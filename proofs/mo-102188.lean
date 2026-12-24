import OMAStatements.S_mo_102188

open OMA.S_mo_102188

/-
Answer: yes. With c_n deterministic, (|S_{n+1}| - c_n)/sqrt n converges in distribution to the Gaussian law N(0,1/3).
Outline: |S_{n+1}| is a maximal signed count of draws below a nondecreasing threshold curve (`config_eq`); its mean is
superdiffusive (`adm_all`), which forces every maximiser to stay near the diagonal (`gap`, `bad_small`); the Efron-Stein
inequality then shows that the maximum differs from the count below the diagonal by a constant plus o(sqrt n) (`var_small`);
the diagonal count is a sum of independent terms, treated by characteristic functions (`limit_law`).
Attribution: Efron-Stein inequality (Efron-Stein 1981, Steele 1986), Doob's L2 maximal inequality;
the two-route multiscale argument is in the spirit of the up-right matching literature
(Ajtai-Komlos-Tusnady, Leighton-Shor, Talagrand). These are reproved here from Mathlib.
Levy's convergence theorem and the Gaussian characteristic function are taken from Mathlib.
-/

namespace MoAux
open MeasureTheory Filter Finset
open scoped unitInterval

noncomputable local instance (priority := 10000) : DecidableEq I := (inferInstance : LinearOrder I).toDecidableEq

noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0
lemma ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; exact ind_nonneg _

/-- signed count below a threshold curve -/
noncomputable def val (n : ℕ) (ε : ℕ → ℝ) (y : ℕ → I) (x : ℕ → I) : ℝ :=
  ∑ e ∈ range n, ε e * ind (x e ≤ y e)

noncomputable def curve (a b : I) (A : Finset ℕ) (x : ℕ → I) (e : ℕ) : I :=
  a ⊔ (A.filter (· ≤ e)).sup (fun i => if x i ≤ b then x i else ⊥)

noncomputable def L (n : ℕ) (ε : ℕ → ℝ) (a b : I) (x : ℕ → I) : ℝ :=
  (range n).powerset.sup' ⟨∅, by simp⟩ (fun A => val n ε (curve a b A x) x)

lemma curve_mono (a b : I) (A : Finset ℕ) (x : ℕ → I) : Monotone (curve a b A x) := by
  intro e f h
  unfold curve
  refine sup_le_sup le_rfl (Finset.sup_mono ?_)
  intro i hi
  simp only [mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans h⟩

lemma curve_ge (a b : I) (A : Finset ℕ) (x : ℕ → I) (e) : a ≤ curve a b A x e := le_sup_left

lemma curve_le {a b : I} (hab : a ≤ b) (A : Finset ℕ) (x : ℕ → I) (e) : curve a b A x e ≤ b := by
  refine sup_le hab (Finset.sup_le fun i _ => ?_)
  split_ifs with h
  · exact h
  · exact bot_le

lemma L_attained {a b : I} (hab : a ≤ b) (n : ℕ) (ε : ℕ → ℝ) (x : ℕ → I) :
    ∃ y : ℕ → I, Monotone y ∧ (∀ e, a ≤ y e) ∧ (∀ e, y e ≤ b) ∧ L n ε a b x = val n ε y x := by
  obtain ⟨A, -, h⟩ := Finset.exists_mem_eq_sup' (s := (range n).powerset) ⟨∅, by simp⟩
    (fun A => val n ε (curve a b A x) x)
  exact ⟨_, curve_mono a b A x, curve_ge a b A x, curve_le hab A x, h⟩

lemma le_L {a b : I} (n : ℕ) (ε : ℕ → ℝ) (x : ℕ → I) (y : ℕ → I) (hy : Monotone y)
    (ha : ∀ e, a ≤ y e) (hb : ∀ e, y e ≤ b) : val n ε y x ≤ L n ε a b x := by
  classical
  let A := (range n).filter (fun e => 0 ≤ ε e ∧ x e ≤ y e)
  refine le_trans ?_ (Finset.le_sup' (fun A => val n ε (curve a b A x) x)
    (show A ∈ (range n).powerset by simp [A]))
  have hc : ∀ e, curve a b A x e ≤ y e := by
    intro e
    refine sup_le (ha e) (Finset.sup_le fun i hi => ?_)
    simp only [mem_filter, A] at hi
    split_ifs
    · exact hi.1.2.2.trans (hy hi.2)
    · exact bot_le
  refine Finset.sum_le_sum fun e he => ?_
  by_cases hs : 0 ≤ ε e
  · refine mul_le_mul_of_nonneg_left (ind_mono fun hx => ?_) hs
    have hm : e ∈ A.filter (· ≤ e) := by simp only [mem_filter, A]; exact ⟨⟨he, hs, hx⟩, le_rfl⟩
    have := Finset.le_sup (f := fun i => if x i ≤ b then x i else ⊥) hm
    simp only [hx.trans (hb e), if_true] at this
    exact this.trans le_sup_right
  · exact mul_le_mul_of_nonpos_left (ind_mono fun hx => hx.trans (hc e)) (not_le.1 hs).le

lemma measurable_curve (a b : I) (A : Finset ℕ) (e : ℕ) : Measurable (fun x => curve a b A x e) := by
  unfold curve
  refine measurable_const.sup ?_
  have hs : ∀ B : Finset ℕ, Measurable (fun x : ℕ → I => B.sup (fun i => if x i ≤ b then x i else ⊥)) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact measurable_const
    | insert i B _ ih =>
      simp only [Finset.sup_insert]
      refine Measurable.sup ?_ ih
      exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
        (measurable_pi_apply i) measurable_const
  exact hs _

lemma measurable_ind {α} [MeasurableSpace α] {p : α → Prop} (h : MeasurableSet {x | p x}) :
    Measurable (fun x => ind (p x)) := by
  classical
  have : (fun x => ind (p x)) = fun x => if p x then (1:ℝ) else 0 := by
    ext x; by_cases hx : p x <;> simp [ind, hx]
  rw [this]
  exact Measurable.ite h measurable_const measurable_const

lemma measurable_L (n : ℕ) (ε : ℕ → ℝ) (a b : I) : Measurable (L n ε a b) := by
  have : L n ε a b = (range n).powerset.sup' ⟨∅, by simp⟩
      (fun A x => val n ε (curve a b A x) x) := by
    ext x
    have h := Finset.sup'_apply (C := fun _ : ℕ → I => ℝ) (s := (range n).powerset) ⟨∅, by simp⟩
      (fun A x => val n ε (curve a b A x) x) x
    exact h.symm
  rw [this]
  refine Finset.measurable_sup' _ fun A _ => ?_
  unfold val
  refine Finset.measurable_fun_sum _ fun e _ => measurable_const.mul (measurable_ind ?_)
  exact measurableSet_le (measurable_pi_apply e) (measurable_curve a b A e)

/-- signs of the draws -/
noncomputable def cfg (e : ℕ) : ℝ := if e = 0 ∨ e % 2 = 1 then 1 else -1

lemma val_step (n : ℕ) (y x : ℕ → I) : val (2*(n+1)+1) cfg y x =
    val (2*n+1) cfg y x + ind (x (2*n+1) ≤ y (2*n+1)) - ind (x (2*n+2) ≤ y (2*n+2)) := by
  have e1 : 2*(n+1)+1 = 2*n+1+1+1 := by ring
  unfold val
  rw [e1, sum_range_succ, sum_range_succ]
  have h1 : cfg (2*n+1) = 1 := by unfold cfg; rw [if_pos]; right; omega
  have h2 : cfg (2*n+1+1) = -1 := by unfold cfg; rw [if_neg]; omega
  rw [h1, h2]; ring

lemma config_sub (x : ℕ → I) (n : ℕ) : ∀ z ∈ configuration x n, ∃ e < 2*n+1, x e = z := by
  induction n with
  | zero => intro z hz; simp [configuration] at hz; exact ⟨0, by simp, hz.symm⟩
  | succ n ih =>
    intro z hz
    have hz' : z ∈ insert (x (2*n+1)) (configuration x n) := by
      simp only [configuration, update] at hz
      split_ifs at hz
      · exact Finset.mem_of_mem_erase hz
      · exact hz
    rcases Finset.mem_insert.1 hz' with h | h
    · exact ⟨2*n+1, by omega, h.symm⟩
    · obtain ⟨e, he, h⟩ := ih z h
      exact ⟨e, by omega, h⟩

noncomputable def cnt (s : Finset I) (q : I) : ℝ := ((s.filter (· ≤ q)).card : ℝ)

lemma cnt_insert {s : Finset I} {u : I} (hu : u ∉ s) (q : I) :
    cnt (insert u s) q = cnt s q + ind (u ≤ q) := by
  unfold cnt
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hu]), ind_true h]; push_cast; ring
  · rw [ind_false h]; ring

lemma cnt_mono (s : Finset I) {q r : I} (h : q ≤ r) : cnt s q ≤ cnt s r := by
  unfold cnt
  exact_mod_cast Finset.card_le_card (fun i hi => by
    simp only [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans h⟩)

lemma cnt_erase {t : Finset I} {w : I} (hw : w ∈ t) (q : I) :
    cnt (t.erase w) q = cnt t q - ind (w ≤ q) := by
  have := cnt_insert (s := t.erase w) (u := w) (by simp) q
  rw [Finset.insert_erase hw] at this
  linarith

lemma config_zero (x y : ℕ → I) : val (2*0+1) cfg y x = cnt (configuration x 0) (y 0) := by
  have := cnt_insert (s := ∅) (u := x 0) (by simp) (y 0)
  have h2 : cnt ∅ (y 0) = 0 := by simp [cnt]
  have h3 : configuration x 0 = insert (x 0) ∅ := by simp [configuration]
  rw [h3, this, h2]
  simp [val, cfg]

lemma config_upper (x : ℕ → I) (hx : Function.Injective x) (n : ℕ) :
    ∀ y : ℕ → I, Monotone y → val (2*n+1) cfg y x ≤ cnt (configuration x n) (y (2*n)) := by
  induction n with
  | zero => intro y _; exact (config_zero x y).le
  | succ n ih =>
    intro y hy
    rw [val_step]
    have hu : x (2*n+1) ∉ configuration x n := fun h => by
      obtain ⟨e, he, h⟩ := config_sub x n _ h
      have := hx h; omega
    have h1 := ih y hy
    have h2 := cnt_mono (configuration x n) (hy (show 2*n ≤ 2*n+1 by omega))
    have h3 := cnt_insert hu (y (2*n+1))
    have h4 := cnt_mono (insert (x (2*n+1)) (configuration x n)) (hy (show 2*n+1 ≤ 2*n+2 by omega))
    have e1 : 2*(n+1) = 2*n+2 := by ring
    rw [e1]
    simp only [configuration, update]
    split_ifs with hr
    · have hwm := Finset.mem_filter.1 (Finset.min'_mem _ hr)
      rw [cnt_erase hwm.1]
      have := ind_mono (fun h => hwm.2.le.trans h : _ ≤ y (2*n+2) → x (2*n+2) ≤ y (2*n+2))
      linarith
    · have := ind_nonneg (x (2*n+2) ≤ y (2*n+2))
      linarith

lemma config_attained (x : ℕ → I) (hx : Function.Injective x) (h0 : ∀ e, x e ≠ ⊥) (n : ℕ) :
    ∀ q : I, ∃ y : ℕ → I, Monotone y ∧ (∀ e, y e ≤ q) ∧
      val (2*n+1) cfg y x = cnt (configuration x n) q := by
  induction n with
  | zero => intro q; exact ⟨fun _ => q, monotone_const, fun _ => le_rfl, config_zero x _⟩
  | succ n ih =>
    intro q
    set t := insert (x (2*n+1)) (configuration x n) with ht
    have hu : x (2*n+1) ∉ configuration x n := fun h => by
      obtain ⟨e, he, h⟩ := config_sub x n _ h
      have := hx h; omega
    have hv : x (2*n+2) ∉ t := fun h => by
      rcases Finset.mem_insert.1 h with h | h
      · have := hx h; omega
      · obtain ⟨e, he, h⟩ := config_sub x n _ h
        have := hx h; omega
    have ext : ∀ q' ≤ q, ∀ r, q' ≤ r → r ≤ q → ∃ z : ℕ → I, Monotone z ∧ (∀ e, z e ≤ q) ∧
        z (2*n+2) = r ∧ val (2*n+1) cfg z x + ind (x (2*n+1) ≤ z (2*n+1)) = cnt t q' := by
      intro q' hq' r hr1 hr2
      obtain ⟨y, hy, hyq, hval⟩ := ih q'
      refine ⟨fun e => if e < 2*n+1 then y e else if e = 2*n+1 then q' else r, ?_, ?_, by simp, ?_⟩
      · intro e f hef
        dsimp only
        split_ifs <;> first | omega | exact hy hef | exact hyq _ | exact (hyq _).trans hr1 | exact hr1 | exact le_rfl
      · intro e; dsimp only
        split_ifs <;> first | exact (hyq _).trans hq' | exact hq' | exact hr2
      · rw [ht, cnt_insert hu, ← hval]
        congr 1
        · refine Finset.sum_congr rfl fun e he => ?_
          have := Finset.mem_range.1 he
          simp only [if_pos this]
        · simp
    have hconf : configuration x (n+1) = update (configuration x n) (x (2*n+1)) (x (2*n+2)) := rfl
    by_cases hdel : ∃ w ∈ t, x (2*n+2) < w ∧ w ≤ q
    · obtain ⟨w, hwt, hvw, hwq⟩ := hdel
      obtain ⟨y, hy, hyq, hy2, hval⟩ := ext q le_rfl q le_rfl le_rfl
      refine ⟨y, hy, hyq, ?_⟩
      rw [val_step, hval, hy2, ind_true (hvw.le.trans hwq), hconf]
      have hr : (t.filter (fun z => x (2*n+2) < z)).Nonempty := ⟨w, by simp [hwt, hvw]⟩
      simp only [update, ← ht]
      rw [dif_pos hr, cnt_erase (Finset.mem_filter.1 (Finset.min'_mem _ hr)).1, ind_true]
      exact (Finset.min'_le _ _ (by simp [hwt, hvw])).trans hwq
    · push Not at hdel
      have hcard : cnt (configuration x (n+1)) q = cnt t q := by
        rw [hconf]; simp only [update, ← ht]
        split_ifs with hr
        · have hm := Finset.mem_filter.1 (Finset.min'_mem _ hr)
          rw [cnt_erase hm.1, ind_false (not_le.2 (hdel _ hm.1 hm.2))]; ring
        · rfl
      by_cases hvq : x (2*n+2) ≤ q
      · set q' := (t.filter (· < x (2*n+2))).sup id with hq'
        have hlt : q' < x (2*n+2) := by
          rw [hq', Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (h0 _))]
          intro b hb; exact (Finset.mem_filter.1 hb).2
        obtain ⟨y, hy, hyq, hy2, hval⟩ := ext q' (hlt.le.trans hvq) q' le_rfl (hlt.le.trans hvq)
        refine ⟨y, hy, hyq, ?_⟩
        rw [val_step, hval, hy2, hcard, ind_false (not_le.2 hlt), sub_zero]
        unfold cnt
        congr 2
        ext z
        simp only [mem_filter]
        refine ⟨fun h => ⟨h.1, h.2.trans (hlt.le.trans hvq)⟩, fun h => ⟨h.1, ?_⟩⟩
        have hz : z < x (2*n+2) := by
          rcases lt_trichotomy z (x (2*n+2)) with h' | h' | h'
          · exact h'
          · exact absurd (h' ▸ h.1) hv
          · exact absurd h.2 (not_le.2 (hdel z h.1 h'))
        exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨h.1, hz⟩)
      · obtain ⟨y, hy, hyq, hy2, hval⟩ := ext q le_rfl q le_rfl le_rfl
        exact ⟨y, hy, hyq, by rw [val_step, hval, hy2, ind_false hvq, hcard, sub_zero]⟩

/-- The cardinality is the maximal signed count below a nondecreasing threshold curve. -/
theorem config_eq (x : ℕ → I) (hx : Function.Injective x) (h0 : ∀ e, x e ≠ ⊥) (n : ℕ) :
    ((configuration x n).card : ℝ) = L (2*n+1) cfg ⊥ ⊤ x := by
  have hc : cnt (configuration x n) ⊤ = ((configuration x n).card : ℝ) := by simp [cnt]
  rw [← hc]
  apply le_antisymm
  · obtain ⟨y, hy, hyq, h⟩ := config_attained x hx h0 n ⊤
    rw [← h]; exact le_L _ _ _ y hy (fun _ => bot_le) hyq
  · obtain ⟨y, hy, -, -, h⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) (2*n+1) cfg x
    rw [h]; exact (config_upper x hx n y hy).trans (cnt_mono _ le_top)

lemma bi {α} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν] {f : α → ℝ} (C : ℝ)
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ (by simpa using hC))

lemma meas_upd (k : ℕ) : Measurable (fun p : (ℕ → I) × I => Function.update p.1 k p.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases h : i = k
  · subst h; simpa using measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply i).comp measurable_fst

lemma resample_map (k : ℕ) :
    (drawLaw.prod (volume : Measure I)).map (fun p => Function.update p.1 k p.2) = drawLaw := by
  refine Measure.eq_infinitePi _ fun s A hA => ?_
  rw [Measure.map_apply (meas_upd k) (MeasurableSet.pi s.countable_toSet fun i _ => hA i)]
  have : (fun p : (ℕ → I) × I => Function.update p.1 k p.2) ⁻¹' (Set.pi s A) =
      (Set.pi (s.erase k) A) ×ˢ (if k ∈ s then A k else Set.univ) := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi => by simpa [Function.update_of_ne hi.1] using h i hi.2, ?_⟩
      split_ifs with hk
      · simpa using h k hk
      · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i = k
      · subst hik; simpa [hi] using h2
      · simpa [Function.update_of_ne hik] using h1 i ⟨hik, hi⟩
  rw [this, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => hA i)]
  split_ifs with hk
  · rw [mul_comm, Finset.mul_prod_erase s (fun i => (volume : Measure I) (A i)) hk]
  · rw [Finset.erase_eq_of_notMem hk]; simp

lemma resample (k : ℕ) {f : (ℕ → I) → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂drawLaw = ∫ x, (∫ t : I, f (Function.update x k t)) ∂drawLaw := by
  conv_lhs => rw [← resample_map k]
  rw [integral_map (meas_upd k).aemeasurable hf.aestronglyMeasurable,
    integral_prod (f := fun p : (ℕ → I) × I => f (Function.update p.1 k p.2)) (bi C (hf.comp (meas_upd k)) (fun x => hC _))]

lemma abs_int_le {α} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂ν| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := C) (ae_of_all _ (by simpa using hC))
  simpa using this

lemma int3 {α} [MeasurableSpace α] {ν : Measure α} {u v w : α → ℝ} (hu : Integrable u ν)
    (hv : Integrable v ν) (hw : Integrable w ν) :
    ∫ x, (u x - v x + w x) ∂ν = ∫ x, u x ∂ν - ∫ x, v x ∂ν + ∫ x, w x ∂ν := by
  have := integral_add (hu.sub hv) hw
  simp only [Pi.sub_apply] at this
  rw [this, integral_sub hu hv]

lemma sq_int_le {α} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) : (∫ x, f x ∂ν)^2 ≤ ∫ x, (f x)^2 ∂ν := by
  set m := ∫ x, f x ∂ν with hm
  have h1 : 0 ≤ ∫ x, (f x - m)^2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have i1 : Integrable f ν := bi C hf hC
  have i2 : Integrable (fun x => (f x)^2) ν := bi (C^2) (hf.pow_const 2) (fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2)
  have h2 : ∫ x, (f x - m)^2 ∂ν = ∫ x, (f x)^2 ∂ν - m^2 := by
    have : ∀ x, (f x - m)^2 = (f x)^2 - 2*m*f x + m^2 := fun x => by ring
    simp_rw [this]
    rw [int3 i2 (i1.const_mul _) (integrable_const _), integral_const_mul, ← hm]
    simp; ring
  linarith

/-- influence of coordinate `i` -/
noncomputable def infl (i : ℕ) (f : (ℕ → I) → ℝ) : ℝ :=
  ∫ x, (∫ t : I, (f x - f (Function.update x i t))^2) ∂drawLaw

/-- Efron–Stein inequality (with a non-sharp constant). -/
theorem efron_stein (n : ℕ) : ∀ (f : (ℕ → I) → ℝ) (C : ℝ), Measurable f → (∀ x, |f x| ≤ C) →
    (∀ x x', (∀ i < n, x i = x' i) → f x = f x') →
    ∫ x, (f x)^2 ∂drawLaw - (∫ x, f x ∂drawLaw)^2 ≤ ∑ i ∈ range n, infl i f := by
  induction n with
  | zero =>
    intro f C _ _ hd
    have : f = fun _ => f (fun _ => 0) := funext fun x => hd _ _ (by simp)
    rw [this]; simp
  | succ n ih =>
    intro f C hf hC hd
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => 0))
    set h : (ℕ → I) → ℝ := fun x => ∫ t : I, f (Function.update x n t) with hh
    have hm2 : Measurable (fun p : (ℕ → I) × I => f (Function.update p.1 n p.2)) := hf.comp (meas_upd n)
    have hhm : Measurable h := (hm2.stronglyMeasurable.integral_prod_right').measurable
    have hhC : ∀ x, |h x| ≤ C := fun x => abs_int_le fun t => hC _
    have hhd : ∀ x x', (∀ i < n, x i = x' i) → h x = h x' := by
      intro x x' hx
      simp only [hh]
      congr 1; ext t
      refine hd _ _ fun i hi => ?_
      by_cases hin : i = n
      · subst hin; simp
      · rw [Function.update_of_ne hin, Function.update_of_ne hin]; exact hx i (by omega)
    have hhu : ∀ x t, h (Function.update x n t) = h x := fun x t => by
      simp only [hh, Function.update_idem]
    have key := ih h C hhm hhC hhd
    have sb : ∀ {a b : ℝ}, |a| ≤ C → |b| ≤ C → |a-b| ≤ 2*C := by
      intro a b ha hb
      rw [abs_le] at *; constructor <;> linarith
    have sqb : ∀ {a b : ℝ}, |a| ≤ C → |b| ≤ C → |(a-b)^2| ≤ (2*C)^2 := by
      intro a b ha hb
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (sb ha hb) 2
    have hmean : ∫ x, h x ∂drawLaw = ∫ x, f x ∂drawLaw := (resample n hf hC).symm
    have mb : ∀ {a b : ℝ}, |a| ≤ C → |b| ≤ C → |a*b| ≤ C*C := by
      intro a b ha hb; rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hC0
    have hcross : ∫ x, f x * h x ∂drawLaw = ∫ x, h x * h x ∂drawLaw := by
      rw [resample n (f := fun x => f x * h x) (hf.mul hhm) (C := C*C) (fun x => mb (hC x) (hhC x))]
      congr 1; ext x
      simp_rw [hhu]
      rw [integral_mul_const]
    have hlast : ∫ x, (f x)^2 ∂drawLaw - ∫ x, (h x)^2 ∂drawLaw ≤ infl n f := by
      have e1 : ∫ x, (f x)^2 ∂drawLaw - ∫ x, (h x)^2 ∂drawLaw = ∫ x, (f x - h x)^2 ∂drawLaw := by
        have : ∀ x, (f x - h x)^2 = (f x)^2 - 2*(f x*h x) + (h x)^2 := fun x => by ring
        simp_rw [this]
        have i1 : Integrable (fun x => (f x)^2) drawLaw := bi (C*C) (hf.pow_const 2) (fun x => by
          rw [pow_two]; exact mb (hC x) (hC x))
        have i2 : Integrable (fun x => (h x)^2) drawLaw := bi (C*C) (hhm.pow_const 2) (fun x => by
          rw [pow_two]; exact mb (hhC x) (hhC x))
        have i3 : Integrable (fun x => 2*(f x*h x)) drawLaw :=
          (bi (C*C) (hf.mul hhm) (fun x => mb (hC x) (hhC x))).const_mul 2
        rw [int3 i1 i3 i2, integral_const_mul, hcross]
        simp_rw [← pow_two]; ring
      rw [e1]
      have hsm : Measurable (fun p : (ℕ → I) × I => (f p.1 - f (Function.update p.1 n p.2))^2) :=
        ((hf.comp measurable_fst).sub hm2).pow_const 2
      refine integral_mono (bi ((2*C)^2) ((hf.sub hhm).pow_const 2) (fun x => sqb (hC x) (hhC x)))
        (bi ((2*C)^2) hsm.stronglyMeasurable.integral_prod_right'.measurable
          (fun x => abs_int_le fun t => sqb (hC x) (hC _))) fun x => ?_
      have hx : Measurable (fun t : I => f (Function.update x n t)) := hm2.comp measurable_prodMk_left
      have := sq_int_le (ν := (volume : Measure I)) (f := fun t => f x - f (Function.update x n t))
        (C := 2*C) (measurable_const.sub hx) (fun t => sb (hC _) (hC _))
      rw [integral_sub (integrable_const _) (bi C hx fun t => hC _)] at this
      simpa using this
    have hrest : ∀ i ∈ range n, infl i h ≤ infl i f := by
      intro i hi
      have hin : i ≠ n := by have := Finset.mem_range.1 hi; omega
      unfold infl
      set Φ : (ℕ → I) → ℝ := fun x => ∫ t : I, (f x - f (Function.update x i t))^2 with hΦ
      have hsm : Measurable (fun p : (ℕ → I) × I => (f p.1 - f (Function.update p.1 i p.2))^2) :=
        ((hf.comp measurable_fst).sub (hf.comp (meas_upd i))).pow_const 2
      have hΦm : Measurable Φ := hsm.stronglyMeasurable.integral_prod_right'.measurable
      have hΦb : ∀ x, |Φ x| ≤ (2*C)^2 := fun x => abs_int_le fun t => sqb (hC x) (hC _)
      rw [resample n hΦm hΦb]
      have hsm' : Measurable (fun p : (ℕ → I) × I => (h p.1 - h (Function.update p.1 i p.2))^2) :=
        ((hhm.comp measurable_fst).sub (hhm.comp (meas_upd i))).pow_const 2
      refine integral_mono (bi ((2*C)^2) hsm'.stronglyMeasurable.integral_prod_right'.measurable
          (fun x => abs_int_le fun t => sqb (hhC x) (hhC _)))
        (bi ((2*C)^2) (hΦm.comp (meas_upd n)).stronglyMeasurable.integral_prod_right'.measurable
          (fun x => abs_int_le fun t => hΦb _)) fun x => ?_
      have hj : Measurable (fun p : I × I => (f (Function.update x n p.1) -
          f (Function.update (Function.update x n p.1) i p.2))^2) := by
        have a1 : Measurable (fun p : I × I => Function.update x n p.1) :=
          (meas_upd n).comp (measurable_const.prodMk measurable_fst)
        exact ((hf.comp a1).sub (hf.comp ((meas_upd i).comp (a1.prodMk measurable_snd)))).pow_const 2
      simp only [hΦ]
      rw [integral_integral_swap (bi ((2*C)^2) hj (fun p => sqb (hC _) (hC _)))]
      refine integral_mono (bi ((2*C)^2) (hsm'.comp measurable_prodMk_left) (fun t => sqb (hhC _) (hhC _)))
        (bi ((2*C)^2) (hj.stronglyMeasurable.integral_prod_left'.measurable)
          (fun x => abs_int_le fun t => sqb (hC _) (hC _))) fun t => ?_
      have m1 : Measurable (fun s : I => f (Function.update x n s)) := hm2.comp measurable_prodMk_left
      have m2 : Measurable (fun s : I => f (Function.update (Function.update x i t) n s)) :=
        hm2.comp measurable_prodMk_left
      have := sq_int_le (ν := (volume : Measure I)) (f := fun s => f (Function.update x n s) -
        f (Function.update (Function.update x i t) n s)) (C := 2*C) (m1.sub m2) (fun s => sb (hC _) (hC _))
      rw [integral_sub (bi C m1 fun t => hC _) (bi C m2 fun t => hC _)] at this
      refine this.trans (le_of_eq ?_)
      congr 1; ext s
      rw [Function.update_comm hin]
    rw [sum_range_succ, ← hmean]
    have := Finset.sum_le_sum hrest
    linarith


-- part 3
/-- alternating signs -/
noncomputable def sg (e : ℕ) : ℝ := if e % 2 = 0 then 1 else -1
noncomputable def blk (s : ℕ) (e : ℕ) : ℝ := if 2 * s ≤ e then sg e else 0
/-- maximal count using the pairs `s ≤ j < t` with thresholds in `[a,b]` -/
noncomputable def bx (s t : ℕ) (a b : I) (x : ℕ → I) : ℝ := L (2*t) (blk s) a b x

lemma val_pairs (s t : ℕ) (hst : s ≤ t) (y x : ℕ → I) :
    val (2*t) (blk s) y x = ∑ j ∈ Ico s t, (ind (x (2*j) ≤ y (2*j)) - ind (x (2*j+1) ≤ y (2*j+1))) := by
  induction t, hst using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, sum_empty]
    refine sum_eq_zero fun e he => ?_
    have := Finset.mem_range.1 he
    simp [blk, show ¬ 2*s ≤ e by omega]
  | succ t hst ih =>
    rw [Finset.sum_Ico_succ_top hst, ← ih, show 2*(t+1) = 2*t+1+1 by ring]
    unfold val
    rw [sum_range_succ, sum_range_succ]
    have h1 : blk s (2*t) = 1 := by unfold blk sg; rw [if_pos (by omega), if_pos (by omega)]
    have h2 : blk s (2*t+1) = -1 := by unfold blk sg; rw [if_pos (by omega), if_neg (by omega)]
    rw [h1, h2]; ring

lemma bx_super {s r t : ℕ} (h1 : s ≤ r) (h2 : r ≤ t) {a m b : I} (ha : a ≤ m) (hb : m ≤ b) (x : ℕ → I) :
    bx s r a m x + bx r t m b x ≤ bx s t a b x := by
  obtain ⟨y, hy, hya, hyb, e1⟩ := L_attained ha (2*r) (blk s) x
  obtain ⟨z, hz, hza, hzb, e2⟩ := L_attained hb (2*t) (blk r) x
  unfold bx
  rw [e1, e2, val_pairs s r h1, val_pairs r t h2]
  refine le_trans (le_of_eq ?_) (le_L (2*t) (blk s) x (fun e => if e < 2*r then y e else z e) ?_ ?_ ?_)
  · rw [val_pairs s t (h1.trans h2), ← Finset.sum_Ico_consecutive _ h1 h2]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_Ico.1 hj
      simp only [show 2*j < 2*r by omega, show 2*j+1 < 2*r by omega, if_true]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_Ico.1 hj
      simp only [show ¬ 2*j < 2*r by omega, show ¬ 2*j+1 < 2*r by omega, if_false]
  · intro e f hef
    dsimp only
    split_ifs
    · exact hy hef
    · exact (hyb _).trans (hza _)
    · omega
    · exact hz hef
  · intro e; split_ifs
    · exact hya e
    · exact ha.trans (hza e)
  · intro e; split_ifs
    · exact (hyb e).trans hb
    · exact hzb e

/-- exchange the bands `(a,a']` and `(c,c']` of equal length by translation -/
noncomputable def ex (a a' c c' u : I) : I := by
  classical
  exact if a < u ∧ u ≤ a' then Set.projIcc 0 1 zero_le_one ((u:ℝ) + (c - a))
    else if c < u ∧ u ≤ c' then Set.projIcc 0 1 zero_le_one ((u:ℝ) - (c - a)) else u

lemma ex_ghost {a a' c c' u : I} (hl : (a':ℝ) - a = c' - c) (hac : a ≤ c) (h : a < u ∧ u ≤ a') :
    (ex a a' c c' u : ℝ) = u + (c - a) := by
  unfold ex; rw [if_pos h, Set.projIcc_of_mem]
  have h1 : (a:ℝ) < u := h.1
  have h2 : (u:ℝ) ≤ a' := h.2
  have h3 : (a:ℝ) ≤ c := hac
  exact ⟨by linarith [u.2.1], by linarith [c'.2.2]⟩

lemma ex_band {a a' c c' u : I} (hl : (a':ℝ) - a = c' - c) (hac : a' ≤ c) (h0 : a ≤ a') (h : c < u ∧ u ≤ c') :
    (ex a a' c c' u : ℝ) = u - (c - a) := by
  unfold ex; rw [if_neg (fun hh => absurd (hh.2.trans hac) (not_le.2 h.1)), if_pos h, Set.projIcc_of_mem]
  have h1 : (c:ℝ) < u := h.1
  have h3 : (a:ℝ) ≤ c := h0.trans hac
  exact ⟨by linarith [a.2.1], by linarith [u.2.2]⟩

lemma ex_other {a a' c c' u : I} (h : ¬ (a < u ∧ u ≤ a')) (h' : ¬ (c < u ∧ u ≤ c')) : ex a a' c c' u = u := by
  unfold ex; rw [if_neg h, if_neg h']

lemma ex_meas (a a' c c' : I) : Measurable (ex a a' c c') := by
  unfold ex
  refine Measurable.ite (measurableSet_Ioc (a := a) (b := a')) ?_ (Measurable.ite (measurableSet_Ioc (a := c) (b := c')) ?_ measurable_id)
  · exact continuous_projIcc.measurable.comp (measurable_subtype_coe.add_const _)
  · exact continuous_projIcc.measurable.comp (measurable_subtype_coe.sub_const _)

lemma ex_mp {a a' c c' : I} (hl : (a':ℝ) - a = c' - c) (hac : a' ≤ c) (h0 : a ≤ a') :
    MeasurePreserving (ex a a' c c') (volume : Measure I) volume := by
  have hm := ex_meas a a' c c'
  refine ⟨hm, ?_⟩
  have hca : a ≤ c := h0.trans hac
  have ra : (a:ℝ) ≤ a' := h0
  have rc : (a':ℝ) ≤ c := hac
  ext A hA
  rw [Measure.map_apply hm hA]
  set d : ℝ := c - a with hd
  have hval : MeasurableSet (Subtype.val '' A) := unitInterval.measurableEmbedding_coe.measurableSet_image' hA
  -- split both sides
  have hG : MeasurableSet (Set.Ioc a a') := measurableSet_Ioc
  have hB : MeasurableSet (Set.Ioc c c') := measurableSet_Ioc
  have key1 : (volume : Measure I) (ex a a' c c' ⁻¹' A ∩ Set.Ioc a a') = volume (A ∩ Set.Ioc c c') := by
    rw [unitInterval.volume_apply, unitInterval.volume_apply,
      ← measure_preimage_add_right volume d (Subtype.val '' (A ∩ Set.Ioc c c'))]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have e := ex_ghost hl hca h2
      refine ⟨_, ⟨h1, ?_⟩, e⟩
      have h3 : (a:ℝ) < u := h2.1
      have h4 : (u:ℝ) ≤ a' := h2.2
      constructor
      · show (c:ℝ) < _; rw [e]; linarith
      · show _ ≤ (c':ℝ); rw [e]; linarith
    · rintro ⟨v, ⟨h1, h2⟩, h3⟩
      have h4 : (c:ℝ) < v := h2.1
      have h5 : (v:ℝ) ≤ c' := h2.2
      have hu : z ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [a.2.1], by linarith [a'.2.2]⟩
      have hb : a < (⟨z, hu⟩ : I) ∧ (⟨z, hu⟩ : I) ≤ a' :=
        ⟨show (a:ℝ) < z by linarith, show z ≤ (a':ℝ) by linarith⟩
      refine ⟨⟨z, hu⟩, ⟨?_, hb⟩, rfl⟩
      have e := ex_ghost hl hca hb
      have : ex a a' c c' ⟨z, hu⟩ = v := Subtype.ext (by rw [e]; exact h3.symm)
      rw [this]; exact h1
  have key2 : (volume : Measure I) (ex a a' c c' ⁻¹' A ∩ Set.Ioc c c') = volume (A ∩ Set.Ioc a a') := by
    rw [unitInterval.volume_apply, unitInterval.volume_apply,
      ← measure_preimage_add_right volume (-d) (Subtype.val '' (A ∩ Set.Ioc a a'))]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have e := ex_band hl hac h0 h2
      refine ⟨_, ⟨h1, ?_⟩, by rw [e]; ring⟩
      have h3 : (c:ℝ) < u := h2.1
      have h4 : (u:ℝ) ≤ c' := h2.2
      constructor
      · show (a:ℝ) < _; rw [e]; linarith
      · show _ ≤ (a':ℝ); rw [e]; linarith
    · rintro ⟨v, ⟨h1, h2⟩, h3⟩
      have h4 : (a:ℝ) < v := h2.1
      have h5 : (v:ℝ) ≤ a' := h2.2
      have hu : z ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [c.2.1], by linarith [c'.2.2]⟩
      have hb : c < (⟨z, hu⟩ : I) ∧ (⟨z, hu⟩ : I) ≤ c' :=
        ⟨show (c:ℝ) < z by linarith, show z ≤ (c':ℝ) by linarith⟩
      refine ⟨⟨z, hu⟩, ⟨?_, hb⟩, rfl⟩
      have e := ex_band hl hac h0 hb
      have : ex a a' c c' ⟨z, hu⟩ = v := Subtype.ext (by rw [e, h3]; ring)
      rw [this]; exact h1
  have key3 : ((ex a a' c c' ⁻¹' A) \ Set.Ioc a a') \ Set.Ioc c c' = (A \ Set.Ioc a a') \ Set.Ioc c c' := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [ex_other h2 h3] at h1; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by rw [ex_other h2 h3]; exact h1, h2⟩, h3⟩
  have dis : ∀ X : Set I, (X \ Set.Ioc a a') ∩ Set.Ioc c c' = X ∩ Set.Ioc c c' := by
    intro X; ext u
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioc]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hh => absurd (hh.2.trans hac) (not_le.2 h.2.1)⟩, h.2⟩⟩
  have split : ∀ X : Set I, (volume : Measure I) X = volume (X ∩ Set.Ioc a a') + (volume (X ∩ Set.Ioc c c') +
      volume ((X \ Set.Ioc a a') \ Set.Ioc c c')) := by
    intro X
    rw [← dis X, measure_inter_add_sdiff _ hB, measure_inter_add_sdiff _ hG]
  rw [split (ex a a' c c' ⁻¹' A), split A, key1, key2, key3]
  ring

/-- exchange the bands for all pairs `r ≤ j < r'` -/
noncomputable def tau (a a' c c' : I) (r r' : ℕ) (x : ℕ → I) (e : ℕ) : I :=
  if 2*r ≤ e ∧ e < 2*r' then ex a a' c c' (x e) else x e

lemma tau_mp {a a' c c' : I} (hl : (a':ℝ) - a = c' - c) (hac : a' ≤ c) (h0 : a ≤ a') (r r' : ℕ) :
    MeasurePreserving (tau a a' c c' r r') drawLaw drawLaw := by
  have hf : ∀ e : ℕ, MeasurePreserving (fun u : I => if 2*r ≤ e ∧ e < 2*r' then ex a a' c c' u else u)
      (volume : Measure I) volume := by
    intro e; split_ifs
    · exact ex_mp hl hac h0
    · exact MeasurePreserving.id _
  refine ⟨measurable_pi_lambda _ fun e => (hf e).measurable.comp (measurable_pi_apply e), ?_⟩
  have := Measure.infinitePi_map_pi (μ := fun _ : ℕ => (volume : Measure I)) (fun e => (hf e).measurable)
  refine this.trans ?_
  congr 1; ext1 e
  exact (hf e).map_eq

noncomputable def hh (a a' c c' u : I) : ℝ := ind (c < u ∧ u ≤ c') - ind (a < u ∧ u ≤ a')

lemma ex_above {a a' c c' : I} (hl : (a':ℝ) - a = c' - c) (hac : a' ≤ c) (h0 : a ≤ a') (hc : c ≤ c')
    (u p : I) (hp : c' ≤ p) : ind (ex a a' c c' u ≤ p) = ind (u ≤ p) := by
  have ra : (a:ℝ) ≤ a' := h0
  have rc : (a':ℝ) ≤ c := hac
  have rp : (c':ℝ) ≤ p := hp
  have rcc : (c:ℝ) ≤ c' := hc
  by_cases h1 : a < u ∧ u ≤ a'
  · have h2 : (u:ℝ) ≤ a' := h1.2
    rw [ind_true (h1.2.trans (hac.trans (hc.trans hp))), ind_true]
    show (ex a a' c c' u : ℝ) ≤ p
    rw [ex_ghost hl (h0.trans hac) h1]; linarith
  · by_cases h2 : c < u ∧ u ≤ c'
    · have h3 : (u:ℝ) ≤ c' := h2.2
      rw [ind_true (h2.2.trans hp), ind_true]
      show (ex a a' c c' u : ℝ) ≤ p
      rw [ex_band hl hac h0 h2]; linarith
    · rw [ex_other h1 h2]

lemma ex_between {a a' c c' : I} (hl : (a':ℝ) - a = c' - c) (hac : a' ≤ c) (h0 : a ≤ a')
    (u p : I) (hp : a' ≤ p) (hp' : p ≤ c) :
    ind (ex a a' c c' u ≤ p) = ind (u ≤ p) + hh a a' c c' u := by
  have ra : (a:ℝ) ≤ a' := h0
  have rc : (a':ℝ) ≤ c := hac
  have rp : (a':ℝ) ≤ p := hp
  have rp' : (p:ℝ) ≤ c := hp'
  unfold hh
  by_cases h1 : a < u ∧ u ≤ a'
  · have h2 : (a:ℝ) < u := h1.1
    have h3 : ¬ (c < u ∧ u ≤ c') := fun h => absurd (h1.2.trans hac) (not_le.2 h.1)
    rw [ind_true (h1.2.trans hp), ind_true h1, ind_false h3, ind_false]
    · ring
    · refine not_le.2 ?_
      show (p:ℝ) < _
      rw [ex_ghost hl (h0.trans hac) h1]; linarith
  · by_cases h2 : c < u ∧ u ≤ c'
    · have h3 : (u:ℝ) ≤ c' := h2.2
      rw [ind_false (not_le.2 (hp'.trans_lt h2.1)), ind_true h2, ind_false h1, ind_true]
      · ring
      · show (ex a a' c c' u : ℝ) ≤ p
        rw [ex_band hl hac h0 h2]; linarith
    · rw [ex_other h1 h2, ind_false h1, ind_false h2]; ring

/-- linear statistic -/
noncomputable def SS (a a' c c' : I) (r k : ℕ) (x : ℕ → I) : ℝ :=
  ∑ i ∈ range k, sg (r+i) * hh a a' c c' (x (r+i))

lemma SS_pairs (a a' c c' : I) (r r' : ℕ) (h : r ≤ r') (x : ℕ → I) :
    SS a a' c c' (2*r) (2*(r'-r)) x = ∑ j ∈ Ico r r', (hh a a' c c' (x (2*j)) - hh a a' c c' (x (2*j+1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp [SS]
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ← ih (by omega)]
    unfold SS
    rw [show 2*(k+1) = 2*k+1+1 by ring, sum_range_succ, sum_range_succ]
    have h1 : sg (2*r+2*k) = 1 := by unfold sg; rw [if_pos (by omega)]
    have h2 : sg (2*r+(2*k+1)) = -1 := by unfold sg; rw [if_neg (by omega)]
    rw [h1, h2, show 2*(r+k) = 2*r+2*k by ring, show 2*r+2*k+1 = 2*r+(2*k+1) by ring]; ring

/-- if every admissible curve changes its value by `D`, so does the maximum -/
lemma bx_shift {s t : ℕ} {a b : I} (hab : a ≤ b) (x x' : ℕ → I) (D : ℝ)
    (h : ∀ y : ℕ → I, (∀ e, a ≤ y e) → (∀ e, y e ≤ b) → val (2*t) (blk s) y x' = val (2*t) (blk s) y x + D) :
    bx s t a b x' = bx s t a b x + D := by
  unfold bx
  obtain ⟨y, hy, hya, hyb, e1⟩ := L_attained hab (2*t) (blk s) x
  obtain ⟨z, hz, hza, hzb, e2⟩ := L_attained hab (2*t) (blk s) x'
  apply le_antisymm
  · rw [e2, h z hza hzb]
    have := le_L (2*t) (blk s) x z hz hza hzb
    linarith
  · rw [e1, ← h y hya hyb]
    exact le_L (2*t) (blk s) x' y hy hya hyb

lemma bx_out {s t r r' : ℕ} (hst : s ≤ t) (h : t ≤ r ∨ r' ≤ s) {a a' c c' p q : I} (hpq : p ≤ q) (x : ℕ → I) :
    bx s t p q (tau a a' c c' r r' x) = bx s t p q x := by
  have := bx_shift (s := s) (t := t) hpq x (tau a a' c c' r r' x) 0 (fun y _ _ => by
    rw [val_pairs s t hst, val_pairs s t hst, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    unfold tau
    rw [if_neg (by omega), if_neg (by omega)])
  simpa using this

lemma bx_above {s t r r' : ℕ} (hst : s ≤ t) {a a' c c' p q : I} (hl : (a':ℝ) - a = c' - c) (hac : a' ≤ c)
    (h0 : a ≤ a') (hc : c ≤ c') (hp : c' ≤ p) (hpq : p ≤ q) (x : ℕ → I) :
    bx s t p q (tau a a' c c' r r' x) = bx s t p q x := by
  have := bx_shift (s := s) (t := t) hpq x (tau a a' c c' r r' x) 0 (fun y hy _ => by
    rw [val_pairs s t hst, val_pairs s t hst, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold tau
    congr 1
    · split_ifs
      · exact ex_above hl hac h0 hc _ _ (hp.trans (hy _))
      · rfl
    · split_ifs
      · exact ex_above hl hac h0 hc _ _ (hp.trans (hy _))
      · rfl)
  simpa using this

lemma bx_between {s r r' : ℕ} (h1 : s ≤ r) (h2 : r ≤ r') {a a' c c' : I} (hl : (a':ℝ) - a = c' - c)
    (hac : a' ≤ c) (h0 : a ≤ a') (x : ℕ → I) :
    bx s r' a' c (tau a a' c c' r r' x) = bx s r' a' c x + SS a a' c c' (2*r) (2*(r'-r)) x := by
  refine bx_shift hac x _ _ fun y hya hyb => ?_
  rw [val_pairs s r' (h1.trans h2), val_pairs s r' (h1.trans h2), SS_pairs _ _ _ _ r r' h2,
    ← Finset.sum_Ico_consecutive _ h1 h2, ← Finset.sum_Ico_consecutive _ h1 h2, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    unfold tau
    rw [if_neg (by omega), if_neg (by omega)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    unfold tau
    rw [if_pos (by omega), if_pos (by omega), ex_between hl hac h0 _ _ (hya _) (hyb _),
      ex_between hl hac h0 _ _ (hya _) (hyb _)]
    ring


-- part 4
lemma iadd {α} [MeasurableSpace α] {ν : Measure α} {u v : α → ℝ} (hu : Integrable u ν)
    (hv : Integrable v ν) : ∫ x, (u x + v x) ∂ν = ∫ x, u x ∂ν + ∫ x, v x ∂ν := integral_add hu hv
lemma iaddI {α} [MeasurableSpace α] {ν : Measure α} {u v : α → ℝ} (hu : Integrable u ν)
    (hv : Integrable v ν) : Integrable (fun x => u x + v x) ν := hu.add hv
/-- independence of a fresh draw -/
lemma single_indep (j : ℕ) {F : (ℕ → I) → ℝ} {g : I → ℝ} {C D : ℝ} (hF : Measurable F)
    (hFC : ∀ x, |F x| ≤ C) (hg : Measurable g) (hgD : ∀ u, |g u| ≤ D)
    (h1 : ∀ x t, F (Function.update x j t) = F x) :
    ∫ x, F x * g (x j) ∂drawLaw = (∫ x, F x ∂drawLaw) * ∫ u : I, g u := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hFC (fun _ => 0))
  rw [resample j (f := fun x => F x * g (x j)) (C := C*D) (hF.mul (hg.comp (measurable_pi_apply j)))
    (fun x => by rw [abs_mul]; exact mul_le_mul (hFC x) (hgD _) (abs_nonneg _) hC)]
  simp_rw [h1, Function.update_self, integral_const_mul]
  rw [integral_mul_const]

lemma int_ind {S : Set I} (hS : MeasurableSet S) : ∫ u : I, ind (u ∈ S) = (volume : Measure I).real S := by
  have : (fun u : I => ind (u ∈ S)) = S.indicator (fun _ => (1:ℝ)) := by
    ext u; by_cases h : u ∈ S
    · rw [ind_true h, Set.indicator_of_mem h]
    · rw [ind_false h, Set.indicator_of_notMem h]
  rw [this, integral_indicator_const _ hS]; simp

lemma vol_Ioc {a b : I} (h : a ≤ b) : (volume : Measure I).real (Set.Ioc a b) = (b:ℝ) - a := by
  rw [Measure.real, unitInterval.volume_Ioc, ENNReal.toReal_ofReal]
  exact sub_nonneg.2 h

lemma sg_sq (e : ℕ) : sg e ^ 2 = 1 := by unfold sg; split_ifs <;> norm_num
lemma sg_abs (e : ℕ) : |sg e| = 1 := by unfold sg; split_ifs <;> norm_num

lemma hh_abs (a a' c c' u : I) : |hh a a' c c' u| ≤ 1 := by unfold hh ind; split_ifs <;> norm_num
lemma hh_cub (a a' c c' u : I) : hh a a' c c' u ^ 3 = hh a a' c c' u := by unfold hh ind; split_ifs <;> norm_num
lemma mI1 (a a' : I) : Measurable (fun u : I => ind (a < u ∧ u ≤ a')) :=
  measurable_ind (measurableSet_Ioc (a := a) (b := a'))
lemma hh_meas (a a' c c' : I) : Measurable (hh a a' c c') := (mI1 c c').sub (mI1 a a')
lemma bI1 (p : Prop) : |ind p| ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma int_I1 {a a' : I} (h : a ≤ a') : ∫ u : I, ind (a < u ∧ u ≤ a') = (a':ℝ) - a := by
  rw [← vol_Ioc h, ← int_ind measurableSet_Ioc]; rfl

lemma int_hh {a a' c c' : I} (h : a ≤ a') (h' : c ≤ c') (hl : (a':ℝ) - a = c' - c) :
    ∫ u : I, hh a a' c c' u = 0 := by
  unfold hh
  rw [integral_sub (bi 1 (mI1 c c') fun _ => bI1 _) (bi 1 (mI1 a a') fun _ => bI1 _), int_I1 h, int_I1 h']
  linarith

lemma int_hh_sq {a a' c c' : I} (h : a ≤ a') (h' : c ≤ c') (hd : a' ≤ c) (hl : (a':ℝ) - a = c' - c) :
    ∫ u : I, hh a a' c c' u ^ 2 = 2 * ((a':ℝ) - a) := by
  have e : ∀ u, hh a a' c c' u ^ 2 = ind (c < u ∧ u ≤ c') + ind (a < u ∧ u ≤ a') := by
    intro u; unfold hh
    by_cases h1 : a < u ∧ u ≤ a'
    · rw [ind_true h1, ind_false (fun h2 => absurd (h1.2.trans hd) (not_le.2 h2.1))]; norm_num
    · rw [ind_false h1]; unfold ind; split_ifs <;> norm_num
  simp_rw [e]
  rw [integral_add (bi 1 (mI1 c c') fun _ => bI1 _) (bi 1 (mI1 a a') fun _ => bI1 _), int_I1 h, int_I1 h']
  linarith

lemma SS_meas (a a' c c' : I) (r k : ℕ) : Measurable (SS a a' c c' r k) := by
  unfold SS
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  exact measurable_const.mul ((hh_meas a a' c c').comp (measurable_pi_apply (r+i)))

lemma X_abs (a a' c c' : I) (e : ℕ) (u : I) : |sg e * hh a a' c c' u| ≤ 1 := by
  rw [abs_mul, sg_abs, one_mul]; exact hh_abs _ _ _ _ _

lemma SS_abs (a a' c c' : I) (r k : ℕ) (x) : |SS a a' c c' r k x| ≤ k := by
  unfold SS
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => X_abs a a' c c' _ _).trans ?_
  simp

lemma SS_upd (a a' c c' : I) (r k : ℕ) (x : ℕ → I) (t : I) :
    SS a a' c c' r k (Function.update x (r+k) t) = SS a a' c c' r k x := by
  unfold SS
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [Function.update_of_ne (by omega)]

lemma SS_moments {a a' c c' : I} (h : a ≤ a') (h' : c ≤ c') (hd : a' ≤ c) (hl : (a':ℝ) - a = c' - c) (r k : ℕ) {q : ℝ}
    (hq : q = 2 * ((a':ℝ) - a)) :
    ∫ x, (SS a a' c c' r k x)^2 ∂drawLaw = k * q ∧
    ∫ x, (SS a a' c c' r k x)^4 ∂drawLaw ≤ 3 * (k*q)^2 + k*q := by
  have hq0 : 0 ≤ q := by
    have h1 : (a:ℝ) ≤ a' := h
    linarith
  induction k with
  | zero => simp [SS]
  | succ k ih =>
    set S := SS a a' c c' r k with hS
    set X : (ℕ → I) → ℝ := fun x => sg (r+k) * hh a a' c c' (x (r+k)) with hX
    have hs : ∀ x, SS a a' c c' r (k+1) x = S x + X x := fun x => by
      simp only [SS, hS, hX, sum_range_succ]
    have mS : Measurable S := SS_meas _ _ _ _ _ _
    have bS : ∀ x, |S x| ≤ k := SS_abs _ _ _ _ _ _
    have bSp : ∀ (m : ℕ) x, |S x ^ m| ≤ (k:ℝ)^m := fun m x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bS x) m
    have gm := hh_meas a a' c c'
    have gb := hh_abs a a' c c'
    have I1 : ∀ m : ℕ, ∫ x, S x ^ m * X x ∂drawLaw = 0 := fun m => by
      have := single_indep (r+k) (F := fun x => S x ^ m) (g := fun u => sg (r+k) * hh a a' c c' u)
        (mS.pow_const m) (bSp m) (measurable_const.mul gm) (X_abs a a' c c' (r+k))
        (fun x t => by simp only [hS]; rw [SS_upd])
      rw [integral_const_mul, int_hh h h' hl, mul_zero, mul_zero] at this
      exact this
    have I2 : ∀ m : ℕ, ∫ x, S x ^ m * X x ^ 2 ∂drawLaw = (∫ x, S x ^ m ∂drawLaw) * q := fun m => by
      have := single_indep (r+k) (F := fun x => S x ^ m) (g := fun u => (sg (r+k) * hh a a' c c' u)^2) (D := 1)
        (mS.pow_const m) (bSp m) ((measurable_const.mul gm).pow_const 2)
        (fun u => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (X_abs a a' c c' _ _))
        (fun x t => by simp only [hS]; rw [SS_upd])
      simp_rw [mul_pow (sg (r+k)), sg_sq, one_mul] at this
      rw [int_hh_sq h h' hd hl, ← hq] at this
      simp only [hX, mul_pow, sg_sq, one_mul]
      exact this
    have mX : Measurable X := measurable_const.mul (gm.comp (measurable_pi_apply (r+k)))
    have bX : ∀ x, |X x| ≤ 1 := fun x => X_abs _ _ _ _ _ _
    have J : ∀ m l : ℕ, Integrable (fun x => S x ^ m * X x ^ l) drawLaw := fun m l =>
      bi ((k:ℝ)^m) ((mS.pow_const m).mul (mX.pow_const l)) (fun x => by
        rw [abs_mul]
        calc |S x ^ m| * |X x ^ l| ≤ (k:ℝ)^m * 1 := mul_le_mul (bSp m x)
              (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (bX x)) (abs_nonneg _) (by positivity)
          _ = _ := mul_one _)
    have J1 : ∀ m, Integrable (fun x => S x ^ m * X x) drawLaw := fun m => by simpa using J m 1
    have J0 : ∀ m, Integrable (fun x => S x ^ m) drawLaw := fun m => by simpa using J m 0
    have cub : ∀ x, X x ^ 3 = X x := fun x => by
      simp only [hX]; rw [mul_pow, hh_cub, show sg (r+k)^3 = sg (r+k)^2 * sg (r+k) by ring, sg_sq, one_mul]
    have E0 : ∫ x, S x ^ 0 ∂drawLaw = 1 := by simp
    obtain ⟨h2, h4⟩ := ih
    constructor
    · have e : ∀ x, (SS a a' c c' r (k+1) x)^2 = S x ^ 2 + (2 * (S x ^ 1 * X x) + S x ^ 0 * X x ^ 2) :=
        fun x => by rw [hs]; ring
      simp_rw [e]
      rw [iadd (J0 2) (iaddI ((J1 1).const_mul 2) (J 0 2)), iadd ((J1 1).const_mul 2) (J 0 2),
        integral_const_mul, I1, I2, h2, E0]
      push_cast; ring
    · have e : ∀ x, (SS a a' c c' r (k+1) x)^4 = S x ^ 4 + (4 * (S x ^ 3 * X x) + (6 * (S x ^ 2 * X x ^ 2) +
          (4 * (S x ^ 1 * X x) + S x ^ 0 * X x ^ 2))) := fun x => by
        rw [hs]
        have h3 := cub x
        have h4 : X x ^ 4 = X x ^ 2 := by rw [show X x ^ 4 = X x ^ 3 * X x by ring, h3]; ring
        linear_combination (4 * S x) * h3 + h4
      simp_rw [e]
      have q1 := iaddI ((J1 1).const_mul 4) (J 0 2)
      have q2 := iaddI ((J 2 2).const_mul 6) q1
      have q3 := iaddI ((J1 3).const_mul 4) q2
      rw [iadd (J0 4) q3, iadd ((J1 3).const_mul 4) q2, iadd ((J 2 2).const_mul 6) q1,
        iadd ((J1 1).const_mul 4) (J 0 2),
        integral_const_mul, integral_const_mul, integral_const_mul, I1, I1, I2, I2, h2, E0]
      push_cast
      nlinarith [mul_nonneg hq0 hq0]

lemma abs_lower (s l : ℝ) (hl : 0 < l) : s^2 / l - s^4 / (4*l^3) ≤ |s| := by
  set u := |s| / l with hu
  have hu0 : 0 ≤ u := by positivity
  have hs : |s| = u * l := by rw [hu]; field_simp
  have h2 : s^2 = (u*l)^2 := by rw [← hs, sq_abs]
  have h4 : s^4 = (u*l)^4 := by rw [show s^4 = (s^2)^2 by ring, h2]; ring
  rw [h2, h4, hs]
  have : (u*l)^2 / l - (u*l)^4/(4*l^3) = (u^2 - u^4/4) * l := by field_simp
  rw [this]
  refine mul_le_mul_of_nonneg_right ?_ hl.le
  have : 0 ≤ 1 - u + u^3/4 := by nlinarith [sq_nonneg (u-1), sq_nonneg (u - 6/5), mul_nonneg hu0 (sq_nonneg (u-6/5))]
  nlinarith [mul_nonneg hu0 this]

theorem SS_L1 {a a' c c' : I} (h : a ≤ a') (h' : c ≤ c') (hd : a' ≤ c) (hl : (a':ℝ) - a = c' - c) (r k : ℕ) {q : ℝ}
    (hq : q = 2 * ((a':ℝ) - a)) :
    3/8 * √(k*q) - 1 ≤ ∫ x, |SS a a' c c' r k x| ∂drawLaw := by
  obtain ⟨h2, h4⟩ := SS_moments h h' hd hl r k hq
  set v := (k:ℝ)*q with hv
  have h0 : 0 ≤ ∫ x, |SS a a' c c' r k x| ∂drawLaw := integral_nonneg fun x => abs_nonneg _
  by_cases hv1 : v < 1
  · have : √v ≤ 1 := by
      rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hv1.le
    linarith
  push Not at hv1
  set w := √v with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hvw : v = w^2 := (Real.sq_sqrt (by linarith)).symm
  have mS := SS_meas a a' c c' r k
  have bS := SS_abs a a' c c' r k
  have bSp : ∀ (m : ℕ) x, |SS a a' c c' r k x ^ m| ≤ (k:ℝ)^m := fun m x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bS x) m
  have i2 : Integrable (fun x => SS a a' c c' r k x ^ 2 / (2*w)) drawLaw :=
    (bi _ (mS.pow_const 2) (bSp 2)).div_const _
  have i4 : Integrable (fun x => SS a a' c c' r k x ^ 4 / (4*(2*w)^3)) drawLaw :=
    (bi _ (mS.pow_const 4) (bSp 4)).div_const _
  have hm := integral_mono (i2.sub i4) (bi (k:ℝ) (mS.abs) (fun x => by rw [abs_abs]; exact bS x))
    (fun x => abs_lower (SS a a' c c' r k x) (2*w) (by linarith))
  simp only [Pi.sub_apply] at hm
  rw [integral_sub i2 i4, integral_div, integral_div, h2] at hm
  refine le_trans ?_ hm
  have h5 : (∫ x, SS a a' c c' r k x ^ 4 ∂drawLaw) / (4*(2*w)^3) ≤ (4*w^4) / (4*(2*w)^3) := by
    refine div_le_div_of_nonneg_right (h4.trans ?_) (by positivity)
    rw [hvw]; rw [hvw] at hv1; nlinarith [sq_nonneg w]
  have h6 : v / (2*w) = w/2 := by rw [hvw]; field_simp
  have h7 : (4*w^4) / (4*(2*w)^3) = w/8 := by field_simp; norm_num
  rw [h6]; rw [h7] at h5; linarith


-- part 5
lemma val_abs (n : ℕ) (ε : ℕ → ℝ) (hε : ∀ e, |ε e| ≤ 1) (y x : ℕ → I) : |val n ε y x| ≤ n := by
  unfold val
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans (by simp)
  rw [abs_mul]; exact mul_le_one₀ (hε i) (abs_nonneg _) (bI1 _)

lemma L_abs {a b : I} (hab : a ≤ b) (n : ℕ) (ε : ℕ → ℝ) (hε : ∀ e, |ε e| ≤ 1) (x : ℕ → I) :
    |L n ε a b x| ≤ n := by
  obtain ⟨y, -, -, -, h⟩ := L_attained hab n ε x
  rw [h]; exact val_abs n ε hε y x

lemma blk_abs (s e : ℕ) : |blk s e| ≤ 1 := by
  unfold blk; split_ifs
  · exact (sg_abs e).le
  · simp

lemma bx_int (s t : ℕ) {a b : I} (hab : a ≤ b) : Integrable (bx s t a b) drawLaw :=
  bi _ (measurable_L _ _ _ _) (L_abs hab _ _ (blk_abs s))

noncomputable def EB (s t : ℕ) (a b : I) : ℝ := ∫ x, bx s t a b x ∂drawLaw

lemma EB_super {s r t : ℕ} (h1 : s ≤ r) (h2 : r ≤ t) {a m b : I} (ha : a ≤ m) (hb : m ≤ b) :
    EB s r a m + EB r t m b ≤ EB s t a b := by
  unfold EB
  rw [← integral_add (bx_int _ _ ha) (bx_int _ _ hb)]
  exact integral_mono ((bx_int _ _ ha).add (bx_int _ _ hb)) (bx_int _ _ (ha.trans hb))
    (fun x => bx_super h1 h2 ha hb x)

/-- two competing routes -/
lemma two_routes {s r r' t : ℕ} (h1 : s ≤ r) (h2 : r ≤ r') (h3 : r' ≤ t) {a a' c c' b : I}
    (h : a ≤ a') (hd : a' ≤ c) (h' : c ≤ c') (hb : c' ≤ b) (hl : (a':ℝ) - a = c' - c) :
    (EB s r a c' + EB r t c' b + EB s r' a' c + EB r' t c b) / 2 +
      (3/8 * √(((2*(r'-r) : ℕ) : ℝ) * (2 * ((a':ℝ) - a))) - 1) / 4 ≤ EB s t a b := by
  set A : (ℕ → I) → ℝ := fun x => bx s r a c' x + bx r t c' b x with hA
  set B : (ℕ → I) → ℝ := fun x => bx s r' a' c x + bx r' t c b x with hB
  set S := SS a a' c c' (2*r) (2*(r'-r)) with hS
  have ac' : a ≤ c' := h.trans (hd.trans h')
  have cb : c ≤ b := h'.trans hb
  have iA : Integrable A drawLaw := (bx_int _ _ ac').add (bx_int _ _ hb)
  have iB : Integrable B drawLaw := (bx_int _ _ hd).add (bx_int _ _ cb)
  have iS : Integrable (fun x => |S x|) drawLaw := (bi _ (SS_meas _ _ _ _ _ _) (SS_abs a a' c c' _ _)).abs
  have iZ : Integrable (fun x => |A x - B x|) drawLaw := (iA.sub iB).abs
  have tm := tau_mp hl hd h r r'
  have mZ : AEStronglyMeasurable (fun x => |A x - B x|) drawLaw := iZ.aestronglyMeasurable
  have hinv : ∫ x, |A (tau a a' c c' r r' x) - B (tau a a' c c' r r' x)| ∂drawLaw = ∫ x, |A x - B x| ∂drawLaw := by
    conv_rhs => rw [← tm.map_eq]
    rw [integral_map tm.measurable.aemeasurable (by rw [tm.map_eq]; exact mZ)]
  have hZt : ∀ x, A (tau a a' c c' r r' x) - B (tau a a' c c' r r' x) = A x - B x - S x := by
    intro x
    simp only [hA, hB, hS]
    rw [bx_out h1 (Or.inl le_rfl) ac', bx_above (h2.trans h3) hl hd h h' le_rfl hb,
      bx_between h1 h2 hl hd h, bx_out h3 (Or.inr le_rfl) cb]
    ring
  simp_rw [hZt] at hinv
  have iZ' : Integrable (fun x => |A x - B x - S x|) drawLaw :=
    ((iA.sub iB).sub (bi _ (SS_meas _ _ _ _ _ _) (SS_abs a a' c c' _ _))).abs
  have hS1 : ∫ x, |S x| ∂drawLaw ≤ 2 * ∫ x, |A x - B x| ∂drawLaw := by
    have := integral_mono iS (iZ.add iZ') (fun x => by
      show |S x| ≤ |A x - B x| + |A x - B x - S x|
      have := abs_sub_abs_le_abs_sub (S x) (A x - B x)
      rw [abs_sub_comm (S x)] at this
      linarith)
    rw [show ((fun x => |A x - B x|) + fun x => |A x - B x - S x|) = fun x => |A x - B x| + |A x - B x - S x| from rfl,
      integral_add iZ iZ', hinv] at this
    linarith
  have hL := SS_L1 h h' hd hl (2*r) (2*(r'-r)) (q := 2 * ((a':ℝ) - a)) rfl
  have hmain := integral_mono (((iA.add iB).add iZ).div_const 2) (bx_int s t (ac'.trans hb)) (fun x => by
    show (A x + B x + |A x - B x|) / 2 ≤ bx s t a b x
    have e1 : A x ≤ bx s t a b x := bx_super h1 (h2.trans h3) ac' hb x
    have e2 : B x ≤ bx s t a b x := by
      have q1 := bx_super (h1.trans h2) h3 (h.trans hd) cb x
      have q2 : bx s r' a' c x ≤ bx s r' a c x := by
        have z1 := bx_super (le_refl s) (h1.trans h2) h hd x
        have z2 : bx s s a a' x = 0 := by
          obtain ⟨y, -, -, -, hy⟩ := L_attained h (2*s) (blk s) x
          unfold bx; rw [hy]; unfold val
          refine Finset.sum_eq_zero fun e he => ?_
          have := Finset.mem_range.1 he
          unfold blk; rw [if_neg (by omega), zero_mul]
        linarith
      simp only [hB]; linarith
    rcases abs_cases (A x - B x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith)
  simp only [Pi.add_apply] at hmain
  rw [integral_div] at hmain
  have e3 : ∫ x, (A x + B x + |A x - B x|) ∂drawLaw = ∫ x, A x ∂drawLaw + ∫ x, B x ∂drawLaw + ∫ x, |A x - B x| ∂drawLaw := by
    have := integral_add (iA.add iB) iZ
    simp only [Pi.add_apply] at this
    rw [this, integral_add iA iB]
  have eA : ∫ x, A x ∂drawLaw = EB s r a c' + EB r t c' b := integral_add (bx_int _ _ ac') (bx_int _ _ hb)
  have eB : ∫ x, B x ∂drawLaw = EB s r' a' c + EB r' t c b := integral_add (bx_int _ _ hd) (bx_int _ _ cb)
  rw [e3, eA, eB] at hmain
  have : ∫ x, bx s t a b x ∂drawLaw = EB s t a b := rfl
  rw [this] at hmain
  linarith

def adm (c K : ℝ) : Prop := ∀ (s t : ℕ) (a b : I), s ≤ t → a ≤ b → c * √(((t:ℝ)-s)*((b:ℝ)-a)) - K ≤ EB s t a b

lemma gm_low {t w : ℝ} (ht : 1/4 ≤ t) (hw : 1/4 ≤ w) (ht1 : t ≤ 1) (hw1 : w ≤ 1) :
    (t+w)/2 - (t-w)^2 ≤ √(t*w) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : 0 ≤ (t-w)^2 := sq_nonneg _
  have h2 : (t-w)^2 ≤ t + w - 1/4 := by nlinarith
  nlinarith [mul_nonneg h1 (sub_nonneg.2 h2)]

lemma sqrt_sub_one {u v : ℝ} (hv : 0 ≤ v) (h : u ≤ v + 1) : √u - 1 ≤ √v := by
  have : √u ≤ √v + 1 := by
    apply Real.sqrt_le_iff.2
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hv, Real.sqrt_nonneg v]
  linarith

set_option maxHeartbeats 1000000 in
lemma adm_step {c K δ θ : ℝ} (hc : 0 ≤ c) (h : adm c K) (hδ0 : 0 < δ) (hδ : δ ≤ 1/8)
    (hθ0 : 0 < θ) (hθ : θ ≤ δ) :
    adm (c * (1 - 8*δ^2 - θ) + √(δ*θ)/4) (2*K + c + 1) := by
  intro s t a b hst hab
  have hab' : (a:ℝ) ≤ b := hab
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  set T : ℝ := (t:ℝ) - s with hT
  set W : ℝ := (b:ℝ) - a with hW
  have hT0 : 0 ≤ T := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hW1 : W ≤ 1 := by linarith [a.2.1, b.2.2]
  have mkpt : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → (a:ℝ) + l*W ∈ Set.Icc (0:ℝ) 1 := fun l h0 h1 =>
    ⟨by have := mul_nonneg h0 hW0; linarith [a.2.1],
     by have := mul_le_mul_of_nonneg_right h1 hW0; linarith [b.2.2]⟩
  let a1 : I := ⟨a + θ*W, mkpt θ hθ0.le (by linarith)⟩
  let c1 : I := ⟨a + (1/2)*W, mkpt _ (by norm_num) (by norm_num)⟩
  let c2 : I := ⟨a + (1/2+θ)*W, mkpt _ (by linarith) (by linarith)⟩
  have hθW : 0 ≤ θ*W := by positivity
  have o1 : a ≤ a1 := show (a:ℝ) ≤ a + θ*W by linarith
  have o2 : a1 ≤ c1 := show (a:ℝ) + θ*W ≤ a + (1/2)*W by nlinarith
  have o3 : c1 ≤ c2 := show (a:ℝ) + (1/2)*W ≤ a + (1/2+θ)*W by nlinarith
  have o4 : c2 ≤ b := show (a:ℝ) + (1/2+θ)*W ≤ b by nlinarith
  set ρ : ℕ := ⌊T*(1/2-δ)⌋₊ with hρ
  have hx0 : 0 ≤ T*(1/2-δ) := mul_nonneg hT0 (by linarith)
  have hρ1 : (ρ:ℝ) ≤ T*(1/2-δ) := Nat.floor_le hx0
  have hρ2 : T*(1/2-δ) < ρ + 1 := Nat.lt_floor_add_one _
  have hρ3 : 2*ρ ≤ t - s := by
    have : ((2*ρ : ℕ):ℝ) ≤ ((t-s:ℕ):ℝ) := by
      rw [Nat.cast_sub hst]; push_cast; nlinarith
    exact_mod_cast this
  have key := two_routes (s := s) (r := s+ρ) (r' := t-ρ) (t := t) (by omega) (by omega) (by omega)
    o1 o2 o3 o4 (show (a:ℝ) + θ*W - a = (a + (1/2+θ)*W) - (a + (1/2)*W) by ring)
  have e1 := h s (s+ρ) a c2 (by omega) (o1.trans (o2.trans o3))
  have e2 := h (s+ρ) t c2 b (by omega) o4
  have e3 := h s (t-ρ) a1 c1 (by omega) o2
  have e4 := h (t-ρ) t c1 b (by omega) (o3.trans o4)
  have ct : ((t-ρ:ℕ):ℝ) = t - ρ := Nat.cast_sub (by omega)
  have cr : ((2*(t-ρ-(s+ρ)) : ℕ):ℝ) = 2*(T - 2*ρ) := by
    push_cast [Nat.cast_sub (show s+ρ ≤ t-ρ by omega), ct]; rw [hT]; ring
  rw [cr] at key
  rw [ct] at e3 e4
  push_cast at e1 e2
  have v1 : ((s:ℝ)+ρ - s) * ((c2:ℝ) - a) = ρ * ((1/2+θ)*W) := by simp only [c2]; ring
  have v2 : ((t:ℝ) - (s+ρ)) * ((b:ℝ) - c2) = (T-ρ) * ((1/2-θ)*W) := by simp only [c2]; rw [hT, hW]; ring
  have v3 : ((t:ℝ) - ρ - s) * ((c1:ℝ) - a1) = (T-ρ) * ((1/2-θ)*W) := by simp only [c1, a1]; rw [hT]; ring
  have v4 : ((t:ℝ) - (t-ρ)) * ((b:ℝ) - c1) = ρ * ((1/2)*W) := by simp only [c1]; rw [hW]; ring
  have v5 : 2*(T - 2*ρ) * (2*((a1:ℝ) - a)) = 4*(T-2*ρ)*(θ*W) := by simp only [a1]; ring
  rw [v1] at e1; rw [v2] at e2; rw [v3] at e3; rw [v4] at e4; rw [v5] at key
  set V := T*W with hV
  have hV0 : 0 ≤ V := mul_nonneg hT0 hW0
  have hρ0 : (0:ℝ) ≤ ρ := Nat.cast_nonneg _
  have low : ∀ w, 0 ≤ w → w ≤ 1 → √V * √((1/2-δ)*w) - 1 ≤ √(ρ*(w*W)) := fun w h0 h1 => by
    rw [← Real.sqrt_mul hV0]
    refine sqrt_sub_one (by positivity) ?_
    have q1 : w*W ≤ 1 := mul_le_one₀ h1 hW0 hW1
    have q2 : 0 ≤ w*W := mul_nonneg h0 hW0
    have := mul_le_mul_of_nonneg_right hρ2.le q2
    calc V * ((1/2-δ)*w) = T*(1/2-δ)*(w*W) := by rw [hV]; ring
      _ ≤ (ρ+1)*(w*W) := this
      _ ≤ _ := by linarith
  have up : ∀ w, 0 ≤ w → √V * √((1/2+δ)*w) ≤ √((T-ρ)*(w*W)) := fun w h0 => by
    rw [← Real.sqrt_mul hV0]
    refine Real.sqrt_le_sqrt ?_
    have q2 : 0 ≤ w*W := mul_nonneg h0 hW0
    calc V * ((1/2+δ)*w) = (T*(1/2+δ))*(w*W) := by rw [hV]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) q2
  have l1 := low (1/2+θ) (by linarith) (by linarith)
  have l4 := low (1/2) (by norm_num) (by norm_num)
  have l2 := up (1/2-θ) (by linarith)
  have g1 := gm_low (t := 1/2-δ) (w := 1/2+θ) (by linarith) (by linarith) (by linarith) (by linarith)
  have g2 := gm_low (t := 1/2+δ) (w := 1/2-θ) (by linarith) (by linarith) (by linarith) (by linarith)
  have g4 := gm_low (t := 1/2-δ) (w := 1/2) (by linarith) (by linarith) (by linarith) (by linarith)
  set R := √V with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have gsum : 2 - 2*θ - 16*δ^2 ≤ √((1/2-δ)*(1/2+θ)) + 2*√((1/2+δ)*(1/2-θ)) + √((1/2-δ)*(1/2)) := by
    have k0 : θ^2 ≤ δ^2 := pow_le_pow_left₀ hθ0.le hθ 2
    have k1 : θ*δ ≤ δ^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hθ hδ0.le
    linarith [g1, g2, g4, k0, k1, sq_nonneg δ]
  have m1 := mul_le_mul_of_nonneg_left gsum hR0
  have sumroot : R*(2 - 2*θ - 16*δ^2) - 2 ≤ √(ρ*((1/2+θ)*W)) + 2*√((T-ρ)*((1/2-θ)*W)) + √(ρ*((1/2)*W)) := by
    linarith
  have m2 := mul_le_mul_of_nonneg_left sumroot hc
  have gain : R * √(δ*θ) ≤ 3/8 * √(4*(T-2*ρ)*(θ*W)) := by
    rw [← Real.sqrt_mul hV0, show (3/8:ℝ) = √(9/64) by
      rw [show (9/64:ℝ) = (3/8)^2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have q3 : 2*δ*T ≤ T - 2*ρ := by linarith
    have q4 := mul_le_mul_of_nonneg_right q3 hθW
    have q5 : 0 ≤ V*(δ*θ) := by positivity
    have q6 : 2*δ*T*(θ*W) = 2*(V*(δ*θ)) := by rw [hV]; ring
    linarith
  linarith [m2, gain, key, e1, e2, e3, e4]

lemma adm_mono {c c' K : ℝ} (h : adm c K) (hc : c' ≤ c) : adm c' K := fun s t a b hst hab =>
  le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) _) (h s t a b hst hab)

lemma adm_zero : adm 0 0 := by
  intro s t a b hst hab
  have mI : ∀ e : ℕ, Measurable (fun x : ℕ → I => ind (x e ≤ a)) := fun e =>
    measurable_ind (measurable_pi_apply (X := fun _ : ℕ => I) e (measurableSet_Iic (a := a)))
  have hI : ∀ e : ℕ, ∫ x, ind (x e ≤ a) ∂drawLaw = ∫ u : I, ind (u ≤ a) := fun e => by
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) e)
    conv_rhs => rw [← this.map_eq]
    rw [integral_map this.measurable.aemeasurable (measurable_ind measurableSet_Iic).aestronglyMeasurable]
  have h0 : ∫ x, val (2*t) (blk s) (fun _ => a) x ∂drawLaw = 0 := by
    simp_rw [val_pairs s t hst]
    have hi : ∀ j ∈ Ico s t, Integrable (fun x : ℕ → I => ind (x (2*j) ≤ a) - ind (x (2*j+1) ≤ a)) drawLaw :=
      fun j _ => (bi 1 (mI _) fun _ => bI1 _).sub (bi 1 (mI _) fun _ => bI1 _)
    rw [integral_finsetSum _ hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_sub (bi 1 (mI _) fun _ => bI1 _) (bi 1 (mI _) fun _ => bI1 _), hI, hI, sub_self]
  rw [zero_mul, zero_sub, neg_zero, ← h0]
  unfold EB
  refine integral_mono ?_ (bx_int s t hab) (fun x => le_L _ _ x _ monotone_const (fun _ => le_rfl) (fun _ => hab))
  refine bi _ ?_ (val_abs _ _ (blk_abs s) _)
  unfold val
  exact Finset.measurable_fun_sum _ fun e _ => measurable_const.mul (mI e)

/-- the normalised expected maximum is unbounded, uniformly over boxes -/
theorem adm_all (C : ℝ) (hC : 1 ≤ C) : ∃ K, adm C K := by
  set δ : ℝ := 1/(1024*C^2) with hδ
  set θ : ℝ := δ*(1/(8*C))^2 with hθ
  have hC0 : 0 < C := by linarith
  have hδ0 : 0 < δ := by positivity
  have hθ0 : 0 < θ := by positivity
  have h1 : 1/(8*C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hθδ : θ ≤ δ := by
    rw [hθ]; exact mul_le_of_le_one_right hδ0.le (pow_le_one₀ (by positivity) h1)
  have hδ8 : δ ≤ 1/8 := by
    rw [hδ]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hsq : √(δ*θ) = δ/(8*C) := by
    rw [hθ, show δ*(δ*(1/(8*C))^2) = (δ/(8*C))^2 by ring, Real.sqrt_sq (by positivity)]
  set κ : ℝ := δ/(128*C) with hκ
  have hκ0 : 0 < κ := by positivity
  have hstep : ∀ m : ℕ, ∃ K, adm (min (m*κ) C) K := by
    intro m
    induction m with
    | zero => exact ⟨0, by simpa [min_eq_left hC0.le] using adm_zero⟩
    | succ m ih =>
      obtain ⟨K, hK⟩ := ih
      set c := min (m*κ) C with hc
      have hc0 : 0 ≤ c := le_min (by positivity) hC0.le
      have hcC : c ≤ C := min_le_right _ _
      refine ⟨_, adm_mono (adm_step hc0 hK hδ0 hδ8 hθ0 hθδ) ?_⟩
      have e1 : c*(8*δ^2+θ) ≤ C*(8*δ^2+θ) := mul_le_mul_of_nonneg_right hcC (by positivity)
      have e2 : C*(8*δ^2+θ) = δ/(128*C) + δ/(64*C) := by
        rw [hθ, show 8*δ^2 = 8*δ*δ by ring]
        nth_rewrite 2 [hδ]
        field_simp; ring
      have e3 : δ/(8*C)/4 = 4*κ := by rw [hκ]; field_simp; norm_num
      have e4 : δ/(64*C) = 2*κ := by rw [hκ]; field_simp; norm_num
      have e5 : min (((m+1:ℕ):ℝ)*κ) C ≤ c + κ := by
        rw [hc]
        rcases le_total ((m:ℝ)*κ) C with h | h
        · rw [min_eq_left h]; exact (min_le_left _ _).trans (by push_cast; linarith)
        · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
      rw [hsq, e3]
      rw [e4, ← hκ] at e2
      nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (C/κ)
  obtain ⟨K, hK⟩ := hstep m
  refine ⟨K, ?_⟩
  rwa [min_eq_right] at hK
  exact ((div_lt_iff₀ hκ0).1 hm).le


-- part 6
open Classical in
/-- number of indices `i < e` with sign `v` -/
noncomputable def ct (ω : ℕ → ℝ) (v : ℝ) : ℕ → ℕ
  | 0 => 0
  | e+1 => ct ω v e + (if ω e = v then 1 else 0)

lemma ct_mono (ω : ℕ → ℝ) (v : ℝ) : Monotone (ct ω v) :=
  monotone_nat_of_le_succ fun e => by simp [ct]

lemma ct_lt {ω : ℕ → ℝ} {v : ℝ} {i e : ℕ} (h : ω i = v) (hi : i < e) : ct ω v i < ct ω v e := by
  have := ct_mono ω v (Nat.succ_le_of_lt hi)
  simp only [Nat.succ_eq_add_one, ct, h, if_true] at this
  omega

lemma sum_ct (ω : ℕ → ℝ) (v : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ range n, ind (ω e = v) * f (ct ω v e) = ∑ j ∈ range (ct ω v n), f j := by
  induction n with
  | zero => simp [ct]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : ω n = v
    · simp only [ct, h, if_true, sum_range_succ, ind_true, one_mul]
    · rw [ind_false h, zero_mul, add_zero]; simp [ct, h]

lemma sum_cmp (f : ℕ → ℝ) (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) (A N : ℕ) :
    ∑ j ∈ range A, f j ≤ ∑ j ∈ range N, f j + |(A:ℝ) - N| := by
  rcases le_total A N with h | h
  · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => h0 i)
    linarith [abs_nonneg ((A:ℝ)-N)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Finset.sum_range_add]
    have : ∑ x ∈ range k, f (N+x) ≤ k := (Finset.sum_le_sum fun i _ => h1 (N+i)).trans (by simp)
    have h2 : (((N+k:ℕ):ℝ) - N) = k := by push_cast; ring
    rw [h2, abs_of_nonneg (Nat.cast_nonneg k)]; linarith

lemma sum_shift_le (f : ℕ → ℝ) (h0 : ∀ j, 0 ≤ f j) (D A : ℕ) :
    ∑ j ∈ range A, f (j + D) ≤ ∑ j ∈ range (A+D), f j := by
  rw [add_comm A D, Finset.sum_range_add]
  have := Finset.sum_nonneg (fun i (_ : i ∈ range D) => h0 i)
  simp_rw [add_comm D]; linarith

def tri (ω : ℕ → ℝ) : Prop := ∀ e, ω e = 1 ∨ ω e = -1 ∨ ω e = 0

lemma tri_split {ω : ℕ → ℝ} (h : tri ω) (e : ℕ) (X : ℝ) : ω e * X = ind (ω e = 1) * X - ind (ω e = -1) * X := by
  rcases h e with h | h | h <;> rw [h] <;> simp [ind] <;> norm_num

lemma val_tri {ω : ℕ → ℝ} (h : tri ω) (n : ℕ) (y x : ℕ → I) :
    val n ω y x = ∑ e ∈ range n, ind (ω e = 1) * ind (x e ≤ y e) - ∑ e ∈ range n, ind (ω e = -1) * ind (x e ≤ y e) := by
  unfold val
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => tri_split h e _

lemma bx0 (N : ℕ) (y x : ℕ → I) : val (2*N) (blk 0) y x =
    ∑ j ∈ range N, ind (x (2*j) ≤ y (2*j)) - ∑ j ∈ range N, ind (x (2*j+1) ≤ y (2*j+1)) := by
  rw [val_pairs 0 N (Nat.zero_le _), Nat.Ico_zero_eq_range, Finset.sum_sub_distrib]

noncomputable def ru (ω : ℕ → ℝ) (D D' : ℕ) (e : ℕ) : ℕ := by
  classical
  exact if ω e = 1 then 2*(ct ω 1 e + D) else 2*(ct ω (-1) e + D')+1

lemma cmp_upper {ω : ℕ → ℝ} (h : tri ω) (n N D : ℕ) (hD : ∀ e < n, ct ω (-1) e ≤ ct ω 1 e + D) (z : ℕ → I) :
    L n ω ⊥ ⊤ (fun e => z (ru ω (D+1) 0 e)) ≤ bx 0 N ⊥ ⊤ z +
      (|((ct ω 1 n + (D+1) : ℕ):ℝ) - N| + |(N:ℝ) - (ct ω (-1) n : ℕ)|) := by
  classical
  obtain ⟨y, hy, -, -, e1⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) n ω (fun e => z (ru ω (D+1) 0 e))
  rw [e1, val_tri h]
  set Y : ℕ → I := fun j => (range n).sup (fun e => if ω e = 1 ∧ ct ω 1 e + (D+1) ≤ j then y e else ⊥) with hY
  have Ym : Monotone Y := by
    intro i j hij
    refine Finset.sup_mono_fun fun e _ => ?_
    split_ifs with q1 q2
    · exact le_rfl
    · exact absurd ⟨q1.1, q1.2.trans hij⟩ q2
    · exact bot_le
    · exact le_rfl
  have h1 : ∑ e ∈ range n, ind (ω e = 1) * ind (z (ru ω (D+1) 0 e) ≤ y e) ≤
      ∑ e ∈ range n, ind (ω e = 1) * (fun j => ind (z (2*(j+(D+1))) ≤ Y (j+(D+1)))) (ct ω 1 e) := by
    refine Finset.sum_le_sum fun e he => ?_
    by_cases q : ω e = 1
    · refine mul_le_mul_of_nonneg_left (ind_mono fun hh => ?_) (ind_nonneg _)
      unfold ru at hh; rw [if_pos q] at hh
      refine hh.trans ?_
      have := Finset.le_sup (f := fun i => if ω i = 1 ∧ ct ω 1 i + (D+1) ≤ ct ω 1 e + (D+1) then y i else ⊥) he
      simpa only [q, le_refl, and_self, if_true] using this
    · rw [ind_false q, zero_mul, zero_mul]
  have h2 : ∑ e ∈ range n, ind (ω e = -1) * (fun j => ind (z (2*j+1) ≤ Y j)) (ct ω (-1) e) ≤
      ∑ e ∈ range n, ind (ω e = -1) * ind (z (ru ω (D+1) 0 e) ≤ y e) := by
    refine Finset.sum_le_sum fun e he => ?_
    by_cases q : ω e = -1
    · refine mul_le_mul_of_nonneg_left (ind_mono fun hh => ?_) (ind_nonneg _)
      unfold ru; rw [if_neg (by rw [q]; norm_num)]
      refine hh.trans (Finset.sup_le fun i _ => ?_)
      split_ifs with w
      · refine hy (le_of_not_gt fun hi => ?_)
        have := ct_mono ω 1 hi.le
        have := hD e (Finset.mem_range.1 he)
        omega
      · exact bot_le
    · rw [ind_false q, zero_mul, zero_mul]
  rw [sum_ct ω 1 (fun j => ind (z (2*(j+(D+1))) ≤ Y (j+(D+1))))] at h1
  rw [sum_ct ω (-1) (fun j => ind (z (2*j+1) ≤ Y j))] at h2
  have h3 := sum_shift_le (fun j => ind (z (2*j) ≤ Y j)) (fun _ => ind_nonneg _) (D+1) (ct ω 1 n)
  have h4 := sum_cmp (fun j => ind (z (2*j) ≤ Y j)) (fun _ => ind_nonneg _) (fun _ => ind_le_one _) (ct ω 1 n + (D+1)) N
  have h5 := sum_cmp (fun j => ind (z (2*j+1) ≤ Y j)) (fun _ => ind_nonneg _) (fun _ => ind_le_one _) N (ct ω (-1) n)
  have h6 := le_L (a := ⊥) (b := ⊤) (2*N) (blk 0) z (fun e => Y (e/2)) (fun i j hij => Ym (Nat.div_le_div_right hij))
    (fun _ => bot_le) (fun _ => le_top)
  rw [bx0] at h6
  simp only [show ∀ j, 2*j/2 = j from fun j => by omega, show ∀ j, (2*j+1)/2 = j from fun j => by omega] at h6
  unfold bx
  linarith

lemma cmp_lower {ω : ℕ → ℝ} (h : tri ω) (n N D : ℕ) (hD : ∀ e < n, ct ω 1 e ≤ ct ω (-1) e + D) (z : ℕ → I) :
    bx 0 N ⊥ ⊤ z - (|(N:ℝ) - (ct ω 1 n : ℕ)| + |((ct ω (-1) n + D : ℕ):ℝ) - N|) ≤
      L n ω ⊥ ⊤ (fun e => z (ru ω 0 D e)) := by
  classical
  obtain ⟨Y, hY, -, -, e1⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) (2*N) (blk 0) z
  have h6 := le_L (a := ⊥) (b := ⊤) n ω (fun e => z (ru ω 0 D e)) (fun e => Y (2*ct ω 1 e))
    (fun i j hij => hY (by have := ct_mono ω 1 hij; omega)) (fun _ => bot_le) (fun _ => le_top)
  refine le_trans ?_ h6
  unfold bx
  rw [e1, bx0, val_tri h]
  have h1 : ∑ e ∈ range n, ind (ω e = 1) * (fun j => ind (z (2*j) ≤ Y (2*j))) (ct ω 1 e) ≤
      ∑ e ∈ range n, ind (ω e = 1) * ind (z (ru ω 0 D e) ≤ Y (2*ct ω 1 e)) := by
    refine Finset.sum_le_sum fun e he => ?_
    by_cases q : ω e = 1
    · unfold ru; rw [if_pos q]; exact le_rfl
    · rw [ind_false q, zero_mul, zero_mul]
  have h2 : ∑ e ∈ range n, ind (ω e = -1) * ind (z (ru ω 0 D e) ≤ Y (2*ct ω 1 e)) ≤
      ∑ e ∈ range n, ind (ω e = -1) * (fun j => ind (z (2*(j+D)+1) ≤ Y (2*(j+D)+1))) (ct ω (-1) e) := by
    refine Finset.sum_le_sum fun e he => ?_
    by_cases q : ω e = -1
    · refine mul_le_mul_of_nonneg_left (ind_mono fun hh => ?_) (ind_nonneg _)
      unfold ru at hh; rw [if_neg (by rw [q]; norm_num)] at hh
      exact hh.trans (hY (by have := hD e (Finset.mem_range.1 he); omega))
    · rw [ind_false q, zero_mul, zero_mul]
  rw [sum_ct ω 1 (fun j => ind (z (2*j) ≤ Y (2*j)))] at h1
  rw [sum_ct ω (-1) (fun j => ind (z (2*(j+D)+1) ≤ Y (2*(j+D)+1)))] at h2
  have h3 := sum_shift_le (fun j => ind (z (2*j+1) ≤ Y (2*j+1))) (fun _ => ind_nonneg _) D (ct ω (-1) n)
  have h4 := sum_cmp (fun j => ind (z (2*j+1) ≤ Y (2*j+1))) (fun _ => ind_nonneg _) (fun _ => ind_le_one _) (ct ω (-1) n + D) N
  have h5 := sum_cmp (fun j => ind (z (2*j) ≤ Y (2*j))) (fun _ => ind_nonneg _) (fun _ => ind_le_one _) N (ct ω 1 n)
  linarith

/-- relabelling the active draws by an injection does not change the mean -/
lemma relabel {ω : ℕ → ℝ} (n : ℕ) (ρ : ℕ → ℕ) (hρ : ∀ i j, ω i ≠ 0 → ω j ≠ 0 → ρ i = ρ j → i = j) :
    ∫ z, L n ω ⊥ ⊤ (fun e => z (ρ e)) ∂drawLaw = ∫ z, L n ω ⊥ ⊤ z ∂drawLaw := by
  classical
  let S := {e : ℕ // ω e ≠ 0}
  let F : (S → I) → ℝ := fun w => L n ω ⊥ ⊤ (fun e => if h : ω e ≠ 0 then w ⟨e, h⟩ else ⊥)
  have vext : ∀ x x' y : ℕ → I, (∀ e, ω e ≠ 0 → x e = x' e) → val n ω y x = val n ω y x' := by
    intro x x' y hx
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases q : ω e = 0
    · rw [q, zero_mul, zero_mul]
    · rw [hx e q]
  have Lle : ∀ x x' : ℕ → I, (∀ e, ω e ≠ 0 → x e = x' e) → L n ω ⊥ ⊤ x ≤ L n ω ⊥ ⊤ x' := by
    intro x x' hx
    obtain ⟨y, hy, h1, h2, e⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) n ω x
    rw [e, vext x x' y hx]; exact le_L _ _ _ _ hy h1 h2
  have Lext : ∀ x x' : ℕ → I, (∀ e, ω e ≠ 0 → x e = x' e) → L n ω ⊥ ⊤ x = L n ω ⊥ ⊤ x' := fun x x' hx =>
    le_antisymm (Lle x x' hx) (Lle x' x fun e he => (hx e he).symm)
  have Fm : Measurable F := by
    refine (measurable_L n ω ⊥ ⊤).comp (measurable_pi_lambda _ fun e => ?_)
    by_cases h : ω e ≠ 0
    · simp only [h, dif_pos, ne_eq, not_false_eq_true]; exact measurable_pi_apply _
    · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const
  have gen : ∀ g : S → ℕ, Function.Injective g →
      ∫ z, F (fun i => z (g i)) ∂drawLaw = ∫ w, F w ∂(Measure.infinitePi (fun _ : S => (volume : Measure I))) := by
    intro g hg
    have := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => (volume : Measure I)) hg
    rw [← this]
    exact (integral_map (μ := drawLaw) (φ := fun (z : ℕ → I) (i : S) => z (g i))
      (measurable_pi_lambda _ fun i => measurable_pi_apply _).aemeasurable Fm.aestronglyMeasurable).symm
  have g1 := gen (fun i => ρ i.1) (fun i j hij => Subtype.ext (hρ _ _ i.2 j.2 hij))
  have g2 := gen (fun i => i.1) Subtype.val_injective
  have k1 : ∀ z : ℕ → I, F (fun i => z (ρ i.1)) = L n ω ⊥ ⊤ (fun e => z (ρ e)) := fun z =>
    Lext _ _ fun e he => by simp [he]
  have k2 : ∀ z : ℕ → I, F (fun i => z i.1) = L n ω ⊥ ⊤ z := fun z => Lext _ _ fun e he => by simp [he]
  simp_rw [k1] at g1; simp_rw [k2] at g2
  rw [g1, g2]

lemma ru_inj {ω : ℕ → ℝ} (h : tri ω) (D D' : ℕ) : ∀ i j, ω i ≠ 0 → ω j ≠ 0 → ru ω D D' i = ru ω D D' j → i = j := by
  classical
  intro i j hi hj hij
  have one : ∀ v, ω i = v → ω j = v → ct ω v i = ct ω v j → i = j := by
    intro v h1 h2 h3
    rcases lt_trichotomy i j with q | q | q
    · have := ct_lt h1 q; omega
    · exact q
    · have := ct_lt h2 q; omega
  have nv : (-1:ℝ) ≠ 1 := by norm_num
  unfold ru at hij
  rcases h i with a | a | a <;> rcases h j with b | b | b <;> first | exact absurd a hi | exact absurd b hj | skip
  · rw [if_pos a, if_pos b] at hij; exact one 1 a b (by omega)
  · rw [if_pos a, if_neg (by rw [b]; exact nv)] at hij; omega
  · rw [if_neg (by rw [a]; exact nv), if_pos b] at hij; omega
  · rw [if_neg (by rw [a]; exact nv), if_neg (by rw [b]; exact nv)] at hij; exact one (-1) a b (by omega)

/-- comparison of an arbitrary word with the alternating word of `N` pairs -/
theorem word_cmp {ω : ℕ → ℝ} (h : tri ω) (n N D : ℕ) (hD : ∀ e < n, ct ω (-1) e ≤ ct ω 1 e + D)
    (hD' : ∀ e < n, ct ω 1 e ≤ ct ω (-1) e + D) :
    |∫ z, L n ω ⊥ ⊤ z ∂drawLaw - EB 0 N ⊥ ⊤| ≤ |(ct ω 1 n : ℝ) - N| + |(ct ω (-1) n : ℝ) - N| + (D+1) := by
  have hω : ∀ e, |ω e| ≤ 1 := fun e => by rcases h e with q | q | q <;> rw [q] <;> norm_num
  have iL : ∀ ρ : ℕ → ℕ, Integrable (fun z : ℕ → I => L n ω ⊥ ⊤ (fun e => z (ρ e))) drawLaw := fun ρ =>
    bi _ ((measurable_L n ω ⊥ ⊤).comp (measurable_pi_lambda _ fun e => measurable_pi_apply _)) (fun z => L_abs bot_le n ω hω _)
  have iB := bx_int 0 N (bot_le : (⊥:I) ≤ ⊤)
  have u := integral_mono (iL (ru ω (D+1) 0)) (iB.add (integrable_const _)) (fun z => cmp_upper h n N D hD z)
  have l := integral_mono (iB.sub (integrable_const _)) (iL (ru ω 0 D)) (fun z => cmp_lower h n N D hD' z)
  rw [relabel n _ (ru_inj h _ _)] at u l
  have eu : ∫ z, (bx 0 N ⊥ ⊤ z + (|((ct ω 1 n + (D+1) : ℕ):ℝ) - N| + |(N:ℝ) - (ct ω (-1) n : ℕ)|)) ∂drawLaw =
      EB 0 N ⊥ ⊤ + (|((ct ω 1 n + (D+1) : ℕ):ℝ) - N| + |(N:ℝ) - (ct ω (-1) n : ℕ)|) := by
    refine (integral_add iB (integrable_const _)).trans ?_
    simp [EB]
  have el : ∫ z, (bx 0 N ⊥ ⊤ z - (|(N:ℝ) - (ct ω 1 n : ℕ)| + |((ct ω (-1) n + D : ℕ):ℝ) - N|)) ∂drawLaw =
      EB 0 N ⊥ ⊤ - (|(N:ℝ) - (ct ω 1 n : ℕ)| + |((ct ω (-1) n + D : ℕ):ℝ) - N|) := by
    refine (integral_sub iB (integrable_const _)).trans ?_
    simp [EB]
  have u' := u.trans_eq eu
  have l' := el.symm.trans_le l
  have t1 : |((ct ω 1 n + (D+1) : ℕ):ℝ) - N| ≤ |(ct ω 1 n : ℝ) - N| + (D+1) := by
    push_cast
    rw [show (ct ω 1 n : ℝ) + (D+1) - N = ((ct ω 1 n : ℝ) - N) + (D+1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show (0:ℝ) ≤ D+1 by positivity)]
  have t2 : |((ct ω (-1) n + D : ℕ):ℝ) - N| ≤ |(ct ω (-1) n : ℝ) - N| + D := by
    push_cast
    rw [show (ct ω (-1) n : ℝ) + D - N = ((ct ω (-1) n : ℝ) - N) + D by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show (0:ℝ) ≤ D by positivity)]
  rw [abs_sub_comm (N:ℝ)] at u' l'
  rw [abs_le]; constructor <;> linarith


-- part 7
/-- partial sums of centred independent terms and their running maximum -/
noncomputable def MM (β : ℕ → ℝ) (h : I → ℝ) (x : ℕ → I) : ℕ → ℝ
  | 0 => 0
  | k+1 => MM β h x k + β k * h (x k)
noncomputable def TT (β : ℕ → ℝ) (h : I → ℝ) (x : ℕ → I) : ℕ → ℝ
  | 0 => 0
  | k+1 => max (TT β h x k) (MM β h x (k+1))

lemma TT_nonneg (β h x) (k : ℕ) : 0 ≤ TT β h x k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (le_max_left _ _)

lemma MM_le_TT (β h x) (n : ℕ) : ∀ k ≤ n, MM β h x k ≤ TT β h x n := by
  induction n with
  | zero => intro k hk; rw [Nat.le_zero.1 hk]; exact le_rfl
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n+1) with q | q
    · exact (ih k (by omega)).trans (le_max_left _ _)
    · rw [le_antisymm hk q]; exact le_max_right _ _

lemma MT (β : ℕ → ℝ) (hβ : ∀ e, |β e| ≤ 1) (h : I → ℝ) (hm : Measurable h) (hb : ∀ u, |h u| ≤ 1) (k : ℕ) :
    Measurable (fun x => MM β h x k) ∧ Measurable (fun x => TT β h x k) ∧
    (∀ x, |MM β h x k| ≤ k) ∧ (∀ x, |TT β h x k| ≤ k) ∧
    (∀ x j t, k ≤ j → MM β h (Function.update x j t) k = MM β h x k ∧
      TT β h (Function.update x j t) k = TT β h x k) := by
  induction k with
  | zero => simp [MM, TT, measurable_const]
  | succ k ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    have m1 : Measurable (fun x => MM β h x (k+1)) :=
      i1.add (measurable_const.mul (hm.comp (measurable_pi_apply (X := fun _ : ℕ => I) k)))
    have b1 : ∀ x, |MM β h x (k+1)| ≤ ((k+1:ℕ):ℝ) := fun x => by
      show |MM β h x k + β k * h (x k)| ≤ _
      refine (abs_add_le _ _).trans ?_
      have : |β k * h (x k)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (hβ k) (abs_nonneg _) (hb _)
      push_cast; linarith [i3 x]
    refine ⟨m1, i2.max m1, b1, fun x => ?_, fun x j t hj => ?_⟩
    · rw [abs_of_nonneg (TT_nonneg _ _ _ _)]
      refine max_le ?_ ((le_abs_self _).trans (b1 x))
      have := (le_abs_self _).trans (i4 x)
      push_cast; linarith
    · have e := (i5 x j t (by omega))
      have e1 : MM β h (Function.update x j t) (k+1) = MM β h x (k+1) := by
        simp only [MM]; rw [e.1, Function.update_of_ne (by omega)]
      exact ⟨e1, by simp only [TT]; rw [e.2, e1]⟩

lemma doob (β : ℕ → ℝ) (hβ : ∀ e, |β e| ≤ 1) (h : I → ℝ) (hm : Measurable h) (hb : ∀ u, |h u| ≤ 1)
    (h0 : ∫ u : I, h u = 0) {v : ℝ} (hv : ∫ u : I, h u ^ 2 ≤ v) (n : ℕ) :
    ∫ x, TT β h x n ∂drawLaw ≤ 2 * √((∑ e ∈ range n, |β e|) * v) := by
  have hv0 : 0 ≤ v := (integral_nonneg fun u => sq_nonneg _).trans hv
  have key : ∀ k : ℕ, ∫ x, (TT β h x k ^ 2 - 2 * (MM β h x k * TT β h x k)) ∂drawLaw ≤ 0 ∧
      ∫ x, MM β h x k ^ 2 ∂drawLaw ≤ (∑ e ∈ range k, |β e|) * v := by
    intro k
    induction k with
    | zero => simp [MM, TT]
    | succ k ih =>
      obtain ⟨i1, i2, i3, i4, i5⟩ := MT β hβ h hm hb k
      obtain ⟨j1, j2, j3, j4, -⟩ := MT β hβ h hm hb (k+1)
      have mu : ∀ {a b c : ℝ}, 0 ≤ c → |a| ≤ c → |b| ≤ c → |a*b| ≤ c*c := fun h a b => by
        rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) h
      have IQ : ∀ m : ℕ, Integrable (fun x => TT β h x m ^ 2 - 2 * (MM β h x m * TT β h x m)) drawLaw := fun m => by
        obtain ⟨j1, j2, j3, j4, -⟩ := MT β hβ h hm hb m
        have a1 : Integrable (fun x => TT β h x m ^ 2) drawLaw := bi ((m:ℝ)*m) (j2.pow_const 2)
          (fun x => by rw [pow_two]; exact mu (Nat.cast_nonneg _) (j4 x) (j4 x))
        have a2 : Integrable (fun x => MM β h x m * TT β h x m) drawLaw := bi ((m:ℝ)*m) (j1.mul j2)
          (fun x => mu (Nat.cast_nonneg _) (j3 x) (j4 x))
        exact a1.sub (a2.const_mul 2)
      have mh : Measurable (fun x : ℕ → I => h (x k)) := hm.comp (measurable_pi_apply (X := fun _ : ℕ => I) k)
      have J : ∀ F : (ℕ → I) → ℝ, Measurable F → (∀ x, |F x| ≤ k) → Integrable (fun x => F x * h (x k)) drawLaw :=
        fun F a b => bi ((k:ℝ)*1) (a.mul mh) (fun x => by
          rw [abs_mul]; exact mul_le_mul (b x) (hb _) (abs_nonneg _) (Nat.cast_nonneg _))
      have ZT := single_indep k i2 i4 hm hb (fun x t => (i5 x k t le_rfl).2)
      have ZM := single_indep k i1 i3 hm hb (fun x t => (i5 x k t le_rfl).1)
      rw [h0, mul_zero] at ZT ZM
      constructor
      · have pt : ∀ x, TT β h x (k+1) ^ 2 - 2 * (MM β h x (k+1) * TT β h x (k+1)) ≤
            (TT β h x k ^ 2 - 2 * (MM β h x k * TT β h x k)) + (-2 * β k) * (TT β h x k * h (x k)) := by
          intro x
          have e : MM β h x (k+1) = MM β h x k + β k * h (x k) := rfl
          have e' : TT β h x (k+1) = max (TT β h x k) (MM β h x (k+1)) := rfl
          rcases le_total (TT β h x k) (MM β h x (k+1)) with q | q
          · rw [e', max_eq_right q, e]; nlinarith [sq_nonneg (MM β h x k + β k * h (x k) - TT β h x k)]
          · rw [e', max_eq_left q, e]; nlinarith
        refine (integral_mono (IQ _) (iaddI (IQ k) ((J _ i2 i4).const_mul _)) pt).trans ?_
        rw [iadd (IQ k) ((J _ i2 i4).const_mul _), integral_const_mul, ZT, mul_zero, add_zero]
        exact ih.1
      · have pt : ∀ x, MM β h x (k+1) ^ 2 ≤ MM β h x k ^ 2 + ((2 * β k) * (MM β h x k * h (x k)) + |β k| * h (x k) ^ 2) := by
          intro x
          have e : MM β h x (k+1) = MM β h x k + β k * h (x k) := rfl
          have q : β k ^ 2 ≤ |β k| := by
            rw [← sq_abs, pow_two]; exact mul_le_of_le_one_left (abs_nonneg _) (hβ k)
          rw [e]; nlinarith [mul_le_mul_of_nonneg_right q (sq_nonneg (h (x k)))]
        have a1 : Integrable (fun x => MM β h x k ^ 2) drawLaw := bi ((k:ℝ)*k) (i1.pow_const 2)
          (fun x => by rw [pow_two]; exact mu (Nat.cast_nonneg _) (i3 x) (i3 x))
        have a3 : Integrable (fun x : ℕ → I => h (x k) ^ 2) drawLaw := bi 1 (mh.pow_const 2)
          (fun x => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb _))
        have a0 : Integrable (fun x => MM β h x (k+1) ^ 2) drawLaw := bi (((k+1:ℕ):ℝ)*((k+1:ℕ):ℝ)) (j1.pow_const 2)
          (fun x => by rw [pow_two]; exact mu (Nat.cast_nonneg _) (j3 x) (j3 x))
        have e3 : ∫ x : ℕ → I, h (x k) ^ 2 ∂drawLaw = ∫ u : I, h u ^ 2 := by
          have := single_indep k (F := fun _ => 1) (g := fun u => h u ^ 2) (C := 1) (D := 1) measurable_const (by simp)
            (hm.pow_const 2) (fun u => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb _)) (fun _ _ => rfl)
          simpa using this
        have q2 := iaddI ((J _ i1 i3).const_mul (2 * β k)) (a3.const_mul |β k|)
        refine (integral_mono a0 (iaddI a1 q2) pt).trans ?_
        rw [iadd a1 q2, iadd ((J _ i1 i3).const_mul (2 * β k)) (a3.const_mul |β k|), integral_const_mul,
          integral_const_mul, ZM, e3, sum_range_succ, add_mul]
        have := mul_le_mul_of_nonneg_left hv (abs_nonneg (β k))
        linarith [ih.2]
  obtain ⟨k1, k2⟩ := key n
  obtain ⟨i1, i2, i3, i4, -⟩ := MT β hβ h hm hb n
  set R := (∑ e ∈ range n, |β e|) * v with hR
  have R0 : 0 ≤ R := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hv0
  have b2 : ∀ {f : (ℕ → I) → ℝ}, (∀ x, |f x| ≤ n) → ∀ x, |f x ^ 2| ≤ (n:ℝ)^2 := fun hf x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
  have a1 : Integrable (fun x => TT β h x n ^ 2) drawLaw := bi _ (i2.pow_const 2) (b2 i4)
  have a2 : Integrable (fun x => MM β h x n ^ 2) drawLaw := bi _ (i1.pow_const 2) (b2 i3)
  have a3 : Integrable (fun x => MM β h x n * TT β h x n) drawLaw := bi ((n:ℝ)*n) (i1.mul i2) (fun x => by
    rw [abs_mul]; exact mul_le_mul (i3 x) (i4 x) (abs_nonneg _) (Nat.cast_nonneg _))
  have T2 : ∫ x, TT β h x n ^ 2 ∂drawLaw ≤ 4 * R := by
    have := integral_mono (a1.div_const 2) (iaddI (a1.sub (a3.const_mul 2)) (a2.const_mul 2)) (fun x => by
      show TT β h x n ^ 2 / 2 ≤ TT β h x n ^ 2 - 2 * (MM β h x n * TT β h x n) + 2 * MM β h x n ^ 2
      nlinarith [sq_nonneg (TT β h x n - 2 * MM β h x n)])
    rw [iadd (a1.sub (a3.const_mul 2)) (a2.const_mul 2), integral_div, integral_const_mul] at this
    have k1' : ∫ x, ((fun x => TT β h x n ^ 2) - fun x => 2 * (MM β h x n * TT β h x n)) x ∂drawLaw ≤ 0 := k1
    linarith
  have hT := sq_int_le (ν := drawLaw) i2 i4
  have : ∫ x, TT β h x n ∂drawLaw ≤ √(4*R) := Real.le_sqrt_of_sq_le (hT.trans T2)
  rwa [Real.sqrt_mul (by norm_num), show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at this


-- part 8
open Classical in
/-- place a fresh uniform point in `(a,b]` when the selector hits it -/
noncomputable def pl (a b : I) (p : I × I) : I :=
  if a < p.1 ∧ p.1 ≤ b then Set.projIcc 0 1 zero_le_one ((a:ℝ) + (b-a)*p.2) else p.1

lemma pl_hit {a b : I} {s r : I} (h : a < s ∧ s ≤ b) : (pl a b (s, r) : ℝ) = a + (b-a)*r := by
  have h1 : (a:ℝ) < s := h.1
  have h2 : (s:ℝ) ≤ b := h.2
  unfold pl; rw [if_pos h, Set.projIcc_of_mem]
  refine ⟨add_nonneg a.2.1 (mul_nonneg (by linarith) r.2.1), ?_⟩
  have := mul_le_mul_of_nonneg_left r.2.2 (show 0 ≤ (b:ℝ)-a by linarith)
  linarith [b.2.2]

lemma pl_out {a b : I} {s r : I} (h : ¬ (a < s ∧ s ≤ b)) : pl a b (s, r) = s := by
  unfold pl; rw [if_neg h]

lemma pl_meas (a b : I) : Measurable (pl a b) := by
  unfold pl
  refine Measurable.ite (measurable_fst (measurableSet_Ioc (a := a) (b := b))) ?_ measurable_fst
  exact continuous_projIcc.measurable.comp
    (measurable_const.add (measurable_const.mul (measurable_subtype_coe.comp measurable_snd)))

lemma pl_law (a b : I) : ((volume : Measure I).prod volume).map (pl a b) = volume := by
  have hm := pl_meas a b
  haveI : IsProbabilityMeasure (((volume : Measure I).prod volume).map (pl a b)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_Iic _ _ fun c => ?_
  rw [Measure.map_apply hm measurableSet_Iic]
  rcases lt_or_ge c a with h1 | h1
  · have : pl a b ⁻¹' Set.Iic c = Set.Iic c ×ˢ Set.univ := by
      ext ⟨s, r⟩
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod, Set.mem_univ, and_true]
      by_cases h : a < s ∧ s ≤ b
      · have h2 : (a:ℝ) < s := h.1
        have h3 : (s:ℝ) ≤ b := h.2
        refine iff_of_false (not_le.2 (h1.trans_le ?_)) (not_le.2 (h1.trans h.1))
        show (a:ℝ) ≤ _
        rw [pl_hit h]; have := mul_nonneg (show 0 ≤ (b:ℝ)-a by linarith) r.2.1; linarith
      · rw [pl_out h]
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  rcases lt_or_ge c b with h2 | h2
  · have r1 : (a:ℝ) ≤ c := h1
    have r2 : (c:ℝ) < b := h2
    have w0 : 0 < (b:ℝ) - a := by linarith
    have hq : ((c:ℝ)-a)/(b-a) ∈ Set.Icc (0:ℝ) 1 := ⟨by apply div_nonneg <;> linarith, by rw [div_le_one w0]; linarith⟩
    have : pl a b ⁻¹' Set.Iic c = (Set.Iic a ×ˢ Set.univ) ∪ (Set.Ioc a b ×ˢ Set.Iic (⟨_, hq⟩ : I)) := by
      ext ⟨s, r⟩
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_Ioc]
      by_cases h : a < s ∧ s ≤ b
      · rw [or_iff_right (not_le.2 h.1), and_iff_right h, ← Subtype.coe_le_coe, pl_hit h, ← Subtype.coe_le_coe]
        show _ ↔ (r:ℝ) ≤ ((c:ℝ)-a)/(b-a)
        rw [le_div_iff₀ w0]; constructor <;> intro <;> linarith
      · rw [pl_out h, or_iff_left (fun q => h q.1)]
        refine ⟨fun q => le_of_not_gt fun q' => h ⟨q', q.trans h2.le⟩, fun q => q.trans h1⟩
    rw [this, measure_union ?_ (measurableSet_Ioc.prod measurableSet_Iic), Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, unitInterval.volume_Iic, unitInterval.volume_Iic, unitInterval.volume_Ioc,
      unitInterval.volume_Iic, ← ENNReal.ofReal_mul w0.le, ← ENNReal.ofReal_add a.2.1 (mul_nonneg w0.le hq.1)]
    · congr 1; field_simp; ring
    · rw [Set.disjoint_left]; rintro ⟨s, r⟩ q1 q2
      exact absurd q1.1 (not_le.2 q2.1.1)
  · have : pl a b ⁻¹' Set.Iic c = Set.Iic c ×ˢ Set.univ := by
      ext ⟨s, r⟩
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod, Set.mem_univ, and_true]
      by_cases h : a < s ∧ s ≤ b
      · have h3 : (a:ℝ) < s := h.1
        have h4 : (s:ℝ) ≤ b := h.2
        refine iff_of_true (le_trans ?_ h2) (h.2.trans h2)
        show _ ≤ (b:ℝ)
        rw [pl_hit h]
        have := mul_le_mul_of_nonneg_left r.2.2 (show 0 ≤ (b:ℝ)-a by linarith); linarith
      · rw [pl_out h]
    rw [this, Measure.prod_prod, measure_univ, mul_one]

lemma place_law (a b : I) : (drawLaw.prod drawLaw).map (fun p e => pl a b (p.1 e, p.2 e)) = drawLaw := by
  have hpl := pl_meas a b
  have hm : Measurable (fun (p : (ℕ → I) × (ℕ → I)) (e : ℕ) => pl a b (p.1 e, p.2 e)) :=
    measurable_pi_lambda _ fun e => hpl.comp
      (((measurable_pi_apply e).comp measurable_fst).prodMk ((measurable_pi_apply e).comp measurable_snd))
  refine Measure.eq_infinitePi _ fun s A hA => ?_
  have hS := MeasurableSet.pi s.countable_toSet fun i _ => hA i
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  have e1 : ∀ t : ℕ → I, drawLaw (Prod.mk t ⁻¹' ((fun (p : (ℕ → I) × (ℕ → I)) (e : ℕ) => pl a b (p.1 e, p.2 e)) ⁻¹' (Set.pi s A)))
      = ∏ i ∈ s, (volume : Measure I) (Prod.mk (t i) ⁻¹' (pl a b ⁻¹' A i)) := by
    intro t
    rw [← Measure.infinitePi_pi (fun _ : ℕ => (volume : Measure I)) (fun i _ => measurable_prodMk_left (hpl (hA i)))]
    rfl
  simp_rw [e1]
  have mg : ∀ i, Measurable (fun u : I => (volume : Measure I) (Prod.mk u ⁻¹' (pl a b ⁻¹' A i))) := fun i =>
    measurable_measure_prodMk_left (hpl (hA i))
  have ind' := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure I)) mg
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun s _ ind' (fun i => (mg i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) i)
  rw [show (∫⁻ ω : ℕ → I, (volume : Measure I) (Prod.mk (ω i) ⁻¹' (pl a b ⁻¹' A i)) ∂drawLaw) =
    ∫⁻ u : I, (volume : Measure I) (Prod.mk u ⁻¹' (pl a b ⁻¹' A i)) from this.lintegral_comp (mg i),
    ← Measure.prod_apply (hpl (hA i)), ← Measure.map_apply hpl (hA i), pl_law]

lemma pl_ind {a b : I} (hab : a ≤ b) (s z y r : I) (hy : (y:ℝ) = a + (b-a)*r) :
    ind (pl a b (s, z) ≤ y) = ind (a < s ∧ s ≤ b) * ind (z ≤ r) + ind (s ≤ a) := by
  have w0 : 0 ≤ (b:ℝ) - a := sub_nonneg.2 hab
  have hay : a ≤ y := show (a:ℝ) ≤ y by rw [hy]; have := mul_nonneg w0 r.2.1; linarith
  have hyb : y ≤ b := show (y:ℝ) ≤ b by rw [hy]; have := mul_le_mul_of_nonneg_left r.2.2 w0; linarith
  by_cases h : a < s ∧ s ≤ b
  · have w1 : 0 < (b:ℝ) - a := sub_pos.2 (h.1.trans_le h.2)
    rw [ind_true h, ind_false (not_le.2 h.1), one_mul, add_zero]
    congr 1; apply propext
    rw [← Subtype.coe_le_coe, pl_hit h, hy, ← Subtype.coe_le_coe]
    constructor
    · intro q; exact le_of_mul_le_mul_left (by linarith) w1
    · intro q; have := mul_le_mul_of_nonneg_left q w0; linarith
  · rw [ind_false h, zero_mul, zero_add, pl_out h]
    congr 1; apply propext
    exact ⟨fun q => le_of_not_gt fun q' => h ⟨q', q.trans hyb⟩, fun q => q.trans hay⟩

lemma L_place {a b : I} (hab : a ≤ b) (n : ℕ) (β : ℕ → ℝ) (t z : ℕ → I) :
    L n β a b (fun e => pl a b (t e, z e)) =
      L n (fun e => β e * ind (a < t e ∧ t e ≤ b)) ⊥ ⊤ z + ∑ e ∈ range n, β e * ind (t e ≤ a) := by
  have w0 : 0 ≤ (b:ℝ) - a := sub_nonneg.2 hab
  have v : ∀ y r : ℕ → I, (∀ e, (y e : ℝ) = a + (b-a)*r e) → val n β y (fun e => pl a b (t e, z e)) =
      val n (fun e => β e * ind (a < t e ∧ t e ≤ b)) r z + ∑ e ∈ range n, β e * ind (t e ≤ a) := by
    intro y r h
    unfold val
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [pl_ind hab _ _ _ _ (h e)]; ring
  apply le_antisymm
  · obtain ⟨y, hy, h1, h2, e⟩ := L_attained hab n β (fun e => pl a b (t e, z e))
    have mem : ∀ e, ((y e:ℝ) - a)/(b-a) ∈ Set.Icc (0:ℝ) 1 := fun e => by
      have q1 : (a:ℝ) ≤ y e := h1 e
      have q2 : (y e:ℝ) ≤ b := h2 e
      exact ⟨div_nonneg (by linarith) w0, div_le_one_of_le₀ (by linarith) w0⟩
    rw [e, v y (fun e => ⟨_, mem e⟩) (fun e => by
      show (y e:ℝ) = a + (b-a)*(((y e:ℝ) - a)/(b-a))
      rcases w0.eq_or_lt with q | q
      · have q1 : (a:ℝ) ≤ y e := h1 e
        have q2 : (y e:ℝ) ≤ b := h2 e
        rw [← q]; linarith
      · field_simp; ring)]
    have := le_L (a := ⊥) (b := ⊤) n (fun e => β e * ind (a < t e ∧ t e ≤ b)) z (fun e => ⟨_, mem e⟩)
      (fun i j hij => by
        show ((y i:ℝ) - a)/(b-a) ≤ ((y j:ℝ) - a)/(b-a)
        have : (y i:ℝ) ≤ y j := hy hij
        exact div_le_div_of_nonneg_right (by linarith) w0) (fun _ => bot_le) (fun _ => le_top)
    linarith
  · obtain ⟨r, hr, -, -, e⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) n (fun e => β e * ind (a < t e ∧ t e ≤ b)) z
    have mem : ∀ e, (a:ℝ) + (b-a)*r e ∈ Set.Icc (0:ℝ) 1 := fun e =>
      ⟨add_nonneg a.2.1 (mul_nonneg w0 (r e).2.1), by
        have := mul_le_mul_of_nonneg_left (r e).2.2 w0; linarith [b.2.2]⟩
    rw [e, ← v (fun e => ⟨_, mem e⟩) r (fun e => rfl)]
    refine le_L n β _ _ (fun i j hij => ?_) (fun e => ?_) (fun e => ?_)
    · show (a:ℝ) + (b-a)*r i ≤ a + (b-a)*r j
      have : (r i:ℝ) ≤ r j := hr hij
      have := mul_le_mul_of_nonneg_left this w0; linarith
    · show (a:ℝ) ≤ a + (b-a)*r e
      have := mul_nonneg w0 (r e).2.1; linarith
    · show (a:ℝ) + (b-a)*r e ≤ b
      have := mul_le_mul_of_nonneg_left (r e).2.2 w0; linarith

lemma ct_sum {ω : ℕ → ℝ} (h : tri ω) (k : ℕ) :
    (ct ω 1 k : ℝ) - ct ω (-1) k = ∑ e ∈ range k, ω e ∧ (ct ω 1 k : ℝ) + ct ω (-1) k = ∑ e ∈ range k, |ω e| := by
  have n1 : (1:ℝ) ≠ -1 := by norm_num
  have n2 : (-1:ℝ) ≠ 1 := by norm_num
  induction k with
  | zero => simp [ct]
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ← ih.1, ← ih.2]
    rcases h k with q | q | q <;> simp only [ct, q, n1, n2, if_true, if_false] <;> norm_num <;> constructor <;> ring

lemma MM_sum (β h x) (k : ℕ) : MM β h x k = ∑ e ∈ range k, β e * h (x e) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]; rfl

lemma blk_sum (s k : ℕ) : 0 ≤ ∑ e ∈ range k, blk s e ∧ ∑ e ∈ range k, blk s e ≤ 1 := by
  have : ∑ e ∈ range k, blk s e = if 2*s ≤ k ∧ k % 2 = 1 then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]; unfold blk sg
      split_ifs <;> first | omega | norm_num
  rw [this]; split_ifs <;> norm_num

lemma blk_count (s t : ℕ) (h : s ≤ t) : ∑ e ∈ range (2*t), |blk s e| = 2*((t:ℝ)-s) := by
  induction t, h using Nat.le_induction with
  | base =>
    rw [sub_self, mul_zero]
    refine Finset.sum_eq_zero fun e he => ?_
    have := Finset.mem_range.1 he
    unfold blk; rw [if_neg (by omega), abs_zero]
  | succ t h ih =>
    rw [show 2*(t+1) = 2*t+1+1 by ring, sum_range_succ, sum_range_succ, ih]
    unfold blk; rw [if_pos (by omega), if_pos (by omega), sg_abs, sg_abs]; push_cast; ring

/-- the mean of a box is that of the unit box with the same number of points -/
theorem box_cmp {s t : ℕ} {a b : I} (hst : s ≤ t) (hab : a ≤ b) :
    |EB s t a b - EB 0 ⌊((t:ℝ)-s)*((b:ℝ)-a)⌋₊ ⊥ ⊤| ≤ 24 * √(((t:ℝ)-s)*((b:ℝ)-a)) + 8 := by
  set W : ℝ := (b:ℝ) - a with hW
  have w0 : 0 ≤ W := sub_nonneg.2 hab
  have w1 : W ≤ 1 := by linarith [a.2.1, b.2.2]
  have T0 : 0 ≤ (t:ℝ)-s := sub_nonneg.2 (by exact_mod_cast hst)
  set V := ((t:ℝ)-s)*W with hV
  have V0 : 0 ≤ V := mul_nonneg T0 w0
  set N := ⌊V⌋₊ with hN
  have N1 : (N:ℝ) ≤ V := Nat.floor_le V0
  have N2 : V < N + 1 := Nat.lt_floor_add_one _
  set n := 2*t with hn
  set β := blk s with hβ
  set h : I → ℝ := fun u => ind (a < u ∧ u ≤ b) - W with hh
  have hm : Measurable h := (mI1 a b).sub_const _
  have hb : ∀ u, |h u| ≤ 1 := fun u => by
    simp only [hh]; rw [abs_le]; constructor <;> linarith [ind_nonneg (a < u ∧ u ≤ b), ind_le_one (a < u ∧ u ≤ b)]
  have ib : ∀ p : I → ℝ, Measurable p → (∀ u, |p u| ≤ 1) → Integrable p (volume : Measure I) := fun p h1 h2 => bi 1 h1 h2
  have ii := ib _ (mI1 a b) (fun u => bI1 _)
  have h0 : ∫ u : I, h u = 0 := by
    simp only [hh]; rw [integral_sub ii (integrable_const _), int_I1 hab]; simp [hW]
  have h2 : ∫ u : I, h u ^ 2 ≤ W := by
    have : ∀ u, h u ^ 2 = (1-2*W) * ind (a < u ∧ u ≤ b) + W^2 := fun u => by
      simp only [hh]; unfold ind; split_ifs <;> ring
    simp_rw [this]
    rw [iadd (ii.const_mul _) (integrable_const _), integral_const_mul, int_I1 hab, ← hW]
    simp; nlinarith
  let ω : (ℕ → I) → ℕ → ℝ := fun t e => β e * ind (a < t e ∧ t e ≤ b)
  have htri : ∀ t, tri (ω t) := fun t e => by
    simp only [ω, hβ]; unfold blk sg ind; split_ifs <;> norm_num
  have babs := blk_abs s
  have nb : ∀ e, |(-β) e| ≤ 1 := fun e => by rw [Pi.neg_apply, abs_neg]; exact babs e
  have ab : ∀ e, |(fun e => |β e|) e| ≤ 1 := fun e => by rw [abs_abs]; exact babs e
  have nab : ∀ e, |(fun e => -|β e|) e| ≤ 1 := fun e => by rw [abs_neg, abs_abs]; exact babs e
  let E1 : (ℕ → I) → ℝ := fun t => TT β h t n + TT (-β) h t n
  let E2 : (ℕ → I) → ℝ := fun t => TT (fun e => |β e|) h t n + TT (fun e => -|β e|) h t n
  have P1 : ∀ t, ∀ k ≤ n, |MM β h t k| ≤ E1 t := fun t k hk => by
    have q1 := MM_le_TT β h t n k hk
    have q2 := MM_le_TT (-β) h t n k hk
    have q3 : MM (-β) h t k = - MM β h t k := by rw [MM_sum, MM_sum, ← Finset.sum_neg_distrib]; simp
    have q4 := TT_nonneg β h t n
    have q5 := TT_nonneg (-β) h t n
    rw [q3] at q2; rw [abs_le]; constructor <;> simp only [E1] <;> linarith
  have P2 : ∀ t, |MM (fun e => |β e|) h t n| ≤ E2 t := fun t => by
    have q1 := MM_le_TT (fun e => |β e|) h t n n le_rfl
    have q2 := MM_le_TT (fun e => -|β e|) h t n n le_rfl
    have q3 : MM (fun e => -|β e|) h t n = - MM (fun e => |β e|) h t n := by
      rw [MM_sum, MM_sum, ← Finset.sum_neg_distrib]; simp
    have q4 := TT_nonneg (fun e => |β e|) h t n
    have q5 := TT_nonneg (fun e => -|β e|) h t n
    rw [q3] at q2; rw [abs_le]; constructor <;> simp only [E2] <;> linarith
  have S1 : ∀ t k, ∑ e ∈ range k, ω t e = MM β h t k + W * ∑ e ∈ range k, β e := fun t k => by
    rw [MM_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp only [ω, hh]; ring
  have S2 : ∀ t, ∑ e ∈ range n, |ω t e| = MM (fun e => |β e|) h t n + 2 * V := fun t' => by
    have : 2 * V = W * ∑ e ∈ range n, |β e| := by rw [hn, hβ, blk_count s t hst, hV]; ring
    rw [this, MM_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by
      simp only [ω, hh]; rw [abs_mul, abs_of_nonneg (ind_nonneg _)]; ring
  have pt : ∀ t, |∫ z, L n (ω t) ⊥ ⊤ z ∂drawLaw - EB 0 N ⊥ ⊤| ≤ 2 * E1 t + E2 t + 7 := by
    intro t
    have dif : ∀ k ≤ n, |(ct (ω t) 1 k : ℝ) - ct (ω t) (-1) k| ≤ E1 t + 1 := fun k hk => by
      rw [(ct_sum (htri t) k).1, S1]
      refine (abs_add_le _ _).trans (add_le_add (P1 t k hk) ?_)
      have := blk_sum s k
      rw [abs_of_nonneg (mul_nonneg w0 this.1)]; exact mul_le_one₀ w1 this.1 this.2
    set D := ⌈E1 t + 1⌉₊ with hD
    have D1 : E1 t + 1 ≤ D := Nat.le_ceil _
    have D2 : (D:ℝ) < E1 t + 1 + 1 := Nat.ceil_lt_add_one ((abs_nonneg _).trans (dif 0 (Nat.zero_le _)))
    have main := word_cmp (htri t) n N D (fun e he => by
        have := abs_le.1 (dif e he.le)
        have : (ct (ω t) (-1) e : ℝ) ≤ ct (ω t) 1 e + D := by linarith
        exact_mod_cast this) (fun e he => by
        have := abs_le.1 (dif e he.le)
        have : (ct (ω t) 1 e : ℝ) ≤ ct (ω t) (-1) e + D := by linarith
        exact_mod_cast this)
    have su : |(ct (ω t) 1 n : ℝ) + ct (ω t) (-1) n - 2*N| ≤ E2 t + 2 := by
      rw [(ct_sum (htri t) n).2, S2]
      have := abs_le.1 (P2 t)
      rw [abs_le]; constructor <;> linarith
    have d := abs_le.1 (dif n le_rfl)
    have su' := abs_le.1 su
    have E10 : 0 ≤ E1 t := add_nonneg (TT_nonneg _ _ _ _) (TT_nonneg _ _ _ _)
    have E20 : 0 ≤ E2 t := add_nonneg (TT_nonneg _ _ _ _) (TT_nonneg _ _ _ _)
    have : |(ct (ω t) 1 n : ℝ) - N| + |(ct (ω t) (-1) n : ℝ) - N| ≤ (E1 t + 1) + (E2 t + 2) := by
      rcases abs_cases ((ct (ω t) 1 n : ℝ) - N) with ⟨q, _⟩ | ⟨q, _⟩ <;>
      rcases abs_cases ((ct (ω t) (-1) n : ℝ) - N) with ⟨q', _⟩ | ⟨q', _⟩ <;> rw [q, q'] <;> linarith
    linarith
  let Φ : (ℕ → I) × (ℕ → I) → (ℕ → I) := fun p e => pl a b (p.1 e, p.2 e)
  have mΦ : Measurable Φ := measurable_pi_lambda _ fun e => (pl_meas a b).comp
      (((measurable_pi_apply e).comp measurable_fst).prodMk ((measurable_pi_apply e).comp measurable_snd))
  have mJ : Measurable (fun p => L n β a b (Φ p)) := (measurable_L n β a b).comp mΦ
  have bJ : ∀ p, |L n β a b (Φ p)| ≤ n := fun p => L_abs hab n β babs _
  let B : (ℕ → I) → ℝ := fun t => ∑ e ∈ range n, β e * ind (t e ≤ a)
  let Jb : (ℕ → I) → ℝ := fun t => ∫ z, L n β a b (Φ (t, z)) ∂drawLaw
  have eEB : EB s t a b = ∫ t, Jb t ∂drawLaw := by
    show ∫ x, L n β a b x ∂drawLaw = _
    conv_lhs => rw [← place_law a b]
    rw [integral_map mΦ.aemeasurable (measurable_L n β a b).aestronglyMeasurable]
    exact integral_prod (f := fun p => L n β a b (Φ p)) (bi _ mJ bJ)
  have iJb : Integrable Jb drawLaw :=
    bi n (mJ.stronglyMeasurable.integral_prod_right').measurable (fun t => abs_int_le fun z => bJ _)
  have mI : ∀ e : ℕ, Measurable (fun x : ℕ → I => ind (x e ≤ a)) := fun e =>
    measurable_ind (measurable_pi_apply (X := fun _ : ℕ => I) e (measurableSet_Iic (a := a)))
  have iBt : ∀ e ∈ range n, Integrable (fun t : ℕ → I => β e * ind (t e ≤ a)) drawLaw := fun e _ =>
    (bi 1 (mI e) fun _ => bI1 _).const_mul _
  have iB : Integrable B drawLaw := integrable_finsetSum _ iBt
  have hI : ∀ e : ℕ, ∫ x, ind (x e ≤ a) ∂drawLaw = ∫ u : I, ind (u ≤ a) := fun e => by
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) e)
    conv_rhs => rw [← this.map_eq]
    rw [integral_map this.measurable.aemeasurable (measurable_ind measurableSet_Iic).aestronglyMeasurable]
  have eB : |∫ t, B t ∂drawLaw| ≤ 1 := by
    simp only [B]
    rw [integral_finsetSum _ iBt]
    simp_rw [integral_const_mul, hI]
    rw [← Finset.sum_mul, abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) (abs_int_le fun u => bI1 _)
    have := blk_sum s n
    rw [abs_of_nonneg this.1]; exact this.2
  have hsplit : ∀ t, Jb t - B t = ∫ z, L n (ω t) ⊥ ⊤ z ∂drawLaw := fun t' => by
    have : ∀ z, L n β a b (Φ (t', z)) = L n (ω t') ⊥ ⊤ z + B t' := fun z => L_place hab n β t' z
    simp only [Jb]; simp_rw [this]
    have oa : ∀ e, |ω t' e| ≤ 1 := fun e => by
      rcases htri t' e with q | q | q <;> rw [q] <;> norm_num
    rw [iadd (bi n (measurable_L _ _ _ _) (L_abs bot_le n _ oa)) (integrable_const _)]
    simp
  have iT : ∀ γ : ℕ → ℝ, (∀ e, |γ e| ≤ 1) → Integrable (fun t => TT γ h t n) drawLaw := fun γ hγ => by
    obtain ⟨-, q2, -, q4, -⟩ := MT γ hγ h hm hb n
    exact bi n q2 q4
  have sqV : √(2*V) ≤ 3/2 * √V := by
    rw [Real.sqrt_mul (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have dT : ∀ γ : ℕ → ℝ, (∀ e, |γ e| ≤ 1) → (∑ e ∈ range n, |γ e| = 2*((t:ℝ)-s)) →
      ∫ x, TT γ h x n ∂drawLaw ≤ 3 * √V := fun γ hγ hs => by
    have := doob γ hγ h hm hb h0 h2 n
    rw [hs, show 2*((t:ℝ)-s)*W = 2*V by rw [hV]; ring] at this
    linarith
  have cnt := blk_count s t hst
  have d1 := dT β babs cnt
  have d2 := dT (-β) nb (by simpa using cnt)
  have d3 := dT (fun e => |β e|) ab (by simpa using cnt)
  have d4 := dT (fun e => -|β e|) nab (by simpa using cnt)
  have i12 := iaddI (iT β babs) (iT (-β) nb)
  have i34 := iaddI (iT _ ab) (iT _ nab)
  have iR := iaddI (iaddI (i12.const_mul 2) i34) (integrable_const (μ := drawLaw) (7:ℝ))
  have eR : ∫ t, (2 * E1 t + E2 t + 7) ∂drawLaw ≤ 24 * √V + 7 := by
    have q := iadd (iaddI (i12.const_mul 2) i34) (integrable_const (μ := drawLaw) (7:ℝ))
    rw [iadd (i12.const_mul 2) i34, integral_const_mul, iadd (iT β babs) (iT (-β) nb), iadd (iT _ ab) (iT _ nab)] at q
    refine (le_of_eq q).trans ?_
    have := Real.sqrt_nonneg V
    simp; linarith
  have iD : Integrable (fun t => Jb t - B t - EB 0 N ⊥ ⊤) drawLaw := (iJb.sub iB).sub (integrable_const _)
  have eD : ∫ t, (Jb t - B t - EB 0 N ⊥ ⊤) ∂drawLaw = EB s t a b - ∫ t, B t ∂drawLaw - EB 0 N ⊥ ⊤ := by
    have q1 := integral_sub (iJb.sub iB) (integrable_const (μ := drawLaw) (EB 0 N ⊥ ⊤))
    have q2 := integral_sub iJb iB
    simp only [Pi.sub_apply] at q1
    rw [q1, q2, ← eEB]; simp
  have up := integral_mono iD iR (fun t => by
    show Jb t - B t - EB 0 N ⊥ ⊤ ≤ 2 * E1 t + E2 t + 7
    rw [hsplit]; exact (abs_le.1 (pt t)).2)
  have lo := integral_mono iR.neg iD (fun t => by
    show -(2 * E1 t + E2 t + 7) ≤ Jb t - B t - EB 0 N ⊥ ⊤
    rw [hsplit]; exact (abs_le.1 (pt t)).1)
  have lo' : -(∫ t, (2 * E1 t + E2 t + 7) ∂drawLaw) ≤ EB s t a b - ∫ t, B t ∂drawLaw - EB 0 N ⊥ ⊤ := by
    rw [← eD, ← integral_neg]; exact lo
  have up' : EB s t a b - ∫ t, B t ∂drawLaw - EB 0 N ⊥ ⊤ ≤ ∫ t, (2 * E1 t + E2 t + 7) ∂drawLaw := by
    rw [← eD]; exact up
  have := abs_le.1 eB
  rw [abs_le]; constructor <;> linarith


-- part 9
/-- mean of the square problem with `n` pairs -/
noncomputable def G (n : ℕ) : ℝ := EB 0 n ⊥ ⊤

lemma EB_nonneg {s t : ℕ} {a b : I} (hst : s ≤ t) (hab : a ≤ b) : 0 ≤ EB s t a b := by
  have := adm_zero s t a b hst hab
  simpa using this

lemma G_mono : Monotone G := fun m n h => by
  have h1 := EB_super (Nat.zero_le m) h (bot_le : (⊥:I) ≤ ⊤) (le_refl (⊤:I))
  have h2 := EB_nonneg h (le_refl (⊤:I))
  unfold G; linarith

lemma G_large (C : ℝ) (hC : 1 ≤ C) : ∃ K, ∀ n : ℕ, C * √n - K ≤ G n := by
  obtain ⟨K, hK⟩ := adm_all C hC
  exact ⟨K, fun n => by simpa [G] using hK 0 n ⊥ ⊤ (Nat.zero_le _) bot_le⟩

/-- `k` diagonal boxes -/
lemma G_diag (k m : ℕ) (hk : 0 < k) : k * (G m - 24 * √m - 8) ≤ G (k*k*m) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have mem : ∀ j : ℕ, j ≤ k → (j:ℝ)/k ∈ Set.Icc (0:ℝ) 1 := fun j hj =>
    ⟨by positivity, by rw [div_le_one hk']; exact_mod_cast hj⟩
  have key : ∀ j : ℕ, ∀ hj : j ≤ k, j * (G m - 24 * √m - 8) ≤ EB 0 (j*(k*m)) ⊥ ⟨_, mem j hj⟩ := by
    intro j
    induction j with
    | zero => intro hj; simpa using EB_nonneg (Nat.zero_le (0*(k*m))) (bot_le : ⊥ ≤ (⟨_, mem 0 hj⟩ : I))
    | succ j ih =>
      intro hj
      have o1 : (⟨_, mem j (by omega)⟩ : I) ≤ ⟨_, mem (j+1) hj⟩ := by
        show (j:ℝ)/k ≤ ((j+1:ℕ):ℝ)/k
        exact div_le_div_of_nonneg_right (by push_cast; linarith) hk'.le
      have o2 : j*(k*m) ≤ (j+1)*(k*m) := Nat.mul_le_mul_right _ (by omega)
      have h1 := EB_super (Nat.zero_le _) o2 (bot_le : ⊥ ≤ (⟨_, mem j (by omega)⟩ : I)) o1
      have h2 := box_cmp o2 o1
      have e : (((((j+1)*(k*m) : ℕ):ℝ) - ((j*(k*m) : ℕ):ℝ)) * ((((⟨_, mem (j+1) hj⟩ : I)):ℝ) - ((⟨_, mem j (by omega)⟩ : I):ℝ))) = m := by
        show (((((j+1)*(k*m) : ℕ):ℝ) - ((j*(k*m) : ℕ):ℝ)) * (((j+1:ℕ):ℝ)/k - (j:ℝ)/k)) = m
        push_cast; field_simp; ring
      rw [e, Nat.floor_natCast] at h2
      have h3 := (abs_le.1 h2).1
      have h4 := ih (by omega)
      have : EB 0 m ⊥ ⊤ = G m := rfl
      have h5 : ((j+1:ℕ):ℝ) * (G m - 24 * √m - 8) = j * (G m - 24 * √m - 8) + (G m - 24 * √m - 8) := by
        push_cast; ring
      rw [h5]; linarith
  have := key k le_rfl
  have e1 : (⟨_, mem k le_rfl⟩ : I) = ⊤ := Subtype.ext (div_self hk'.ne')
  rw [e1] at this
  rwa [mul_assoc]

/-- crude ratio bound from diagonal boxes -/
lemma G_ratio {m n : ℕ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) (hkn : k*k*m ≤ n) (hn : n ≤ (k+1)*(k+1)*m) :
    k * √n * (G m - 32 * √m) ≤ (k+1) * √m * G n := by
  have h1 := (G_diag k m hk).trans (G_mono hkn)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have sm : (1:ℝ) ≤ √m := by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have h2 : k * (G m - 32 * √m) ≤ G n := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hk'.le) h1; linarith
  have h3 : √n ≤ (k+1) * √m := by
    have q : (n:ℝ) ≤ (((k+1)*(k+1)*m : ℕ):ℝ) := by exact_mod_cast hn
    have this : (n:ℝ) ≤ ((k:ℝ)+1)^2 * m := by
      push_cast at q; linarith
    calc √n ≤ √(((k:ℝ)+1)^2 * m) := Real.sqrt_le_sqrt this
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have g0 : 0 ≤ G n := EB_nonneg (Nat.zero_le _) bot_le
  calc k * √n * (G m - 32 * √m) = √n * (k * (G m - 32 * √m)) := by ring
    _ ≤ √n * G n := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 g0

/-- a two-block upper bound with error `C √n` and multiplicative loss `1+η`, in iterated form,
forces the normalised means to be asymptotically nondecreasing -/
lemma G_regular (half : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (A : ℝ), 0 ≤ A →
      (∀ m : ℕ, 2*m ≤ n → G m ≤ A * √m) → G n ≤ ((1+η) * A + C) * √n) (j : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (A : ℝ), 0 ≤ A → (∀ m : ℕ, 2^j*m ≤ n → G m ≤ A * √m) →
      ∀ m ≤ n, G m ≤ ((1+η)^j * A + C) * √m := by
  induction j with
  | zero => exact ⟨0, le_rfl, fun n A _ h m hm => by simpa using h m (by simpa using hm)⟩
  | succ j ih =>
    obtain ⟨C, hC, h1⟩ := ih
    obtain ⟨C', hC', h2⟩ := half η hη
    refine ⟨(1+η)^j * C' + C, by positivity, fun n A hA h m hm => ?_⟩
    have := h1 n ((1+η)*A + C') (by positivity) (fun m' hm' => h2 m' A hA fun m'' hm'' => h m'' (by
      calc 2^(j+1)*m'' = 2^j*(2*m'') := by ring
        _ ≤ 2^j*m' := Nat.mul_le_mul_left _ hm''
        _ ≤ n := hm')) m hm
    refine this.trans (le_of_eq ?_); ring


-- part 10
lemma L_near {a b : I} (hab : a ≤ b) (n : ℕ) (ε : ℕ → ℝ) (hε : ∀ e, |ε e| ≤ 1) (x x' : ℕ → I) (i : ℕ)
    (h : ∀ e, e ≠ i → x e = x' e) : L n ε a b x ≤ L n ε a b x' + 1 := by
  obtain ⟨y, hy, h1, h2, e⟩ := L_attained hab n ε x
  rw [e]
  refine le_trans ?_ (add_le_add_left (le_L n ε x' y hy h1 h2) 1)
  have : val n ε y x - val n ε y x' ≤ ∑ e ∈ range n, (if e = i then (1:ℝ) else 0) := by
    unfold val
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    split_ifs with q
    · rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_one₀ (hε e) (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;> linarith [ind_nonneg (x e ≤ y e), ind_le_one (x e ≤ y e), ind_nonneg (x' e ≤ y e), ind_le_one (x' e ≤ y e)]
    · rw [h e q, sub_self]
  have h3 : ∑ e ∈ range n, (if e = i then (1:ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  linarith

lemma L_dep {a b : I} (hab : a ≤ b) (n : ℕ) (ε : ℕ → ℝ) (x x' : ℕ → I) (h : ∀ e < n, x e = x' e) :
    L n ε a b x = L n ε a b x' := by
  have k : ∀ x x' : ℕ → I, (∀ e < n, x e = x' e) → L n ε a b x ≤ L n ε a b x' := fun x x' h => by
    obtain ⟨y, hy, h1, h2, e⟩ := L_attained hab n ε x
    rw [e]
    refine le_trans (le_of_eq ?_) (le_L n ε x' y hy h1 h2)
    exact Finset.sum_congr rfl fun e he => by rw [h e (Finset.mem_range.1 he)]
  exact le_antisymm (k _ _ h) (k _ _ fun e he => (h e he).symm)

/-- two-block statistic -/
noncomputable def UU (r n : ℕ) (p q : I) (x : ℕ → I) : ℝ := bx 0 r ⊥ q x + bx r n p ⊤ x

lemma UU_meas (r n : ℕ) (p q : I) : Measurable (UU r n p q) := (measurable_L _ _ _ _).add (measurable_L _ _ _ _)
lemma UU_abs (r n : ℕ) (p q : I) (x) : |UU r n p q x| ≤ (2*r : ℕ) + (2*n : ℕ) :=
  (abs_add_le _ _).trans (add_le_add (L_abs bot_le _ _ (blk_abs _) _) (L_abs le_top _ _ (blk_abs _) _))

lemma UU_int (r n : ℕ) (p q : I) : ∫ x, UU r n p q x ∂drawLaw = EB 0 r ⊥ q + EB r n p ⊤ :=
  integral_add (bx_int _ _ bot_le) (bx_int _ _ le_top)

lemma UU_var {r n : ℕ} (hr : r ≤ n) (p q : I) :
    ∫ x, (UU r n p q x - ∫ z, UU r n p q z ∂drawLaw)^2 ∂drawLaw ≤ 8*n := by
  have m := UU_meas r n p q
  have b := UU_abs r n p q
  set C : ℝ := (2*r : ℕ) + (2*n : ℕ)
  set μ := ∫ z, UU r n p q z ∂drawLaw with hμ
  have es := efron_stein (2*n) (UU r n p q) C m b (fun x x' h => by
    unfold UU bx
    rw [L_dep bot_le (2*r) _ x x' (fun e he => h e (by omega)), L_dep le_top (2*n) _ x x' h])
  have i2 : Integrable (fun x => (UU r n p q x)^2) drawLaw := bi (C^2) (m.pow_const 2) (fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (b x) 2)
  have i1 : Integrable (UU r n p q) drawLaw := bi C m b
  have e : ∀ x, (UU r n p q x - μ)^2 = (UU r n p q x)^2 - 2*μ*UU r n p q x + μ^2 := fun x => by ring
  simp_rw [e]
  rw [int3 i2 (i1.const_mul _) (integrable_const _), integral_const_mul, ← hμ]
  have inf : ∀ i ∈ range (2*n), infl i (UU r n p q) ≤ 4 := fun i _ => by
    unfold infl
    refine (le_abs_self _).trans (abs_int_le fun x => abs_int_le fun t => ?_)
    have h1 : ∀ e, e ≠ i → x e = Function.update x i t e := fun e he => (Function.update_of_ne he _ _).symm
    have h2 : ∀ e, e ≠ i → Function.update x i t e = x e := fun e he => Function.update_of_ne he _ _
    have a1 := L_near (bot_le : ⊥ ≤ q) (2*r) _ (blk_abs 0) _ _ i h1
    have a2 := L_near (bot_le : ⊥ ≤ q) (2*r) _ (blk_abs 0) _ _ i h2
    have a3 := L_near (le_top : p ≤ ⊤) (2*n) _ (blk_abs r) _ _ i h1
    have a4 := L_near (le_top : p ≤ ⊤) (2*n) _ (blk_abs r) _ _ i h2
    have : |UU r n p q x - UU r n p q (Function.update x i t)| ≤ 2 := by
      unfold UU bx; rw [abs_le]; constructor <;> linarith
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (by norm_num)
  have sm : ∑ i ∈ range (2*n), (4:ℝ) = 8*n := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have fin := (es.trans (Finset.sum_le_sum inf)).trans_eq sm
  simp only [integral_const, probReal_univ, one_smul]
  linarith [fin, pow_two μ]

lemma UU_ge {r n : ℕ} (hr : r ≤ n) {p q : I} (y : ℕ → I) (hy : Monotone y) (hp : p ≤ y (2*r)) (hq : y (2*r) ≤ q)
    (x : ℕ → I) : val (2*n) (blk 0) y x ≤ UU r n p q x := by
  rw [val_pairs 0 n (Nat.zero_le _), ← Finset.sum_Ico_consecutive _ (Nat.zero_le r) hr]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (le_L (2*r) (blk 0) x (fun e => min (y e) q) (fun i j hij => min_le_min_right _ (hy hij))
      (fun _ => bot_le) (fun _ => min_le_right _ _))
    rw [val_pairs 0 r (Nat.zero_le _)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    rw [min_eq_left ((hy (by omega)).trans hq), min_eq_left ((hy (by omega)).trans hq)]
  · refine le_trans (le_of_eq ?_) (le_L (2*n) (blk r) x (fun e => max (y e) p) (fun i j hij => max_le_max_right _ (hy hij))
      (fun _ => le_max_right _ _) (fun _ => le_top))
    rw [val_pairs r n hr]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.1 hj
    rw [max_eq_left (hp.trans (hy (by omega))), max_eq_left (hp.trans (hy (by omega)))]


-- part 11
lemma UU_L1 {r n : ℕ} (hr : r ≤ n) (p q : I) :
    ∫ x, |UU r n p q x - ∫ z, UU r n p q z ∂drawLaw| ∂drawLaw ≤ 3 * √n := by
  set μ := ∫ z, UU r n p q z ∂drawLaw
  have m : Measurable (fun x => |UU r n p q x - μ|) := ((UU_meas r n p q).sub_const _).abs
  have h := sq_int_le (ν := drawLaw) (C := ((2*r : ℕ) + (2*n : ℕ) : ℝ) + |μ|) m (fun x => by
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add_left (UU_abs r n p q x) _))
  simp_rw [sq_abs] at h
  have h2 := h.trans (UU_var hr p q)
  refine (Real.le_sqrt_of_sq_le h2).trans ?_
  rw [Real.sqrt_mul (by norm_num)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- expectation version of the two-block bound over a grid of mesh `1/Q` -/
theorem two_block {r n : ℕ} (hr : r ≤ n) (Q : ℕ) (hQ : 0 < Q) (M0 : ℝ)
    (h : ∀ p q : I, (q:ℝ) ≤ p + 1/Q → p ≤ q → EB 0 r ⊥ q + EB r n p ⊤ ≤ M0) :
    G n ≤ M0 + 3 * Q * √n := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have mem : ∀ j : ℕ, j ≤ Q → (j:ℝ)/Q ∈ Set.Icc (0:ℝ) 1 := fun j hj =>
    ⟨by positivity, by rw [div_le_one hQ']; exact_mod_cast hj⟩
  let P : ℕ → I := fun j => Set.projIcc 0 1 zero_le_one ((j:ℝ)/Q)
  have Pv : ∀ j ≤ Q, (P j : ℝ) = (j:ℝ)/Q := fun j hj => by
    simp only [P]; rw [Set.projIcc_of_mem _ (mem j hj)]
  let U : ℕ → (ℕ → I) → ℝ := fun j => UU r n (P j) (P (j+1))
  let D : ℕ → (ℕ → I) → ℝ := fun j x => |U j x - ∫ z, U j z ∂drawLaw|
  have iD : ∀ j ∈ range Q, Integrable (D j) drawLaw := fun j _ =>
    ((bi _ (UU_meas _ _ _ _) (UU_abs r n _ _)).sub (integrable_const _)).abs
  have pt : ∀ x, bx 0 n ⊥ ⊤ x ≤ M0 + ∑ j ∈ range Q, D j x := by
    intro x
    obtain ⟨y, hy, -, -, e⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) (2*n) (blk 0) x
    have : ∃ j < Q, P j ≤ y (2*r) ∧ y (2*r) ≤ P (j+1) := by
      set w : ℝ := (y (2*r) : ℝ) with hw
      have w0 : 0 ≤ w := (y (2*r)).2.1
      have w1 : w ≤ 1 := (y (2*r)).2.2
      rcases w1.eq_or_lt with q | q
      · refine ⟨Q-1, by omega, ?_, ?_⟩
        · show (P (Q-1) : ℝ) ≤ w; rw [q]; exact (P (Q-1)).2.2
        · show w ≤ (P (Q-1+1) : ℝ)
          rw [Pv _ (by omega), Nat.sub_add_cancel hQ, div_self hQ'.ne', q]
      · have z0 : 0 ≤ w*Q := by positivity
        have fl : ⌊w*Q⌋₊ < Q := by rw [Nat.floor_lt z0]; nlinarith
        refine ⟨⌊w*Q⌋₊, fl, ?_, ?_⟩
        · show (P _ : ℝ) ≤ w; rw [Pv _ fl.le, div_le_iff₀ hQ']; exact Nat.floor_le z0
        · show w ≤ (P _ : ℝ); rw [Pv _ fl, le_div_iff₀ hQ']; push_cast; exact (Nat.lt_floor_add_one _).le
    obtain ⟨j, hj, h1, h2⟩ := this
    have a1 : bx 0 n ⊥ ⊤ x ≤ U j x := by unfold bx; rw [e]; exact UU_ge hr y hy h1 h2 x
    have a2 : ∫ z, U j z ∂drawLaw ≤ M0 := by
      rw [show ∫ z, U j z ∂drawLaw = _ from UU_int r n (P j) (P (j+1))]
      refine h _ _ ?_ (h1.trans h2)
      rw [Pv _ hj, Pv _ hj.le]; push_cast; rw [add_div]
    have a3 := Finset.single_le_sum (f := fun j => D j x) (fun i _ => abs_nonneg _) (Finset.mem_range.2 hj)
    have a4 : U j x - ∫ z, U j z ∂drawLaw ≤ D j x := le_abs_self _
    linarith [a3]
  have iS : Integrable (fun x => ∑ j ∈ range Q, D j x) drawLaw := integrable_finsetSum _ iD
  have := integral_mono (bx_int 0 n bot_le) ((integrable_const M0).add iS) pt
  have e2 : ∫ x, (M0 + ∑ j ∈ range Q, D j x) ∂drawLaw = M0 + ∑ j ∈ range Q, ∫ x, D j x ∂drawLaw := by
    refine (integral_add (integrable_const M0) iS).trans ?_
    rw [integral_finsetSum _ iD]; simp
  have e3 : ∑ j ∈ range Q, ∫ x, D j x ∂drawLaw ≤ ∑ j ∈ range Q, 3 * √n :=
    Finset.sum_le_sum fun j _ => UU_L1 hr _ _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at e3
  have e4 : G n ≤ ∫ x, (M0 + ∑ j ∈ range Q, D j x) ∂drawLaw := this
  linarith

/-- rectangle means through the square function -/
lemma EB_le {s t : ℕ} {a b : I} (hst : s ≤ t) (hab : a ≤ b) {A : ℝ} (hA : 0 ≤ A)
    (h : G ⌊((t:ℝ)-s)*((b:ℝ)-a)⌋₊ ≤ A * √(⌊((t:ℝ)-s)*((b:ℝ)-a)⌋₊)) :
    EB s t a b ≤ (A + 24) * √(((t:ℝ)-s)*((b:ℝ)-a)) + 8 := by
  have h1 := (abs_le.1 (box_cmp hst hab)).2
  have h0 : 0 ≤ ((t:ℝ)-s)*((b:ℝ)-a) := mul_nonneg (sub_nonneg.2 (by exact_mod_cast hst)) (sub_nonneg.2 hab)
  have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le h0)) hA
  have : EB 0 ⌊((t:ℝ)-s)*((b:ℝ)-a)⌋₊ ⊥ ⊤ = G ⌊((t:ℝ)-s)*((b:ℝ)-a)⌋₊ := rfl
  linarith



-- part 12
lemma G_zero : G 0 = 0 := by
  have h : ∀ x, bx 0 0 ⊥ ⊤ x = 0 := fun x => by
    have := L_abs (bot_le : (⊥:I) ≤ ⊤) (2*0) (blk 0) (blk_abs 0) x
    simpa [bx] using this
  unfold G EB; simp [h]

lemma G_succ (n : ℕ) : G (n+1) ≤ G n + 1 := by
  have pt : ∀ x, bx 0 (n+1) ⊥ ⊤ x ≤ bx 0 n ⊥ ⊤ x + 1 := fun x => by
    obtain ⟨y, hy, h1, h2, e⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) (2*(n+1)) (blk 0) x
    have h3 := le_L (2*n) (blk 0) x y hy h1 h2
    unfold bx
    rw [e, val_pairs 0 (n+1) (Nat.zero_le _), Finset.sum_Ico_succ_top (Nat.zero_le _),
      ← val_pairs 0 n (Nat.zero_le _)]
    linarith [ind_le_one (x (2*n) ≤ y (2*n)), ind_nonneg (x (2*n+1) ≤ y (2*n+1))]
  have := integral_mono (bx_int 0 (n+1) bot_le) ((bx_int 0 n bot_le).add (integrable_const 1)) pt
  have e : ∫ x, (bx 0 n ⊥ ⊤ x + 1) ∂drawLaw = G n + 1 := by
    rw [iadd (bx_int 0 n bot_le) (integrable_const 1)]; simp [G, EB]
  calc G (n+1) ≤ ∫ x, (bx 0 n ⊥ ⊤ x + 1) ∂drawLaw := this
    _ = _ := e

lemma half_bound (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (A : ℝ), 0 ≤ A →
      (∀ m : ℕ, 2*m ≤ n → G m ≤ A * √m) → G n ≤ ((1+η) * A + C) * √n := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  set Q : ℕ := k+1 with hQ
  have hQ0 : 0 < Q := Nat.succ_pos k
  have hQ1 : (1:ℝ)/Q ≤ η := by rw [hQ]; push_cast; exact hk.le
  refine ⟨24*(1+η)+17+3*Q, by positivity, fun n A hA h => ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have := h 0 (by omega)
    subst h0; simpa using this
  set r := n/2 with hr
  have r2 : 2*r ≤ n := by omega
  have s1 : (1:ℝ) ≤ √n := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast h0)
  have sm : √((2*r : ℕ):ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast r2)
  have g1 : G n ≤ G (2*r) + 1 := by
    rcases (show n = 2*r ∨ n = 2*r+1 by omega) with q | q
    · rw [← q]; linarith
    · conv_lhs => rw [q]
      exact G_succ _
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have fl : ∀ X : ℝ, X ≤ r → G ⌊X⌋₊ ≤ A * √(⌊X⌋₊) := fun X hX => h _ (by
    have : ⌊X⌋₊ ≤ r := Nat.floor_le_of_le hX
    omega)
  have h3 : ((⊥:I):ℝ) = 0 := rfl
  have h4 : ((⊤:I):ℝ) = 1 := rfl
  have g2 := two_block (r := r) (n := 2*r) (by omega) Q hQ0 ((A+24)*((1+η)*√((2*r : ℕ):ℝ)) + 16) (fun p q hq hpq => by
    have b1 := EB_le (Nat.zero_le r) (bot_le : ⊥ ≤ q) hA (fl _ (by
      have := q.2.2
      rw [h3]; push_cast; nlinarith))
    have b2 := EB_le (show r ≤ 2*r by omega) (le_top : p ≤ ⊤) hA (fl _ (by
      have := p.2.1
      rw [h4]; push_cast; nlinarith))
    rw [h3] at b1; rw [h4] at b2
    set u := √(((r:ℝ)-((0:ℕ):ℝ))*((q:ℝ)-0)) with hu
    set v := √((((2*r:ℕ):ℝ)-r)*(1-(p:ℝ))) with hv
    set z := √((2*r : ℕ):ℝ) with hz
    have u2 : u^2 = r*q := by
      rw [hu, Real.sq_sqrt]
      · push_cast; ring
      · push_cast; have := mul_nonneg r0 q.2.1; linarith
    have v2 : v^2 = r*(1-p) := by
      rw [hv, Real.sq_sqrt]
      · push_cast; ring
      · push_cast; have := mul_nonneg r0 (sub_nonneg.2 p.2.2); linarith
    have z2 : z^2 = 2*r := by rw [hz, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have u0 : 0 ≤ u := Real.sqrt_nonneg _
    have v0 : 0 ≤ v := Real.sqrt_nonneg _
    have z0 : 0 ≤ z := Real.sqrt_nonneg _
    have key : u + v ≤ (1+η)*z := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1 ?_
      have a1 : (r:ℝ)*(q + (1-p)) ≤ r*(1+η) := mul_le_mul_of_nonneg_left (by linarith) r0
      have a2 : (u+v)^2 ≤ (1+η)*z^2 := by nlinarith [sq_nonneg (u-v)]
      have a3 : (1+η)*z^2 ≤ (1+η)^2*z^2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg z)
      calc (u+v)^2 ≤ _ := a2
        _ ≤ _ := a3
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left key (show 0 ≤ A+24 by linarith)
    linarith)
  have e1 : (A+24)*((1+η)*√((2*r : ℕ):ℝ)) ≤ (A+24)*((1+η)*√n) := by gcongr
  have e2 : 3*(Q:ℝ)*√((2*r : ℕ):ℝ) ≤ 3*Q*√n := by gcongr
  have e3 : ((1+η) * A + (24*(1+η)+17+3*Q)) * √n = (A+24)*((1+η)*√n) + 3*Q*√n + 17*√n := by ring
  rw [e3]; linarith

/-- the normalised means are asymptotically nondecreasing -/
theorem G_reg (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ m ≤ n,
    G m ≤ ((1+η) * (G n / √n) + C) * √m := by
  set η₁ := min (η/3) 1 with h1
  have p1 : 0 < η₁ := lt_min (by linarith) one_pos
  have l1 : η₁ ≤ η/3 := min_le_left _ _
  have l2 : η₁ ≤ 1 := min_le_right _ _
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt p1
  set K : ℕ := k0+1 with hK
  have hK1 : (1:ℝ)/K ≤ η₁ := by rw [hK]; push_cast; exact hk0.le
  set J := K*K with hJ
  have J0 : 0 < J := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hJK : K*K ≤ 2^J := (Nat.lt_two_pow_self).le
  set η' := Real.log (1+η₁) / J with h2
  have p2 : 0 < η' := div_pos (Real.log_pos (by linarith)) (by exact_mod_cast J0)
  have pw : (1+η')^J ≤ 1+η₁ := by
    calc (1+η')^J ≤ (Real.exp η')^J := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp η']) _
      _ = Real.exp (J*η') := (Real.exp_nat_mul _ _).symm
      _ = 1+η₁ := by
        have : (J:ℝ)*η' = Real.log (1+η₁) := by
          have : (J:ℝ) ≠ 0 := by exact_mod_cast J0.ne'
          rw [h2]; field_simp
        rw [this, Real.exp_log (by linarith)]
  obtain ⟨C, hC, hreg⟩ := G_regular half_bound J η' p2
  refine ⟨(1+η₁)*32 + C, by positivity, fun n hn m hm => ?_⟩
  have sn : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have g0 : 0 ≤ G n := EB_nonneg (Nat.zero_le _) bot_le
  set g := G n / √n with hg
  have gg : 0 ≤ g := by positivity
  have hgn : G n = g * √n := by rw [hg]; field_simp
  have step := hreg n ((1+η₁)*g+32) (by positivity) (fun m' hm' => by
    rcases Nat.eq_zero_or_pos m' with q | q
    · subst q; simp [G_zero]
    set k := Nat.sqrt (n/m') with hk
    have k1 : k*k ≤ n/m' := Nat.sqrt_le _
    have k2 : n/m' < (k+1)*(k+1) := Nat.lt_succ_sqrt _
    have k3 : K ≤ k := Nat.le_sqrt.2 (hJK.trans ((Nat.le_div_iff_mul_le q).2 hm'))
    have kpos : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) k3
    have a1 : k*k*m' ≤ n := (Nat.le_div_iff_mul_le q).1 k1
    have a2 : n ≤ (k+1)*(k+1)*m' := ((Nat.div_lt_iff_lt_mul q).1 k2).le
    have r := G_ratio q kpos a1 a2
    rw [hgn] at r
    have kr : (0:ℝ) < k := by exact_mod_cast kpos
    have r2 : k * (G m' - 32*√m') ≤ (k+1) * √m' * g := by
      refine le_of_mul_le_mul_right ?_ sn
      linarith
    have kk : 1 ≤ η₁ * k := by
      have : (1:ℝ)/k ≤ η₁ := (one_div_le_one_div_of_le (by exact_mod_cast Nat.succ_pos k0) (by exact_mod_cast k3)).trans hK1
      rwa [div_le_iff₀ kr] at this
    refine le_of_mul_le_mul_left ?_ kr
    have r3 : 0 ≤ √(m':ℝ) * g := by positivity
    nlinarith [mul_le_mul_of_nonneg_right kk r3]) m hm
  refine step.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have b1 : (1+η')^J * ((1+η₁)*g+32) ≤ (1+η₁) * ((1+η₁)*g+32) := mul_le_mul_of_nonneg_right pw (by positivity)
  have b2 : (1+η₁)*(1+η₁) ≤ 1+η := by nlinarith
  have b3 := mul_le_mul_of_nonneg_right b2 gg
  linarith

-- part 13
lemma g_large (T : ℝ) : ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, T ≤ G n / √n := by
  obtain ⟨K, hK⟩ := G_large (|T|+1) (by linarith [abs_nonneg T])
  obtain ⟨N, hN⟩ := exists_nat_ge (K^2)
  refine ⟨N+1, Nat.succ_pos _, fun n hn => ?_⟩
  have h0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have h1 : K ≤ √n := by
    refine (le_abs_self K).trans (Real.abs_le_sqrt (hN.trans ?_))
    exact_mod_cast (by omega : N ≤ n)
  rw [le_div_iff₀ h0]
  have := hK n
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self T) h0.le]

/-- quantitative strict concavity -/
lemma conc {ρ p q δ e : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (hδ : 0 ≤ δ) (hq : q ≤ p + e) (he : e ≤ δ^2/8) (h : δ ≤ |q - ρ|) :
    √(ρ*q) + √((1-ρ)*(1-p)) ≤ 1 - δ^2/16 := by
  have h1 : √((1-ρ)*(1-p)) ≤ ((1-ρ)+(1-p))/2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg ((1-ρ)-(1-p))]
  rw [Real.sqrt_mul r0]
  set x := √ρ with hx
  set y := √q with hy
  have x2 : x^2 = ρ := Real.sq_sqrt r0
  have y2 : y^2 = q := Real.sq_sqrt q0
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have x1 : x ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by linarith)
  have y1 : y ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by linarith)
  have h2 : δ^2 ≤ (q-ρ)^2 := by
    rw [← sq_abs (q-ρ)]; exact pow_le_pow_left₀ hδ h 2
  have h3 : (q-ρ)^2 ≤ 4*(y-x)^2 := by
    have : (q-ρ)^2 = (y+x)^2*(y-x)^2 := by rw [← x2, ← y2]; ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  nlinarith

/-- two-block means through a far point lose a large multiple of `√n` -/
lemma gap (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (e : ℝ) (he : e ≤ δ^2/8) (T : ℝ) (hT : 0 ≤ T) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ r ≤ n, ∀ p q : I, p ≤ q → (q:ℝ) ≤ p + e → δ ≤ |(q:ℝ) - (r:ℝ)/n| →
      EB 0 r ⊥ q + EB r n p ⊤ + T * √n ≤ G n := by
  set κ := δ^2/16 with hκ
  have k0 : 0 < κ := by positivity
  have k1 : κ ≤ 1 := by rw [hκ]; nlinarith
  obtain ⟨C, hC, hreg⟩ := G_reg (κ/2) (by linarith)
  obtain ⟨N, hN0, hN⟩ := g_large ((C+40+T)*(2/κ))
  refine ⟨N, hN0, fun n hn r hr p q hpq hq hfar => ?_⟩
  have n0 : 0 < n := by omega
  have nr : (0:ℝ) < n := by exact_mod_cast n0
  have sn : 0 < √(n:ℝ) := Real.sqrt_pos.2 nr
  have s1 : (1:ℝ) ≤ √n := by
    rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast n0)
  have g0 : 0 ≤ G n := EB_nonneg (Nat.zero_le _) bot_le
  have big := hN n hn
  have reg := hreg n n0
  set g := G n / √n with hg
  have gg : 0 ≤ g := by positivity
  have hgn : G n = g * √n := by rw [hg]; field_simp
  set A := (1+κ/2)*g + C with hA
  have A0 : 0 ≤ A := by positivity
  have rn : (r:ℝ) ≤ n := by exact_mod_cast hr
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have h3 : ((⊥:I):ℝ) = 0 := rfl
  have h4 : ((⊤:I):ℝ) = 1 := rfl
  have fl : ∀ X : ℝ, X ≤ n → G ⌊X⌋₊ ≤ A * √(⌊X⌋₊) := fun X hX => reg _ (Nat.floor_le_of_le hX)
  have b1 := EB_le (Nat.zero_le r) (bot_le : ⊥ ≤ q) A0 (fl _ (by
    have := q.2.2
    rw [h3]; push_cast; nlinarith))
  have b2 := EB_le hr (le_top : p ≤ ⊤) A0 (fl _ (by
    have := p.2.1
    rw [h4]; nlinarith))
  rw [h3] at b1; rw [h4] at b2
  have ρ0 : 0 ≤ (r:ℝ)/n := by positivity
  have ρ1 : (r:ℝ)/n ≤ 1 := by rw [div_le_one nr]; exact rn
  have c := conc ρ0 ρ1 p.2.2 q.2.1 q.2.2 hδ.le hq he hfar
  rw [← hκ] at c
  have u1 : √(((r:ℝ)-((0:ℕ):ℝ))*((q:ℝ)-0)) = √n * √((r:ℝ)/n*q) := by
    rw [← Real.sqrt_mul nr.le]; congr 1; push_cast; field_simp; ring
  have u2 : √(((n:ℝ)-r)*(1-(p:ℝ))) = √n * √((1-(r:ℝ)/n)*(1-p)) := by
    rw [← Real.sqrt_mul nr.le]; congr 1; field_simp
  rw [u1] at b1; rw [u2] at b2
  have t1 : EB 0 r ⊥ q + EB r n p ⊤ ≤ (A+24)*(√n*(1-κ)) + 16 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c sn.le) (show 0 ≤ A+24 by linarith)
    linarith
  have t2 : (A+24)*(1-κ) + 16 + T ≤ g := by
    have h5 : C+40+T ≤ g*(κ/2) := by
      have := mul_le_mul_of_nonneg_right big (show 0 ≤ κ/2 by linarith)
      have e2 : (C+40+T)*(2/κ)*(κ/2) = C+40+T := by field_simp
      linarith
    have h6 : (1+κ/2)*(1-κ) ≤ 1-κ/2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 gg
    have h8 : (C+24)*(1-κ) ≤ C+24 := mul_le_of_le_one_right (by linarith) (by linarith)
    have h9 : (A+24)*(1-κ) = (1+κ/2)*(1-κ)*g + (C+24)*(1-κ) := by rw [hA]; ring
    rw [h9]; linarith
  have t3 := mul_le_mul_of_nonneg_right t2 sn.le
  rw [hgn]
  have t4 : 16 ≤ 16*√(n:ℝ) := by linarith
  linarith

-- part 14
lemma M_eq_UU (n : ℕ) (x : ℕ → I) : UU n n ⊤ ⊤ x = bx 0 n ⊥ ⊤ x := by
  have : bx n n ⊤ ⊤ x = 0 := by
    obtain ⟨y, -, -, -, e⟩ := L_attained (le_refl (⊤:I)) (2*n) (blk n) x
    unfold bx; rw [e, val_pairs n n le_rfl]; simp
  unfold UU; rw [this, add_zero]

lemma M_var (n : ℕ) : ∫ x, (bx 0 n ⊥ ⊤ x - G n)^2 ∂drawLaw ≤ 8*n := by
  have := UU_var (le_refl n) ⊤ ⊤
  simp_rw [M_eq_UU] at this
  exact this

lemma far_prob {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) (p q : I) {T : ℝ} (hT : 0 < T)
    (h : EB 0 r ⊥ q + EB r n p ⊤ + T * √n ≤ G n) :
    ∫ x, ind (bx 0 n ⊥ ⊤ x ≤ UU r n p q x) ∂drawLaw ≤ 32 / T^2 := by
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have sn : 0 < √(n:ℝ) := Real.sqrt_pos.2 nr
  have s2 : √(n:ℝ)^2 = n := Real.sq_sqrt nr.le
  set μ := ∫ z, UU r n p q z ∂drawLaw with hμ
  have hμ' : μ = EB 0 r ⊥ q + EB r n p ⊤ := UU_int r n p q
  have mM : Measurable (bx 0 n ⊥ ⊤) := measurable_L _ _ _ _
  have mU := UU_meas r n p q
  have aM : ∀ x, |bx 0 n ⊥ ⊤ x| ≤ (2*n:ℕ) := fun x => L_abs bot_le _ _ (blk_abs 0) x
  have mi : Measurable (fun x => ind (bx 0 n ⊥ ⊤ x ≤ UU r n p q x)) := measurable_ind (measurableSet_le mM mU)
  have sqi : ∀ (f : (ℕ → I) → ℝ) (B c : ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      Integrable (fun x => 2*(f x - c)^2) drawLaw := fun f B c hf hB =>
    (bi ((B+|c|)^2) ((hf.sub_const c).pow_const 2) (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (hB x) _)) 2)).const_mul 2
  have i1 := sqi _ _ μ mU (UU_abs r n p q)
  have i2 := sqi _ _ (G n) mM aM
  have pt : ∀ x, (T*√n)^2 * ind (bx 0 n ⊥ ⊤ x ≤ UU r n p q x) ≤
      2*(UU r n p q x - μ)^2 + 2*(bx 0 n ⊥ ⊤ x - G n)^2 := fun x => by
    by_cases hx : bx 0 n ⊥ ⊤ x ≤ UU r n p q x
    · rw [ind_true hx, mul_one]
      have h1 : T*√n ≤ (UU r n p q x - μ) - (bx 0 n ⊥ ⊤ x - G n) := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [sq_nonneg ((UU r n p q x - μ) + (bx 0 n ⊥ ⊤ x - G n))]
    · rw [ind_false hx, mul_zero]; positivity
  have := integral_mono ((bi 1 mi (fun x => bI1 _)).const_mul _) (iaddI i1 i2) pt
  rw [integral_const_mul, iadd i1 i2, integral_const_mul, integral_const_mul] at this
  have v1 := UU_var hr p q
  have v2 := M_var n
  rw [← hμ] at v1
  rw [le_div_iff₀ (by positivity)]
  have e : (T*√n)^2 = T^2 * n := by rw [mul_pow, s2]
  rw [e] at this
  refine le_of_mul_le_mul_right ?_ nr
  linarith

/-- grid points -/
noncomputable def gp (Q j : ℕ) : I := Set.projIcc 0 1 zero_le_one ((j:ℝ)/Q)

lemma gp_val {Q j : ℕ} (hQ : 0 < Q) (hj : j ≤ Q) : (gp Q j : ℝ) = (j:ℝ)/Q := by
  unfold gp; rw [Set.projIcc_of_mem]
  exact ⟨by positivity, by rw [div_le_one (by exact_mod_cast hQ)]; exact_mod_cast hj⟩

lemma cell {Q : ℕ} (hQ : 0 < Q) (y : I) : ∃ j < Q, gp Q j ≤ y ∧ y ≤ gp Q (j+1) := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  set w : ℝ := (y : ℝ) with hw
  have w0 : 0 ≤ w := y.2.1
  have w1 : w ≤ 1 := y.2.2
  rcases w1.eq_or_lt with q | q
  · refine ⟨Q-1, by omega, ?_, ?_⟩
    · show (gp Q (Q-1) : ℝ) ≤ w; rw [q]; exact (gp Q (Q-1)).2.2
    · show w ≤ (gp Q (Q-1+1) : ℝ)
      rw [gp_val hQ (by omega), Nat.sub_add_cancel hQ, div_self hQ'.ne', q]
  · have z0 : 0 ≤ w*Q := by positivity
    have fl : ⌊w*Q⌋₊ < Q := by rw [Nat.floor_lt z0]; nlinarith
    refine ⟨⌊w*Q⌋₊, fl, ?_, ?_⟩
    · show (gp Q _ : ℝ) ≤ w; rw [gp_val hQ fl.le, div_le_iff₀ hQ']; exact Nat.floor_le z0
    · show w ≤ (gp Q _ : ℝ); rw [gp_val hQ fl, le_div_iff₀ hQ']; push_cast; exact (Nat.lt_floor_add_one _).le

lemma gp_step {Q j : ℕ} (hQ : 0 < Q) (hj : j < Q) : gp Q j ≤ gp Q (j+1) ∧ (gp Q (j+1) : ℝ) = gp Q j + 1/Q := by
  have e : (gp Q (j+1) : ℝ) = gp Q j + 1/Q := by
    rw [gp_val hQ hj, gp_val hQ hj.le]; push_cast; rw [add_div]
  refine ⟨?_, e⟩
  show (gp Q j : ℝ) ≤ gp Q (j+1)
  rw [e]; have : (0:ℝ) ≤ 1/Q := by positivity
  linarith

/-- number of far cells through which a maximiser may pass at time `r` -/
noncomputable def Bad (Q : ℕ) (δ : ℝ) (n r : ℕ) (x : ℕ → I) : ℝ :=
  ∑ j ∈ range Q, ind (δ ≤ |(gp Q (j+1) : ℝ) - (r:ℝ)/n|) * ind (bx 0 n ⊥ ⊤ x ≤ UU r n (gp Q j) (gp Q (j+1)) x)

lemma Bad_meas (Q δ n r) : Measurable (Bad Q δ n r) := by
  unfold Bad
  refine Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (measurable_ind ?_)
  exact measurableSet_le (measurable_L _ _ _ _) (UU_meas _ _ _ _)

lemma Bad_nonneg (Q δ n r x) : 0 ≤ Bad Q δ n r x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)

lemma Bad_abs (Q δ n r x) : |Bad Q δ n r x| ≤ Q := by
  rw [abs_of_nonneg (Bad_nonneg _ _ _ _ _)]
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun i _ => ?_).trans (by simp)
  exact mul_le_one₀ (ind_le_one _) (ind_nonneg _) (ind_le_one _)

lemma bad_spec {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hd : (1:ℝ)/Q ≤ δ) {n r : ℕ} (hr : r ≤ n) {x y : ℕ → I} (hy : Monotone y)
    (he : bx 0 n ⊥ ⊤ x = val (2*n) (blk 0) y x) (hb : Bad Q δ n r x < 1) : |(y (2*r) : ℝ) - (r:ℝ)/n| ≤ 2*δ := by
  obtain ⟨j, hj, h1, h2⟩ := cell hQ (y (2*r))
  have h3 : bx 0 n ⊥ ⊤ x ≤ UU r n (gp Q j) (gp Q (j+1)) x := by rw [he]; exact UU_ge hr y hy h1 h2 x
  have h4 : ¬ δ ≤ |(gp Q (j+1) : ℝ) - (r:ℝ)/n| := fun h => by
    have := Finset.single_le_sum (f := fun j => ind (δ ≤ |(gp Q (j+1) : ℝ) - (r:ℝ)/n|) *
      ind (bx 0 n ⊥ ⊤ x ≤ UU r n (gp Q j) (gp Q (j+1)) x))
      (fun i _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) (Finset.mem_range.2 hj)
    rw [ind_true h, ind_true h3, one_mul] at this
    exact absurd (lt_of_le_of_lt this hb) (lt_irrefl _)
  have h5 := (gp_step hQ hj).2
  have h1' : (gp Q j : ℝ) ≤ y (2*r) := h1
  have h2' : (y (2*r) : ℝ) ≤ gp Q (j+1) := h2
  have h6 := abs_lt.1 (not_le.1 h4)
  rw [abs_le]; constructor <;> linarith

lemma bad_small (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (β : ℝ) (hβ : 0 < β) :
    ∃ Q : ℕ, 0 < Q ∧ (1:ℝ)/Q ≤ δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ r ≤ n, ∫ x, Bad Q δ n r x ∂drawLaw ≤ β := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ^2/8 by positivity)
  set Q : ℕ := k+1 with hQ
  have hQ0 : 0 < Q := Nat.succ_pos k
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ0
  have hQ1 : (1:ℝ)/Q ≤ δ^2/8 := by rw [hQ]; push_cast; exact hk.le
  set T := √(32*Q/β) with hT
  have T2 : T^2 = 32*Q/β := Real.sq_sqrt (by positivity)
  have T0 : 0 < T := Real.sqrt_pos.2 (by positivity)
  obtain ⟨N, hN0, hN⟩ := gap δ hδ hδ1 (1/Q) hQ1 T T0.le
  refine ⟨Q, hQ0, hQ1.trans (by nlinarith), N, hN0, fun n hn r hr => ?_⟩
  have mi : ∀ j, Measurable (fun x => ind (bx 0 n ⊥ ⊤ x ≤ UU r n (gp Q j) (gp Q (j+1)) x)) := fun j =>
    measurable_ind (measurableSet_le (measurable_L _ _ _ _) (UU_meas _ _ _ _))
  unfold Bad
  rw [integral_finsetSum _ (fun j _ => (bi 1 (mi j) (fun x => bI1 _)).const_mul _)]
  have : ∀ j ∈ range Q, ∫ x, ind (δ ≤ |(gp Q (j+1) : ℝ) - (r:ℝ)/n|) *
      ind (bx 0 n ⊥ ⊤ x ≤ UU r n (gp Q j) (gp Q (j+1)) x) ∂drawLaw ≤ 32/T^2 := fun j hj => by
    rw [integral_const_mul]
    by_cases h : δ ≤ |(gp Q (j+1) : ℝ) - (r:ℝ)/n|
    · rw [ind_true h, one_mul]
      have st := gp_step hQ0 (Finset.mem_range.1 hj)
      exact far_prob (by omega) hr _ _ T0 (hN n hn r hr _ _ st.1 st.2.le h)
    · rw [ind_false h, zero_mul]; positivity
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, T2]; field_simp


/-- comparison of a product with the exponential of the sum -/
lemma prod_exp (a : ℕ → ℝ) (n : ℕ) (h0 : ∀ j < n, 0 ≤ a j) (h1 : ∀ j < n, a j ≤ 1) :
    |∏ j ∈ range n, (1 - a j) - Real.exp (-∑ j ∈ range n, a j)| ≤ ∑ j ∈ range n, a j ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have i := ih (fun j hj => h0 j (by omega)) (fun j hj => h1 j (by omega))
    have a0 := h0 n (by omega)
    have a1 := h1 n (by omega)
    rw [prod_range_succ, sum_range_succ, sum_range_succ, neg_add, Real.exp_add]
    set P := ∏ j ∈ range n, (1 - a j)
    set E := Real.exp (-∑ j ∈ range n, a j)
    have E0 : 0 ≤ E := (Real.exp_pos _).le
    have E1 : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun j hj => h0 j (by have := Finset.mem_range.1 hj; omega)))
    have q1 : 1 - a n ≤ Real.exp (-a n) := by have := Real.add_one_le_exp (-a n); linarith
    have q2 : Real.exp (-a n) ≤ 1 - a n + a n ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := -a n) (by rw [abs_neg, abs_of_nonneg a0]; exact a1)
      have := (abs_le.1 this).2
      nlinarith
    have e : P * (1 - a n) - E * Real.exp (-a n) = (P - E) * (1 - a n) + E * ((1 - a n) - Real.exp (-a n)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - a n by linarith)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans i
    · rw [abs_mul, abs_of_nonneg E0]
      refine (mul_le_of_le_one_left (abs_nonneg _) E1).trans ?_
      rw [abs_le]; constructor <;> linarith [sq_nonneg (a n)]

lemma diag_sum (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ range n, ((j:ℝ)/n) * (1 - (j:ℝ)/n) = ((n:ℝ)^2 - 1) / (6*n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ∀ m : ℕ, ∑ j ∈ range m, (j:ℝ) = m*(m-1)/2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ m : ℕ, ∑ j ∈ range m, (j:ℝ)^2 = m*(m-1)*(2*m-1)/6 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have : ∀ j : ℕ, ((j:ℝ)/n) * (1 - (j:ℝ)/n) = (j:ℝ) * (1/n) - (j:ℝ)^2 * (1/n^2) := fun j => by field_simp
  simp_rw [this]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h1, h2]
  field_simp; ring


-- part 15
/-- the diagonal threshold curve -/
noncomputable def dg (n e : ℕ) : I := Set.projIcc 0 1 zero_le_one (((e/2 : ℕ):ℝ)/n)
/-- difference between the maximal count and the count below the diagonal -/
noncomputable def ff (n : ℕ) (x : ℕ → I) : ℝ := bx 0 n ⊥ ⊤ x - val (2*n) (blk 0) (dg n) x

lemma dg_val {n e : ℕ} (he : e < 2*n) : (dg n e : ℝ) = ((e/2 : ℕ):ℝ)/n := by
  have h0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold dg; rw [Set.projIcc_of_mem]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one h0]; exact_mod_cast (by omega : e/2 ≤ n)

lemma val_meas (n : ℕ) (ε : ℕ → ℝ) (y : ℕ → I) : Measurable (val n ε y) := by
  unfold val
  refine Finset.measurable_fun_sum _ fun e _ => measurable_const.mul (measurable_ind ?_)
  exact measurableSet_le (measurable_pi_apply e) measurable_const

lemma ff_meas (n : ℕ) : Measurable (ff n) := (measurable_L _ _ _ _).sub (val_meas _ _ _)

lemma ff_abs (n : ℕ) (x) : |ff n x| ≤ (2*n:ℕ) + (2*n:ℕ) :=
  (abs_sub _ _).trans (add_le_add (L_abs bot_le _ _ (blk_abs 0) x) (val_abs _ _ (blk_abs 0) _ _))

lemma val_upd (n : ℕ) (ε : ℕ → ℝ) (y x : ℕ → I) (i : ℕ) (hi : i < n) (t : I) :
    val n ε y x - val n ε y (Function.update x i t) = ε i * (ind (x i ≤ y i) - ind (t ≤ y i)) := by
  unfold val
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self]; ring
  · intro e _ he; rw [Function.update_of_ne he, sub_self]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

lemma ind_near {u y d : I} {w : ℝ} (h : ¬ |(u:ℝ) - d| ≤ w) (hy : |(y:ℝ) - d| ≤ w) : ind (u ≤ y) = ind (u ≤ d) := by
  have h1 := abs_le.1 hy
  have h2 : w < |(u:ℝ) - d| := not_le.1 h
  rcases lt_abs.1 h2 with h3 | h3
  · have a1 : ¬ u ≤ y := not_le.2 (show (y:ℝ) < u by linarith)
    have w0 : 0 ≤ w := (abs_nonneg _).trans hy
    have a2 : ¬ u ≤ d := not_le.2 (show (d:ℝ) < u by linarith)
    rw [ind_false a1, ind_false a2]
  · have w0 : 0 ≤ w := (abs_nonneg _).trans hy
    have a1 : u ≤ y := show (u:ℝ) ≤ y by linarith
    have a2 : u ≤ d := show (u:ℝ) ≤ d by linarith
    rw [ind_true a1, ind_true a2]

/-- controls the influence of the draw `i` -/
noncomputable def HH (Q : ℕ) (δ : ℝ) (n i : ℕ) (x : ℕ → I) : ℝ :=
  Bad Q δ n (i/2) x + Bad Q δ n (i/2+1) x + ind (|(x i:ℝ) - dg n i| ≤ 3*δ)

lemma HH_nonneg (Q δ n i x) : 0 ≤ HH Q δ n i x :=
  add_nonneg (add_nonneg (Bad_nonneg _ _ _ _ _) (Bad_nonneg _ _ _ _ _)) (ind_nonneg _)

lemma near_meas (d : I) (w : ℝ) : MeasurableSet {u : I | |(u:ℝ) - d| ≤ w} :=
  measurableSet_le ((measurable_subtype_coe.sub_const _).abs) measurable_const

lemma HH_meas (Q δ n i) : Measurable (HH Q δ n i) :=
  ((Bad_meas _ _ _ _).add (Bad_meas _ _ _ _)).add
    (measurable_ind (measurableSet_preimage (measurable_pi_apply (X := fun _ : ℕ => I) i) (near_meas (dg n i) (3*δ))))

lemma HH_abs (Q δ n i x) : |HH Q δ n i x| ≤ Q + Q + 1 :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (Bad_abs _ _ _ _ _) (Bad_abs _ _ _ _ _))) (bI1 _))

lemma pin {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hd : (1:ℝ)/Q ≤ δ) {n i : ℕ} (hi : i < 2*n) (hn : (1:ℝ)/n ≤ δ)
    {x y : ℕ → I} (hy : Monotone y) (he : bx 0 n ⊥ ⊤ x = val (2*n) (blk 0) y x) (h : HH Q δ n i x < 1) :
    |(y i : ℝ) - dg n i| ≤ 3*δ ∧ ¬ |(x i:ℝ) - dg n i| ≤ 3*δ := by
  have b1 := Bad_nonneg Q δ n (i/2) x
  have b2 := Bad_nonneg Q δ n (i/2+1) x
  have b3 := ind_nonneg (|(x i:ℝ) - dg n i| ≤ 3*δ)
  unfold HH at h
  constructor
  · have c1 := abs_le.1 (bad_spec hQ hd (show i/2 ≤ n by omega) hy he (by linarith))
    have c2 := abs_le.1 (bad_spec hQ hd (show i/2+1 ≤ n by omega) hy he (by linarith))
    have m1 : (y (2*(i/2)) : ℝ) ≤ y i := hy (by omega)
    have m2 : (y i : ℝ) ≤ y (2*(i/2+1)) := hy (by omega)
    rw [dg_val hi]
    have e : ((i/2+1 : ℕ):ℝ)/n = ((i/2:ℕ):ℝ)/n + 1/n := by push_cast; rw [add_div]
    rw [e] at c2
    have d0 : 0 ≤ δ := le_trans (by positivity) hd
    rw [abs_le]; constructor <;> linarith
  · intro hx; rw [ind_true hx] at h; linarith

lemma ff_le {n i : ℕ} (hi : i < 2*n) (x : ℕ → I) (t : I) {w : ℝ}
    (hx : ∀ y : ℕ → I, Monotone y → bx 0 n ⊥ ⊤ x = val (2*n) (blk 0) y x → |(y i : ℝ) - dg n i| ≤ w)
    (h1 : ¬ |(x i:ℝ) - dg n i| ≤ w) (h2 : ¬ |(t:ℝ) - dg n i| ≤ w) :
    ff n x ≤ ff n (Function.update x i t) := by
  obtain ⟨y, hy, hy1, hy2, e⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) (2*n) (blk 0) x
  have a1 := le_L (2*n) (blk 0) (Function.update x i t) y hy hy1 hy2
  have a2 := hx y hy e
  have a3 := val_upd (2*n) (blk 0) y x i hi t
  have a4 := val_upd (2*n) (blk 0) (dg n) x i hi t
  rw [ind_near h1 a2, ind_near h2 a2] at a3
  unfold ff bx
  linarith

lemma ff_influence {Q : ℕ} (hQ : 0 < Q) {δ : ℝ} (hd : (1:ℝ)/Q ≤ δ) {n i : ℕ} (hi : i < 2*n) (hn : (1:ℝ)/n ≤ δ)
    (x : ℕ → I) (t : I) :
    (ff n x - ff n (Function.update x i t))^2 ≤ 4 * (HH Q δ n i x + HH Q δ n i (Function.update x i t)) := by
  set x' := Function.update x i t with hx'
  have p1 := HH_nonneg Q δ n i x
  have p2 := HH_nonneg Q δ n i x'
  have hxi : x' i = t := by rw [hx', Function.update_self]
  have hback : Function.update x' i (x i) = x := by rw [hx', Function.update_idem, Function.update_eq_self]
  have small : |ff n x - ff n x'| ≤ 2 := by
    have k1 : ∀ e, e ≠ i → x e = x' e := fun e he => (Function.update_of_ne he _ _).symm
    have n1 := L_near (bot_le : (⊥:I) ≤ ⊤) (2*n) _ (blk_abs 0) x x' i k1
    have n2 := L_near (bot_le : (⊥:I) ≤ ⊤) (2*n) _ (blk_abs 0) x' x i (fun e he => (k1 e he).symm)
    have a4 := val_upd (2*n) (blk 0) (dg n) x i hi t
    have a5 : |blk 0 i * (ind (x i ≤ dg n i) - ind (t ≤ dg n i))| ≤ 1 := by
      rw [abs_mul]
      refine mul_le_one₀ (blk_abs 0 i) (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;> linarith [ind_nonneg (x i ≤ dg n i), ind_le_one (x i ≤ dg n i), ind_nonneg (t ≤ dg n i), ind_le_one (t ≤ dg n i)]
    rw [← a4, ← hx'] at a5
    have a6 := abs_le.1 a5
    unfold ff bx
    rw [abs_le]; constructor <;> linarith
  have sq4 : (ff n x - ff n x')^2 ≤ 4 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) small 2).trans (by norm_num)
  by_cases h1 : HH Q δ n i x < 1
  · by_cases h2 : HH Q δ n i x' < 1
    · obtain ⟨y, hy, -, -, e⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) (2*n) (blk 0) x
      obtain ⟨z, hz, -, -, e'⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) (2*n) (blk 0) x'
      have f1 := (pin hQ hd hi hn hy e h1).2
      have f2 := (pin hQ hd hi hn hz e' h2).2
      have g1 := ff_le hi x t (fun y hy e => (pin hQ hd hi hn hy e h1).1) f1 (by rw [← hxi]; exact f2)
      have g2 := ff_le hi x' (x i) (fun y hy e => (pin hQ hd hi hn hy e h2).1) f2 f1
      rw [hback] at g2
      rw [← hx'] at g1
      have : ff n x - ff n x' = 0 := by linarith
      rw [this, zero_pow two_ne_zero]; linarith
    · push Not at h2; linarith
  · push Not at h1; linarith

lemma near_int (d : I) (w : ℝ) (hw : 0 ≤ w) : ∫ u : I, ind (|(u:ℝ) - d| ≤ w) ≤ 2*w := by
  have h := int_ind (near_meas d w)
  have h' : ∫ u : I, ind (|(u:ℝ) - d| ≤ w) = (volume : Measure I).real {u : I | |(u:ℝ) - d| ≤ w} := h
  rw [h']
  let a : I := ⟨max 0 (d-w), le_max_left _ _, max_le zero_le_one (by linarith [d.2.2])⟩
  let b : I := ⟨min 1 (d+w), le_min zero_le_one (by linarith [d.2.1]), min_le_left _ _⟩
  have sub : {u : I | |(u:ℝ) - d| ≤ w} ⊆ Set.Icc a b := by
    intro u hu
    have h1 := abs_le.1 (show |(u:ℝ) - d| ≤ w from hu)
    constructor
    · show max 0 ((d:ℝ)-w) ≤ u; exact max_le u.2.1 (by linarith)
    · show (u:ℝ) ≤ min 1 ((d:ℝ)+w); exact le_min u.2.2 (by linarith)
  refine (measureReal_mono sub).trans ?_
  rw [Measure.real, unitInterval.volume_Icc]
  have hab : (b:ℝ) - a ≤ 2*w := by
    have h1 : (b:ℝ) ≤ d+w := min_le_right _ _
    have h2 : (d:ℝ)-w ≤ a := le_max_right _ _
    linarith
  rw [ENNReal.toReal_ofReal']; exact max_le hab (by linarith)

lemma HH_int {Q : ℕ} {δ β : ℝ} (hδ : 0 ≤ δ) {n i : ℕ} (hi : i < 2*n)
    (hb : ∀ r ≤ n, ∫ x, Bad Q δ n r x ∂drawLaw ≤ β) : ∫ x, HH Q δ n i x ∂drawLaw ≤ 2*β + 6*δ := by
  have iB : ∀ r, Integrable (Bad Q δ n r) drawLaw := fun r => bi _ (Bad_meas _ _ _ _) (Bad_abs _ _ _ _)
  have mg : Measurable (fun u : I => ind (|(u:ℝ) - dg n i| ≤ 3*δ)) := measurable_ind (near_meas _ _)
  have iN : Integrable (fun x : ℕ → I => ind (|(x i:ℝ) - dg n i| ≤ 3*δ)) drawLaw :=
    bi 1 (mg.comp (measurable_pi_apply i)) (fun _ => bI1 _)
  have e : ∫ x : ℕ → I, ind (|(x i:ℝ) - dg n i| ≤ 3*δ) ∂drawLaw = ∫ u : I, ind (|(u:ℝ) - dg n i| ≤ 3*δ) := by
    have := single_indep i (F := fun _ => 1) (C := 1) (D := 1) measurable_const (fun _ => by simp) mg (fun _ => bI1 _) (fun _ _ => rfl)
    simpa using this
  have h1 := hb (i/2) (by omega)
  have h2 := hb (i/2+1) (by omega)
  have h3 := near_int (dg n i) (3*δ) (by linarith)
  unfold HH
  rw [iadd (iaddI (iB _) (iB _)) iN, iadd (iB _) (iB _), e]
  linarith

/-- Integrate the pointwise replacement bound before substituting the particular envelope. -/
lemma integrated_step {i n : ℕ} {H : (ℕ → I) → ℝ} {C : ℝ} (mH : Measurable H)
    (aH : ∀ x, |H x| ≤ C)
    (estimate : ∀ (x : ℕ → I) (t : I),
      (ff n x - ff n (Function.update x i t))^2 ≤ 4 * (H x + H (Function.update x i t))) :
    infl i (ff n) ≤ 8 * ∫ x, H x ∂drawLaw := by
  have mU : Measurable (fun p : (ℕ → I) × I => H (Function.update p.1 i p.2)) := mH.comp (meas_upd i)
  have iH := bi _ mH aH (ν := drawLaw)
  have mW : Measurable (fun x => ∫ t : I, H (Function.update x i t)) :=
    mU.stronglyMeasurable.integral_prod_right'.measurable
  have iW : Integrable (fun x => ∫ t : I, H (Function.update x i t)) drawLaw :=
    bi _ mW (fun x => abs_int_le fun t => aH _)
  have ms : Measurable (fun p : (ℕ → I) × I => (ff n p.1 - ff n (Function.update p.1 i p.2))^2) :=
    (((ff_meas n).comp measurable_fst).sub ((ff_meas n).comp (meas_upd i))).pow_const 2
  set B : ℝ := (2*n:ℕ) + (2*n:ℕ) with hB
  have as : ∀ x t, |(ff n x - ff n (Function.update x i t))^2| ≤ (B+B)^2 := fun x t => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (ff_abs n _) (ff_abs n _))) 2
  have step : infl i (ff n) ≤ ∫ x, (4 * (H x + ∫ t : I, H (Function.update x i t))) ∂drawLaw := by
    unfold infl
    refine integral_mono (bi _ ms.stronglyMeasurable.integral_prod_right'.measurable
      (fun x => abs_int_le fun t => as x t)) ((iaddI iH iW).const_mul 4) fun x => ?_
    have mx : Measurable (fun t : I => H (Function.update x i t)) := mU.comp measurable_prodMk_left
    have ix := bi _ mx (fun t => aH _) (ν := (volume : Measure I))
    have := integral_mono (bi _ (ms.comp measurable_prodMk_left) (fun t => as x t) (ν := (volume : Measure I)))
      ((iaddI (integrable_const (H x)) ix).const_mul 4) (fun t => estimate x t)
    refine this.trans (le_of_eq ?_)
    rw [integral_const_mul, iadd (integrable_const _) ix]; simp
  rw [integral_const_mul, iadd iH iW, ← resample i mH aH] at step
  linarith

lemma infl_bound {Q : ℕ} (hQ : 0 < Q) {δ β : ℝ} (hd : (1:ℝ)/Q ≤ δ) (hδ : 0 ≤ δ) {n i : ℕ} (hi : i < 2*n) (hn : (1:ℝ)/n ≤ δ)
    (hb : ∀ r ≤ n, ∫ x, Bad Q δ n r x ∂drawLaw ≤ β) : infl i (ff n) ≤ 8*(2*β + 6*δ) := by
  exact (integrated_step (HH_meas Q δ n i) (HH_abs Q δ n i)
    (ff_influence hQ hd hi hn)).trans
    (mul_le_mul_of_nonneg_left (HH_int hδ hi hb) (by norm_num))

/-- the maximal count is asymptotically linear -/
theorem var_small (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
    ∫ x, (ff n x - ∫ z, ff n z ∂drawLaw)^2 ∂drawLaw ≤ ε * n := by
  set δ := min 1 (ε/200) with hδ
  have d0 : 0 < δ := lt_min one_pos (by positivity)
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : δ ≤ ε/200 := min_le_right _ _
  obtain ⟨Q, hQ, hd, N, hN0, hN⟩ := bad_small δ d0 d1 (ε/200) (by positivity)
  obtain ⟨N', hN'⟩ := exists_nat_ge (1/δ)
  refine ⟨N + N', fun n hn => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1:ℝ)/n ≤ δ := by
    have : (1:ℝ)/δ ≤ n := hN'.trans (by exact_mod_cast (by omega : N' ≤ n))
    rw [div_le_iff₀ d0] at this
    rw [div_le_iff₀ n0]; linarith
  have m := ff_meas n
  have b := ff_abs n
  set C : ℝ := (2*n:ℕ) + (2*n:ℕ)
  set μ := ∫ z, ff n z ∂drawLaw with hμ
  have es := efron_stein (2*n) (ff n) C m b (fun x x' h => by
    unfold ff bx
    rw [L_dep bot_le (2*n) _ x x' h]
    congr 1
    exact Finset.sum_congr rfl fun e he => by rw [h e (Finset.mem_range.1 he)])
  have i2 : Integrable (fun x => (ff n x)^2) drawLaw := bi (C^2) (m.pow_const 2) (fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (b x) 2)
  have i1 : Integrable (ff n) drawLaw := bi C m b
  have e : ∀ x, (ff n x - μ)^2 = (ff n x)^2 - 2*μ*ff n x + μ^2 := fun x => by ring
  simp_rw [e]
  rw [int3 i2 (i1.const_mul _) (integrable_const _), integral_const_mul, ← hμ]
  have inf : ∀ i ∈ range (2*n), infl i (ff n) ≤ 8*(2*(ε/200)+6*δ) := fun i hi =>
    infl_bound hQ hd d0.le (Finset.mem_range.1 hi) hn1 (hN n (by omega))
  have sm := es.trans (Finset.sum_le_sum inf)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sm
  push_cast at sm
  have : (2*(n:ℝ))*(8*(2*(ε/200)+6*δ)) ≤ ε*n := by
    have : 16*(2*(ε/200)+6*δ) ≤ ε := by linarith
    nlinarith
  simp only [integral_const, probReal_univ, one_smul]
  linarith [pow_two μ]

-- part 17
/-- independence of a fresh draw, complex version -/
lemma single_indepC (j : ℕ) {F : (ℕ → I) → ℂ} {g : I → ℂ} (hF : Measurable F)
    (hFC : ∀ x, ‖F x‖ ≤ 1) (hg : Measurable g) (hgD : ∀ u, ‖g u‖ ≤ 1)
    (h1 : ∀ x t, F (Function.update x j t) = F x) :
    ∫ x, F x * g (x j) ∂drawLaw = (∫ x, F x ∂drawLaw) * ∫ u : I, g u := by
  have m : Measurable (fun x : ℕ → I => F x * g (x j)) := hF.mul (hg.comp (measurable_pi_apply j))
  have b : ∀ x : ℕ → I, ‖F x * g (x j)‖ ≤ 1 := fun x => by
    rw [norm_mul]; exact mul_le_one₀ (hFC x) (norm_nonneg _) (hgD _)
  conv_lhs => rw [← resample_map j]
  rw [integral_map (meas_upd j).aemeasurable m.aestronglyMeasurable,
    integral_prod (f := fun p : (ℕ → I) × I => F (Function.update p.1 j p.2) * g (Function.update p.1 j p.2 j))
      (Integrable.of_bound (m.comp (meas_upd j)).aestronglyMeasurable 1 (ae_of_all _ fun p => b _))]
  simp_rw [h1, Function.update_self, integral_const_mul]
  rw [integral_mul_const]

lemma int_Iic (c : I) : ∫ u : I, ind (u ≤ c) = c := by
  have h := int_ind (measurableSet_Iic (a := c))
  have h' : ∫ u : I, ind (u ≤ c) = (volume : Measure I).real (Set.Iic c) := h
  rw [h', Measure.real, unitInterval.volume_Iic, ENNReal.toReal_ofReal c.2.1]

lemma meas_Iic (c : I) : Measurable (fun u : I => ind (u ≤ c)) := measurable_ind (measurableSet_Iic (a := c))

lemma gint (s : ℝ) (c : I) : ∫ u : I, Complex.exp ((s * ind (u ≤ c) : ℝ) * Complex.I) =
    1 + (c:ℝ) * (Complex.exp (s * Complex.I) - 1) := by
  have e : ∀ u : I, Complex.exp ((s * ind (u ≤ c) : ℝ) * Complex.I) =
      1 + ((ind (u ≤ c) : ℝ) : ℂ) * (Complex.exp (s * Complex.I) - 1) := fun u => by
    by_cases h : u ≤ c
    · rw [ind_true h]; simp
    · rw [ind_false h]; simp
  simp_rw [e]
  have i1 : Integrable (fun u : I => ((ind (u ≤ c) : ℝ) : ℂ)) (volume : Measure I) :=
    (bi 1 (meas_Iic c) (fun _ => bI1 _)).ofReal
  have h2 : ∫ u : I, ((ind (u ≤ c) : ℝ) : ℂ) = ((∫ u : I, ind (u ≤ c) : ℝ) : ℂ) := integral_ofReal
  rw [integral_add (integrable_const _) (i1.mul_const _), integral_mul_const, h2, int_Iic]
  simp

lemma val_two (k : ℕ) (y x : ℕ → I) : val (2*(k+1)) (blk 0) y x =
    val (2*k) (blk 0) y x + (ind (x (2*k) ≤ y (2*k)) - ind (x (2*k+1) ≤ y (2*k+1))) := by
  rw [val_pairs 0 (k+1) (Nat.zero_le _), Finset.sum_Ico_succ_top (Nat.zero_le _), ← val_pairs 0 k (Nat.zero_le _)]

lemma val_free (n : ℕ) (ε : ℕ → ℝ) (y x : ℕ → I) (i : ℕ) (hi : n ≤ i) (t : I) :
    val n ε y (Function.update x i t) = val n ε y x := by
  unfold val
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Function.update_of_ne]
  have := Finset.mem_range.1 he; omega

lemma nexp (u : ℝ) : ‖Complex.exp (u * Complex.I)‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I u).le

lemma mexp {α} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => Complex.exp ((f x : ℝ) * Complex.I)) :=
  Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hf).mul_const _)

lemma pair_alg (s : ℝ) (c : ℝ) : (1 + (c:ℂ) * (Complex.exp (s * Complex.I) - 1)) *
    (1 + (c:ℂ) * (Complex.exp ((-s : ℝ) * Complex.I) - 1)) = ((1 - 2*c*(1-c)*(1 - Real.cos s) : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  have h1 := Complex.sin_sq_add_cos_sq (s:ℂ)
  have h2 := Complex.I_sq
  linear_combination (c:ℂ)^2 * h1 - (c:ℂ)^2 * Complex.sin s ^ 2 * h2

/-- characteristic function of the count below a fixed curve -/
lemma char_prod (s : ℝ) (y : ℕ → I) (k : ℕ) (hy : ∀ j < k, y (2*j+1) = y (2*j)) :
    ∫ x, Complex.exp ((s * val (2*k) (blk 0) y x : ℝ) * Complex.I) ∂drawLaw =
      ((∏ j ∈ range k, (1 - 2*(y (2*j) : ℝ)*(1-(y (2*j) : ℝ))*(1 - Real.cos s)) : ℝ) : ℂ) := by
  induction k with
  | zero => simp [val]
  | succ k ih =>
    have ih' := ih (fun j hj => hy j (by omega))
    set c := y (2*k) with hc
    have e : ∀ x : ℕ → I, Complex.exp ((s * val (2*(k+1)) (blk 0) y x : ℝ) * Complex.I) =
        (Complex.exp ((s * val (2*k) (blk 0) y x : ℝ) * Complex.I) *
          Complex.exp ((s * ind (x (2*k) ≤ c) : ℝ) * Complex.I)) *
          Complex.exp (((-s) * ind (x (2*k+1) ≤ c) : ℝ) * Complex.I) := fun x => by
      rw [← Complex.exp_add, ← Complex.exp_add, val_two, hy k (by omega)]
      congr 1; push_cast; ring
    simp_rw [e]
    have mV := mexp ((val_meas (2*k) (blk 0) y).const_mul s)
    have mg : ∀ s : ℝ, Measurable (fun u : I => Complex.exp ((s * ind (u ≤ c) : ℝ) * Complex.I)) := fun s =>
      mexp ((meas_Iic c).const_mul s)
    have s1 := single_indepC (2*k+1) (F := fun x => Complex.exp ((s * val (2*k) (blk 0) y x : ℝ) * Complex.I) *
          Complex.exp ((s * ind (x (2*k) ≤ c) : ℝ) * Complex.I))
        (g := fun u => Complex.exp (((-s) * ind (u ≤ c) : ℝ) * Complex.I))
        (mV.mul ((mg s).comp (measurable_pi_apply (2*k))))
        (fun x => by rw [norm_mul]; exact mul_le_one₀ (nexp _) (norm_nonneg _) (nexp _))
        (mg (-s)) (fun u => nexp _)
        (fun x t => by rw [val_free _ _ _ _ _ (by omega), Function.update_of_ne (by omega)])
    have s2 := single_indepC (2*k) (F := fun x => Complex.exp ((s * val (2*k) (blk 0) y x : ℝ) * Complex.I))
        (g := fun u => Complex.exp ((s * ind (u ≤ c) : ℝ) * Complex.I)) mV (fun x => nexp _) (mg s) (fun u => nexp _)
        (fun x t => by rw [val_free _ _ _ _ _ le_rfl])
    rw [s1, s2, ih', gint, gint, mul_assoc, pair_alg, prod_range_succ, ← Complex.ofReal_mul]

lemma char_diag (s : ℝ) (n : ℕ) :
    ∫ x, Complex.exp ((s * val (2*n) (blk 0) (dg n) x : ℝ) * Complex.I) ∂drawLaw =
      ((∏ j ∈ range n, (1 - 2*((j:ℝ)/n)*(1-(j:ℝ)/n)*(1 - Real.cos s)) : ℝ) : ℂ) := by
  rw [char_prod s (dg n) n (fun j _ => by unfold dg; rw [show (2*j+1)/2 = 2*j/2 by omega])]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [dg_val (by omega), show 2*j/2 = j by omega]

lemma cos_lim (t : ℝ) : Tendsto (fun n : ℕ => (n:ℝ) * (1 - Real.cos (t/√n))) atTop (nhds (t^2/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨N, hN⟩ := exists_nat_ge (t^2)
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat (t^4))
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have sn : 0 < √(n:ℝ) := Real.sqrt_pos.2 n0
  have s2 : √(n:ℝ)^2 = n := Real.sq_sqrt n0.le
  set s := t/√(n:ℝ) with hs
  have e2 : s^2 = t^2/n := by rw [hs, div_pow, s2]
  have hs1 : |s| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, e2, div_le_one n0]
    exact hN.trans (by exact_mod_cast (by omega : N ≤ n))
  have cb := Real.cos_bound hs1
  have e4 : |s|^4 = t^4/n^2 := by
    rw [show |s|^4 = (|s|^2)^2 by ring, sq_abs, e2, div_pow]; ring
  rw [e4, e2] at cb
  rw [Real.norm_eq_abs]
  have e : (n:ℝ) * (1 - Real.cos s) - t^2/2 = -(n * (Real.cos s - (1 - t^2/n/2))) := by field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos n0]
  refine (mul_le_mul_of_nonneg_left cb n0.le).trans ?_
  have : (n:ℝ) * (t^4/n^2*(5/96)) = (t^4/n)*(5/96) := by field_simp
  rw [this]
  have : 0 ≤ t^4/(n:ℝ) := by positivity
  linarith

lemma prod_lim (t : ℝ) : Tendsto (fun n : ℕ => ∏ j ∈ range n, (1 - 2*((j:ℝ)/n)*(1-(j:ℝ)/n)*(1 - Real.cos (t/√n))))
    atTop (nhds (Real.exp (-(t^2/6)))) := by
  set a : ℕ → ℕ → ℝ := fun n j => 2*((j:ℝ)/n)*(1-(j:ℝ)/n)*(1 - Real.cos (t/√n)) with ha
  have hA : Tendsto (fun n : ℕ => ∑ j ∈ range n, a n j) atTop (nhds (t^2/6)) := by
    have l1 := cos_lim t
    have l2 : Tendsto (fun n : ℕ => (1 - 1/(n:ℝ) * (1/(n:ℝ)))/3) atTop (nhds ((1 - 0*0)/3)) :=
      ((tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.mul tendsto_one_div_atTop_nhds_zero_nat)).div_const 3)
    have l3 := l1.mul l2
    rw [show t^2/2 * ((1 - 0*0)/3) = t^2/6 by ring] at l3
    refine l3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : ∀ j, a n j = (((j:ℝ)/n)*(1-(j:ℝ)/n)) * (2*(1 - Real.cos (t/√n))) := fun j => by simp only [ha]; ring
    simp_rw [e]
    rw [← Finset.sum_mul, diag_sum n hn]
    field_simp; ring
  have hE : Tendsto (fun n : ℕ => Real.exp (-∑ j ∈ range n, a n j)) atTop (nhds (Real.exp (-(t^2/6)))) :=
    (Real.continuous_exp.tendsto _).comp hA.neg
  have hD : Tendsto (fun n : ℕ => ∏ j ∈ range n, (1 - a n j) - Real.exp (-∑ j ∈ range n, a n j)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (t^4))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have n0 : (0:ℝ) < n := by exact_mod_cast hn
    have s2 : √(n:ℝ)^2 = n := Real.sq_sqrt n0.le
    set s := t/√(n:ℝ) with hs
    have e2 : s^2 = t^2/n := by rw [hs, div_pow, s2]
    have c0 : 0 ≤ 1 - Real.cos s := by linarith [Real.cos_le_one s]
    have c2 : 1 - Real.cos s ≤ 2 := by linarith [Real.neg_one_le_cos s]
    have c1 : 1 - Real.cos s ≤ t^2/n := by
      have := Real.one_sub_sq_div_two_le_cos (x := s)
      rw [e2] at this
      have : 0 ≤ t^2/(n:ℝ) := by positivity
      linarith
    have d : ∀ j < n, 0 ≤ 2*((j:ℝ)/n)*(1-(j:ℝ)/n) ∧ 2*((j:ℝ)/n)*(1-(j:ℝ)/n) ≤ 1/2 := fun j hj => by
      have q0 : 0 ≤ (j:ℝ)/n := by positivity
      have q1 : (j:ℝ)/n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast hj.le
      constructor
      · have := mul_nonneg q0 (sub_nonneg.2 q1); linarith
      · nlinarith [sq_nonneg ((j:ℝ)/n - 1/2)]
    have a0 : ∀ j < n, 0 ≤ a n j := fun j hj => mul_nonneg (d j hj).1 c0
    have a1 : ∀ j < n, a n j ≤ 1 := fun j hj => by
      have := mul_le_mul (d j hj).2 c2 c0 (by norm_num)
      simp only [ha]; linarith
    have a2 : ∀ j < n, a n j ≤ t^2/n := fun j hj => by
      have := mul_le_mul (d j hj).2 c1 c0 (by norm_num)
      have : 0 ≤ t^2/(n:ℝ) := by positivity
      simp only [ha]; linarith
    refine (prod_exp (a n) n a0 a1).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (t^2/(n:ℝ))^2) fun j hj =>
      pow_le_pow_left₀ (a0 j (Finset.mem_range.1 hj)) (a2 j (Finset.mem_range.1 hj)) 2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have := hD.add hE
  simpa using this

-- part 18
/-- drop the first draw -/
def sh (x : ℕ → I) (e : ℕ) : I := x (e+1)

lemma sh_mp : MeasurePreserving sh drawLaw drawLaw := by
  have hm : Measurable sh := measurable_pi_lambda _ fun e => measurable_pi_apply (e+1)
  refine ⟨hm, Measure.eq_infinitePi _ fun s A hA => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => hA i)]
  let f : ℕ ↪ ℕ := ⟨fun e => e+1, fun a b h => by simpa using h⟩
  have : sh ⁻¹' (Set.pi s A) = Set.pi (s.map f) (fun i => A (i-1)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro h _ ⟨i, hi, rfl⟩; exact h i hi
    · intro h i hi; exact h (i+1) ⟨i, hi, rfl⟩
  rw [this, Measure.infinitePi_pi _ (fun i _ => hA (i-1)), Finset.prod_map]
  rfl

lemma ae_good : ∀ᵐ x ∂drawLaw, Function.Injective x ∧ ∀ e, x e ≠ ⊥ := by
  have h1 : ∀ e, ∀ᵐ x ∂drawLaw, x e ≠ ⊥ := fun e => by
    have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) e
    have : ∀ᵐ u ∂(volume : Measure I), u ≠ ⊥ := by
      rw [ae_iff]; simp
    exact mp.quasiMeasurePreserving.ae this
  have h2 : ∀ i j, i ≠ j → ∀ᵐ x ∂drawLaw, x i ≠ x j := fun i j hij => by
    have ms : MeasurableSet {x : ℕ → I | x i ≠ x j} :=
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    have : ∀ᵐ p ∂(drawLaw.prod (volume : Measure I)), Function.update p.1 j p.2 ∈ {x : ℕ → I | x i ≠ x j} := by
      rw [Measure.ae_prod_iff_ae_ae (meas_upd j ms)]
      refine ae_of_all _ fun x => ?_
      have : ∀ᵐ u ∂(volume : Measure I), u ≠ x i := by rw [ae_iff]; simp
      filter_upwards [this] with u hu
      show Function.update x j u i ≠ Function.update x j u j
      rw [Function.update_self, Function.update_of_ne hij]; exact hu.symm
    have k := (ae_map_iff (meas_upd j).aemeasurable ms).2 this
    rw [resample_map j] at k
    exact k
  have h3 : ∀ᵐ x ∂drawLaw, ∀ i j, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases h : i = j
    · exact ae_of_all _ fun x hx => absurd h hx
    · filter_upwards [h2 i j h] with x hx _ using hx
  filter_upwards [h3, ae_all_iff.2 h1] with x hx hx1
  exact ⟨fun i j h => by_contra fun hij => hx i j hij h, hx1⟩

lemma val_shift (n : ℕ) (y x : ℕ → I) : val (2*n+1) cfg y x =
    val (2*n) (blk 0) (fun e => y (e+1)) (sh x) + ind (x 0 ≤ y 0) := by
  unfold val
  rw [Finset.sum_range_succ']
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    have : cfg (e+1) = blk 0 e := by
      have b : blk 0 e = sg e := by unfold blk; rw [if_pos (by omega)]
      rw [b]; unfold cfg sg
      by_cases h : e % 2 = 0
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [this]; rfl
  · simp [cfg]

lemma card_shift (x : ℕ → I) (hx : Function.Injective x) (h0 : ∀ e, x e ≠ ⊥) (n : ℕ) :
    |((configuration x n).card : ℝ) - bx 0 n ⊥ ⊤ (sh x)| ≤ 1 := by
  rw [config_eq x hx h0]
  obtain ⟨y, hy, -, -, e⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) (2*n+1) cfg x
  obtain ⟨z, hz, -, -, e'⟩ := L_attained (bot_le : (⊥:I) ≤ ⊤) (2*n) (blk 0) (sh x)
  have h1 := le_L (2*n) (blk 0) (sh x) (fun e => y (e+1)) (fun a b h => hy (by omega)) (fun _ => bot_le) (fun _ => le_top)
  have h2 := le_L (2*n+1) cfg x (fun e => if e = 0 then ⊥ else z (e-1)) (fun a b h => by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact bot_le
    · omega
    · exact hz (by omega)) (fun _ => bot_le) (fun _ => le_top)
  rw [val_shift] at h2
  have e3 : val (2*n) (blk 0) (fun e => (fun e => if e = 0 then ⊥ else z (e-1)) (e+1)) (sh x) =
      val (2*n) (blk 0) z (sh x) := by simp
  rw [e3, ← e'] at h2
  rw [e, val_shift] at h2 ⊢
  unfold bx
  have p1 := ind_nonneg (x 0 ≤ (fun e => if e = 0 then ⊥ else z (e-1)) 0)
  have p2 := ind_le_one (x 0 ≤ y 0)
  rw [abs_le]; constructor <;> linarith

lemma exp_lip (u v : ℝ) : ‖Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I)‖ ≤ |u - v| := by
  have e : Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I) =
      Complex.exp (v * Complex.I) * (Complex.exp (Complex.I * ((u-v : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

noncomputable def ce (n : ℕ) : ℝ := ∫ z, ff n z ∂drawLaw
noncomputable def sc (n : ℕ) : ℝ := if n = 0 then 1 else √n
noncomputable def XX (n : ℕ) (x : ℕ → I) : ℝ := (((configuration x n).card : ℝ) - ce n) / sc n

lemma sc_pos (n : ℕ) : 0 < sc n := by
  unfold sc; split_ifs with h
  · exact one_pos
  · exact Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero h)

lemma XX_aem (n : ℕ) : AEMeasurable (XX n) drawLaw := by
  have m : Measurable (fun x => (L (2*n+1) cfg ⊥ ⊤ x - ce n) / sc n) := ((measurable_L _ _ _ _).sub_const _).div_const _
  refine m.aemeasurable.congr ?_
  filter_upwards [ae_good] with x hx
  unfold XX; rw [config_eq x hx.1 hx.2]

lemma L1_small (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∫ x, |ff n x - ce n| ∂drawLaw ≤ ε * √n := by
  obtain ⟨N, hN⟩ := var_small (ε^2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h := sq_int_le (ν := drawLaw) (f := fun x => |ff n x - ce n|) (C := ((2*n:ℕ) + (2*n:ℕ) : ℝ) + |ce n|)
    (((ff_meas n).sub_const _).abs) (fun x => by
      rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add_left (ff_abs n x) _))
  simp_rw [sq_abs] at h
  refine (Real.le_sqrt_of_sq_le (h.trans (hN n hn))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]

lemma char_close (t ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ‖∫ x, Complex.exp ((t * XX n x : ℝ) * Complex.I) ∂drawLaw -
      ((∏ j ∈ range n, (1 - 2*((j:ℝ)/n)*(1-(j:ℝ)/n)*(1 - Real.cos (t/√n))) : ℝ) : ℂ)‖ ≤ |t| * (1/√n + ε) := by
  obtain ⟨N, hN⟩ := L1_small ε hε
  refine ⟨N, fun n hn n0 => ?_⟩
  have sn : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast n0)
  have hsc : sc n = √n := by unfold sc; rw [if_neg n0.ne']
  set V : (ℕ → I) → ℝ := val (2*n) (blk 0) (dg n) with hV
  have mV : Measurable V := val_meas _ _ _
  have mE := mexp (mV.const_mul (t/√n))
  have e1 : ∫ x, Complex.exp ((t/√n * V (sh x) : ℝ) * Complex.I) ∂drawLaw =
      ∫ x, Complex.exp ((t/√n * V x : ℝ) * Complex.I) ∂drawLaw := by
    have := integral_map (μ := drawLaw) sh_mp.measurable.aemeasurable
      (f := fun x => Complex.exp ((t/√n * V x : ℝ) * Complex.I)) mE.aestronglyMeasurable
    rw [sh_mp.map_eq] at this
    exact this.symm
  rw [← char_diag, ← e1]
  have i1 : Integrable (fun x => Complex.exp ((t * XX n x : ℝ) * Complex.I)) drawLaw := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => nexp _)
    exact (Complex.measurable_exp.comp_aemeasurable
      ((Complex.measurable_ofReal.comp_aemeasurable ((XX_aem n).const_mul t)).mul_const _)).aestronglyMeasurable
  have i2 : Integrable (fun x => Complex.exp ((t/√n * V (sh x) : ℝ) * Complex.I)) drawLaw :=
    Integrable.of_bound (mE.comp sh_mp.measurable).aestronglyMeasurable 1 (ae_of_all _ fun x => nexp _)
  rw [← integral_sub i1 i2]
  have mf : Measurable (fun x => |ff n x - ce n|) := ((ff_meas n).sub_const _).abs
  have bf : ∀ x, |(|ff n x - ce n|)| ≤ ((2*n:ℕ) + (2*n:ℕ) : ℝ) + |ce n| := fun x => by
    rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add_left (ff_abs n x) _)
  have i3 : Integrable (fun x => |ff n (sh x) - ce n|) drawLaw :=
    bi _ (mf.comp sh_mp.measurable) (fun x => bf (sh x))
  have e2 : ∫ x, |ff n (sh x) - ce n| ∂drawLaw = ∫ x, |ff n x - ce n| ∂drawLaw := by
    have := integral_map (μ := drawLaw) sh_mp.measurable.aemeasurable
      (f := fun x => |ff n x - ce n|) mf.aestronglyMeasurable
    rw [sh_mp.map_eq] at this
    exact this.symm
  have b := norm_integral_le_of_norm_le (μ := drawLaw)
    (f := fun x => Complex.exp ((t * XX n x : ℝ) * Complex.I) - Complex.exp ((t/√n * V (sh x) : ℝ) * Complex.I))
    (g := fun x => |t|/√n * (1 + |ff n (sh x) - ce n|)) ((iaddI (integrable_const 1) i3).const_mul _) (by
      filter_upwards [ae_good] with x hx
      refine (exp_lip _ _).trans ?_
      have c := card_shift x hx.1 hx.2 n
      have e : t * XX n x - t/√n * V (sh x) =
          t/√n * ((((configuration x n).card : ℝ) - bx 0 n ⊥ ⊤ (sh x)) + (ff n (sh x) - ce n)) := by
        unfold XX ff; rw [hsc]; field_simp; ring
      rw [e, abs_mul, abs_div, abs_of_pos sn]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_left c _)) (by positivity))
  refine b.trans ?_
  rw [integral_const_mul, iadd (integrable_const 1) i3, e2]
  have h := hN n hn
  have : |t| * (1/√n + ε) = |t|/√n * (1 + ε*√n) := by field_simp
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [integral_const, probReal_univ, one_smul]
  linarith

lemma char_lim (t : ℝ) : Tendsto (fun n : ℕ => ∫ x, Complex.exp ((t * XX n x : ℝ) * Complex.I) ∂drawLaw) atTop
    (nhds ((Real.exp (-(t^2/6)) : ℝ) : ℂ)) := by
  have h1 := (Complex.continuous_ofReal.tendsto _).comp (prod_lim t)
  have h2 : Tendsto (fun n : ℕ => ∫ x, Complex.exp ((t * XX n x : ℝ) * Complex.I) ∂drawLaw -
      ((∏ j ∈ range n, (1 - 2*((j:ℝ)/n)*(1-(j:ℝ)/n)*(1 - Real.cos (t/√n))) : ℝ) : ℂ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η := ε/(2*(|t|+1)) with hη
    have t0 := abs_nonneg t
    have η0 : 0 < η := by positivity
    obtain ⟨N, hN⟩ := char_close t η η0
    obtain ⟨N', hN'⟩ := exists_nat_gt ((1/η)^2)
    refine ⟨N+N'+1, fun n hn => ?_⟩
    rw [dist_zero_right]
    refine (hN n (by omega) (by omega)).trans_lt ?_
    have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have sn : 0 < √(n:ℝ) := Real.sqrt_pos.2 n0
    have l : 1/η ≤ √n := Real.le_sqrt_of_sq_le (hN'.le.trans (by exact_mod_cast (by omega : N' ≤ n)))
    have l2 : 1/√(n:ℝ) ≤ η := by
      rw [div_le_iff₀ η0] at l
      rw [div_le_iff₀ sn]; linarith
    have l3 : η*(2*(|t|+1)) = ε := by rw [hη]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left l2 t0]
  have := h2.add h1
  simpa using this

noncomputable def lim : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 (1/3), inferInstance⟩

lemma lim_nd (x : ℝ) : (lim : Measure ℝ) ≠ Measure.dirac x := by
  intro h
  have hn : NullSingletonClass (ProbabilityTheory.gaussianReal 0 (1/3)) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
  have h1 : (lim : Measure ℝ) {x} = 0 := measure_singleton (μ := ProbabilityTheory.gaussianReal 0 (1/3)) x
  rw [h] at h1
  simp at h1

lemma lim_char (t : ℝ) : charFun (lim : Measure ℝ) t = ((Real.exp (-(t^2/6)) : ℝ) : ℂ) := by
  have : charFun (lim : Measure ℝ) t = _ := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := 1/3) t
  rw [this, Complex.ofReal_exp]
  congr 1; push_cast; ring

theorem limit_law : TendstoInDistribution XX atTop (id : ℝ → ℝ) (fun _ => drawLaw) (lim : Measure ℝ) where
  forall_aemeasurable := XX_aem
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
    rw [lim_char]
    refine (char_lim t).congr fun n => ?_
    rw [charFun_apply_real, integral_map (XX_aem n) (by fun_prop)]
    simp only [Complex.ofReal_mul]

end MoAux

theorem OMA.solution : type_of% @OMA.S_mo_102188.main := by
  exact ⟨MoAux.ce, MoAux.sc, MoAux.lim, MoAux.sc_pos, MoAux.lim_nd, MoAux.limit_law⟩
