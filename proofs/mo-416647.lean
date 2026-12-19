import OMAStatements.S_mo_416647

open Finset
open scoped BigOperators

namespace OMA.S_mo_416647

/-! Uniform averages over finite sets of independent word assignments. -/

private noncomputable def avg {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

private lemma avg_mono {ι : Type} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

private lemma avg_const {ι : Type} [Fintype ι] [Nonempty ι] (c : ℝ) :
    avg (fun _ : ι => c) = c := by
  have h := Fintype.card_ne_zero (α := ι)
  simp [avg, show (Fintype.card ι : ℝ) ≠ 0 by exact_mod_cast h]

private lemma avg_div {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    avg (fun i => f i / c) = avg f / c := by
  simp only [avg, ← sum_div]
  ring

private lemma avg_sum {ι κ : Type} [Fintype ι] (s : Finset κ) (f : ι → κ → ℝ) :
    avg (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, avg (fun i => f i j) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

private lemma avg_add {ι : Type} [Fintype ι] (f g : ι → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

private lemma avg_prod {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (f : ι → κ → ℝ) :
    avg (fun a : ι → κ => ∏ i, f i (a i)) = ∏ i, avg (f i) := by
  classical
  simp only [avg, prod_div_distrib, Fintype.card_pi, Nat.cast_prod]
  rw [Fintype.prod_sum]

private lemma avg_apply {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (i : ι) (f : κ → ℝ) :
    avg (fun a : ι → κ => f (a i)) = avg f := by
  classical
  let g (j : ι) (x : κ) := if j = i then f x else 1
  have hg (a : ι → κ) : (∏ j, g j (a j)) = f (a i) := by
    simp [g]
  have h := avg_prod g
  simp only [hg] at h
  rw [h]
  have h' (j : ι) : avg (g j) = if j = i then avg f else 1 := by
    by_cases hj : j = i <;> simp [g, hj, avg_const]
  simp [h']

private lemma avg_apply₂ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    {i j : ι} (hij : i ≠ j) (f g : κ → ℝ) :
    avg (fun a : ι → κ => f (a i) * g (a j)) = avg f * avg g := by
  classical
  let q (r : ι) (x : κ) := (if r = i then f x else 1) * (if r = j then g x else 1)
  have hq (a : ι → κ) : (∏ r, q r (a r)) = f (a i) * g (a j) := by
    simp only [q, prod_mul_distrib, Fintype.prod_ite_eq']
  have hq' (r : ι) : avg (q r) =
      (if r = i then avg f else 1) * (if r = j then avg g else 1) := by
    by_cases hi : r = i
    · subst r
      simp [q, hij]
    · by_cases hj : r = j
      · subst r
        simp [q, hij.symm]
      · simp [q, hi, hj, avg_const]
  have h := avg_prod q
  simp only [hq, hq'] at h
  simpa only [prod_mul_distrib, Fintype.prod_ite_eq'] using h

private lemma collision {t : ℕ} (ht : 2 ≤ t) {v w : Vertex t} (hvw : v ≠ w) (i : Fin t) :
    avg (fun a : Vertex t → Word t => if a v i = a w i then 1 else 0) =
      1 / (2 * (t : ℝ)) := by
  classical
  letI : Nonempty (Fin (2 * t)) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Word t) := ⟨fun _ => Classical.choice inferInstance⟩
  let f (c : Fin (2 * t)) (x : Fin (2 * t)) : ℝ := if x = c then 1 else 0
  have hf (c : Fin (2 * t)) : avg (fun z : Word t => f c (z i)) = 1 / (2 * (t : ℝ)) := by
    rw [avg_apply (κ := Fin (2 * t)) i]
    simp [avg, f, Nat.cast_mul]
  have he (a : Vertex t → Word t) :
      (if a v i = a w i then (1 : ℝ) else 0) =
      ∑ c, f c (a v i) * f c (a w i) := by
    simp [f, eq_comm]
  simp_rw [he]
  rw [avg_sum]
  calc
    _ = ∑ _ : Fin (2 * t), (1 / (2 * (t : ℝ))) * (1 / (2 * (t : ℝ))) := by
      apply sum_congr rfl
      intro c _
      have h := avg_apply₂ hvw (fun z : Word t => f c (z i)) (fun z : Word t => f c (z i))
      rw [hf c] at h
      exact h
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      have hp : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      field_simp <;> ring

/-- A box with expected occupancy at most one has bounded exponential moment. -/
private lemma box_moment {t : ℕ} (ht : 2 ≤ t) (B : Box t)
    (hB : (wordBox B).card * 2 ^ t ≤ Fintype.card (Word t)) :
    avg (fun a : Vertex t → Word t => (2 : ℝ) ^ (occupied a B).card) ≤ 4 := by
  classical
  letI : Nonempty (Fin (2 * t)) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Word t) := ⟨fun _ => Classical.choice inferInstance⟩
  let f (w : Word t) : ℝ := 1 + if InBox B w then 1 else 0
  have hword : 0 < (Fintype.card (Word t) : ℝ) := by positivity
  have hn : 0 < (2 : ℝ) ^ t := by positivity
  have hf : avg f ≤ 1 + 1 / (2 : ℝ) ^ t := by
    rw [show avg f = _ from avg_add (fun _ => 1) (fun w => if InBox B w then 1 else 0)]
    rw [avg_const]
    apply add_le_add_right
    change (∑ w, (if InBox B w then (1 : ℝ) else 0)) / _ ≤ _
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    change ((wordBox B).card : ℝ) / (Fintype.card (Word t) : ℝ) ≤ 1 / (2 : ℝ)^t
    apply (div_le_div_iff₀ hword hn).2
    rw [one_mul]
    exact_mod_cast hB
  have hfactor (a : Vertex t → Word t) :
      (∏ v, f (a v)) = (2 : ℝ) ^ (occupied a B).card := by
    have h (v : Vertex t) : f (a v) = (2 : ℝ) ^ (if InBox B (a v) then 1 else 0 : ℕ) := by
      by_cases hv : InBox B (a v) <;> norm_num [f, hv]
    simp_rw [h]
    rw [prod_pow_eq_pow_sum, ← sum_filter]
    simp [occupied]
  have hpos : 0 ≤ avg f := by
    unfold avg f
    positivity
  have hpow : avg (fun a : Vertex t → Word t => (2 : ℝ) ^ (occupied a B).card) =
      (avg f) ^ (2 ^ t : ℕ) := by
    simpa [hfactor] using (avg_prod (ι := Vertex t) fun _ => f)
  rw [hpow]
  calc
    _ ≤ (1 + 1 / (2 : ℝ)^t) ^ (2 ^ t : ℕ) := pow_le_pow_left₀ hpos hf _
    _ ≤ Real.exp (1 / (2 : ℝ)^t) ^ (2 ^ t : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (1 / (2 : ℝ)^t)) _
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    _ ≤ 4 := by linarith [Real.exp_one_lt_d9]



private theorem wordBox_card_hole {t : ℕ} (C : Box t) :
    (wordBox C).card = ∏ i, (C i).card := by
  classical
  let e : ↥(wordBox C) ≃ ((i : Fin t) → ↥(C i)) :=
    { toFun := fun w i => ⟨w.val i, (Finset.mem_filter.mp w.property).2 i⟩
      invFun := fun w => ⟨fun i => w i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i => (w i).property⟩⟩
      left_inv := fun w => Subtype.ext (by funext i; rfl)
      right_inv := fun w => by funext i; apply Subtype.ext; rfl }
  simpa [Fintype.card_pi] using Fintype.card_congr e

private theorem one_small_box {t : ℕ} (C D : Box t)
    (h : ∀ i, Disjoint (C i) (D i)) :
    (wordBox C).card * 2 ^ t ≤ Fintype.card (Word t) ∨
      (wordBox D).card * 2 ^ t ≤ Fintype.card (Word t) := by
  classical
  have hprod : (wordBox C).card * (wordBox D).card ≤ t ^ t * t ^ t := by
    rw [wordBox_card_hole, wordBox_card_hole, ← Finset.prod_mul_distrib]
    calc
      (∏ i : Fin t, (C i).card * (D i).card) ≤ ∏ _i : Fin t, t * t := by
        apply Finset.prod_le_prod'
        intro i _
        have hsum : (C i).card + (D i).card ≤ 2 * t := by
          rw [← Finset.card_union_of_disjoint (h i)]
          simpa using Finset.card_le_univ ((C i) ∪ (D i))
        have hs : ((C i).card : ℤ) + (D i).card ≤ 2 * (t : ℤ) := by
          exact_mod_cast hsum
        have hp : ((C i).card : ℤ) * (D i).card ≤ (t : ℤ) * t := by
          have hnon : (0 : ℤ) ≤ (t : ℤ) + (t : ℤ) + (C i).card + (D i).card := by positivity
          nlinarith [mul_nonneg (sub_nonneg.mpr hs) hnon,
            sq_nonneg ((C i).card - ((D i).card : ℤ))]
        exact_mod_cast hp
      _ = t ^ t * t ^ t := by simp [mul_pow]
  have hc : Fintype.card (Word t) = 2 ^ t * t ^ t := by
    simp only [Word, Fintype.card_pi_const, Fintype.card_fin, mul_pow]
  rw [hc]
  by_contra! hn
  have hC : t ^ t < (wordBox C).card := by
    by_contra! hle
    exact (not_le_of_gt hn.1) (by simpa [mul_comm] using Nat.mul_le_mul_left (2 ^ t) hle)
  have hD : t ^ t < (wordBox D).card := by
    by_contra! hle
    exact (not_le_of_gt hn.2) (by simpa [mul_comm] using Nat.mul_le_mul_left (2 ^ t) hle)
  have hpos : 0 < (wordBox C).card := by omega
  have hlt : t ^ t * t ^ t < (wordBox C).card * (wordBox D).card := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right (t ^ t) hC.le)
      (Nat.mul_lt_mul_of_pos_left hD hpos)
  exact (not_lt_of_ge hprod) hlt

private def fiber {t : ℕ} (a : Vertex t → Word t) (A : Finset (Vertex t))
    (i : Fin t) (c : Fin (2 * t)) : Finset (Vertex t) :=
  A.filter (fun v => a v i = c)

private def frequent {t : ℕ} (a : Vertex t → Word t) (A : Finset (Vertex t)) : Box t :=
  fun i => Finset.univ.filter (fun c => A.card ≤ (2 * (2 * t) * t) * (fiber a A i c).card)

private theorem frequent_occupancy {t : ℕ} (ht : 2 ≤ t) (a : Vertex t → Word t)
    (A : Finset (Vertex t)) :
    A.card ≤ 2 * (occupied a (frequent a A)).card := by
  classical
  let badFiber := fun (i : Fin t) (c : Fin (2 * t)) =>
    if c ∈ frequent a A i then ∅ else fiber a A i c
  let badAt := fun i : Fin t => (Finset.univ : Finset (Fin (2 * t))).biUnion (badFiber i)
  let bad := (Finset.univ : Finset (Fin t)).biUnion badAt
  let k := (2 * t) * t
  have hk : 0 < k := by
    dsimp [k]
    exact Nat.mul_pos (by omega) (by omega)
  have hscale (i : Fin t) (c : Fin (2 * t)) :
      (2 * k) * (badFiber i c).card ≤ A.card := by
    by_cases hc : c ∈ frequent a A i
    · simp [badFiber, hc]
    · have hlt : (2 * (2 * t) * t) * (fiber a A i c).card < A.card := by
        simpa [frequent] using hc
      simpa [badFiber, hc, k, mul_assoc] using hlt.le
  have hscaleAt (i : Fin t) : (2 * k) * (badAt i).card ≤ (2 * t) * A.card := by
    calc
      (2 * k) * (badAt i).card ≤
          (2 * k) * ∑ c : Fin (2 * t), (badFiber i c).card :=
        Nat.mul_le_mul_left _ (Finset.card_biUnion_le)
      _ = ∑ c : Fin (2 * t), (2 * k) * (badFiber i c).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _c : Fin (2 * t), A.card := Finset.sum_le_sum fun c _ => hscale i c
      _ = (2 * t) * A.card := by simp
  have hscaleAll : (2 * k) * bad.card ≤ k * A.card := by
    calc
      (2 * k) * bad.card ≤ (2 * k) * ∑ i : Fin t, (badAt i).card :=
        Nat.mul_le_mul_left _ (Finset.card_biUnion_le)
      _ = ∑ i : Fin t, (2 * k) * (badAt i).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _i : Fin t, (2 * t) * A.card := Finset.sum_le_sum fun i _ => hscaleAt i
      _ = k * A.card := by simp [k]; ring
  have hbad : 2 * bad.card ≤ A.card := by
    by_contra! hcontra
    have hlt := Nat.mul_lt_mul_of_pos_left hcontra hk
    apply (not_lt_of_ge hscaleAll)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hlt
  have hcover : A ⊆ bad ∪ occupied a (frequent a A) := by
    intro v hv
    apply Finset.mem_union.mpr
    by_cases hgood : InBox (frequent a A) (a v)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
    · left
      change ¬ (∀ i, a v i ∈ frequent a A i) at hgood
      obtain ⟨i, hi⟩ := not_forall.mp hgood
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ?_⟩
      refine ⟨a v i, Finset.mem_univ _, ?_⟩
      simp [badFiber, hi, fiber, hv]
  have hcard := Finset.card_le_card hcover
  have hunion := Finset.card_union_le bad (occupied a (frequent a A))
  omega

/-- Disjoint sets of frequent letters would put one side inside a small box. -/
theorem hole {t : ℕ} (ht : 2 ≤ t) {a : Vertex t → Word t} (ha : Sparse a)
    (A B : Finset (Vertex t)) (hA : 2 * cutoff t ≤ A.card) (hB : 2 * cutoff t ≤ B.card) :
    ∃ (U V : Finset (Vertex t)), U ⊆ A ∧ V ⊆ B ∧
      A.card ≤ (2 * (2 * t) * t) * U.card ∧ B.card ≤ (2 * (2 * t) * t) * V.card ∧
      ∀ u ∈ U, ∀ v ∈ V, ¬ adj a u v := by
  classical
  by_contra hh
  push Not at hh
  have hd (i : Fin t) : Disjoint (frequent a A i) (frequent a B i) := by
    apply Finset.disjoint_left.mpr
    intro c hcA hcB
    have hlargeA : A.card ≤ (2 * (2 * t) * t) * (fiber a A i c).card :=
      (Finset.mem_filter.mp hcA).2
    have hlargeB : B.card ≤ (2 * (2 * t) * t) * (fiber a B i c).card :=
      (Finset.mem_filter.mp hcB).2
    obtain ⟨u, hu, v, hv, hadj⟩ :=
      hh (fiber a A i c) (fiber a B i c) (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hlargeA hlargeB
    exact hadj i ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hoA := frequent_occupancy ht a A
  have hoB := frequent_occupancy ht a B
  rcases one_small_box (frequent a A) (frequent a B) hd with hsmall | hsmall
  · have hs := ha (frequent a A) hsmall
    omega
  · have hs := ha (frequent a B) hsmall
    omega



open Filter

private lemma eventually_quadratic_lt_rpow (a b s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∀ᶠ t : ℕ in atTop, a * (t : ℝ) ^ 2 < b * ((2 : ℝ) ^ t) ^ s := by
  have hbase : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
  have hratio : ∀ᶠ t : ℕ in atTop, (t : ℝ) ^ 2 / ((2 : ℝ) ^ s) ^ t < b / a :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 hbase).eventually
      (gt_mem_nhds (div_pos hb ha))
  filter_upwards [hratio] with t ht
  have hdenom : 0 < ((2 : ℝ) ^ s) ^ t :=
    pow_pos (zero_lt_one.trans hbase) _
  rw [← Real.rpow_pow_comm (show 0 ≤ (2 : ℝ) by norm_num) s t]
  calc
    a * (t : ℝ) ^ 2 < a * (b / a * ((2 : ℝ) ^ s) ^ t) :=
      mul_lt_mul_of_pos_left ((div_lt_iff₀ hdenom).mp ht) ha
    _ = b * ((2 : ℝ) ^ s) ^ t := by field_simp [ha.ne']

lemma growth (p0 d α ε γ C : ℝ) (hp0 : 0 < p0) (hd : 0 < d)
    (hα : 0 < α) (hε : 0 < ε) (hγ : 0 < γ) (hC : 0 < C) (n₀ : ℕ) :
    ∃ t : ℕ, 2 ≤ t ∧ n₀ ≤ 2 ^ t ∧
      (2 * (4 * (t : ℝ) ^ 2 + 6) ≤ d * (2 : ℝ) ^ t) ∧
      (2 * (4 * (t : ℝ) ^ 2 + 6) ≤ ((2 : ℝ) ^ t) ^ α) ∧
      ((4 * (t : ℝ) ^ 2) * (C * ((2 : ℝ) ^ t) ^ (1 - ε)) <
        p0 * (d * (2 : ℝ) ^ t)) ∧
      ((4 * (t : ℝ) ^ 2) * C < p0 * ((2 : ℝ) ^ t) ^ (α * γ)) := by
  have hdGrowth := eventually_quadratic_lt_rpow 20 d 1 (by norm_num) hd (by norm_num)
  have hαGrowth := eventually_quadratic_lt_rpow 20 1 α (by norm_num) zero_lt_one hα
  have hεGrowth := eventually_quadratic_lt_rpow (4 * C) (p0 * d) ε
    (mul_pos (by norm_num) hC) (mul_pos hp0 hd) hε
  have hγGrowth := eventually_quadratic_lt_rpow (4 * C) p0 (α * γ)
    (mul_pos (by norm_num) hC) hp0 (mul_pos hα hγ)
  obtain ⟨t, ht, hn, hd', hα', hε', hγ'⟩ :=
    ((eventually_ge_atTop (2 : ℕ)).and
      ((eventually_ge_atTop n₀).and
        (hdGrowth.and (hαGrowth.and (hεGrowth.and hγGrowth))))).exists
  have htReal : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have htSq : 1 ≤ (t : ℝ) ^ 2 := by nlinarith [sq_nonneg ((t : ℝ) - 1)]
  have hquad : 2 * (4 * (t : ℝ) ^ 2 + 6) ≤ 20 * (t : ℝ) ^ 2 := by linarith
  have hε'' : (4 * (t : ℝ) ^ 2) * C < (p0 * d) * ((2 : ℝ) ^ t) ^ ε := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hε'
  refine ⟨t, ht, hn.trans (Nat.lt_pow_self (show 1 < (2 : ℕ) by decide)).le,
    hquad.trans ?_, hquad.trans ?_, ?_, ?_⟩
  · simpa only [Real.rpow_one] using hd'.le
  · simpa only [one_mul] using hα'.le
  · have hX : 0 < (2 : ℝ) ^ t := pow_pos (by norm_num) _
    have hratio : 0 < ((2 : ℝ) ^ t) ^ ε := Real.rpow_pos_of_pos hX _
    rw [Real.rpow_sub hX, Real.rpow_one]
    calc
      (4 * (t : ℝ) ^ 2) * (C * ((2 : ℝ) ^ t / ((2 : ℝ) ^ t) ^ ε)) =
          ((4 * (t : ℝ) ^ 2) * C / ((2 : ℝ) ^ t) ^ ε) * (2 : ℝ) ^ t := by ring
      _ < (p0 * d) * (2 : ℝ) ^ t :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hratio).mpr hε'') hX
      _ = p0 * (d * (2 : ℝ) ^ t) := mul_assoc _ _ _
  · simpa only [mul_assoc, mul_left_comm, mul_comm] using hγ'


/-- Averaging the sum of the edge deficit and the box penalty gives one labeling
with many edges and small occupancy in every small box. -/
private lemma dense_sparse {t : ℕ} (ht : 2 ≤ t) :
    ∃ a : Vertex t → Word t, Dense a ∧ Sparse a := by
  classical
  letI : Nonempty (Fin (2 * t)) := ⟨⟨0, by omega⟩⟩
  letI : Nonempty (Word t) := ⟨fun _ => Classical.choice inferInstance⟩
  let n := (2 : ℝ)^t
  have hn4 : 4 ≤ n := by
    have h : (2 : ℝ)^2 ≤ (2 : ℝ)^t := pow_le_pow_right₀ (by norm_num) ht
    norm_num [n] at h ⊢
    exact h
  have hn : 0 < n := by linarith
  let boxes : Finset (Box t) := univ.filter fun B => (wordBox B).card * 2^t ≤ Fintype.card (Word t)
  let penalty (a : Vertex t → Word t) := (∑ B ∈ boxes, (2 : ℝ) ^ (occupied a B).card) /
    (2 : ℝ) ^ cutoff t
  let loss (a : Vertex t → Word t) (v w : Vertex t) : ℝ :=
    if v = w then 1 else ∑ i : Fin t, if a v i = a w i then 1 else 0
  let bad (a : Vertex t → Word t) := (∑ v, ∑ w, loss a v w) / n^2
  have hpen : avg penalty ≤ 1/16 := by
    dsimp only [penalty]
    rw [avg_div, avg_sum]
    have hc : boxes.card ≤ 2 ^ (2 * t ^ 2) := by
      refine (card_le_univ boxes).trans_eq ?_
      simp only [Box, Fintype.card_pi_const, Fintype.card_finset, Fintype.card_fin]
      rw [← pow_mul]
      congr 1
      ring
    have hb : (∑ B ∈ boxes, avg (fun a => (2 : ℝ) ^ (occupied a B).card)) ≤
        (4 : ℝ) * (2 : ℝ) ^ (2 * t ^ 2) := by
      calc
        _ ≤ ∑ _B ∈ boxes, (4 : ℝ) := sum_le_sum (fun B hB => box_moment ht B (mem_filter.mp hB).2)
        _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul]
          have hcast : (boxes.card : ℝ) ≤ (2 : ℝ) ^ (2 * t^2) := by exact_mod_cast hc
          linarith
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ (4 : ℝ) * (2 : ℝ) ^ (2 * t ^ 2) := hb
      _ ≤ 1 / 16 * (2 : ℝ) ^ cutoff t := by
        change (4 : ℝ) * (2 : ℝ) ^ (2 * t^2) ≤ 1/16 * 2^(4*t^2+6)
        rw [pow_add]
        norm_num
        have hh : (2 : ℝ)^(2*t^2) ≤ (2 : ℝ)^(4*t^2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
  have hloss (v w : Vertex t) :
      avg (fun a => loss a v w) ≤ (if v = w then (1 : ℝ) else 0) + 1/2 := by
    by_cases heq : v = w
    · simp [loss, heq, avg_const]
    · simp only [loss, if_neg heq]
      rw [avg_sum]
      simp_rw [collision ht heq]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
      have htreal : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      field_simp <;> norm_num
  have hbad : avg bad ≤ 3/4 := by
    dsimp only [bad]
    rw [avg_div, avg_sum]
    simp_rw [avg_sum]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ ∑ v : Vertex t, ∑ w : Vertex t, ((if v = w then (1 : ℝ) else 0) + 1/2) :=
        sum_le_sum (fun v _ => sum_le_sum fun w _ => hloss v w)
      _ = n * (1 + n / 2) := by simp [sum_add_distrib, n, nsmul_eq_mul]; ring
      _ ≤ 3/4 * n^2 := by nlinarith [mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ n - 4 by linarith)]
  have htavg : avg (fun a => bad a + penalty a) ≤ (13 : ℝ) / 16 := by
    rw [avg_add]
    linarith
  obtain ⟨a, ha⟩ : ∃ a, bad a + penalty a < (7 : ℝ) / 8 := by
    by_contra! h
    have hle := avg_mono h
    rw [avg_const] at hle
    linarith
  have hb0 : 0 ≤ bad a := by
    apply div_nonneg _ (by positivity)
    exact sum_nonneg fun v _ => sum_nonneg fun w _ => by unfold loss; positivity
  have hp0 : 0 ≤ penalty a := by unfold penalty; positivity
  have hlower (v w : Vertex t) : (if adj a v w then (0 : ℝ) else 1) ≤ loss a v w := by
    by_cases heq : v = w
    · simp only [loss, if_pos heq]
      split <;> norm_num
    · simp only [loss, if_neg heq]
      by_cases hadj : adj a v w
      · simp [hadj]
      · have hg := hadj
        simp only [adj, not_forall, not_not] at hg
        obtain ⟨i, hi⟩ := hg
        simpa [hadj, hi] using
          (single_le_sum (f := fun i => if a v i = a w i then (1 : ℝ) else 0)
            (fun j _ => by positivity) (mem_univ i))
  refine ⟨a, ?_, ?_⟩
  · have he : (edges (adj a) univ univ : ℝ) =
        ∑ v : Vertex t, ∑ w : Vertex t, if adj a v w then 1 else 0 := by
      rw [← Fintype.sum_prod_type (fun vw : Vertex t × Vertex t =>
        if adj a vw.1 vw.2 then (1 : ℝ) else 0)]
      simp [edges]
    have htotal : (edges (adj a) univ univ : ℝ) +
          (∑ v : Vertex t, ∑ w : Vertex t, if adj a v w then (0 : ℝ) else 1) = n^2 := by
      rw [he, ← sum_add_distrib]
      simp_rw [← sum_add_distrib]
      have h (v w : Vertex t) :
          (if adj a v w then (1 : ℝ) else 0) + (if adj a v w then (0 : ℝ) else 1) = 1 := by
        split <;> simp
      simp [h, n, nsmul_eq_mul, pow_two]
    have hsum := sum_le_sum (fun v (_ : v ∈ (univ : Finset (Vertex t))) =>
      sum_le_sum fun w (_ : w ∈ (univ : Finset (Vertex t))) => hlower v w)
    have hlt : bad a < (7 : ℝ)/8 := by linarith
    change (∑ v, ∑ w, loss a v w) / n^2 < _ at hlt
    have hlt' := (div_lt_iff₀ (by positivity : 0 < n^2)).mp hlt
    apply le_of_lt
    have hw : n^2 < (8 : ℝ) * edges (adj a) univ univ := by linarith
    exact_mod_cast (show ((2 : ℝ)^t)^2 < (8 : ℝ) * edges (adj a) univ univ from hw)
  · intro B hB
    have hmem : B ∈ boxes := mem_filter.mpr ⟨mem_univ _, hB⟩
    by_contra! hbig
    have hsum : (2 : ℝ) ^ cutoff t ≤ ∑ C ∈ boxes, (2 : ℝ) ^ (occupied a C).card :=
      (pow_le_pow_right₀ (by norm_num) hbig).trans
        (single_le_sum (f := fun C => (2 : ℝ) ^ (occupied a C).card) (fun _ _ => by positivity) hmem)
    have hge : 1 ≤ penalty a := (le_div_iff₀ (by positivity)).2 (by simpa using hsum)
    linarith

/-- The empty rectangle persists in every subgraph obtained by deleting edges. -/
private lemma jumbled_lower {t : ℕ} (ht : 2 ≤ t) {a : Vertex t → Word t} (ha : Sparse a)
    {E : Vertex t → Vertex t → Prop} (hE : ∀ v w, E v w → adj a v w)
    {A B : Finset (Vertex t)} (hbal : A.card = B.card) (hsize : 2*cutoff t ≤ A.card)
    {p β : ℝ} (hp : 0 < p) (hj : Jumbled E A B p β) :
    p * (A.card : ℝ) ≤ (4 * (t : ℝ)^2) * β := by
  classical
  obtain ⟨U, V, hU, hV, hUc, hVc, hhole⟩ := hole ht ha A B hsize (hbal ▸ hsize)
  have hzero : edges E U V = 0 := by
    unfold edges
    rw [card_eq_zero, filter_eq_empty_iff]
    intro vw hvw hev
    have hs := mem_product.mp hvw
    exact hhole vw.1 hs.1 vw.2 hs.2 (hE _ _ hev)
  let k := (4 : ℝ)*(t : ℝ)^2
  have hk : 0 < k := by
    have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    positivity
  have hm : 0 < (A.card : ℝ) := by
    have hs : 0 < A.card := by unfold cutoff at hsize; omega
    exact_mod_cast hs
  have hUR : (A.card : ℝ) ≤ k * U.card := by
    have h : (A.card : ℝ) ≤ (2*(2*(t : ℝ))*t)*U.card := by exact_mod_cast hUc
    convert h using 1 <;> dsimp [k] <;> ring
  have hVR : (A.card : ℝ) ≤ k * V.card := by
    rw [hbal]
    have h : (B.card : ℝ) ≤ (2*(2*(t : ℝ))*t)*V.card := by exact_mod_cast hVc
    convert h using 1 <;> dsimp [k] <;> ring
  let z := (U.card : ℝ) * V.card
  have hlU := (div_le_iff₀ hk).2 (by simpa [mul_comm] using hUR)
  have hlV := (div_le_iff₀ hk).2 (by simpa [mul_comm] using hVR)
  have hz : (A.card : ℝ) / k ≤ Real.sqrt z := by
    rw [Real.le_sqrt (by positivity) (by dsimp [z]; positivity)]
    simpa [sq, z] using mul_le_mul hlU hlV (by positivity) (by positivity : 0 ≤ (U.card : ℝ))
  have hsq : 0 < Real.sqrt z := (div_pos hm hk).trans_le hz
  have hj' := hj U hU V hV
  rw [hzero] at hj'
  have hneg : 0 ≤ p * (U.card : ℝ) * V.card := by positivity
  simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hneg] at hj'
  have hpsq : p * Real.sqrt z ≤ β := by
    apply (le_of_mul_le_mul_right _ hsq)
    rw [mul_assoc, Real.mul_self_sqrt (by dsimp [z]; positivity)]
    simpa [z, mul_assoc] using hj'
  have hb := mul_le_mul_of_nonneg_left hz hp.le
  have hh := (div_le_iff₀ hk).1 (show p * (A.card : ℝ) / k ≤ β by
    rw [mul_div_assoc]
    exact hb.trans hpsq)
  simpa [k, mul_comm] using hh

end OMA.S_mo_416647

theorem OMA.solution : type_of% @OMA.S_mo_416647.main := by
  open OMA.S_mo_416647 in
  intro p₀ d α ε γ C hp hd hα hε hγ hC n₀
  obtain ⟨t, ht, hn, hlin, hpoly, hlinβ, hpolyβ⟩ := growth p₀ d α ε γ C hp hd hα hε hγ hC n₀
  obtain ⟨a, hdense, hsparse⟩ := dense_sparse ht
  have hk : 0 < (4 : ℝ)*(t : ℝ)^2 := by
    have hh : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    positivity
  refine ⟨t, a, ht, hn, hdense, ?_, ?_⟩
  · intro E A B p β hE _ hbal hp' hsize hj
    have hnat : 2*cutoff t ≤ A.card := by
      have h := hlin.trans hsize
      unfold cutoff
      exact_mod_cast h
    have hlow := jumbled_lower ht hsparse hE hbal hnat (hp.trans_le hp') hj
    apply lt_of_mul_lt_mul_left _ hk.le
    calc
      _ < p₀ * (d * (2 : ℝ)^t) := hlinβ
      _ ≤ p * (A.card : ℝ) := mul_le_mul hp' hsize (by positivity) (hp.trans_le hp').le
      _ ≤ _ := hlow
  · intro E A B p β hE _ hbal hp' hsize hj
    have hnat : 2*cutoff t ≤ A.card := by
      have h := hpoly.trans hsize
      unfold cutoff
      exact_mod_cast h
    have hlow := jumbled_lower ht hsparse hE hbal hnat (hp.trans_le hp') hj
    have hn' : 0 < ((2 : ℝ)^t)^α := by positivity
    have hm := hn'.trans_le hsize
    have hpow := Real.rpow_le_rpow hn'.le hsize hγ.le
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hg : (4*(t : ℝ)^2)*C < p * (A.card : ℝ)^γ :=
      hpolyβ.trans_le (mul_le_mul hp' hpow (by positivity) (hp.trans_le hp').le)
    apply lt_of_mul_lt_mul_left _ hk.le
    rw [Real.rpow_sub hm, Real.rpow_one]
    calc
      _ = (((4*(t : ℝ)^2)*C) / (A.card : ℝ)^γ) * A.card := by ring
      _ < p * (A.card : ℝ) := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).2 hg) hm
      _ ≤ _ := hlow
