import OMAStatements.S_mo_394854

namespace Mo394854Proof

open MeasureTheory Filter Finset Matrix
open scoped Topology BigOperators
open OMA.S_mo_394854 OMA.S_mo_394854.CharacterCode

/-! ### Part 1: Asymptotics of `codeCount v D` via box congruences and Burnside's lemma -/

private def bddSumSet (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => range (N + 1)).filter fun f => ∑ i, f i ≤ N

private lemma mem_bddSumSet {k N : ℕ} {f : Fin k → ℕ} :
    f ∈ bddSumSet k N ↔ ∑ i, f i ≤ N := by
  simp only [bddSumSet, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff,
    and_iff_right_iff_imp]
  exact fun h i => (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h

private lemma card_bddSumSet : ∀ k N : ℕ, (bddSumSet k N).card = (N + k).choose k
  | 0, N => by
      simp [bddSumSet, Nat.choose_zero_right]
  | k + 1, 0 => by
      have h : bddSumSet (k + 1) 0 = {0} := by
        ext f
        simp [mem_bddSumSet, funext_iff]
      simp [h]
  | k + 1, N + 1 => by
      have hpart : bddSumSet (k + 1) (N + 1) =
          (bddSumSet (k + 1) N) ∪
            ((bddSumSet (k + 1) (N + 1)).filter fun f => ∑ i, f i = N + 1) := by
        ext f
        simp only [mem_union, mem_filter, mem_bddSumSet]
        omega
      have hdisj : Disjoint (bddSumSet (k + 1) N)
          ((bddSumSet (k + 1) (N + 1)).filter fun f => ∑ i, f i = N + 1) := by
        refine disjoint_left.mpr fun f h1 h2 => ?_
        rw [mem_bddSumSet] at h1
        rw [mem_filter] at h2
        omega
      have heq : ((bddSumSet (k + 1) (N + 1)).filter fun f => ∑ i, f i = N + 1).card =
          (bddSumSet k (N + 1)).card := by
        refine Finset.card_bij (fun f _ (i : Fin k) => f i.succ) ?_ ?_ ?_
        · intro f hf
          rw [mem_filter, mem_bddSumSet] at hf
          rw [mem_bddSumSet]
          have := hf.2; rw [Fin.sum_univ_succ] at this; omega
        · intro f₁ hf₁ f₂ hf₂ h
          rw [mem_filter] at hf₁ hf₂
          have hs : ∑ i : Fin k, f₁ i.succ = ∑ i : Fin k, f₂ i.succ :=
            sum_congr rfl fun i _ => congrFun h i
          ext i
          refine Fin.cases ?_ (fun j => congrFun h j) i
          have e1 := hf₁.2; have e2 := hf₂.2
          rw [Fin.sum_univ_succ] at e1 e2; omega
        · intro g hg
          rw [mem_bddSumSet] at hg
          refine ⟨Fin.cons (N + 1 - ∑ i, g i) g, ?_, funext fun _ => rfl⟩
          rw [mem_filter, mem_bddSumSet]
          have : ∑ i : Fin (k + 1), Fin.cons (N + 1 - ∑ j, g j) g i = N + 1 := by
            rw [Fin.sum_univ_succ]; simp; omega
          exact ⟨this.le, this⟩
      rw [hpart, card_union_of_disjoint hdisj, heq, card_bddSumSet (k + 1) N,
        card_bddSumSet k (N + 1), show N + 1 + (k + 1) = (N + k + 1) + 1 by ring,
        Nat.choose_succ_succ]
      have e1 : N + k + 1 = N + (k + 1) := by omega
      have e2 : N + 1 + k = N + k + 1 := by omega
      rw [e2, e1, add_comm]

private lemma tendsto_choose_div (k : ℕ) :
    Tendsto (fun N : ℕ => ((N + k).choose k : ℝ) / ((N : ℝ) + 1) ^ k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have hprod : Tendsto (fun N : ℕ => ∏ j ∈ range k, (((N : ℝ) + k - j) / ((N : ℝ) + 1)))
      atTop (𝓝 (∏ _j ∈ range k, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun j _ => ?_
    have h1 : Tendsto (fun N : ℕ => 1 + ((k : ℝ) - j - 1) / ((N : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    refine h1.congr fun N => ?_
    have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hN]; ring
  simp only [prod_const_one] at hprod
  have hdiv := hprod.div_const (k.factorial : ℝ)
  refine hdiv.congr' (eventually_atTop.mpr ⟨k, fun N _ => ?_⟩)
  have hdf := Nat.descFactorial_eq_factorial_mul_choose (N + k) k
  have hpr : ((N + k).descFactorial k : ℝ) = ∏ j ∈ range k, ((N : ℝ) + k - j) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    have hjl : j < k := mem_range.mp hj
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [prod_div_distrib, prod_const, card_range, ← hpr,
    show ((N + k).descFactorial k : ℝ) = (k.factorial : ℝ) * ((N + k).choose k : ℝ) by
      exact_mod_cast hdf]
  field_simp [hfk]

private def toL {q : ℕ} (t : Law q) (x : Fin q) : Label t := x

private lemma label_zero_eq {q : ℕ} (t : Law q) :
    (0 : Label t) = toL t (tableZero t) := rfl

private lemma weight_eq_sum_label {q : ℕ} (t : Law q) (m : Fin q → ℕ) :
    toL t (weight t m) = ∑ x : Fin q, m x • toL t x := rfl

private lemma v_nsmul_label {v : ℕ} (t : Law v) (x : Label t) : v • x = 0 := by
  obtain ⟨k, hk⟩ : addOrderOf x ∣ Fintype.card (Label t) := addOrderOf_dvd_card
  have hv : v = addOrderOf x * k := (Fintype.card_fin v).symm.trans hk
  calc v • x = (addOrderOf x * k) • x := congrArg (· • x) hv
    _ = k • (addOrderOf x • x) := by rw [mul_nsmul]
    _ = 0 := by rw [addOrderOf_nsmul_eq_zero, smul_zero]

private lemma card_mod_zero_sum {v : ℕ} (hv : 2 ≤ v) (t : Law v) :
    Nat.card {r : (univ.erase (tableZero t) : Finset (Fin v)) → Fin v //
      ∑ x, (r x).1 • toL t x.1 = 0} = v ^ (v - 2) := by
  classical
  let S : Finset (Fin v) := univ.erase (tableZero t)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hv0 : 0 < v := by omega
  let ev : (S → Fin v) → Label t := fun r => ∑ x : S, (r x).1 • toL t x.1
  let R : Label t → Finset (S → Fin v) := fun g => univ.filter fun r => ev r = g
  have hshift : ∀ (x₀ : S) (g : Label t), (R g).card = (R (g + toL t x₀.1)).card := by
    intro x₀ g
    let step : Fin v → Fin v := fun a => ⟨(a.1 + 1) % v, Nat.mod_lt _ hv0⟩
    let unstep : Fin v → Fin v := fun a => ⟨(a.1 + (v - 1)) % v, Nat.mod_lt _ hv0⟩
    have hstep_smul : ∀ (a : Fin v) (y : Label t), (step a).1 • y = a.1 • y + y := by
      intro a y
      by_cases ha : a.1 + 1 < v
      · simp [step, Nat.mod_eq_of_lt ha, succ_nsmul]
      · have he : a.1 + 1 = v := by omega
        simp only [step, he, Nat.mod_self, zero_nsmul]
        rw [← succ_nsmul, he, v_nsmul_label]
    refine Finset.card_bij (fun r _ => Function.update r x₀ (step (r x₀))) ?_ ?_ ?_
    · intro r hr
      simp only [R, mem_filter, mem_univ, true_and, ev] at hr ⊢
      rw [← Finset.add_sum_erase _ _ (mem_univ x₀)]
      conv_rhs => rw [← hr, ← Finset.add_sum_erase _ _ (mem_univ x₀)]
      simp only [Function.update_self, hstep_smul]
      have hs : ∑ x ∈ univ.erase x₀, (Function.update r x₀ (step (r x₀)) x).1 • toL t x.1 =
          ∑ x ∈ univ.erase x₀, (r x).1 • toL t x.1 :=
        sum_congr rfl fun x hx => by
          rw [Function.update_of_ne (ne_of_mem_erase hx)]
      rw [hs]; abel
    · intro r₁ _ r₂ _ h
      ext x
      by_cases hx : x = x₀
      · subst hx
        have hx0 := congrArg (fun a : Fin v => (a.1 + (v - 1)) % v) (congrFun h x)
        simp only [Function.update_self, step] at hx0
        have e1 : (((r₁ x).1 + 1) % v + (v - 1)) % v = (r₁ x).1 := by
          rw [Nat.mod_add_mod, show (r₁ x).1 + 1 + (v - 1) = (r₁ x).1 + v by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (r₁ x).2]
        have e2 : (((r₂ x).1 + 1) % v + (v - 1)) % v = (r₂ x).1 := by
          rw [Nat.mod_add_mod, show (r₂ x).1 + 1 + (v - 1) = (r₂ x).1 + v by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (r₂ x).2]
        have hx0' : (((r₁ x).1 + 1) % v + (v - 1)) % v = (((r₂ x).1 + 1) % v + (v - 1)) % v := hx0
        exact congrArg Fin.val (Fin.ext (e1.symm.trans (hx0'.trans e2)))
      · have hx' : x ≠ x₀ := hx
        have h1 := congrFun h x
        simp only [Function.update, dif_neg hx'] at h1; exact congrArg Fin.val h1
    · intro r hr
      let r' := Function.update r x₀ (unstep (r x₀))
      have hsu : step (unstep (r x₀)) = r x₀ := by
        apply Fin.ext
        simp only [step, unstep, Nat.mod_add_mod,
          show (r x₀).1 + (v - 1) + 1 = (r x₀).1 + v by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (r x₀).2]
      have hupd : Function.update r' x₀ (step (r' x₀)) = r := by
        ext x
        by_cases hx : x = x₀
        · subst hx; simp [r', hsu]
        · simp [r', Function.update_of_ne hx]
      refine ⟨r', ?_, hupd⟩
      simp only [R, mem_filter, mem_univ, true_and] at hr ⊢
      have hev : ev (Function.update r' x₀ (step (r' x₀))) = ev r' + toL t x₀.1 := by
        simp only [ev]
        rw [← Finset.add_sum_erase _ _ (mem_univ x₀)]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (mem_univ x₀)]
        simp only [Function.update_self, hstep_smul]
        have hs : ∑ x ∈ univ.erase x₀,
            (Function.update r' x₀ (step (r' x₀)) x).1 • toL t x.1 =
            ∑ x ∈ univ.erase x₀, (r' x).1 • toL t x.1 :=
          sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
        rw [hs]; abel
      rw [hupd, hr] at hev
      exact add_right_cancel hev.symm
  have hconst : ∀ g : Label t, (R g).card = (R 0).card := by
    intro g
    by_cases hg : (g : Fin v) = tableZero t
    · have : g = (0 : Label t) := hg
      rw [this]
    · let gf : Fin v := g
      have hx : gf ∈ S := Finset.mem_erase.mpr ⟨hg, mem_univ gf⟩
      have hs := (hshift ⟨gf, hx⟩ 0).symm
      rw [zero_add] at hs; exact hs
  have htot : ∑ g : Label t, (R g).card = Fintype.card (S → Fin v) := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (S → Fin v)))
      (t := (univ : Finset (Label t))) (f := ev) (fun _ _ => mem_univ _)
    simpa [R] using this.symm
  have hSc : Fintype.card S = v - 1 := by
    simp [S, card_erase_of_mem (mem_univ _)]
  simp only [hconst, sum_const, card_univ, show Fintype.card (Label t) = v from Fintype.card_fin v,
    smul_eq_mul, Fintype.card_fun, Fintype.card_fin, hSc] at htot
  have hpow : v ^ (v - 1) = v * v ^ (v - 2) := by
    rw [← pow_succ', show v - 2 + 1 = v - 1 by omega]
  rw [hpow] at htot
  exact Nat.eq_of_mul_eq_mul_left hv0 htot

private lemma zeroHist_weight_iff {v : ℕ} (t : Law v) (m : Fin v → ℕ) :
    let S : Finset (Fin v) := univ.erase (tableZero t)
    weight t m = tableZero t ↔ ∑ x : S, (m x.1 % v) • toL t x.1 = 0 := by
  intro S
  change toL t (weight t m) = (0 : Label t) ↔ _
  rw [weight_eq_sum_label, ← add_sum_erase _ _ (mem_univ (tableZero t)),
    show toL t (tableZero t) = 0 from rfl, smul_zero, zero_add]
  have hS : ∑ x ∈ univ.erase (tableZero t), m x • toL t x = ∑ x : S, m x.1 • toL t x.1 :=
    (sum_attach S fun x => m x • toL t x).symm
  rw [hS]
  have hmod : ∀ x : S, m x.1 • toL t x.1 = (m x.1 % v) • toL t x.1 := fun x => by
    conv_lhs => rw [← Nat.div_add_mod (m x.1) v]
    rw [add_nsmul, mul_nsmul, v_nsmul_label, smul_zero, zero_add]
  simp_rw [hmod]

private lemma tendsto_zeroHist_div {v : ℕ} (hv : 2 ≤ v) (t : Law v) :
    Tendsto (fun D : ℕ => (Nat.card (ZeroHist t D) : ℝ) / (D : ℝ) ^ (v - 1))
      atTop (𝓝 (1 / (v.factorial : ℝ))) := by
  classical
  have hv0 : 0 < v := by omega
  let S : Finset (Fin v) := univ.erase (tableZero t)
  have hSc : Fintype.card S = v - 1 := by simp [S, card_erase_of_mem (mem_univ _)]
  let eS : Fin (v - 1) ≃ S := (Fintype.equivFinOfCardEq hSc).symm
  let R0 : Finset (S → Fin v) :=
    univ.filter fun r : S → Fin v => ∑ x : S, (r x).1 • toL t x.1 = 0
  have hR0 : R0.card = v ^ (v - 2) := by
    have h := card_mod_zero_sum hv t
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    convert h using 2
  have hupper : ∀ D : ℕ,
      Nat.card (ZeroHist t D) ≤ v ^ (v - 2) * (D / v + (v - 1)).choose (v - 1) := by
    intro D
    let _ : Fintype (ZeroHist t D) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← hR0, ← card_bddSumSet (v - 1) (D / v), mul_comm,
      ← card_product]
    let phi : ZeroHist t D → (Fin (v - 1) → ℕ) × (S → Fin v) :=
      fun m => (fun i => m.1 (eS i).1 / v, fun x => ⟨m.1 x.1 % v, Nat.mod_lt _ hv0⟩)
    have hmem : ∀ m : ZeroHist t D, phi m ∈ bddSumSet (v - 1) (D / v) ×ˢ R0 := by
      intro m
      refine mem_product.mpr ⟨mem_bddSumSet.mpr ?_, ?_⟩
      · have hle : v * ∑ i : Fin (v - 1), m.1 (eS i).1 / v ≤ D := by
          rw [mul_sum]
          calc ∑ i : Fin (v - 1), v * (m.1 (eS i).1 / v)
              ≤ ∑ i : Fin (v - 1), m.1 (eS i).1 :=
                sum_le_sum fun i _ => Nat.mul_div_le _ _
            _ = ∑ x : S, m.1 x.1 := Equiv.sum_comp eS (fun x : S => m.1 x.1)
            _ = ∑ x ∈ S, m.1 x := sum_attach S m.1
            _ ≤ ∑ x : Fin v, m.1 x := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ = D := m.2.1
        exact (Nat.le_div_iff_mul_le hv0).mpr (by rwa [mul_comm])
      · simp only [R0, mem_filter, mem_univ, true_and, phi]
        exact (zeroHist_weight_iff t m.1).mp m.2.2
    have hinj : Function.Injective phi := by
      intro m₁ m₂ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have hS_eq : ∀ x : S, m₁.1 x.1 = m₂.1 x.1 := fun x => by
        have hq : m₁.1 x.1 / v = m₂.1 x.1 / v := by
          have := congrFun h1 (eS.symm x); dsimp only [phi] at this; rwa [eS.apply_symm_apply] at this
        have hr : m₁.1 x.1 % v = m₂.1 x.1 % v :=
          congrArg Fin.val (congrFun h2 x)
        rw [← Nat.div_add_mod (m₁.1 x.1) v, ← Nat.div_add_mod (m₂.1 x.1) v, hq, hr]
      apply Subtype.ext; ext x
      by_cases hx : x = tableZero t
      · subst hx
        have s1 := m₁.2.1; have s2 := m₂.2.1
        have s1' := (add_sum_erase univ m₁.1 (mem_univ (tableZero t))).trans s1
        have s2' := (add_sum_erase univ m₂.1 (mem_univ (tableZero t))).trans s2
        have hss : ∑ y ∈ univ.erase (tableZero t), m₁.1 y =
            ∑ y ∈ univ.erase (tableZero t), m₂.1 y := by
          change ∑ y ∈ S, m₁.1 y = ∑ y ∈ S, m₂.1 y
          rw [← sum_attach S, ← sum_attach S]
          exact sum_congr rfl fun y _ => hS_eq y
        omega
      · exact hS_eq ⟨x, mem_erase.mpr ⟨hx, mem_univ x⟩⟩
    exact (Finset.card_image_of_injective univ hinj).symm.trans_le
      (card_le_card fun _ hy => by rcases mem_image.mp hy with ⟨m, _, rfl⟩; exact hmem m)
  have hlower : ∀ D : ℕ, v ^ 2 ≤ D →
      v ^ (v - 2) * ((D - v ^ 2) / v + (v - 1)).choose (v - 1) ≤ Nat.card (ZeroHist t D) := by
    intro D hD
    let _ : Fintype (ZeroHist t D) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← hR0, ← card_bddSumSet (v - 1) ((D - v ^ 2) / v), mul_comm,
      ← card_product]
    let psi : {p // p ∈ bddSumSet (v - 1) ((D - v ^ 2) / v) ×ˢ R0} → ZeroHist t D := fun p =>
      let f : Fin v → ℕ := fun x =>
        if hx : x ∈ S then v * p.1.1 (eS.symm ⟨x, hx⟩) + (p.1.2 ⟨x, hx⟩).1 else 0
      ⟨Function.update f (tableZero t) (D - ∑ x ∈ S, f x), by
        have hp := mem_product.mp p.2
        have hq := mem_bddSumSet.mp hp.1
        have hSsum : ∑ x ∈ S, f x ≤ D := by
          rw [← sum_attach S]
          have h1 : ∑ x : S, f x.1 =
              v * (∑ i : Fin (v - 1), p.1.1 i) + ∑ x : S, (p.1.2 x).1 := by
            simp only [f, Finset.coe_mem, ↓reduceDIte, sum_add_distrib, ← mul_sum]
            congr 2
            exact Equiv.sum_comp eS.symm p.1.1
          have h2 : v * ∑ i : Fin (v - 1), p.1.1 i ≤ D - v ^ 2 :=
            (Nat.mul_le_mul_left v hq).trans (Nat.mul_div_le _ _)
          have h3 : ∑ x : S, (p.1.2 x).1 ≤ (v - 1) * v := by
            calc ∑ x : S, (p.1.2 x).1 ≤ ∑ _x : S, v := sum_le_sum fun x _ => (p.1.2 x).2.le
              _ = Fintype.card S * v := by simp
              _ = (v - 1) * v := by rw [hSc]
          have h4 : (v - 1) * v ≤ v ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul_right v (Nat.sub_le v 1)
          exact h1.le.trans ((Nat.add_le_add h2 (h3.trans h4)).trans_eq (Nat.sub_add_cancel hD))
        refine ⟨?_, ?_⟩
        · rw [← add_sum_erase _ _ (mem_univ (tableZero t)), Function.update_self]
          have he : ∑ x ∈ univ.erase (tableZero t),
              Function.update f (tableZero t) (D - ∑ y ∈ S, f y) x = ∑ x ∈ S, f x :=
            sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_erase hx) _ _
          rw [he, Nat.sub_add_cancel hSsum]
        · rw [show weight t _ = tableZero t ↔ _ from zeroHist_weight_iff t _]
          have hmeq : ∀ x : S,
              Function.update f (tableZero t) (D - ∑ y ∈ S, f y) x.1 % v = (p.1.2 x).1 := by
            intro x
            rw [Function.update_of_ne (ne_of_mem_erase x.2)]
            simp [f, x.2, Nat.mul_add_mod, Nat.mod_eq_of_lt (p.1.2 x).2]
          simp_rw [hmeq]
          exact (mem_filter.mp hp.2).2⟩
    have hinj : Function.Injective psi := by
      intro p₁ p₂ h
      have hm : ∀ x : S, (psi p₁).1 x.1 = (psi p₂).1 x.1 :=
        fun x => congrFun (congrArg Subtype.val h) x.1
      have hval : ∀ (p : {p // p ∈ bddSumSet (v - 1) ((D - v ^ 2) / v) ×ˢ R0}) (x : S),
          (psi p).1 x.1 = v * p.1.1 (eS.symm x) + (p.1.2 x).1 := fun p x => by
        simp [psi, Function.update_of_ne (ne_of_mem_erase x.2), x.2]
      apply Subtype.ext; refine Prod.ext (funext fun i => ?_) (funext fun x => Fin.ext ?_)
      · have e := hm (eS i)
        rw [hval, hval, eS.symm_apply_apply] at e
        have d1 := congrArg (· / v) e
        rwa [Nat.mul_add_div hv0, Nat.mul_add_div hv0,
          Nat.div_eq_of_lt (p₁.1.2 (eS i)).2, Nat.div_eq_of_lt (p₂.1.2 (eS i)).2,
          add_zero, add_zero] at d1
      · have e := hm x
        rw [hval, hval] at e
        have m1 := congrArg (· % v) e
        rwa [Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (p₁.1.2 x).2, Nat.mod_eq_of_lt (p₂.1.2 x).2] at m1
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective psi hinj
  have hlim_aux : ∀ s : ℕ,
      Tendsto (fun D : ℕ =>
        ((v ^ (v - 2) * ((D - s) / v + (v - 1)).choose (v - 1) : ℕ) : ℝ) / (D : ℝ) ^ (v - 1))
        atTop (𝓝 (1 / (v.factorial : ℝ))) := by
    intro s
    let g : ℕ → ℕ := fun D => (D - s) / v
    have hg_top : Tendsto g atTop atTop := by
      refine tendsto_atTop.mpr fun B => eventually_atTop.mpr ⟨B * v + s, fun D hD => ?_⟩
      exact (Nat.le_div_iff_mul_le hv0).mpr (by omega)
    have hch := (tendsto_choose_div (v - 1)).comp hg_top
    have hrat : Tendsto (fun D : ℕ => ((g D : ℝ) + 1) / (D : ℝ)) atTop (𝓝 (1 / (v : ℝ))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun D : ℕ => ((D : ℝ) - s) / ((v : ℝ) * D))
        (h := fun D : ℕ => ((D : ℝ) + v) / ((v : ℝ) * D)) ?_ ?_ ?_ ?_
      · have : Tendsto (fun D : ℕ => 1 / (v : ℝ) - (s : ℝ) / (v : ℝ) / (D : ℝ))
            atTop (𝓝 (1 / (v : ℝ) - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [sub_zero] at this
        refine this.congr' (eventually_atTop.mpr ⟨1, fun D hD => ?_⟩)
        have hDp : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hvp : (v : ℝ) ≠ 0 := by positivity
        field_simp [hDp, hvp]
      · have : Tendsto (fun D : ℕ => 1 / (v : ℝ) + 1 / (D : ℝ))
            atTop (𝓝 (1 / (v : ℝ) + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at this
        refine this.congr' (eventually_atTop.mpr ⟨1, fun D hD => ?_⟩)
        have hDp : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hvp : (v : ℝ) ≠ 0 := by positivity
        field_simp [hDp, hvp]
      · filter_upwards [eventually_ge_atTop (s + 1)] with D hD
        have hDp : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
        have hvp : (0 : ℝ) < v := Nat.cast_pos.mpr hv0
        have h1 : D - s < (g D + 1) * v := by
          have hdm := Nat.div_add_mod (D - s) v; have hml := Nat.mod_lt (D - s) hv0
          change D - s < ((D - s) / v + 1) * v; rw [add_mul, one_mul, mul_comm]; omega
        have h1r : (D : ℝ) - s ≤ ((g D : ℝ) + 1) * v := by
          rw [← Nat.cast_sub (by omega : s ≤ D)]
          exact_mod_cast h1.le
        rw [div_le_div_iff₀ (mul_pos hvp hDp) hDp]
        nlinarith
      · filter_upwards [eventually_ge_atTop 1] with D hD
        have hDp : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
        have hvp : (0 : ℝ) < v := by positivity
        have h1 : g D * v ≤ D := (Nat.div_mul_le_self (D - s) v).trans (Nat.sub_le D s)
        have h1r : (g D : ℝ) * v ≤ D := by exact_mod_cast h1
        rw [div_le_div_iff₀ hDp (mul_pos hvp hDp)]
        nlinarith
    have hcomb := ((hch.mul (hrat.pow (v - 1))).const_mul ((v : ℝ) ^ (v - 2)))
    have hval : (v : ℝ) ^ (v - 2) * (1 / ((v - 1).factorial : ℝ) * (1 / (v : ℝ)) ^ (v - 1)) =
        1 / (v.factorial : ℝ) := by
      have hvp : (v : ℝ) ≠ 0 := by positivity
      have hvf : (v.factorial : ℝ) = (v : ℝ) * ((v - 1).factorial : ℝ) := by
        conv_lhs => rw [show v = (v - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.cast_mul, show (((v - 1) + 1 : ℕ) : ℝ) = (v : ℝ) by
          exact_mod_cast (show v - 1 + 1 = v by omega)]
      have hvp2 : (v : ℝ) ^ (v - 1) = (v : ℝ) * (v : ℝ) ^ (v - 2) := by
        rw [← pow_succ', show v - 2 + 1 = v - 1 by omega]
      rw [_root_.one_div_pow, hvp2, hvf]
      field_simp [hvp]
    rw [hval] at hcomb
    refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun D hD => ?_⟩)
    have hgp : ((g D : ℝ) + 1) ^ (v - 1) ≠ 0 := by positivity
    have hDp : (D : ℝ) ^ (v - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    simp only [Function.comp_apply, div_pow, Nat.cast_mul, Nat.cast_pow]
    have hfp : ((v - 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hgp, hDp, hfp]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_aux (v ^ 2)) (hlim_aux 0) ?_ ?_
  · filter_upwards [eventually_ge_atTop (v ^ 2)] with D hD
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlower D hD) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with D _
    simpa only [Nat.sub_zero] using
      div_le_div_of_nonneg_right (by exact_mod_cast hupper D) (by positivity)

private lemma card_zeroHist_tied_le {v : ℕ} (t : Law v) (D : ℕ) (x₁ : Fin v)
    (hx₁ : x₁ ≠ tableZero t) (P : ZeroHist t D → Prop)
    (hdet : ∀ m₁ m₂ : ZeroHist t D, P m₁ → P m₂ →
      (∀ y : Fin v, y ≠ tableZero t → y ≠ x₁ → m₁.1 y = m₂.1 y) → m₁.1 x₁ = m₂.1 x₁) :
    Nat.card {m : ZeroHist t D // P m} ≤ (D + 1) ^ (v - 2) := by
  classical
  let _ : Fintype {m : ZeroHist t D // P m} := Fintype.ofFinite _
  let U : Finset (Fin v) := (univ.erase (tableZero t)).erase x₁
  have hUc : Fintype.card U = v - 2 := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_erase.mpr ⟨hx₁, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  let f : {m : ZeroHist t D // P m} → (U → Fin (D + 1)) := fun m u =>
    ⟨m.1.1 u.1, Nat.lt_succ_of_le
      ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ u.1)).trans m.1.2.1.le)⟩
  have hinj : Function.Injective f := by
    intro m₁ m₂ h
    have hU : ∀ y : Fin v, y ≠ tableZero t → y ≠ x₁ → m₁.1.1 y = m₂.1.1 y := fun y h0 h1 =>
      congrArg Fin.val (congrFun h ⟨y, mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, mem_univ y⟩⟩⟩)
    have hx := hdet m₁.1 m₂.1 m₁.2 m₂.2 hU
    have hnz : ∀ y : Fin v, y ≠ tableZero t → m₁.1.1 y = m₂.1.1 y := fun y h0 => by
      by_cases hy : y = x₁
      · exact hy ▸ hx
      · exact hU y h0 hy
    apply Subtype.ext; apply Subtype.ext; ext y
    by_cases hy : y = tableZero t
    · subst hy
      have s1 := m₁.1.2.1; have s2 := m₂.1.2.1
      rw [← add_sum_erase _ _ (mem_univ (tableZero t))] at s1 s2
      have : ∑ w ∈ univ.erase (tableZero t), m₁.1.1 w =
          ∑ w ∈ univ.erase (tableZero t), m₂.1.1 w :=
        sum_congr rfl fun w hw => hnz w (ne_of_mem_erase hw)
      omega
    · exact hnz y hy
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card {m : ZeroHist t D // P m}
      ≤ Fintype.card (U → Fin (D + 1)) := Fintype.card_le_of_injective f hinj
    _ = (D + 1) ^ (v - 2) := by rw [Fintype.card_fun, Fintype.card_fin, hUc]

private lemma card_nongen_le {v : ℕ} (hv : 2 ≤ v) (t : Law v) (D : ℕ) :
    Nat.card {m : ZeroHist t D // ¬ generates t m.1} ≤ v * (D + 1) ^ (v - 2) := by
  classical
  let _ : Fintype (ZeroHist t D) := Fintype.ofFinite _
  let A : Finset (ZeroHist t D) := univ.filter fun m => ¬ generates t m.1
  let B : Fin v → Finset (ZeroHist t D) := fun x =>
    if x = tableZero t then ∅ else univ.filter fun m => m.1 x = 0
  have hsub : A ⊆ univ.biUnion B := by
    intro m hm
    have hng : ¬ generates t m.1 := (mem_filter.mp hm).2
    simp only [generates, AddSubgroup.eq_top_iff', not_forall] at hng
    obtain ⟨x, hx⟩ := hng
    have hxz : (x : Fin v) ≠ tableZero t := by
      intro he
      have h0 : x = (0 : Label t) := he; rw [h0] at hx; exact hx (AddSubgroup.zero_mem _)
    have hmx : m.1 x = 0 := by
      by_contra hne
      exact hx (AddSubgroup.subset_closure (Nat.pos_of_ne_zero hne))
    refine mem_biUnion.mpr ⟨x, mem_univ _, ?_⟩
    let xf : Fin v := x
    have hxz' : xf ≠ tableZero t := hxz
    change m ∈ B xf; dsimp only [B]; rw [if_neg hxz']; exact mem_filter.mpr ⟨mem_univ _, hmx⟩
  have hBc : ∀ x : Fin v, (B x).card ≤ (D + 1) ^ (v - 2) := fun x => by
    by_cases hx : x = tableZero t
    · simp [B, hx]
    · simp only [B, if_neg hx]
      have hcard := card_zeroHist_tied_le t D x hx (fun m => m.1 x = 0)
        (fun _ _ h1 h2 _ => h1.trans h2.symm)
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  have _ := hv
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc A.card ≤ (univ.biUnion B).card := card_le_card hsub
    _ ≤ ∑ x : Fin v, (B x).card := card_biUnion_le
    _ ≤ ∑ _x : Fin v, (D + 1) ^ (v - 2) := sum_le_sum fun x _ => hBc x
    _ = v * (D + 1) ^ (v - 2) := by simp

private def permLaw {q : ℕ} (e : Equiv.Perm (Fin q)) (t : Law q) : Law q :=
  ⟨fun x y => e (t.1 (e.symm x) (e.symm y)), by
    refine ⟨fun x y z => ?_, fun x y => ?_, ?_⟩
    · simp [t.2.1]
    · simp [t.2.2.1]
    · obtain ⟨z, hz1, hz2⟩ := t.2.2.2
      refine ⟨e z, fun x => by simp [hz1], fun x => ?_⟩
      obtain ⟨y, hy⟩ := hz2 (e.symm x)
      exact ⟨e y, by simp [hy]⟩⟩

private lemma permLaw_zero {q : ℕ} (e : Equiv.Perm (Fin q)) (t : Law q) :
    tableZero (permLaw e t) = e (tableZero t) := by
  have h1 : (permLaw e t).1 (tableZero (permLaw e t)) (e (tableZero t)) = e (tableZero t) :=
    (permLaw e t).2.2.2.choose_spec.1 (e (tableZero t))
  have h2 : t.1 (tableZero t) (e.symm (tableZero (permLaw e t))) =
      e.symm (tableZero (permLaw e t)) :=
    t.2.2.2.choose_spec.1 (e.symm (tableZero (permLaw e t)))
  change e (t.1 (e.symm (tableZero (permLaw e t))) (e.symm (e (tableZero t)))) = e (tableZero t) at h1
  rw [Equiv.symm_apply_apply] at h1
  rw [t.2.2.1 (e.symm (tableZero (permLaw e t))) (tableZero t), h2, Equiv.apply_symm_apply] at h1
  exact h1

private def respects_addEquiv {q : ℕ} (e : Equiv.Perm (Fin q)) (t u : Law q)
    (he : Respects e t u) : Label t ≃+ Label u where
  toEquiv := e
  map_add' x y := he x y

private def permGenerating {q D : ℕ} (e : Equiv.Perm (Fin q)) (p : Generating q D) :
    Generating q D := by
  let t := p.1.1
  let m := p.1.2
  let t' := permLaw e t
  have hresp : Respects e t t' := fun x y => by simp [t', permLaw]
  let φ : Label t ≃+ Label t' := respects_addEquiv e t t' hresp
  refine ⟨⟨t', ⟨fun x => m.1 (e.symm x), ?_, ?_⟩⟩, ?_⟩
  · exact (Equiv.sum_comp e.symm m.1).trans m.2.1
  · change (∑ x : Fin q, m.1 (e.symm x) • toL t' x) = (0 : Label t')
    have hsum : ∑ x : Fin q, m.1 (e.symm x) • toL t' x =
        φ (∑ y : Fin q, m.1 y • toL t y) := by
      rw [map_sum]
      refine Fintype.sum_equiv e.symm _ _ fun x => ?_
      rw [map_nsmul]
      change m.1 (e.symm x) • toL t' x = m.1 (e.symm x) • toL t' (e (e.symm x))
      rw [e.apply_symm_apply]
    rw [hsum, show (∑ y : Fin q, m.1 y • toL t y) = (0 : Label t) from m.2.2, map_zero]
  · rw [generates, AddSubgroup.eq_top_iff']
    intro y
    have hmem : φ.symm y ∈ AddSubgroup.closure {x : Label t | 0 < m.1 x} := by
      rw [show AddSubgroup.closure {x : Label t | 0 < m.1 x} = ⊤ from p.2]; trivial
    have : y = φ (φ.symm y) := (φ.apply_symm_apply y).symm
    rw [this]
    refine AddSubgroup.closure_induction (fun x hx => AddSubgroup.subset_closure ?_)
      (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
      (fun _ _ ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ ha) hmem
    have he' : e.symm (φ x) = x := e.symm_apply_apply x
    show 0 < m.1 (e.symm (φ x)); rw [he']; exact hx

private noncomputable instance genMulAction (q D : ℕ) :
    MulAction (Equiv.Perm (Fin q)) (Generating q D) where
  smul := permGenerating
  one_smul p := by
    have hheq : ∀ (t₁ t₂ : Law q) (_ : t₁ = t₂) (m₁ : ZeroHist t₁ D) (m₂ : ZeroHist t₂ D),
        m₁.1 = m₂.1 → HEq m₁ m₂ := by
      rintro t₁ _ rfl m₁ m₂ hm; exact heq_of_eq (Subtype.ext hm)
    have ht : permLaw 1 p.1.1 = p.1.1 := Subtype.ext (funext fun _ => funext fun _ => rfl)
    exact Subtype.ext (Sigma.ext ht (hheq _ _ ht _ _ (funext fun _ => rfl)))
  mul_smul e₁ e₂ p := by
    have hheq : ∀ (t₁ t₂ : Law q) (_ : t₁ = t₂) (m₁ : ZeroHist t₁ D) (m₂ : ZeroHist t₂ D),
        m₁.1 = m₂.1 → HEq m₁ m₂ := by
      rintro t₁ _ rfl m₁ m₂ hm; exact heq_of_eq (Subtype.ext hm)
    have ht : permLaw (e₁ * e₂) p.1.1 = permLaw e₁ (permLaw e₂ p.1.1) :=
      Subtype.ext (funext fun x => funext fun y => by simp [permLaw, Equiv.Perm.mul_def])
    exact Subtype.ext (Sigma.ext ht (hheq _ _ ht _ _ (funext fun x => rfl)))

private lemma orbitRel_eq_orbitRelation (q D : ℕ) :
    MulAction.orbitRel (Equiv.Perm (Fin q)) (Generating q D) = orbitRelation q D := by
  ext p s
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e.symm, fun x y => ?_, fun x => ?_⟩
    · change e.symm (e (s.1.1.1 (e.symm x) (e.symm y))) = s.1.1.1 (e.symm x) (e.symm y)
      simp
    · change s.1.2.1 (e.symm x) = s.1.2.1 (e.symm x); rfl
  · rintro ⟨e, het, hem⟩
    refine ⟨e.symm, ?_⟩
    have ht : permLaw e.symm s.1.1 = p.1.1 := Subtype.ext (funext fun x => funext fun y =>
      e.injective (by simpa [permLaw] using (het x y).symm))
    have hheq : ∀ (t₁ t₂ : Law q) (h : t₁ = t₂) (m₁ : ZeroHist t₁ D) (m₂ : ZeroHist t₂ D),
        m₁.1 = m₂.1 → HEq m₁ m₂ := by
      rintro t₁ _ rfl m₁ m₂ hm; exact heq_of_eq (Subtype.ext hm)
    exact Subtype.ext (Sigma.ext ht (hheq _ _ ht _ _ (funext fun x => hem x)))

private lemma codeCount_le {q : ℕ} (hq : 1 ≤ q) (D : ℕ) :
    codeCount q D ≤ lawCount q * (D + 1) ^ (q - 1) := by
  classical
  have hz_le : ∀ t : Law q, Nat.card (ZeroHist t D) ≤ (D + 1) ^ (q - 1) := fun t => by
    let _ : Fintype (ZeroHist t D) := Fintype.ofFinite _
    let S : Finset (Fin q) := univ.erase (tableZero t)
    have hSc : Fintype.card S = q - 1 := by simp [S, card_erase_of_mem (mem_univ _)]
    let f : ZeroHist t D → (S → Fin (D + 1)) := fun m x =>
      ⟨m.1 x.1, Nat.lt_succ_of_le
        ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x.1)).trans m.2.1.le)⟩
    have hinj : Function.Injective f := by
      intro m₁ m₂ h
      have hS : ∀ x ∈ S, m₁.1 x = m₂.1 x := fun x hx =>
        congrArg Fin.val (congrFun h ⟨x, hx⟩)
      apply Subtype.ext; ext x
      by_cases hx : x = tableZero t
      · subst hx
        have s1 := m₁.2.1; have s2 := m₂.2.1
        have e1 := (add_sum_erase univ m₁.1 (mem_univ (tableZero t))).trans s1
        have e2 := (add_sum_erase univ m₂.1 (mem_univ (tableZero t))).trans s2
        have es : ∑ y ∈ univ.erase (tableZero t), m₁.1 y =
            ∑ y ∈ univ.erase (tableZero t), m₂.1 y := sum_congr rfl fun y hy => hS y hy
        linarith
      · exact hS x (mem_erase.mpr ⟨hx, mem_univ x⟩)
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card (ZeroHist t D)
        ≤ Fintype.card (S → Fin (D + 1)) := Fintype.card_le_of_injective f hinj
      _ = (D + 1) ^ (q - 1) := by rw [Fintype.card_fun, Fintype.card_fin, hSc]
  have _ := hq
  let _ : ∀ t : Law q, Fintype (ZeroHist t D) := fun _ => Fintype.ofFinite _
  let _ : Fintype (Generating q D) := Fintype.ofFinite _
  let _ : Fintype (CodeClass q D) := Fintype.ofFinite _
  calc codeCount q D
      = Fintype.card (CodeClass q D) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Generating q D) :=
        Fintype.card_le_of_surjective (Quotient.mk (orbitRelation q D)) Quotient.mk_surjective
    _ ≤ Fintype.card (Labeled q D) := Fintype.card_subtype_le _
    _ = ∑ t : Law q, Fintype.card (ZeroHist t D) := Fintype.card_sigma
    _ ≤ ∑ _t : Law q, (D + 1) ^ (q - 1) :=
        sum_le_sum fun t _ => by simpa [Nat.card_eq_fintype_card] using hz_le t
    _ = lawCount q * (D + 1) ^ (q - 1) := by
        simp [lawCount, Nat.card_eq_fintype_card]

private lemma tendsto_codeCount_div {v : ℕ} (hv : 2 ≤ v) :
    Tendsto (fun D : ℕ => (codeCount v D : ℝ) / (D : ℝ) ^ (v - 1))
      atTop (𝓝 ((lawCount v : ℝ) / (v.factorial : ℝ) ^ 2)) := by
  classical
  have hpow_zero : Tendsto (fun D : ℕ => ((D : ℝ) + 1) ^ (v - 2) / (D : ℝ) ^ (v - 1))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun D : ℕ => (1 + 1 / (D : ℝ)) ^ (v - 2) * (1 / (D : ℝ)))
        atTop (𝓝 ((1 + 0) ^ (v - 2) * 0)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow
        (v - 2)).mul (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simp only [add_zero, mul_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun D hD => ?_⟩)
    have hDp : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsp : (D : ℝ) ^ (v - 1) = (D : ℝ) ^ (v - 2) * (D : ℝ) := by
      rw [← pow_succ, show v - 2 + 1 = v - 1 by omega]
    rw [show 1 + 1 / (D : ℝ) = ((D : ℝ) + 1) / D by field_simp [hDp], div_pow,
      div_mul_div_comm, mul_one, ← pow_succ, show v - 2 + 1 = v - 1 by omega]
  have hgen_t : ∀ t : Law v,
      Tendsto (fun D : ℕ =>
        (Nat.card {m : ZeroHist t D // generates t m.1} : ℝ) / (D : ℝ) ^ (v - 1))
        atTop (𝓝 (1 / (v.factorial : ℝ))) := fun t => by
    have hng : Tendsto (fun D : ℕ =>
        (Nat.card {m : ZeroHist t D // ¬ generates t m.1} : ℝ) / (D : ℝ) ^ (v - 1))
        atTop (𝓝 0) := by
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun D _ => by positivity⟩)
        (eventually_atTop.mpr ⟨1, fun D _ => ?_⟩)
        (by simpa using hpow_zero.const_mul (v : ℝ))
      calc (Nat.card {m : ZeroHist t D // ¬ generates t m.1} : ℝ) / (D : ℝ) ^ (v - 1)
          ≤ ((v : ℝ) * ((D : ℝ) + 1) ^ (v - 2)) / (D : ℝ) ^ (v - 1) :=
            div_le_div_of_nonneg_right (by exact_mod_cast card_nongen_le hv t D) (by positivity)
        _ = (v : ℝ) * (((D : ℝ) + 1) ^ (v - 2) / (D : ℝ) ^ (v - 1)) := mul_div_assoc _ _ _
    have hdiff := (tendsto_zeroHist_div hv t).sub hng
    rw [sub_zero] at hdiff
    refine hdiff.congr fun D => ?_
    let _ : Fintype (ZeroHist t D) := Fintype.ofFinite _
    have hsum : Nat.card {m : ZeroHist t D // generates t m.1} +
        Nat.card {m : ZeroHist t D // ¬ generates t m.1} = Nat.card (ZeroHist t D) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      exact Nat.add_sub_of_le (Fintype.card_subtype_le _)
    have hr : (Nat.card {m : ZeroHist t D // generates t m.1} : ℝ) =
        (Nat.card (ZeroHist t D) : ℝ) - (Nat.card {m : ZeroHist t D // ¬ generates t m.1} : ℝ) := by
      have : (Nat.card {m : ZeroHist t D // generates t m.1} : ℝ) + (Nat.card {m : ZeroHist t D // ¬ generates t m.1} : ℝ) = (Nat.card (ZeroHist t D) : ℝ) := by exact_mod_cast hsum
      linarith
    rw [hr, sub_div]
  have hgen : Tendsto (fun D : ℕ => (Nat.card (Generating v D) : ℝ) / (D : ℝ) ^ (v - 1))
      atTop (𝓝 ((lawCount v : ℝ) / (v.factorial : ℝ))) := by
    have hs := tendsto_finset_sum (univ : Finset (Law v)) fun t _ => hgen_t t
    have hlim : ∑ _t : Law v, (1 : ℝ) / (v.factorial : ℝ) =
        (lawCount v : ℝ) / (v.factorial : ℝ) := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, lawCount, Nat.card_eq_fintype_card]
    rw [hlim] at hs
    refine hs.congr fun D => ?_
    let _ : ∀ t : Law v, Fintype (ZeroHist t D) := fun _ => Fintype.ofFinite _
    let _ : Fintype (Generating v D) := Fintype.ofFinite _
    have heq : Nat.card (Generating v D) =
        ∑ t : Law v, Nat.card {m : ZeroHist t D // generates t m.1} := by
      simp only [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
      exact Fintype.card_congr
        ⟨fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩,
          fun _ => rfl, fun _ => rfl⟩
    rw [heq, Nat.cast_sum, sum_div]
  have hfix_ne : ∀ e : Equiv.Perm (Fin v), e ≠ 1 →
      Tendsto (fun D : ℕ =>
        (Nat.card (MulAction.fixedBy (Generating v D) e) : ℝ) / (D : ℝ) ^ (v - 1))
        atTop (𝓝 0) := by
    intro e he
    have hex : ∃ x₀ : Fin v, e x₀ ≠ x₀ := by
      by_contra hall; push_neg at hall
      exact he (Equiv.ext hall)
    obtain ⟨x₀, hx₀⟩ := hex
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ => by positivity⟩)
      (eventually_atTop.mpr ⟨1, fun D _ => ?_⟩)
      (by simpa using hpow_zero.const_mul (lawCount v : ℝ))
    have hfb : Nat.card (MulAction.fixedBy (Generating v D) e) ≤
        lawCount v * (D + 1) ^ (v - 2) := by
      let _ : ∀ t : Law v, Fintype (ZeroHist t D) := fun _ => Fintype.ofFinite _
      let _ : Fintype (Generating v D) := Fintype.ofFinite _
      have hper_t : ∀ t : Law v,
          Nat.card {m : ZeroHist t D // permLaw e t = t ∧ ∀ x, m.1 (e.symm x) = m.1 x} ≤
            (D + 1) ^ (v - 2) := fun t => by
        by_cases ht : permLaw e t = t
        · have hez : e (tableZero t) = tableZero t := by
            exact ((congrArg tableZero ht).symm.trans (permLaw_zero e t)).symm
          have hx1 : e x₀ ≠ tableZero t := fun h => hx₀ (by
            have : e x₀ = e (tableZero t) := h.trans hez.symm
            have := e.injective this; subst this; exact hez)
          refine card_zeroHist_tied_le t D (e x₀) hx1
            (fun m => permLaw e t = t ∧ ∀ x, m.1 (e.symm x) = m.1 x) ?_
          intro m₁ m₂ hm₁ hm₂ hU
          have h1 := hm₁.2 (e x₀); simp only [Equiv.symm_apply_apply] at h1
          have h2 := hm₂.2 (e x₀); simp only [Equiv.symm_apply_apply] at h2
          rw [← h1, ← h2]
          exact hU x₀ (fun h => hx₀ (h ▸ hez)) hx₀.symm
        · convert Nat.zero_le _
          rw [Nat.card_eq_zero]; left
          exact ⟨fun m => ht m.2.1⟩
      let inj : MulAction.fixedBy (Generating v D) e →
          Σ t : Law v, {m : ZeroHist t D // permLaw e t = t ∧ ∀ x, m.1 (e.symm x) = m.1 x} :=
        fun p => ⟨p.1.1.1, ⟨p.1.1.2, by
          have hp : permGenerating e p.1 = p.1 := p.2
          have ht : permLaw e p.1.1.1 = p.1.1.1 := congrArg (fun q : Generating v D => q.1.1) hp
          refine ⟨ht, fun x => ?_⟩
          have hm : HEq (permGenerating e p.1).1.2 p.1.1.2 :=
            (Sigma.ext_iff.mp (Subtype.ext_iff.mp hp)).2
          have hval : ∀ (t₁ t₂ : Law v) (_ : t₁ = t₂) (m₁ : ZeroHist t₁ D) (m₂ : ZeroHist t₂ D),
              HEq m₁ m₂ → m₁.1 = m₂.1 := by
            rintro t₁ _ rfl m₁ m₂ h; exact congrArg Subtype.val (eq_of_heq h)
          exact congrFun (hval _ _ ht _ _ hm) x⟩⟩
      have hinj : Function.Injective inj := fun p₁ p₂ h => by
        apply Subtype.ext; apply Subtype.ext
        have ht : (inj p₁).1 = (inj p₂).1 := congrArg Sigma.fst h
        cases p₁ with | mk p₁ hp₁ => cases p₂ with | mk p₂ hp₂ =>
        cases p₁ with | mk s₁ g₁ => cases p₂ with | mk s₂ g₂ =>
        cases s₁ with | mk t₁ m₁ => cases s₂ with | mk t₂ m₂ =>
        change t₁ = t₂ at ht; subst ht
        have hm := eq_of_heq (Sigma.ext_iff.mp h).2
        have hm' : m₁ = m₂ := congrArg Subtype.val hm; subst hm'; rfl
      let _ : Fintype (MulAction.fixedBy (Generating v D) e) := Fintype.ofFinite _
      let _ : ∀ t : Law v, Fintype
        {m : ZeroHist t D // permLaw e t = t ∧ ∀ x, m.1 (e.symm x) = m.1 x} :=
        fun _ => Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card (MulAction.fixedBy (Generating v D) e)
          ≤ Fintype.card (Σ t : Law v,
              {m : ZeroHist t D // permLaw e t = t ∧ ∀ x, m.1 (e.symm x) = m.1 x}) :=
            Fintype.card_le_of_injective inj hinj
        _ = ∑ t : Law v,
              Fintype.card {m : ZeroHist t D // permLaw e t = t ∧ ∀ x, m.1 (e.symm x) = m.1 x} :=
            Fintype.card_sigma
        _ ≤ ∑ _t : Law v, (D + 1) ^ (v - 2) :=
            sum_le_sum fun t _ => by simpa [Nat.card_eq_fintype_card] using hper_t t
        _ = lawCount v * (D + 1) ^ (v - 2) := by simp [lawCount, Nat.card_eq_fintype_card]
    calc (Nat.card (MulAction.fixedBy (Generating v D) e) : ℝ) / (D : ℝ) ^ (v - 1)
        ≤ ((lawCount v : ℝ) * ((D : ℝ) + 1) ^ (v - 2)) / (D : ℝ) ^ (v - 1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hfb) (by positivity)
      _ = (lawCount v : ℝ) * (((D : ℝ) + 1) ^ (v - 2) / (D : ℝ) ^ (v - 1)) :=
          mul_div_assoc _ _ _
  have hsum_e : Tendsto (fun D : ℕ =>
      (∑ e : Equiv.Perm (Fin v),
        (Nat.card (MulAction.fixedBy (Generating v D) e) : ℝ) / (D : ℝ) ^ (v - 1)))
      atTop (𝓝 ((lawCount v : ℝ) / (v.factorial : ℝ))) := by
    have h1 : Tendsto (fun D : ℕ =>
        (Nat.card (MulAction.fixedBy (Generating v D) (1 : Equiv.Perm (Fin v))) : ℝ) /
          (D : ℝ) ^ (v - 1))
        atTop (𝓝 ((lawCount v : ℝ) / (v.factorial : ℝ))) := by
      refine hgen.congr fun D => ?_
      have : MulAction.fixedBy (Generating v D) (1 : Equiv.Perm (Fin v)) = Set.univ := by
        ext p; simp [MulAction.fixedBy]
      rw [this, Nat.card_coe_set_eq, Set.ncard_univ]
    have hrest : Tendsto (fun D : ℕ =>
        ∑ e ∈ (univ : Finset (Equiv.Perm (Fin v))).erase 1,
          (Nat.card (MulAction.fixedBy (Generating v D) e) : ℝ) / (D : ℝ) ^ (v - 1))
        atTop (𝓝 0) := by
      simpa using tendsto_finset_sum ((univ : Finset (Equiv.Perm (Fin v))).erase 1)
        fun e he => hfix_ne e (ne_of_mem_erase he)
    simpa [add_sum_erase _ _ (mem_univ (1 : Equiv.Perm (Fin v)))] using h1.add hrest
  have hdiv := hsum_e.div_const (v.factorial : ℝ)
  rw [div_div, ← sq] at hdiv
  refine hdiv.congr fun D => ?_
  let _ : Fintype (Generating v D) := Fintype.ofFinite _
  let _ : ∀ e : Equiv.Perm (Fin v), Fintype (MulAction.fixedBy (Generating v D) e) :=
    fun _ => Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel (Equiv.Perm (Fin v)) (Generating v D))) :=
    Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin v)) (Generating v D)
  have horb : Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin v)) (Generating v D))) =
      codeCount v D := by
    unfold codeCount CodeClass; rw [← orbitRel_eq_orbitRelation v D, Nat.card_eq_fintype_card]
  rw [horb, Fintype.card_perm, Fintype.card_fin] at hburn
  simp only [Nat.card_eq_fintype_card, ← sum_div, ← Nat.cast_sum,
    show (∑ e : Equiv.Perm (Fin v), Fintype.card (MulAction.fixedBy (Generating v D) e) : ℝ) =
      (codeCount v D : ℝ) * (v.factorial : ℝ) by exact_mod_cast hburn]
  have hvf : (v.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero v)
  field_simp [hvf]

/-! ### Part 2: Sublattice index `|det M|` and finite abelian duality into `AddCircle (1 : ℚ)` -/

private def colRange {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : AddSubgroup (Fin n → ℤ) :=
  AddMonoidHom.range M.mulVecLin.toAddMonoidHom

private lemma mem_colRange {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {z : Fin n → ℤ} :
    z ∈ colRange M ↔ ∃ a : Fin n → ℤ, M.mulVec a = z := Iff.rfl

private def zVecR {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

private def zVecQ {n : ℕ} (z : Fin n → ℤ) : Fin n → ℚ := fun i => (z i : ℚ)

private lemma finite_quotient_colRange {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) :
    Finite ((Fin n → ℤ) ⧸ colRange M) := by
  have hd : 0 < M.det.natAbs := Int.natAbs_pos.mpr hM
  let d : ℤ := M.det
  have hpos : (0 : ℤ) < |d| := abs_pos.mpr hM
  have hrep : ∀ z : Fin n → ℤ, ∃ q : Fin n → ℤ,
      ∀ i, (M.adjugate.mulVec z - d • q) i ∈ Finset.Ico (0 : ℤ) |d| := fun z => by
    refine ⟨fun i => (if 0 ≤ d then 1 else -1) * ((M.adjugate.mulVec z i) / |d|), fun i => ?_⟩
    have hds : d * (if 0 ≤ d then 1 else -1) = |d| := by
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    have heq : (M.adjugate.mulVec z - d • fun j =>
        (if 0 ≤ d then (1 : ℤ) else -1) * (M.adjugate.mulVec z j / |d|)) i =
        M.adjugate.mulVec z i % |d| := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hds]
      have := Int.mul_ediv_add_emod (M.adjugate.mulVec z i) |d|
      linarith
    rw [heq, Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => Finset.Ico (0 : ℤ) |d|
  let phi : (Fin n → Finset.Ico (0 : ℤ) |d|) → Option ((Fin n → ℤ) ⧸ colRange M) := fun r => by
    classical
    exact if h : ∃ w : Fin n → ℤ, d • w = M.mulVec (fun i => (r i).1)
      then some (QuotientAddGroup.mk h.choose) else none
  have hsurj : ∀ g : (Fin n → ℤ) ⧸ colRange M, ∃ r, phi r = some g := by
    refine Quotient.ind fun z => ?_
    obtain ⟨q, hq⟩ := hrep z
    let r : Fin n → Finset.Ico (0 : ℤ) |d| := fun i => ⟨(M.adjugate.mulVec z - d • q) i, hq i⟩
    have hw : d • (z - M.mulVec q) = M.mulVec (fun i => (r i).1) := by
      change d • (z - M.mulVec q) = M.mulVec (M.adjugate.mulVec z - d • q)
      rw [mulVec_sub, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul, smul_sub]
    have hex : ∃ w : Fin n → ℤ, d • w = M.mulVec (fun i => (r i).1) := ⟨z - M.mulVec q, hw⟩
    refine ⟨r, ?_⟩
    simp only [phi, dif_pos hex, Option.some.injEq]
    have heq : hex.choose = z - M.mulVec q := by
      ext i
      exact mul_left_cancel₀ hM (congrFun (hex.choose_spec.trans hw.symm) i)
    rw [heq, QuotientAddGroup.eq]
    simp [mem_colRange]
  exact Finite.of_injective (fun g => (hsurj g).choose) fun g₁ g₂ h => by
    have e1 : phi (hsurj g₁).choose = some g₁ := (hsurj g₁).choose_spec
    have e2 : phi (hsurj g₂).choose = some g₂ := (hsurj g₂).choose_spec
    dsimp only at h; rw [h] at e1; exact Option.some.inj (e1.symm.trans e2)

private lemma card_quotient_colRange {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (hM : M.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ colRange M) = M.det.natAbs := by
  classical
  let _ : Finite ((Fin n → ℤ) ⧸ colRange M) := finite_quotient_colRange M hM
  let _ : Fintype ((Fin n → ℤ) ⧸ colRange M) := Fintype.ofFinite _
  let MR : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hMR_det : MR.det = (M.det : ℝ) := by
    simpa [MR, RingHom.mapMatrix_apply] using ((Int.castRingHom ℝ).map_det M).symm
  have hMR_ne : MR.det ≠ 0 := by rw [hMR_det]; exact Int.cast_ne_zero.mpr hM
  have hMR_unit : IsUnit MR.det := isUnit_iff_ne_zero.mpr hMR_ne
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' MR
  let box : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hbox_vol : volume box = 1 := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Real.volume_Ico]
  have hL_inj : Function.Injective L := fun u v h => by
    have := congrArg MR⁻¹.mulVec h
    simpa [L, mulVec_mulVec, nonsing_inv_mul _ hMR_unit] using this
  have hL_surj : Function.Surjective L := fun y =>
    ⟨MR⁻¹.mulVec y, by simp [L, mulVec_mulVec, mul_nonsing_inv _ hMR_unit]⟩
  let P : Set (Fin n → ℝ) := L '' box
  have hP_meas : MeasurableSet P :=
    (LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv.toHomeomorph
      |>.measurableEmbedding.measurableSet_image.mpr hbox_meas
  have hP_vol : volume P = (M.det.natAbs : ENNReal) := by
    rw [Measure.addHaar_image_linearMap volume L box, LinearMap.det_toLin', hMR_det, hbox_vol,
      mul_one, show |(M.det : ℝ)| = (M.det.natAbs : ℝ) by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast],
      ENNReal.ofReal_natCast]
  let rep : (Fin n → ℤ) ⧸ colRange M → (Fin n → ℤ) := fun g => g.out
  have hrep : ∀ g, QuotientAddGroup.mk (rep g) = g := Quotient.out_eq
  let F : Set (Fin n → ℝ) := ⋃ g : (Fin n → ℤ) ⧸ colRange M, (zVecR (rep g) + ·) '' box
  have hF_meas : MeasurableSet F :=
    MeasurableSet.iUnion fun g =>
      (measurableEmbedding_addLeft (zVecR (rep g))).measurableSet_image.mpr hbox_meas
  have hmulVec_cast : ∀ a : Fin n → ℤ, L (zVecR a) = zVecR (M.mulVec a) := fun a => by
    ext i; simp [L, MR, zVecR, mulVec, dotProduct]
  have hbox_uniq : ∀ (z₁ z₂ : Fin n → ℤ) (u₁ u₂ : Fin n → ℝ),
      u₁ ∈ box → u₂ ∈ box → zVecR z₁ + u₁ = zVecR z₂ + u₂ → z₁ = z₂ := by
    intro z₁ z₂ u₁ u₂ hu₁ hu₂ h
    ext i
    have hi := congrFun h i
    have b1 := hu₁ i trivial; have b2 := hu₂ i trivial
    simp only [Pi.add_apply, zVecR, Set.mem_Ico] at hi b1 b2
    have hlt : |(z₁ i - z₂ i : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [abs_lt] at hlt
    have a1 : z₁ i - z₂ i < 1 := by exact_mod_cast hlt.2
    have a2 : (-1 : ℤ) < z₁ i - z₂ i := by exact_mod_cast hlt.1
    omega
  have hF_vol : volume F = (Fintype.card ((Fin n → ℤ) ⧸ colRange M) : ENNReal) := by
    rw [measure_iUnion]
    · simp [Set.image_add_left, measure_preimage_add, hbox_vol, tsum_fintype]
    · intro g₁ g₂ hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
      have hz := hbox_uniq _ _ _ _ hu₂ hu₁ heq
      exact hne (by rw [← hrep g₁, ← hrep g₂, hz])
    · intro g
      exact (measurableEmbedding_addLeft _).measurableSet_image.mpr hbox_meas
  have hP_tile : ∀ y : Fin n → ℝ, ∃! a : Fin n → ℤ, y ∈ (L (zVecR a) + ·) '' P := by
    intro y
    let x := MR⁻¹.mulVec y
    let a : Fin n → ℤ := fun i => ⌊x i⌋
    refine ⟨a, ⟨L (x - zVecR a), ⟨x - zVecR a, fun i _ => ?_, rfl⟩, ?_⟩, ?_⟩
    · simp only [Pi.sub_apply, zVecR, Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add']; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    · change L (zVecR a) + L (x - zVecR a) = y
      rw [← L.map_add, add_sub_cancel]
      simp [L, x, mulVec_mulVec, mul_nonsing_inv _ hMR_unit]
    · rintro b ⟨_, ⟨u, hu, rfl⟩, hy⟩
      dsimp only at hy; rw [← L.map_add] at hy
      have hx : L (zVecR a + (x - zVecR a)) = y := by
        rw [add_sub_cancel]; simp [L, x, mulVec_mulVec, mul_nonsing_inv _ hMR_unit]
      exact (hbox_uniq b a u (x - zVecR a) hu
        (fun i _ => by simp only [Pi.sub_apply, zVecR, Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add']; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩)
        (hL_inj (hy.trans hx.symm)))
  have hF_tile : ∀ y : Fin n → ℝ, ∃! a : Fin n → ℤ, y ∈ (L (zVecR a) + ·) '' F := by
    intro y
    let z : Fin n → ℤ := fun i => ⌊y i⌋
    let g : (Fin n → ℤ) ⧸ colRange M := QuotientAddGroup.mk z
    have hmem : z - rep g ∈ colRange M := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hrep, sub_self]
    obtain ⟨a, ha⟩ := hmem
    refine ⟨a, ⟨zVecR (rep g) + (y - zVecR z),
        Set.mem_iUnion.mpr ⟨g, y - zVecR z,
          fun i _ => by simp only [Pi.sub_apply, zVecR, Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add']; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩, rfl⟩, ?_⟩, ?_⟩
    · ext i
      have hai := congrFun ha i
      simp only [hmulVec_cast, Pi.add_apply, Pi.sub_apply, zVecR]
      have : (M.mulVec a i : ℝ) = (z i : ℝ) - (rep g i : ℝ) := by exact_mod_cast hai
      linarith
    · rintro b ⟨_, hFb, hy⟩
      rw [Set.mem_iUnion] at hFb
      obtain ⟨g', u, hu, rfl⟩ := hFb
      have hzb : M.mulVec b + rep g' = z := by
        refine hbox_uniq (M.mulVec b + rep g') z u (y - zVecR z) hu
          (fun i _ => by simp only [Pi.sub_apply, zVecR, Set.mem_Ico, sub_nonneg, sub_lt_iff_lt_add']; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩) ?_
        ext i; have := congrFun hy i
        simp only [hmulVec_cast, Pi.add_apply, Pi.sub_apply, zVecR, Int.cast_add] at this ⊢
        linarith
      have hgg : g' = g := by
        have hmk : (QuotientAddGroup.mk (M.mulVec b + rep g') : (Fin n → ℤ) ⧸ colRange M) =
            QuotientAddGroup.mk (rep g') := by
          rw [QuotientAddGroup.eq]; exact ⟨-b, by change M.mulVec (-b) = _; rw [mulVec_neg]; abel⟩
        change g' = QuotientAddGroup.mk z
        rw [← hzb, hmk, hrep g']
      subst hgg
      have hma : M.mulVec b = M.mulVec a := by
        ext i; have h1 := congrFun ha i; have h2 := congrFun hzb i
        have h1' : M.mulVec a i = z i - rep g i := congrFun ha i
        have h2' : M.mulVec b i + rep g i = z i := congrFun hzb i
        linarith
      have hba : zVecR b = zVecR a := hL_inj (by rw [hmulVec_cast, hmulVec_cast, hma])
      ext i; exact Int.cast_injective (congrFun hba i)
  have hvol_eq : volume P = volume F := by
    have h1 : volume P = ∑' a : Fin n → ℤ, volume (P ∩ (L (zVecR a) + ·) '' F) := by
      have hunion : P = ⋃ a : Fin n → ℤ, P ∩ (L (zVecR a) + ·) '' F := by
        ext y; simp only [Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun hp => ⟨(hF_tile y).exists.choose, hp, (hF_tile y).exists.choose_spec⟩,
          fun ⟨_, hp, _⟩ => hp⟩
      conv_lhs => rw [hunion]
      refine measure_iUnion (fun a b hne => Set.disjoint_left.mpr fun y ha hb =>
        hne ((hF_tile y).unique ha.2 hb.2)) fun a =>
        hP_meas.inter ((measurableEmbedding_addLeft _).measurableSet_image.mpr hF_meas)
    have h2 : volume F = ∑' a : Fin n → ℤ, volume (F ∩ (L (zVecR (-a)) + ·) '' P) := by
      have hunion : F = ⋃ a : Fin n → ℤ, F ∩ (L (zVecR (-a)) + ·) '' P := by
        ext y; simp only [Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun hf => ⟨-(hP_tile y).exists.choose, hf,
            by simpa using (hP_tile y).exists.choose_spec⟩,
          fun ⟨_, hf, _⟩ => hf⟩
      conv_lhs => rw [hunion]
      refine measure_iUnion (fun a b hne => Set.disjoint_left.mpr fun y ha hb =>
        hne (neg_injective ((hP_tile y).unique ha.2 hb.2))) fun a =>
        hF_meas.inter ((measurableEmbedding_addLeft _).measurableSet_image.mpr hP_meas)
    rw [h1, h2]
    refine tsum_congr fun a => ?_
    have hshift : (-L (zVecR a) + ·) '' (P ∩ (L (zVecR a) + ·) '' F) =
        F ∩ (L (zVecR (-a)) + ·) '' P := by
      have hneg : L (zVecR (-a)) = -L (zVecR a) := by
        rw [show zVecR (-a) = -zVecR a by ext i; simp [zVecR], map_neg]
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, hneg]
      constructor
      · rintro ⟨w, ⟨hwP, u, huF, rfl⟩, rfl⟩
        exact ⟨by simpa using huF, _, hwP, rfl⟩
      · rintro ⟨hyF, w, hwP, rfl⟩
        exact ⟨w, ⟨hwP, _, hyF, by abel⟩, rfl⟩
    have hpre : (-L (zVecR a) + ·) '' (P ∩ (L (zVecR a) + ·) '' F) =
        (L (zVecR a) + ·) ⁻¹' (P ∩ (L (zVecR a) + ·) '' F) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨w, hw, hwy⟩ => by convert hw using 1; rw [← hwy]; abel,
        fun hw => ⟨L (zVecR a) + y, hw, by abel⟩⟩
    rw [← hshift, hpre, measure_preimage_add]
  rw [hP_vol, hF_vol] at hvol_eq
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hvol_eq.symm

private abbrev QCircle := AddCircle (1 : ℚ)
private abbrev QDual (G : Type*) [AddCommGroup G] := G →+ QCircle

private lemma qcircle_eq_zero_iff (r : ℚ) : (r : QCircle) = 0 ↔ ∃ z : ℤ, (z : ℚ) = r := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul, mul_one]

private def zmodChar (n : ℕ) [NeZero n] (k : ZMod n) : QDual (ZMod n) :=
  ZMod.lift n ⟨{
    toFun := fun m : ℤ => ((((k.val : ℤ) * m : ℤ) : ℚ) / (n : ℚ) : QCircle)
    map_zero' := by simp
    map_add' := fun a b => by
      rw [← QuotientAddGroup.mk_add]; congr 1; push_cast; ring }, by
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    show ((((k.val : ℤ) * (n : ℤ) : ℤ) : ℚ) / (n : ℚ) : QCircle) = 0
    rw [qcircle_eq_zero_iff]; exact ⟨k.val, by push_cast; field_simp [hnq]⟩⟩

private lemma zmodChar_apply (n : ℕ) [NeZero n] (k a : ZMod n) :
    zmodChar n k a = (((k.val : ℚ) * (a.val : ℚ)) / (n : ℚ) : QCircle) := by
  have ha : a = ((a.val : ℤ) : ZMod n) := by simp
  conv_lhs => rw [ha]
  unfold zmodChar; rw [ZMod.lift_coe]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul, Int.cast_natCast]

private noncomputable def zmodDualEquiv (n : ℕ) [NeZero n] : QDual (ZMod n) ≃+ ZMod n := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hinj : Function.Injective (zmodChar n) := fun k₁ k₂ h => by
    by_cases hn1 : n = 1
    · subst hn1; exact Subsingleton.elim _ _
    · haveI : Fact (1 < n) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne n, hn1⟩⟩
      have h1 : zmodChar n k₁ 1 - zmodChar n k₂ 1 = 0 := by rw [h, sub_self]
      rw [zmodChar_apply, zmodChar_apply, ZMod.val_one, Nat.cast_one, mul_one, mul_one,
        ← QuotientAddGroup.mk_sub, qcircle_eq_zero_iff] at h1
      obtain ⟨z, hz⟩ := h1
      have hint : z * (n : ℤ) = (k₁.val : ℤ) - (k₂.val : ℤ) := by
        exact_mod_cast (show (z : ℚ) * n = (k₁.val : ℚ) - (k₂.val : ℚ) by
          rw [hz]; field_simp [hnq])
      have hk1 : (k₁.val : ℤ) < n := by exact_mod_cast k₁.val_lt
      have hk2 : (k₂.val : ℤ) < n := by exact_mod_cast k₂.val_lt
      have hz0 : z = 0 := by
        rcases lt_trichotomy z 0 with hlt | rfl | hgt
        · nlinarith
        · rfl
        · nlinarith
      rw [hz0, zero_mul] at hint
      exact ZMod.val_injective n (by omega)
  have hsurj : Function.Surjective (zmodChar n) := fun φ => by
    obtain ⟨r, hr⟩ := Quotient.exists_rep (φ 1)
    have hnr : ((n : ℚ) * r : QCircle) = 0 := by
      have : ((n : ℚ) * r : QCircle) = n • (φ 1) := by
        rw [← hr, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      rw [this, ← map_nsmul, show n • (1 : ZMod n) = 0 by simp, map_zero]
    obtain ⟨m, hm⟩ := (qcircle_eq_zero_iff _).mp hnr
    let k : ZMod n := (m : ZMod n)
    have hmk1 : zmodChar n k 1 = φ 1 := by
      by_cases hn1 : n = 1
      · subst hn1
        rw [show (1 : ZMod 1) = 0 from Subsingleton.elim _ _, map_zero, map_zero]
      · haveI : Fact (1 < n) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne n, hn1⟩⟩
        rw [← hr, zmodChar_apply, ZMod.val_one, Nat.cast_one, mul_one, eq_comm, ← sub_eq_zero,
          ← QuotientAddGroup.mk_sub, qcircle_eq_zero_iff]
        have hk_mod : (k.val : ℤ) = m % (n : ℤ) := ZMod.val_intCast m
        have hdiv : (m : ℚ) = (n : ℚ) * ((m / (n : ℤ) : ℤ) : ℚ) + (k.val : ℚ) := by
          exact_mod_cast (show m = (n : ℤ) * (m / (n : ℤ)) + (k.val : ℤ) by
            rw [hk_mod]; exact (Int.mul_ediv_add_emod m n).symm)
        refine ⟨m / (n : ℤ), ?_⟩
        have hrq : r = (m : ℚ) / (n : ℚ) := by field_simp [hnq]; linarith
        rw [hrq, hdiv]; field_simp [hnq]; ring
    refine ⟨k, AddMonoidHom.ext fun a => ?_⟩
    have ha : a = a.val • (1 : ZMod n) := by simp
    conv_lhs => rw [ha]; rw [map_nsmul, hmk1]
    conv_rhs => rw [ha]; rw [map_nsmul]
  exact AddEquiv.symm {
    toEquiv := Equiv.ofBijective (zmodChar n) ⟨hinj, hsurj⟩
    map_add' := fun k₁ k₂ => AddMonoidHom.ext fun a => by
      change zmodChar n (k₁ + k₂) a = zmodChar n k₁ a + zmodChar n k₂ a
      simp only [zmodChar_apply]
      have hqa : ∀ x y : ℚ, (x : QCircle) + (y : QCircle) = ((x + y : ℚ) : QCircle) :=
        fun x y => ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).map_add x y).symm
      have hqs : ∀ x y : ℚ, (x : QCircle) - (y : QCircle) = ((x - y : ℚ) : QCircle) :=
        fun x y => ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).map_sub x y).symm
      rw [hqa, eq_comm, ← sub_eq_zero, hqs, qcircle_eq_zero_iff]
      have hdm : k₁.val + k₂.val = n * ((k₁.val + k₂.val) / n) + (k₁ + k₂).val := by
        rw [ZMod.val_add]; exact (Nat.div_add_mod _ _).symm
      let qn : ℕ := (k₁.val + k₂.val) / n
      have hdm' : k₁.val + k₂.val = n * qn + (k₁ + k₂).val := hdm
      have hdq : (k₁.val : ℚ) + (k₂.val : ℚ) = (n : ℚ) * (qn : ℚ) + ((k₁ + k₂).val : ℚ) := by
        exact_mod_cast hdm'
      refine ⟨(qn : ℤ) * (a.val : ℤ), ?_⟩
      push_cast; field_simp [hnq]; linear_combination -(a.val : ℚ) * hdq }

private lemma qdual_nonempty_equiv (G : Type*) [AddCommGroup G] [Finite G] :
    Nonempty (QDual G ≃+ G) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  have hne : ∀ i : ι, NeZero (p i ^ e i) :=
    fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let e1 : QDual G ≃+ QDual (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    { toFun := fun f => f.comp φ.symm.toAddMonoidHom
      invFun := fun g => g.comp φ.toAddMonoidHom
      left_inv := fun f => AddMonoidHom.ext fun x => by simp
      right_inv := fun g => AddMonoidHom.ext fun x => by simp
      map_add' := fun _ _ => rfl }
  let e2 : QDual (DirectSum ι fun i => ZMod (p i ^ e i)) ≃+ ∀ i : ι, QDual (ZMod (p i ^ e i)) :=
    { toFun := fun f i => f.comp (DirectSum.of (fun j => ZMod (p i ^ e i |> fun _ => p j ^ e j)) i)
      invFun := fun g => DirectSum.toAddMonoid g
      left_inv := fun f => by ext i x; simp
      right_inv := fun g => funext fun i => AddMonoidHom.ext fun x => by simp
      map_add' := fun _ _ => rfl }
  let e3 : (∀ i : ι, QDual (ZMod (p i ^ e i))) ≃+ (∀ i : ι, ZMod (p i ^ e i)) :=
    AddEquiv.piCongrRight fun i => @zmodDualEquiv _ (hne i)
  let e4 : (∀ i : ι, ZMod (p i ^ e i)) ≃+ DirectSum ι (fun i => ZMod (p i ^ e i)) :=
    { toFun := fun f => ∑ i : ι, DirectSum.of (fun j => ZMod (p j ^ e j)) i (f i)
      invFun := fun d i => d i
      left_inv := fun f => funext fun i => by simp [DirectSum.of_apply]
      right_inv := fun d => by
        ext i; simp [DirectSum.of_apply]
      map_add' := fun f g => by simp [sum_add_distrib] }
  exact ⟨((e1.trans e2).trans (e3.trans e4)).trans φ.symm⟩

private lemma card_qdual (G : Type*) [AddCommGroup G] [Finite G] :
    Nat.card (QDual G) = Nat.card G :=
  Nat.card_congr (Classical.choice (qdual_nonempty_equiv G)).toEquiv

private lemma exists_qdual_ne_zero {G : Type*} [AddCommGroup G] [Finite G] {g : G} (hg : g ≠ 0) :
    ∃ χ : QDual G, χ g ≠ 0 := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  have hfg : φ g ≠ 0 := fun h => hg (φ.injective (h.trans φ.map_zero.symm))
  have hex : ∃ i : ι, (φ g) i ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hfg (DFunLike.ext _ _ hall)
  obtain ⟨i, hi⟩ := hex
  let n := p i ^ e i
  have hn : 0 < n := pow_pos (hp i).pos _
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let _ : NeZero n := ⟨hn.ne'⟩
  let ψ : QDual (ZMod n) := zmodChar n 1
  let proj : DirectSum ι (fun j => ZMod (p j ^ e j)) →+ ZMod n :=
    DirectSum.component ℤ ι (fun j => ZMod (p j ^ e j)) i
  refine ⟨ψ.comp (proj.comp φ.toAddMonoidHom), ?_⟩
  have hval : ((φ g) i).val ≠ 0 := fun h => hi (ZMod.val_injective n (by simpa using h))
  have hlt : ((φ g) i).val < n := ((φ g) i).val_lt
  haveI : Fact (1 < n) := ⟨by omega⟩
  intro h0
  change zmodChar n 1 ((φ g) i) = 0 at h0
  rw [zmodChar_apply, ZMod.val_one, Nat.cast_one, one_mul, qcircle_eq_zero_iff] at h0
  obtain ⟨z, hz⟩ := h0
  have hint : z * (n : ℤ) = (((φ g) i).val : ℤ) := by
    exact_mod_cast (show (z : ℚ) * n = (((φ g) i).val : ℚ) by rw [hz]; field_simp [hnq])
  have h1 : (0 : ℤ) < (((φ g) i).val : ℤ) := by omega
  have h2 : (((φ g) i).val : ℤ) < (n : ℤ) := by omega
  rcases lt_trichotomy z 0 with hzn | rfl | hzp
  · nlinarith
  · linarith
  · nlinarith

private def evalQDual (G : Type*) [AddCommGroup G] : G →+ QDual (QDual G) where
  toFun g := {
    toFun := fun χ => χ g
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  map_zero' := AddMonoidHom.ext fun χ => χ.map_zero
  map_add' _ _ := AddMonoidHom.ext fun χ => map_add χ _ _

private lemma evalQDual_bijective (G : Type*) [AddCommGroup G] [Finite G] :
    Function.Bijective (evalQDual G) := by
  let _ : Finite (QDual G) :=
    Finite.of_equiv G (Classical.choice (qdual_nonempty_equiv G)).symm.toEquiv
  let _ : Finite (QDual (QDual G)) :=
    Finite.of_equiv (QDual G) (Classical.choice (qdual_nonempty_equiv (QDual G))).symm.toEquiv
  have hinj : Function.Injective (evalQDual G) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hne
    obtain ⟨χ, hχ⟩ := exists_qdual_ne_zero hne
    exact hχ (by simpa [evalQDual] using DFunLike.congr_fun hg χ)
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (QDual (QDual G)) := Fintype.ofFinite _
  refine ⟨hinj, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩ |>.2⟩
  simp only [← Nat.card_eq_fintype_card, card_qdual]

private lemma closure_eq_top_of_sep {G ι : Type*} [AddCommGroup G] [Finite G]
    (χ : ι → QDual G) (hsep : ∀ g : G, (∀ i, χ i g = 0) → g = 0) :
    AddSubgroup.closure (Set.range χ) = ⊤ := by
  let _ : Finite (QDual G) :=
    Finite.of_equiv G (Classical.choice (qdual_nonempty_equiv G)).symm.toEquiv
  by_contra hne
  let K := AddSubgroup.closure (Set.range χ)
  have hex : ∃ q : QDual G ⧸ K, q ≠ 0 := by
    rw [AddSubgroup.eq_top_iff'] at hne; push_neg at hne
    obtain ⟨φ, hφ⟩ := hne
    exact ⟨QuotientAddGroup.mk φ, fun h => hφ ((QuotientAddGroup.eq_zero_iff φ).mp h)⟩
  obtain ⟨q, hq⟩ := hex
  obtain ⟨ψ, hψ⟩ := exists_qdual_ne_zero hq
  obtain ⟨g, hg⟩ := (evalQDual_bijective G).2 (ψ.comp (QuotientAddGroup.mk' K))
  have hg0 : g = 0 := hsep g fun i => by
    have hgi := DFunLike.congr_fun hg (χ i)
    have h0 : QuotientAddGroup.mk' K (χ i) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨i, rfl⟩)
    change (χ i) g = ψ (QuotientAddGroup.mk' K (χ i)) at hgi
    rw [h0, map_zero] at hgi; exact hgi
  rw [hg0, map_zero] at hg
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact hψ (by simpa [evalQDual] using DFunLike.congr_fun hg.symm φ)

/-! ### Part 3: Affine equivalence, simplex volumes, beyond-facet bound, and greedy extraction -/

private def embedZ {d : ℕ} (x : Lattice d) : Fin (d + 1) → ℤ := Fin.cons 1 x

private def homogMat {d : ℕ} (x : Fin (d + 1) → Lattice d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  fun r i => embedZ (x i) r

private def edgeMatR {d : ℕ} (x : Fin (d + 1) → (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  fun r i => x i.succ r - x 0 r

private lemma det_homogMat_cast {d : ℕ} (x : Fin (d + 1) → Lattice d) :
    ((homogMat x).det : ℝ) = (edgeMatR (fun i => zVecR (x i))).det := by
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (homogMat x).map (Int.cast : ℤ → ℝ)
  have hA : ((homogMat x).det : ℝ) = A.det := by
    simpa [A, RingHom.mapMatrix_apply] using (Int.castRingHom ℝ).map_det (homogMat x)
  rw [hA]
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun i j =>
    if i = j then 1 else if i = 0 then -1 else 0
  have hU : U.det = 1 := by
    refine det_of_upperTriangular (fun i j hij => ?_) |>.trans ?_
    · have hne : i ≠ j := ne_of_gt hij
      have hi0 : i ≠ 0 := fun h => by subst h; exact not_lt_zero' hij
      simp [U, hne, hi0]
    · simp [U]
  have hAU : (A * U).det = A.det := by rw [det_mul, hU, mul_one]
  rw [← hAU, det_succ_row_zero]
  have hrow0 : ∀ j : Fin (d + 1), (A * U) 0 j = if j = 0 then 1 else 0 := fun j => by
    by_cases hj : j = 0
    · subst hj
      rw [mul_apply, Fin.sum_univ_succ]
      simp [A, U, homogMat, embedZ, Fin.succ_ne_zero]
    · rw [mul_apply, Fin.sum_univ_succ]
      have hrest : ∑ i : Fin d, A 0 i.succ * U i.succ j = 1 := by
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
        rw [Finset.sum_eq_single k]
        · simp [A, U, homogMat, embedZ]
        · intro b _ hb; simp [U, Fin.succ_ne_zero, hb]
        · intro hk; exact absurd (mem_univ k) hk
      have hA00 : A 0 0 = 1 := by simp [A, homogMat, embedZ]
      have hU0j : U 0 j = -1 := by simp [U, Ne.symm hj]
      rw [hA00, hU0j, hrest, if_neg hj]; ring
  rw [Fin.sum_univ_succ]
  simp only [hrow0, ↓reduceIte, Fin.succ_ne_zero, mul_zero, sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul]
  simp only [zero_mul, sum_const_zero, add_zero]; congr 1; ext r i
  simp only [submatrix_apply, Fin.succAbove_zero, mul_apply, Fin.sum_univ_succ]
  have hrest : ∑ k : Fin d, A r.succ k.succ * U k.succ i.succ = A r.succ i.succ := by
    rw [Finset.sum_eq_single i]
    · simp [U]
    · intro b _ hb; simp [U, Fin.succ_ne_zero, hb]
    · intro hi; exact absurd (mem_univ i) hi
  rw [hrest]
  have hU0 : U 0 i.succ = -1 := by simp [U, (Fin.succ_ne_zero i).symm]
  rw [hU0]; simp only [A, homogMat, embedZ, edgeMatR, zVecR, map_apply, Fin.cons_succ]; ring

private def aglOfHomog {d : ℕ} (E : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (Fin (d + 1) → ℤ))
    (hdeg : ∀ z, E z 0 = z 0) : Lattice d ≃ᵃ[ℤ] Lattice d := by
  let t : Lattice d := fun r => E (Pi.single 0 1) r.succ
  let L : Lattice d →ₗ[ℤ] Lattice d := {
    toFun := fun x r => E (Fin.cons 0 x) r.succ
    map_add' := fun x y => by
      have : (Fin.cons 0 (x + y) : Fin (d + 1) → ℤ) = Fin.cons 0 x + Fin.cons 0 y := by
        ext i; refine Fin.cases (by simp) (fun _ => rfl) i
      ext r; simp [this]
    map_smul' := fun c x => by
      have : (Fin.cons 0 (c • x) : Fin (d + 1) → ℤ) = c • Fin.cons 0 x := by
        ext i; refine Fin.cases (by simp) (fun _ => rfl) i
      ext r; simp only [this, map_smul, Pi.smul_apply, RingHom.id_apply] }
  let Linv : Lattice d →ₗ[ℤ] Lattice d := {
    toFun := fun x r => E.symm (Fin.cons 0 x) r.succ
    map_add' := fun x y => by
      have : (Fin.cons 0 (x + y) : Fin (d + 1) → ℤ) = Fin.cons 0 x + Fin.cons 0 y := by
        ext i; refine Fin.cases (by simp) (fun _ => rfl) i
      ext r; simp [this]
    map_smul' := fun c x => by
      have : (Fin.cons 0 (c • x) : Fin (d + 1) → ℤ) = c • Fin.cons 0 x := by
        ext i; refine Fin.cases (by simp) (fun _ => rfl) i
      ext r; simp only [this, map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hcons0 : ∀ (F : (Fin (d + 1) → ℤ) →ₗ[ℤ] (Fin (d + 1) → ℤ)),
      (∀ z, F z 0 = z 0) → ∀ x : Lattice d,
      Fin.cons 0 (fun r => F (Fin.cons 0 x) r.succ) = F (Fin.cons 0 x) := fun F hF x => by
    ext i; refine Fin.cases ?_ (fun _ => rfl) i
    simp [hF]
  have hdeg_inv : ∀ z, E.symm z 0 = z 0 := fun z => by
    have h := hdeg (E.symm z); rw [LinearEquiv.apply_symm_apply] at h; exact h.symm
  let Leq : Lattice d ≃ₗ[ℤ] Lattice d := {
    L with
    invFun := Linv
    left_inv := fun x => by
      ext r
      have := congrFun (congrArg E.symm (hcons0 E.toLinearMap hdeg x)) r.succ
      simpa [L, Linv] using this
    right_inv := fun x => by
      ext r
      have := congrFun (congrArg E (hcons0 E.symm.toLinearMap hdeg_inv x)) r.succ
      simpa [L, Linv] using this }
  exact {
    toEquiv := {
      toFun := fun x => Leq x + t
      invFun := fun y => Leq.symm (y - t)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
    linear := Leq
    map_vadd' := fun p x => by simp [vadd_eq_add, add_assoc] }

private lemma aglOfHomog_apply {d : ℕ} (E : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (Fin (d + 1) → ℤ))
    (hdeg : ∀ z, E z 0 = z 0) (x : Lattice d) :
    embedZ (aglOfHomog E hdeg x) = E (embedZ x) := by
  have hsplit : embedZ x = Fin.cons 0 x + Pi.single 0 1 := by
    ext i; refine Fin.cases (by simp [embedZ]) (fun j => by simp [embedZ, Fin.succ_ne_zero]) i
  ext i
  refine Fin.cases ?_ (fun r => ?_) i
  · simp [embedZ, hdeg]
  · rw [hsplit, map_add]; rfl

private def homogOfAgl {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) :
    (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (Fin (d + 1) → ℤ) := by
  let f : (Fin (d + 1) → ℤ) →ₗ[ℤ] (Fin (d + 1) → ℤ) := {
    toFun := fun z => Fin.cons (z 0) (e.linear (fun r => z r.succ) + z 0 • e 0)
    map_add' := fun z₁ z₂ => by
      ext i; refine Fin.cases rfl (fun r => ?_) i
      have h1 : e.linear (fun s => z₁ s.succ + z₂ s.succ) =
          e.linear (fun s => z₁ s.succ) + e.linear (fun s => z₂ s.succ) :=
        e.linear.map_add (fun s => z₁ s.succ) (fun s => z₂ s.succ)
      simp only [Fin.cons_succ, Pi.add_apply, h1, add_smul]; abel
    map_smul' := fun c z => by
      ext i; refine Fin.cases rfl (fun r => ?_) i
      have h1 : e.linear (fun s => c * z s.succ) r = c * e.linear (fun s => z s.succ) r :=
        congrFun (e.linear.map_smul c (fun s => z s.succ)) r
      simp only [Fin.cons_succ, Pi.smul_apply, Pi.add_apply, RingHom.id_apply, smul_eq_mul, h1]
      ring }
  let g : (Fin (d + 1) → ℤ) →ₗ[ℤ] (Fin (d + 1) → ℤ) := {
    toFun := fun z => Fin.cons (z 0) (e.symm.linear (fun r => z r.succ) + z 0 • e.symm 0)
    map_add' := fun z₁ z₂ => by
      ext i; refine Fin.cases rfl (fun r => ?_) i
      have h1 : e.symm.linear (fun s => z₁ s.succ + z₂ s.succ) =
          e.symm.linear (fun s => z₁ s.succ) + e.symm.linear (fun s => z₂ s.succ) :=
        e.symm.linear.map_add (fun s => z₁ s.succ) (fun s => z₂ s.succ)
      simp only [Fin.cons_succ, Pi.add_apply, h1, add_smul]; abel
    map_smul' := fun c z => by
      ext i; refine Fin.cases rfl (fun r => ?_) i
      have h1 : e.symm.linear (fun s => c * z s.succ) r = c * e.symm.linear (fun s => z s.succ) r :=
        congrFun (e.symm.linear.map_smul c (fun s => z s.succ)) r
      simp only [Fin.cons_succ, Pi.smul_apply, Pi.add_apply, RingHom.id_apply, smul_eq_mul, h1]
      ring }
  have he_app : ∀ x : Lattice d, e x = e.linear x + e 0 := fun x => by
    simpa [vadd_eq_add] using e.map_vadd 0 x
  have hes_app : ∀ x : Lattice d, e.symm x = e.symm.linear x + e.symm 0 := fun x => by
    simpa [vadd_eq_add] using e.symm.map_vadd 0 x
  have he0 : e.symm.linear (e 0) + e.symm 0 = 0 := by
    rw [← hes_app (e 0), e.symm_apply_apply]
  have hes0 : e.linear (e.symm 0) + e 0 = 0 := by
    rw [← he_app (e.symm 0), e.apply_symm_apply]
  exact {
    f with
    invFun := g
    left_inv := fun z => by
      ext i; refine Fin.cases rfl (fun r => ?_) i
      change (e.symm.linear (e.linear (fun s => z s.succ) + z 0 • e 0) + z 0 • e.symm 0) r =
        z r.succ
      rw [map_add, map_smul]
      have h1 : e.symm.linear (e.linear fun s => z s.succ) = fun s => z s.succ :=
        e.linear.symm_apply_apply _
      have h2 : z 0 • e.symm.linear (e 0) + z 0 • e.symm 0 = 0 := by
        rw [← smul_add, he0, smul_zero]
      rw [h1, add_assoc, h2, add_zero]
    right_inv := fun z => by
      ext i; refine Fin.cases rfl (fun r => ?_) i
      change (e.linear (e.symm.linear (fun s => z s.succ) + z 0 • e.symm 0) + z 0 • e 0) r =
        z r.succ
      rw [map_add, map_smul]
      have h1 : e.linear (e.symm.linear fun s => z s.succ) = fun s => z s.succ :=
        e.linear.apply_symm_apply _
      have h2 : z 0 • e.linear (e.symm 0) + z 0 • e 0 = 0 := by
        rw [← smul_add, hes0, smul_zero]
      rw [h1, add_assoc, h2, add_zero] }

private lemma homogOfAgl_apply {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) (x : Lattice d) :
    homogOfAgl e (embedZ x) = embedZ (e x) := by
  have he : e x = e.linear x + e 0 := by simpa [vadd_eq_add] using e.map_vadd 0 x
  ext i; refine Fin.cases rfl (fun r => by simp [homogOfAgl, embedZ, he]) i

private lemma homogOfAgl_deg {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) (z : Fin (d + 1) → ℤ) :
    homogOfAgl e z 0 = z 0 := rfl

private def aglReal {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := by
  let M : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix' e.linear.toLinearMap
  let MR : Matrix (Fin d) (Fin d) ℝ := M.map (Int.cast : ℤ → ℝ)
  exact {
    toFun := fun x => MR.mulVec x + zVecR (e 0)
    linear := Matrix.toLin' MR
    map_vadd' := fun p v => by simp [vadd_eq_add, mulVec_add, add_assoc] }

private lemma aglReal_zVec {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) (x : Lattice d) :
    aglReal e (zVecR x) = zVecR (e x) := by
  have he : e x = e.linear x + e 0 := by simpa [vadd_eq_add] using e.map_vadd 0 x
  have hM : (LinearMap.toMatrix' e.linear.toLinearMap).mulVec x = e.linear x :=
    Matrix.toLin'_toMatrix' e.linear.toLinearMap |> fun h => congrFun (congrArg DFunLike.coe h) x
  ext r
  change ((LinearMap.toMatrix' e.linear.toLinearMap).map (Int.cast : ℤ → ℝ)).mulVec (zVecR x) r +
    (e 0 r : ℝ) = (e x r : ℝ)
  rw [he, Pi.add_apply, Int.cast_add, ← hM]
  simp [mulVec, dotProduct, zVecR]

private lemma hull_image_agl {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) (P Q : Points d)
    (hPQ : ∀ x, x ∈ P ↔ e x ∈ Q) :
    aglReal e '' hull P = hull Q := by
  unfold hull
  rw [(aglReal e).image_convexHull, ← Set.image_comp]
  congr 1; ext y
  simp only [Set.mem_image, Function.comp_apply, Finset.mem_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, (hPQ x).mp hx, (aglReal_zVec e x).symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨e.symm w, (hPQ _).mpr (by simpa using hw), ?_⟩
    change aglReal e (zVecR (e.symm w)) = zVecR w
    rw [aglReal_zVec, e.apply_symm_apply]

private lemma normVolume_agl {d : ℕ} (e : Lattice d ≃ᵃ[ℤ] Lattice d) (P Q : Points d)
    (hPQ : ∀ x, x ∈ P ↔ e x ∈ Q) :
    normVolume P = normVolume Q := by
  let M : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix' e.linear.toLinearMap
  let N : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix' e.linear.symm.toLinearMap
  have hMN : M * N = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have : e.linear.toLinearMap.comp e.linear.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e.linear.apply_symm_apply
    rw [this, LinearMap.toMatrix'_id]
  have hdet1 : |(M.det : ℝ)| = 1 := by
    have : M.det * N.det = 1 := by rw [← det_mul, hMN, det_one]
    have habs : |M.det| = 1 := by
      rcases Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ this) with h | h <;> rw [h] <;> norm_num
    exact_mod_cast habs
  let MR : Matrix (Fin d) (Fin d) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hMR : |LinearMap.det (Matrix.toLin' MR)| = 1 := by
    rw [LinearMap.det_toLin', show MR.det = (M.det : ℝ) by
      simpa [MR, RingHom.mapMatrix_apply] using ((Int.castRingHom ℝ).map_det M).symm, hdet1]
  have himg : hull Q = (zVecR (e 0) + ·) '' (Matrix.toLin' MR '' hull P) := by
    rw [← hull_image_agl e P Q hPQ]
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨MR.mulVec u, ⟨u, hu, rfl⟩, add_comm _ _⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, add_comm _ _⟩
  unfold normVolume
  rw [himg, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hMR]
  simp

private def stdSimplex0 (d : ℕ) : Set (Fin d → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

private lemma stdSimplex0_eq_hull (d : ℕ) :
    stdSimplex0 d = convexHull ℝ (insert (0 : Fin d → ℝ) (Set.range fun i : Fin d => Pi.single i 1)) := by
  apply Set.Subset.antisymm
  · intro u ⟨hu0, hus⟩
    let S : Finset (Fin (d + 1)) := univ
    let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i, u i) u
    let p : Fin (d + 1) → (Fin d → ℝ) := Fin.cons 0 (fun i => Pi.single i 1)
    have hsw : ∑ i : Fin (d + 1), w i = 1 := by rw [Fin.sum_univ_succ]; simp [w]
    have hm : S.centerMass w p ∈ convexHull ℝ
        (insert (0 : Fin d → ℝ) (Set.range fun i : Fin d => Pi.single i 1)) :=
      S.centerMass_mem_convexHull (fun i _ => Fin.cases (sub_nonneg.mpr hus) hu0 i)
        (by linarith)
        (fun i _ => Fin.cases (Set.mem_insert _ _) (fun j => Set.mem_insert_of_mem _ ⟨j, rfl⟩) i)
    have hcm : S.centerMass w p = u := by
      simp only [Finset.centerMass, S, hsw, inv_one, one_smul, Fin.sum_univ_succ, w, p,
        Fin.cons_zero, smul_zero, zero_add, Fin.cons_succ]
      ext j; simp [Pi.single_apply]
    rwa [hcm] at hm
  · refine convexHull_min ?_ ?_
    · rintro y (rfl | ⟨i, rfl⟩)
      · exact ⟨fun _ => le_rfl, by simp⟩
      · refine ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩
    · intro u ⟨hu0, hus⟩ v ⟨hv0, hvs⟩ a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hu0 i)) (mul_nonneg hb (hv0 i)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      nlinarith

private lemma volume_stdSimplex0 : ∀ d : ℕ,
    volume (stdSimplex0 d) = ENNReal.ofReal (1 / (d.factorial : ℝ))
  | 0 => by
      have : stdSimplex0 0 = Set.univ := by ext u; simp [stdSimplex0]
      rw [this, MeasureTheory.volume_pi, Measure.pi_univ]; simp
  | d + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      have hmp : MeasurePreserving e volume volume :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      have himg : e ⁻¹' {p : ℝ × (Fin d → ℝ) |
          p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ (fun v => (1 - p.1) • v) '' stdSimplex0 d} =
          stdSimplex0 (d + 1) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_setOf_eq, e, MeasurableEquiv.piFinSuccAbove_apply,
          Fin.insertNthEquiv_symm_apply, Set.mem_Icc, Set.mem_image, stdSimplex0,
          Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.succAbove_zero]
        constructor
        · rintro ⟨⟨h0, h1⟩, v, ⟨hv0, hvs⟩, hv⟩
          refine ⟨⟨h0, fun i => ?_⟩, ?_⟩
          · have hi : (1 - u 0) * v i = u i.succ := congrFun hv i
            rw [← hi]; exact mul_nonneg (sub_nonneg.mpr h1) (hv0 i)
          · have : ∑ i : Fin d, u i.succ = (1 - u 0) * ∑ i, v i := by
              rw [mul_sum]; exact sum_congr rfl fun i _ => (congrFun hv i).symm
            rw [this]
            have : (1 - u 0) * ∑ i, v i ≤ (1 - u 0) * 1 :=
              mul_le_mul_of_nonneg_left hvs (sub_nonneg.mpr h1)
            linarith
        · rintro ⟨⟨h0, hs⟩, hsum⟩
          have hrest : 0 ≤ ∑ i : Fin d, u i.succ := sum_nonneg fun i _ => hs i
          have h1 : u 0 ≤ 1 := by linarith
          refine ⟨⟨h0, h1⟩, ?_⟩
          by_cases hu1 : u 0 = 1
          · refine ⟨0, ⟨fun _ => le_rfl, by simp⟩, funext fun i => ?_⟩
            have hi0 : u i.succ = 0 :=
              le_antisymm ((single_le_sum (fun j _ => hs j) (mem_univ i)).trans (by linarith)) (hs i)
            change (1 - u 0) * 0 = u i.succ; simp [hi0]
          · have hp : 0 < 1 - u 0 := sub_pos.mpr (lt_of_le_of_ne h1 hu1)
            refine ⟨fun i => u i.succ / (1 - u 0),
              ⟨fun i => div_nonneg (hs i) hp.le, ?_⟩,
              funext fun i => by change (1 - u 0) * (u i.succ / (1 - u 0)) = u i.succ; exact mul_div_cancel₀ _ hp.ne'⟩
            rw [← sum_div, div_le_one hp]; linarith
      let T : Set (ℝ × (Fin d → ℝ)) :=
        {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ (fun v => (1 - p.1) • v) '' stdSimplex0 d}
      have hT_meas : MeasurableSet T := by
        have hopen : IsClosed T := by
          have : T = {p : ℝ × (Fin d → ℝ) |
              0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ p.1 + ∑ i, p.2 i ≤ 1} := by
            ext ⟨t, w⟩
            simp only [T, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_image, stdSimplex0]
            constructor
            · rintro ⟨⟨ht0, ht1⟩, v, ⟨hv0, hvs⟩, rfl⟩
              refine ⟨ht0, fun i => mul_nonneg (sub_nonneg.mpr ht1) (hv0 i), ?_⟩
              simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
              nlinarith
            · rintro ⟨ht0, hw0, hsum⟩
              have hws : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw0 i
              have ht1 : t ≤ 1 := by linarith
              refine ⟨⟨ht0, ht1⟩, ?_⟩
              by_cases h1 : t = 1
              · refine ⟨0, ⟨fun _ => le_rfl, by simp⟩, funext fun i => ?_⟩
                have : w i = 0 := le_antisymm
                  ((single_le_sum (fun j _ => hw0 j) (mem_univ i)).trans (by linarith)) (hw0 i)
                simp [h1, this]
              · have hp : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 h1)
                refine ⟨fun i => w i / (1 - t), ⟨fun i => div_nonneg (hw0 i) hp.le, ?_⟩,
                  funext fun i => by simp [mul_div_cancel₀ _ hp.ne']⟩
                rw [← sum_div, div_le_one hp]; linarith
          rw [this]
          have hc1 : IsClosed {p : ℝ × (Fin d → ℝ) | 0 ≤ p.1} :=
            isClosed_le continuous_const continuous_fst
          have hc2 : IsClosed {p : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ p.2 i} := by
            have : {p : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ p.2 i} =
                ⋂ i : Fin d, {p : ℝ × (Fin d → ℝ) | 0 ≤ p.2 i} := by ext p; simp
            rw [this]
            exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)
          have hc3 : IsClosed {p : ℝ × (Fin d → ℝ) | p.1 + ∑ i, p.2 i ≤ 1} :=
            isClosed_le (continuous_fst.add (continuous_finset_sum univ fun i _ =>
              (continuous_apply i).comp continuous_snd)) continuous_const
          exact hc1.inter (hc2.inter hc3)
        exact hopen.measurableSet
      rw [← himg, hmp.measure_preimage hT_meas.nullMeasurableSet]
      change (volume.prod volume) T = _
      rw [Measure.prod_apply hT_meas]
      have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) =
          if t ∈ Set.Icc (0 : ℝ) 1 then
            ENNReal.ofReal ((1 - t) ^ d * (1 / (d.factorial : ℝ)))
          else 0 := fun t => by
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · rw [if_pos ht]
          have hpre : Prod.mk t ⁻¹' T =
              ((1 - t) • (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) '' stdSimplex0 d := by
            ext w; simp only [Set.mem_preimage, T, Set.mem_setOf_eq, ht, true_and, Set.mem_image, LinearMap.smul_apply, LinearMap.id_apply]
          have hnn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          rw [hpre, Measure.addHaar_image_linearMap, LinearMap.det_smul, LinearMap.det_id,
            mul_one, Module.finrank_fin_fun, abs_of_nonneg (pow_nonneg hnn d),
            volume_stdSimplex0 d, ← ENNReal.ofReal_mul (pow_nonneg hnn d)]
        · rw [if_neg ht]
          have : Prod.mk t ⁻¹' T = ∅ := by ext w; simp only [Set.mem_preimage, T, Set.mem_setOf_eq, ht, false_and, Set.mem_empty_iff_false]
          simp [this]
      simp_rw [hslice]
      have hint : ∫⁻ t : ℝ, (if t ∈ Set.Icc (0 : ℝ) 1 then
          ENNReal.ofReal ((1 - t) ^ d * (1 / (d.factorial : ℝ))) else 0) =
          ∫⁻ t in Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal ((1 - t) ^ d * (1 / (d.factorial : ℝ))) := by
        rw [← lintegral_indicator measurableSet_Icc]
        congr 1; ext t; by_cases h : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [h]
      rw [hint, ← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (zero_le_one' ℝ),
          intervalIntegral.integral_mul_const]
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => -((1 - s) ^ (d + 1) / ((d : ℝ) + 1))) ((1 - t) ^ d) t := by
          intro t _
          have h1 := ((hasDerivAt_id t).const_sub 1).pow (d + 1)
          have h2 := (h1.div_const ((d : ℝ) + 1)).neg
          have h0 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          have h3 := ((h0.pow (d + 1)).div_const ((d : ℝ) + 1)).neg
          refine h3.congr_deriv ?_
          have hdp : ((d : ℝ) + 1) ≠ 0 := by positivity
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rw [← neg_div, div_eq_iff hdp]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (((continuous_const.sub continuous_id).pow d).intervalIntegrable 0 1)]
        simp [Nat.factorial_succ, mul_comm ((d : ℝ) + 1), div_div]
      · exact (((continuous_const.sub continuous_id).pow d).mul continuous_const).integrableOn_Icc
      · refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
        exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) d) (by positivity)

private lemma simplex_hull_eq {d : ℕ} (x : Fin (d + 1) → (Fin d → ℝ)) :
    convexHull ℝ (Set.range x) =
      (x 0 + ·) '' (Matrix.toLin' (edgeMatR x) '' stdSimplex0 d) := by
  let f : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := {
    toFun := fun u => Matrix.toLin' (edgeMatR x) u + x 0
    linear := Matrix.toLin' (edgeMatR x)
    map_vadd' := fun p v => by
      change Matrix.toLin' (edgeMatR x) (v + p) + x 0 =
        Matrix.toLin' (edgeMatR x) v + (Matrix.toLin' (edgeMatR x) p + x 0)
      rw [map_add, add_assoc] }
  have hf : convexHull ℝ (Set.range x) = f '' stdSimplex0 d := by
    rw [stdSimplex0_eq_hull, f.image_convexHull]
    congr 1; ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine Fin.cases ⟨0, Or.inl rfl, by simp [f]⟩ (fun j => ⟨Pi.single j 1, Or.inr ⟨j, rfl⟩, ?_⟩) i
      ext r; simp [f, edgeMatR, mulVec, dotProduct, Pi.single_apply]
    · rintro ⟨u, rfl | ⟨j, rfl⟩, rfl⟩
      · exact ⟨0, by simp [f]⟩
      · refine ⟨j.succ, ?_⟩
        ext r; simp [f, edgeMatR, mulVec, dotProduct, Pi.single_apply]
  rw [hf]; ext y; simp only [Set.mem_image]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨_, ⟨u, hu, rfl⟩, (add_comm _ _).trans h⟩, fun ⟨_, ⟨u, hu, rfl⟩, h⟩ => ⟨u, hu, (add_comm _ _).trans h⟩⟩

private lemma volume_simplex_real {d : ℕ} (x : Fin (d + 1) → (Fin d → ℝ)) :
    volume (convexHull ℝ (Set.range x)) =
      ENNReal.ofReal (|(edgeMatR x).det| / (d.factorial : ℝ)) := by
  rw [simplex_hull_eq, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin', volume_stdSimplex0,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

private lemma normVolume_simplex_real {d : ℕ} (x : Fin (d + 1) → (Fin d → ℝ)) :
    (d.factorial : ℝ) * (volume (convexHull ℝ (Set.range x))).toReal = |(edgeMatR x).det| := by
  have hfk : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [volume_simplex_real, ENNReal.toReal_ofReal (by positivity), mul_div_cancel₀ _ hfk]

private lemma normVolume_simplexZ {d : ℕ} (x : Fin (d + 1) → Lattice d) :
    (d.factorial : ℝ) * (volume (convexHull ℝ (Set.range fun i => zVecR (x i)))).toReal =
      ((homogMat x).det.natAbs : ℝ) := by
  rw [normVolume_simplex_real, ← det_homogMat_cast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private lemma mem_simplex_bary {d : ℕ} (x : Fin (d + 1) → (Fin d → ℝ)) (w : Fin d → ℝ) :
    w ∈ convexHull ℝ (Set.range x) ↔
      ∃ μ : Fin (d + 1) → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • x i = w := by
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, μ, hμ, hsum, rfl⟩
    classical
    refine ⟨fun i => if i ∈ s then μ i else 0,
      fun i => by by_cases h : i ∈ s <;> simp [h] <;> exact hμ i h,
      by simpa using hsum, ?_⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum (0 : Fin d → ℝ)]
    simp [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, vadd_eq_add, Finset.sum_ite]
  · rintro ⟨μ, hμ, hsum, rfl⟩
    refine ⟨univ, μ, fun i _ => hμ i, hsum, ?_⟩
    rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hsum (0 : Fin d → ℝ)]
    simp [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, vadd_eq_add]

private lemma volume_affine_hyperplane {d : ℕ} (a : Fin d → ℝ) (b : ℝ) (ha : a ≠ 0) :
    volume {w : Fin d → ℝ | ∑ i, a i * w i = b} = 0 := by
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin d, a i • LinearMap.proj i
  have hf_ne : f ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    intro h0
    have := congrFun (congrArg DFunLike.coe h0) (Pi.single i 1)
    simp [f, Pi.single_apply] at this
    exact hi this
  let K : Subspace ℝ (Fin d → ℝ) := LinearMap.ker f
  have hK_top : K ≠ ⊤ := by
    intro ht; apply hf_ne; refine LinearMap.ext fun w => ?_
    have hw : w ∈ K := by rw [ht]; exact Submodule.mem_top
    exact LinearMap.mem_ker.mp hw
  by_cases hex : ∃ w₀ : Fin d → ℝ, f w₀ = b
  · obtain ⟨w₀, hw₀⟩ := hex
    have hset : {w : Fin d → ℝ | ∑ i, a i * w i = b} = (w₀ + ·) '' (K : Set (Fin d → ℝ)) := by
      ext w; simp only [Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe, K, LinearMap.mem_ker]
      have hfw : ∀ u, f u = ∑ i, a i * u i := fun u => by simp [f]
      constructor
      · intro hw; exact ⟨w - w₀, by rw [map_sub, hfw, hw, hw₀, sub_self], by abel⟩
      · rintro ⟨u, hu, rfl⟩; rw [← hfw, map_add, hw₀, hu, add_zero]
    rw [hset, Set.image_add_left, measure_preimage_add]
    exact Measure.addHaar_submodule volume K hK_top
  · have : {w : Fin d → ℝ | ∑ i, a i * w i = b} = ∅ := by
      ext w; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hw; exact hex ⟨w, by simpa [f] using hw⟩
    simp [this]

private lemma bary_functional {d : ℕ} (x : Fin (d + 1) → Lattice d)
    (hdet : (homogMat x).det ≠ 0) :
    ∃ (L : Fin (d + 1) → (Fin d → ℝ) → ℝ) (A : Fin (d + 1) → Fin d → ℝ) (B : Fin (d + 1) → ℝ),
      (∀ i w, L i w = ∑ r, A i r * w r + B i) ∧
      (∀ w, ∑ i, L i w = 1) ∧
      (∀ w, ∑ i, L i w • zVecR (x i) = w) ∧
      (∀ (μ : Fin (d + 1) → ℝ) (w : Fin d → ℝ),
        ∑ i, μ i = 1 → ∑ i, μ i • zVecR (x i) = w → ∀ i, μ i = L i w) ∧
      (∀ (y : Lattice d) (i : Fin (d + 1)),
        ∃ c : ℤ, (c : ℝ) = ((homogMat x).det.natAbs : ℝ) * L i (zVecR y)) := by
  let MR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (homogMat x).map (Int.cast : ℤ → ℝ)
  have hMR_det : MR.det = ((homogMat x).det : ℝ) := by
    simpa [MR, RingHom.mapMatrix_apply] using ((Int.castRingHom ℝ).map_det (homogMat x)).symm
  have hMR_ne : MR.det ≠ 0 := by rw [hMR_det]; exact Int.cast_ne_zero.mpr hdet
  have hMR_u : IsUnit MR.det := isUnit_iff_ne_zero.mpr hMR_ne
  let N := MR⁻¹
  let A : Fin (d + 1) → Fin d → ℝ := fun i r => N i r.succ
  let B : Fin (d + 1) → ℝ := fun i => N i 0
  let L : Fin (d + 1) → (Fin d → ℝ) → ℝ := fun i w => ∑ r, A i r * w r + B i
  have hL_eq : ∀ i w, L i w = (N.mulVec (Fin.cons 1 w)) i := fun i w => by
    simp [L, A, B, mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
  have hmul : ∀ w : Fin d → ℝ, MR.mulVec (fun i => L i w) = Fin.cons 1 w := fun w => by
    simp_rw [hL_eq]
    rw [mulVec_mulVec, mul_nonsing_inv _ hMR_u, one_mulVec]
  refine ⟨L, A, B, fun _ _ => rfl, fun w => ?_, fun w => ?_, fun μ w hs hw i => ?_, fun y i => ?_⟩
  · have h0 := congrFun (hmul w) 0
    simpa [MR, homogMat, embedZ, mulVec, dotProduct] using h0
  · ext r
    have hr := congrFun (hmul w) r.succ
    simpa [MR, homogMat, embedZ, zVecR, mulVec, dotProduct, mul_comm] using hr
  · have hMμ : MR.mulVec μ = Fin.cons 1 w := by
      ext k; refine Fin.cases ?_ (fun r => ?_) k
      · simpa [MR, homogMat, embedZ, mulVec, dotProduct] using hs
      · have := congrFun hw r
        simpa [MR, homogMat, embedZ, zVecR, mulVec, dotProduct, mul_comm] using this
    rw [hL_eq, ← hMμ, mulVec_mulVec, nonsing_inv_mul _ hMR_u, one_mulVec]
  · let sgn : ℤ := if 0 ≤ (homogMat x).det then 1 else -1
    refine ⟨sgn * ((homogMat x).adjugate.mulVec (embedZ y)) i, ?_⟩
    have hadj : MR.adjugate * MR = MR.det • 1 := adjugate_mul MR
    have hN : MR.det • N = MR.adjugate := by
      calc MR.det • N = (MR.det • (1 : Matrix _ _ ℝ)) * N := by simp
        _ = MR.adjugate * (MR * N) := by rw [← hadj, Matrix.mul_assoc]
        _ = MR.adjugate := by rw [mul_nonsing_inv _ hMR_u, Matrix.mul_one]
    have hnat : ((homogMat x).det.natAbs : ℝ) = (sgn : ℝ) * MR.det := by
      rw [hMR_det]
      have hz : ((homogMat x).det.natAbs : ℤ) = sgn * (homogMat x).det := by
        rw [Int.natCast_natAbs]
        by_cases h : 0 ≤ (homogMat x).det
        · simp [sgn, h, abs_of_nonneg h]
        · simp [sgn, h, abs_of_neg (lt_of_not_ge h)]
      have hzr := congrArg (Int.cast : ℤ → ℝ) hz
      rw [Int.cast_natCast, Int.cast_mul] at hzr; exact hzr
    have hadj_cast : MR.adjugate = (homogMat x).adjugate.map (Int.cast : ℤ → ℝ) := by
      ext a b
      have := congrFun (congrFun ((Int.castRingHom ℝ).map_adjugate (homogMat x)) a) b
      simpa [MR, RingHom.mapMatrix_apply] using this.symm
    have hcons : (Fin.cons 1 (zVecR y) : Fin (d + 1) → ℝ) = zVecR (embedZ y) := by
      ext k; refine Fin.cases (by simp [embedZ, zVecR]) (fun _ => rfl) k
    rw [hL_eq, hnat, mul_assoc, hcons]
    have h1 : MR.det * (N.mulVec (zVecR (embedZ y))) i =
        (MR.adjugate.mulVec (zVecR (embedZ y))) i := by
      rw [← hN]; simp [smul_mulVec]
    rw [h1, hadj_cast]
    simp [mulVec, dotProduct, zVecR]

private lemma isCompact_convexHull_finite {d : ℕ} {s : Set (Fin d → ℝ)} (hs : s.Finite) :
    IsCompact (convexHull ℝ s) := by
  classical
  let _ : Fintype s := hs.fintype
  have heq : convexHull ℝ s =
      (fun w : s → ℝ => ∑ p : s, w p • p.1) '' (stdSimplex ℝ s) := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · intro q hq
        refine ⟨Pi.single ⟨q, hq⟩ 1, ⟨fun p => by by_cases h : p = ⟨q, hq⟩ <;> simp [h],
          by simp⟩, by simp [Pi.single_apply]⟩
      · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
        refine ⟨a • w₁ + b • w₂, convex_stdSimplex ℝ s hw₁ hw₂ ha hb hab, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, add_smul, mul_smul, sum_add_distrib, ← smul_sum,
          smul_eq_mul]
    · rintro _ ⟨w, ⟨hw0, hw1⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun p _ => hw0 p) hw1
        (fun p _ => subset_convexHull ℝ s p.2)
  rw [heq]
  exact (isCompact_stdSimplex ℝ s).image
    (continuous_finset_sum univ fun p _ => (continuous_apply p).smul continuous_const)

private lemma isCompact_hull {d : ℕ} (P : Points d) : IsCompact (hull P) :=
  isCompact_convexHull_finite (P.finite_toSet.image fun z : Lattice d => fun i => (z i : ℝ))

private lemma beyond_facet_bound {d : ℕ} (x : Fin (d + 1) → Lattice d)
    (hdet : (homogMat x).det ≠ 0) (P : Points d) (hxP : ∀ i, x i ∈ P)
    (y : Lattice d) (hyP : y ∈ P) (c : Fin (d + 1) → ℤ)
    (hc : ∀ i, (c i : ℝ) = ((homogMat x).det.natAbs : ℝ) *
      (bary_functional x hdet).choose i (zVecR y)) :
    let q : ℕ := (homogMat x).det.natAbs
    ∑ i, c i = (q : ℤ) ∧
      q + (∑ i ∈ univ.filter (fun i => c i < 0), (-c i).toNat) ≤ Nat.floor (normVolume P) ∧
      (∑ i, (c i).natAbs ≤ 2 * Nat.floor (normVolume P)) ∧
      ((∀ i, 0 ≤ c i) → zVecR y ∈ convexHull ℝ (Set.range fun i => zVecR (x i))) := by
  classical
  let L := (bary_functional x hdet).choose
  have hbf := (bary_functional x hdet).choose_spec
  change ∃ (A : Fin (d + 1) → Fin d → ℝ) (B : Fin (d + 1) → ℝ),
    (∀ i w, L i w = (∑ r, A i r * w r) + B i) ∧
    (∀ w, ∑ i, L i w = 1) ∧
    (∀ w, ∑ i, L i w • zVecR (x i) = w) ∧
    (∀ (μ : Fin (d + 1) → ℝ) (w : Fin d → ℝ), ∑ i, μ i = 1 → ∑ i, μ i • zVecR (x i) = w →
      ∀ i, μ i = L i w) ∧ _ at hbf
  obtain ⟨A, B, hLA, hsum1, hcomb, huniq, _⟩ := hbf
  intro q
  have hq_pos : 0 < q := Int.natAbs_pos.mpr hdet
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hc_sum : ∑ i, c i = (q : ℤ) := by
    have : ((∑ i, c i : ℤ) : ℝ) = (q : ℝ) := by
      rw [Int.cast_sum]; simp_rw [hc]; rw [← mul_sum, hsum1, mul_one]
    exact_mod_cast this
  let S : Set (Fin d → ℝ) := convexHull ℝ (Set.range fun i => zVecR (x i))
  let Si : Fin (d + 1) → Set (Fin d → ℝ) := fun i =>
    convexHull ℝ (Set.range (Function.update (fun j => zVecR (x j)) i (zVecR y)))
  let neg : Finset (Fin (d + 1)) := univ.filter fun i => c i < 0
  have hsub_S : S ⊆ hull P :=
    convexHull_mono (by rintro _ ⟨i, rfl⟩; exact ⟨x i, hxP i, rfl⟩)
  have hsub_Si : ∀ i, Si i ⊆ hull P := fun i =>
    convexHull_mono (by
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj; simpa using ⟨y, hyP, rfl⟩
      · simpa [Function.update_of_ne hj] using ⟨x j, hxP j, rfl⟩)
  have hSi_bary : ∀ i ∈ neg, ∀ w ∈ Si i,
      L i w ≤ 0 ∧ ∀ j ≠ i, L i (zVecR y) * L j w ≤ L j (zVecR y) * L i w := by
    intro i hi w hw
    have hci : c i < 0 := (mem_filter.mp hi).2
    have hLi : L i (zVecR y) < 0 := by
      have : (c i : ℝ) < 0 := Int.cast_lt_zero.mpr hci
      rw [hc i] at this; nlinarith
    obtain ⟨β, hβ0, hβs, rfl⟩ := (mem_simplex_bary _ _).mp hw
    let ν : Fin (d + 1) → ℝ := fun k =>
      β i * L k (zVecR y) + if k = i then 0 else β k
    have hνs : ∑ k, ν k = 1 := by
      simp only [ν, sum_add_distrib, ← mul_sum, hsum1, mul_one]
      have hite : (∑ k : Fin (d + 1), if k = i then (0 : ℝ) else β k) = ∑ k ∈ univ.erase i, β k := by
        rw [← add_sum_erase univ (fun k => if k = i then (0 : ℝ) else β k) (mem_univ i), if_pos rfl, zero_add]
        exact sum_congr rfl fun k hk => if_neg (ne_of_mem_erase hk)
      rw [hite]
      have hβe : β i + ∑ k ∈ univ.erase i, β k = 1 := (add_sum_erase univ β (mem_univ i)).trans hβs
      linarith
    have hνc : ∑ k, ν k • zVecR (x k) =
        ∑ k, β k • Function.update (fun j => zVecR (x j)) i (zVecR y) k := by
      have h1 : ∑ k, (β i * L k (zVecR y)) • zVecR (x k) = β i • zVecR y := by
        simp_rw [mul_smul]; rw [← smul_sum, hcomb]
      have h2 : ∑ k, (if k = i then (0 : ℝ) else β k) • zVecR (x k) =
          ∑ k ∈ univ.erase i, β k • Function.update (fun j => zVecR (x j)) i (zVecR y) k := by
        rw [← add_sum_erase univ (fun k => (if k = i then (0 : ℝ) else β k) • zVecR (x k)) (mem_univ i),
          if_pos rfl, zero_smul, zero_add]
        refine sum_congr rfl fun k hk => ?_
        have hne : k ≠ i := ne_of_mem_erase hk
        rw [if_neg hne, Function.update_of_ne hne]
      simp only [ν, add_smul, sum_add_distrib]
      rw [h1, h2, ← add_sum_erase univ
        (fun k => β k • Function.update (fun j => zVecR (x j)) i (zVecR y) k) (mem_univ i),
        Function.update_self]
    have hLw : ∀ k, L k (∑ m, β m • Function.update (fun j => zVecR (x j)) i (zVecR y) m) = ν k :=
      fun k => (huniq ν _ hνs hνc k).symm
    refine ⟨?_, fun j hji => ?_⟩
    · rw [hLw i]; simp only [ν, ↓reduceIte, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hβ0 i) hLi.le
    · rw [hLw i, hLw j]; simp only [ν, ↓reduceIte, add_zero, if_neg hji]
      have : 0 ≤ β j * (-L i (zVecR y)) := mul_nonneg (hβ0 j) (neg_nonneg.mpr hLi.le)
      linarith
  have hA_ne : ∀ (α : Fin (d + 1) → ℝ), (∃ i j, α i ≠ α j) → (∑ k, α k • A k) ≠ 0 := by
    intro α ⟨i, j, hij⟩ h0
    have hconst : ∀ w, ∑ k, α k * L k w = ∑ k, α k * B k := fun w => by
      simp_rw [hLA]; simp only [mul_add, sum_add_distrib]
      have : ∑ k, α k * ∑ r, A k r * w r = ∑ r, (∑ k, α k * A k r) * w r := by
        calc ∑ k, α k * ∑ r, A k r * w r = ∑ k, ∑ r, α k * (A k r * w r) := by simp_rw [mul_sum]
          _ = ∑ r, ∑ k, α k * (A k r * w r) := Finset.sum_comm
          _ = ∑ r, (∑ k, α k * A k r) * w r := by simp_rw [sum_mul, mul_assoc]
      have h0r : ∀ r, ∑ k, α k * A k r = 0 := fun r => by
        simpa [Pi.smul_apply] using congrFun h0 r
      simp [this, h0r]
    have hLx : ∀ m k, L k (zVecR (x m)) = if k = m then 1 else 0 := fun m k =>
      (huniq (fun l => if l = m then 1 else 0) (zVecR (x m)) (by simp) (by simp [ite_smul]) k).symm
    have hi := hconst (zVecR (x i)); have hj := hconst (zVecR (x j))
    simp only [hLx, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at hi hj
    exact hij (hi.trans hj.symm)
  have hae_S : ∀ i ∈ neg, volume (S ∩ Si i) = 0 := fun i hi => by
    refine measure_mono_null (fun w ⟨hwS, hwSi⟩ => ?_)
      (volume_affine_hyperplane (A i) (-B i) ?_)
    · obtain ⟨μ, hμ0, hμs, rfl⟩ := (mem_simplex_bary _ _).mp hwS
      have hge : 0 ≤ L i (∑ k, μ k • zVecR (x k)) := (huniq μ _ hμs rfl i) ▸ hμ0 i
      have hle := (hSi_bary i hi _ hwSi).1
      have h0 : L i (∑ k, μ k • zVecR (x k)) = 0 := le_antisymm hle hge
      rw [hLA i] at h0; change ∑ r, A i r * _ = -B i; linarith
    · have := hA_ne (fun k => if k = i then 1 else 0) ?_
      · simpa using this
      · have hex : ∃ j : Fin (d + 1), j ≠ i := by
          have hci : c i < 0 := (mem_filter.mp hi).2
          by_contra hall; push_neg at hall
          have : ∑ k, c k = c i := by
            rw [Finset.sum_eq_single i]; intro k _ hk; exact absurd (hall k) hk; simp
          omega
        obtain ⟨j, hj⟩ := hex; exact ⟨i, j, by simp [hj]⟩
  have hae_ij : ∀ i ∈ neg, ∀ j ∈ neg, i ≠ j → volume (Si i ∩ Si j) = 0 := by
    intro i hi j hj hij
    have hLi : L i (zVecR y) < 0 := by
      have : (c i : ℝ) < 0 := Int.cast_lt_zero.mpr (mem_filter.mp hi).2
      rw [hc i] at this; nlinarith
    have hLj : L j (zVecR y) < 0 := by
      have : (c j : ℝ) < 0 := Int.cast_lt_zero.mpr (mem_filter.mp hj).2
      rw [hc j] at this; nlinarith
    let a : Fin d → ℝ := fun r => L i (zVecR y) * A j r - L j (zVecR y) * A i r
    let b : ℝ := -(L i (zVecR y) * B j - L j (zVecR y) * B i)
    refine measure_mono_null (fun w ⟨hwi, hwj⟩ => ?_) (volume_affine_hyperplane a b ?_)
    · have h1 := (hSi_bary i hi w hwi).2 j hij.symm
      have h2 := (hSi_bary j hj w hwj).2 i hij
      have heq : L i (zVecR y) * L j w - L j (zVecR y) * L i w = 0 := by linarith
      rw [hLA j w, hLA i w] at heq
      change ∑ r, a r * w r = b
      have : ∑ r, a r * w r =
          L i (zVecR y) * (∑ r, A j r * w r) - L j (zVecR y) * (∑ r, A i r * w r) := by
        simp only [a, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
      rw [this]; dsimp only [b]; linarith
    · let α : Fin (d + 1) → ℝ := fun k =>
        if k = j then L i (zVecR y) else if k = i then -L j (zVecR y) else 0
      have hα : ∃ u v, α u ≠ α v := ⟨j, i, by simp [α, hij, hij.symm]; linarith⟩
      have hne := hA_ne α hα
      intro ha0; apply hne; ext r
      have := congrFun ha0 r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, α]
      rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij, mem_univ i⟩)]
      simp only [↓reduceIte, if_neg hij, a, Pi.zero_apply] at this ⊢
      have h0 : ∑ k ∈ (univ.erase j).erase i,
          (if k = j then L i (zVecR y) else if k = i then -L j (zVecR y) else 0) * A k r = 0 :=
        sum_eq_zero fun k hk => by
          simp [ne_of_mem_erase hk, ne_of_mem_erase (mem_of_mem_erase hk)]
      rw [h0]; linarith
  have hSi_vol : ∀ i ∈ neg,
      (d.factorial : ℝ) * (volume (Si i)).toReal = ((-c i).toNat : ℝ) := by
    intro i hi
    have hci : c i < 0 := (mem_filter.mp hi).2
    let x' : Fin (d + 1) → Lattice d := Function.update x i y
    have hSi_eq : Si i = convexHull ℝ (Set.range fun j => zVecR (x' j)) := by
      have hfn : Function.update (fun j => zVecR (x j)) i (zVecR y) = fun j => zVecR (x' j) := by
        ext j r; by_cases h : j = i <;> simp [x', h]
      dsimp only [Si]; rw [hfn]
    rw [hSi_eq, normVolume_simplexZ]
    let MR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (homogMat x).map (Int.cast : ℤ → ℝ)
    let MR' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (homogMat x').map (Int.cast : ℤ → ℝ)
    let C : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun k j =>
      if j = i then L k (zVecR y) else if k = j then 1 else 0
    have hprod : MR * C = MR' := by
      ext r j
      by_cases hj : j = i
      · subst hj
        rw [mul_apply]
        have hlhs : ∑ k, MR r k * C k j = ∑ k, ((embedZ (x k) r : ℤ) : ℝ) * L k (zVecR y) :=
          sum_congr rfl fun k _ => by simp [C, MR, homogMat]
        have hrhs : MR' r j = ((embedZ y r : ℤ) : ℝ) := by simp [MR', x', homogMat]
        rw [hlhs, hrhs]
        refine Fin.cases ?_ (fun s => ?_) r
        · simp only [embedZ, Fin.cons_zero, Int.cast_one, one_mul]; exact hsum1 (zVecR y)
        · have hs := congrFun (hcomb (zVecR y)) s
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zVecR] at hs
          simp only [embedZ, Fin.cons_succ]
          exact (sum_congr rfl fun k _ => mul_comm _ _).trans hs
      · rw [mul_apply, Finset.sum_eq_single j]
        · simp [C, hj, MR, MR', x', homogMat, Function.update_of_ne hj]
        · intro k _ hk; simp [C, hj, hk]
        · simp
    have hC_det : C.det = L i (zVecR y) := by
      classical
      let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i
      let C' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := C.submatrix σ σ
      have hss : C'.det = C.det := by
        simp [C', det_submatrix_equiv_self]
      rw [← hss, det_succ_row_zero, Fin.sum_univ_succ]
      have hrest : ∀ j : Fin d, C' 0 j.succ = 0 := fun j => by
        have h1 : σ j.succ ≠ i := fun h => Fin.succ_ne_zero j (σ.injective (h.trans (Equiv.swap_apply_left 0 i).symm))
        have h2 : σ 0 ≠ σ j.succ := fun h => Fin.succ_ne_zero j (σ.injective h).symm
        change (if σ j.succ = i then L (σ 0) (zVecR y) else if σ 0 = σ j.succ then 1 else 0) = 0
        rw [if_neg h1, if_neg h2]
      have hsub1 : C'.submatrix Fin.succ (Fin.succAbove 0) = 1 := by
        ext a b
        have h1 : σ b.succ ≠ i := fun h =>
          Fin.succ_ne_zero b (σ.injective (h.trans (Equiv.swap_apply_left 0 i).symm))
        change (if σ b.succ = i then L (σ a.succ) (zVecR y) else if σ a.succ = σ b.succ then 1 else 0) = _
        rw [if_neg h1]; simp [σ.injective.eq_iff, Fin.succ_inj, Matrix.one_apply]
      have h00 : C' 0 0 = L i (zVecR y) := by
        change (if σ 0 = i then L (σ 0) (zVecR y) else _) = _
        have hs0 : σ 0 = i := Equiv.swap_apply_left 0 i
        rw [hs0, if_pos rfl]
      simp only [hrest, hsub1, h00, mul_zero, zero_mul, sum_const_zero, add_zero, det_one, mul_one, Fin.val_zero, pow_zero, one_mul]
    have hdet' : |((homogMat x').det : ℝ)| = -(c i : ℝ) := by
      have h1 : MR'.det = MR.det * C.det := by rw [← hprod, det_mul]
      have hMR : |MR.det| = (q : ℝ) := by
        rw [show MR.det = ((homogMat x).det : ℝ) by
          simpa [MR, RingHom.mapMatrix_apply] using ((Int.castRingHom ℝ).map_det (homogMat x)).symm,
          ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have hMR' : MR'.det = ((homogMat x').det : ℝ) := by
        simpa [MR', RingHom.mapMatrix_apply] using ((Int.castRingHom ℝ).map_det (homogMat x')).symm
      rw [← hMR', h1, abs_mul, hMR, hC_det, abs_of_neg (by
        have : (c i : ℝ) < 0 := Int.cast_lt_zero.mpr hci; rw [hc i] at this; nlinarith),
        mul_neg, ← hc i]
    have hnat' : ((homogMat x').det.natAbs : ℝ) = |((homogMat x').det : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hto : ((-c i).toNat : ℝ) = -(c i : ℝ) := by
      have : ((-c i).toNat : ℤ) = -c i := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hnat', hdet', hto]
  have hS_meas : MeasurableSet S :=
    (isCompact_convexHull_finite (Set.finite_range _)).isClosed.measurableSet
  have hSi_meas : ∀ i, MeasurableSet (Si i) := fun i =>
    (isCompact_convexHull_finite (Set.finite_range _)).isClosed.measurableSet
  have hp_fin : volume (hull P) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono
      (Metric.isBounded_iff_subset_closedBall 0 |>.mp
        ((isCompact_hull P).isBounded) |> Classical.choose_spec))
    exact ProperSpace.isCompact_closedBall _ _ |>.measure_lt_top.ne
  have hvol_ge : (q : ℝ) + ∑ i ∈ neg, ((-c i).toNat : ℝ) ≤ normVolume P := by
    let U : Set (Fin d → ℝ) := S ∪ ⋃ i ∈ neg, Si i
    have hU_sub : U ⊆ hull P :=
      Set.union_subset hsub_S (Set.iUnion₂_subset fun i _ => hsub_Si i)
    have hbiU_vol : volume (⋃ i ∈ neg, Si i) = ∑ i ∈ neg, volume (Si i) :=
      measure_biUnion_finset₀
        (fun i hi j hj hij => hae_ij i hi j hj hij)
        (fun i _ => (hSi_meas i).nullMeasurableSet)
    have hU_vol : volume U = volume S + ∑ i ∈ neg, volume (Si i) := by
      rw [← hbiU_vol]
      have hnull : volume (S ∩ ⋃ i ∈ neg, Si i) = 0 := by
        rw [Set.inter_iUnion₂]
        exact (measure_biUnion_null_iff neg.finite_toSet.countable).mpr hae_S
      exact measure_union₀ (Finset.measurableSet_biUnion neg fun i _ => hSi_meas i).nullMeasurableSet hnull
    have hle : volume U ≤ volume (hull P) := measure_mono hU_sub
    have hfinS : volume S ≠ ⊤ := ne_top_of_le_ne_top hp_fin (measure_mono hsub_S)
    have hfinSi : ∀ i ∈ neg, volume (Si i) ≠ ⊤ :=
      fun i _ => ne_top_of_le_ne_top hp_fin (measure_mono (hsub_Si i))
    have htr := ENNReal.toReal_mono hp_fin hle
    rw [hU_vol, ENNReal.toReal_add hfinS (ENNReal.sum_ne_top.mpr hfinSi),
      ENNReal.toReal_sum hfinSi] at htr
    have hmul := mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg d.factorial)
    rw [mul_add, mul_sum, normVolume_simplexZ x] at hmul
    rwa [sum_congr rfl fun i hi => hSi_vol i hi] at hmul
  have hv_nn : 0 ≤ normVolume P := by unfold normVolume; positivity
  have hfl : q + ∑ i ∈ neg, (-c i).toNat ≤ Nat.floor (normVolume P) :=
    Nat.le_floor (by exact_mod_cast hvol_ge)
  refine ⟨hc_sum, hfl, ?_, fun hnn => ?_⟩
  · let pos : Finset (Fin (d + 1)) := univ.filter fun i => 0 ≤ c i
    have hpart : ∑ i, c i = ∑ i ∈ pos, c i + ∑ i ∈ neg, c i := by
      rw [← sum_union (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
      congr 1; ext i; simp only [pos, neg, mem_union, mem_filter, mem_univ, true_and]; exact ⟨fun _ => le_or_gt 0 (c i), fun _ => trivial⟩
    have habs : (∑ i, (c i).natAbs : ℤ) = ∑ i ∈ pos, c i - ∑ i ∈ neg, c i := by
      have hab : ∀ i, |c i| = if 0 ≤ c i then c i else -c i := fun i => by
        split_ifs with h
        · exact abs_of_nonneg h
        · exact abs_of_neg (lt_of_not_ge h)
      simp only [Nat.cast_sum, Int.natCast_natAbs, hab]
      rw [← sum_filter_add_sum_filter_not univ (fun i => 0 ≤ c i)]
      have hn : univ.filter (fun i => ¬ 0 ≤ c i) = neg := by ext i; simp [neg]
      have h1 : ∑ i ∈ pos, (if 0 ≤ c i then c i else -c i) = ∑ i ∈ pos, c i :=
        sum_congr rfl fun i hi => if_pos (mem_filter.mp hi).2
      have h2 : ∑ i ∈ neg, (if 0 ≤ c i then c i else -c i) = -∑ i ∈ neg, c i := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i hi => if_neg (not_le.mpr (mem_filter.mp hi).2)
      change ∑ i ∈ pos, _ + _ = _; rw [hn, h1, h2, sub_eq_add_neg]
    have hneg_sum : (∑ i ∈ neg, (-c i).toNat : ℤ) = -∑ i ∈ neg, c i := by
      push_cast; rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => Int.toNat_of_nonneg (by have := (mem_filter.mp hi).2; omega)
    have hfl_z : (q : ℤ) + (∑ i ∈ neg, (-c i).toNat : ℤ) ≤ (Nat.floor (normVolume P) : ℤ) := by
      exact_mod_cast hfl
    have : (∑ i, (c i).natAbs : ℤ) ≤ 2 * (Nat.floor (normVolume P) : ℤ) := by omega
    exact_mod_cast this
  · refine (mem_simplex_bary _ _).mpr ⟨fun i => L i (zVecR y), fun i => ?_,
      hsum1 _, hcomb _⟩
    have : (0 : ℝ) ≤ (c i : ℝ) := Int.cast_nonneg_iff.mpr (hnn i)
    rw [hc i] at this
    exact nonneg_of_mul_nonneg_right this hqr

private lemma hull_subset_has_simplex {d : ℕ} (P : Points d) (hpos : 0 < normVolume P) :
    ∃ x : Fin (d + 1) → Lattice d, (∀ i, x i ∈ P) ∧ (homogMat x).det ≠ 0 := by
  let S : Set (Fin d → ℝ) := (fun z : Lattice d => zVecR z) '' (P : Set (Lattice d))
  have hspan : affineSpan ℝ S = ⊤ := by
    by_contra hne
    have hvol0 : volume (affineSpan ℝ S : Set (Fin d → ℝ)) = 0 :=
      MeasureTheory.Measure.addHaar_affineSubspace volume (affineSpan ℝ S) hne
    have h0 : volume (hull P) = 0 :=
      measure_mono_null (convexHull_subset_affineSpan S) hvol0
    unfold normVolume at hpos
    simp [h0] at hpos
  obtain ⟨s, hsS, htot, hind⟩ := exists_affineIndependent ℝ (Fin d → ℝ) S
  rw [hspan] at htot
  have hfin : s.Finite := (P.finite_toSet.image _).subset hsS
  let _ : Fintype s := hfin.fintype
  have hcard : Fintype.card s = d + 1 := by
    have hne_s : Nonempty s := by
      by_contra he; rw [not_nonempty_iff] at he
      have hs0 : s = ∅ := Set.eq_empty_of_isEmpty s
      rw [hs0] at htot
      have hbot : affineSpan ℝ (∅ : Set (Fin d → ℝ)) = ⊥ :=
        le_bot_iff.mp ((affineSpan_le (k := ℝ) (s := ∅) (Q := ⊥)).mpr (Set.empty_subset _))
      rw [hbot] at htot
      exact False.elim (by
        have h0 : (0 : Fin d → ℝ) ∈ (⊥ : AffineSubspace ℝ (Fin d → ℝ)) :=
          htot.symm ▸ AffineSubspace.mem_top ℝ (Fin d → ℝ) 0
        exact Set.notMem_empty 0 h0)
    have h1 := AffineIndependent.finrank_vectorSpan hind
      (Nat.sub_add_cancel (Fintype.card_pos (α := s))).symm
    rw [Subtype.range_coe, ← direction_affineSpan, htot, AffineSubspace.direction_top,
      finrank_top, Module.finrank_fin_fun] at h1
    have : 1 ≤ Fintype.card s := Fintype.card_pos
    omega
  let es : Fin (d + 1) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hchoose : ∀ i : Fin (d + 1), ∃ z ∈ P, zVecR z = (es i).1 := fun i => by
    simpa [S] using hsS (es i).2
  let x : Fin (d + 1) → Lattice d := fun i => (hchoose i).choose
  refine ⟨x, fun i => (hchoose i).choose_spec.1, fun hdet0 => ?_⟩
  have hR0 : (edgeMatR (fun i => zVecR (x i))).det = 0 := by
    rw [← det_homogMat_cast, hdet0, Int.cast_zero]
  have hx_eq : ∀ i, zVecR (x i) = (es i).1 := fun i => (hchoose i).choose_spec.2
  have hind' : AffineIndependent ℝ (fun i => zVecR (x i)) := by
    have hfun : (fun i => zVecR (x i)) = ((↑) : s → Fin d → ℝ) ∘ es := funext hx_eq
    rw [hfun]; exact hind.comp_embedding es.toEmbedding
  have hli : LinearIndependent ℝ (fun j : Fin d => zVecR (x j.succ) - zVecR (x 0)) := by
    have h0 := (affineIndependent_iff_linearIndependent_vsub ℝ
      (fun i => zVecR (x i)) (0 : Fin (d + 1))).mp hind'
    exact h0.comp (fun j : Fin d => (⟨j.succ, Fin.succ_ne_zero j⟩ : {i : Fin (d + 1) // i ≠ 0}))
      (fun _ _ hab => Fin.succ_inj.mp (congrArg Subtype.val hab))
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hR0
  have hcomb : ∑ j : Fin d, v j • (zVecR (x j.succ) - zVecR (x 0)) = 0 := by
    ext r; simpa [edgeMatR, mulVec, dotProduct, mul_comm] using congrFun hv0 r
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli v hcomb))

private def affine_hyperplane_subspace {d : ℕ} (a : Fin d → ℝ) (b : ℝ) :
    AffineSubspace ℝ (Fin d → ℝ) where
  carrier := {p | (∑ r, a r * p r) + b = 0}
  smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h1 h2 h3 => by
    change (∑ r, a r * p₁ r) + b = 0 at h1
    change (∑ r, a r * p₂ r) + b = 0 at h2
    change (∑ r, a r * p₃ r) + b = 0 at h3
    change (∑ r, a r * (c * (p₁ r - p₂ r) + p₃ r)) + b = 0
    have hlin : ∑ r, a r * (c * (p₁ r - p₂ r) + p₃ r) =
        c * (∑ r, a r * p₁ r - ∑ r, a r * p₂ r) + ∑ r, a r * p₃ r := by
      calc ∑ r, a r * (c * (p₁ r - p₂ r) + p₃ r)
          = ∑ r, (c * (a r * p₁ r - a r * p₂ r) + a r * p₃ r) :=
            sum_congr rfl fun r _ => by ring
        _ = c * (∑ r, a r * p₁ r - ∑ r, a r * p₂ r) + ∑ r, a r * p₃ r := by
            rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    have e1 : ∑ r, a r * p₁ r = -b := by linarith
    have e2 : ∑ r, a r * p₂ r = -b := by linarith
    rw [hlin, e1, e2]; linarith

private lemma exists_facet_simplex_of_span_top {d : ℕ}
    (Z : Points d) (hZ : Z.Nonempty) (y : Lattice d)
    (a : Fin d → ℝ) (b : ℝ)
    (hZ0 : ∀ z ∈ Z, (∑ r, a r * zVecR z r) + b = 0)
    (hly : (∑ r, a r * zVecR y r) + b < 0)
    (hV : vectorSpan ℝ (insert (zVecR y) ((fun z : Lattice d => zVecR z) '' (Z : Set (Lattice d)))) = ⊤) :
    ∃ w : Fin d → Lattice d, (∀ j, w j ∈ Z) ∧
      (homogMat (Fin.cons (α := fun _ => Lattice d) y w)).det ≠ 0 := by
  classical
  let SZ : Set (Fin d → ℝ) := (fun z : Lattice d => zVecR z) '' (Z : Set (Lattice d))
  obtain ⟨z₀, hz₀⟩ := hZ
  obtain ⟨s, hsSZ, hsp_s, hind_s⟩ := exists_affineIndependent ℝ (Fin d → ℝ) SZ
  let _ : Fintype s := ((Z.finite_toSet.image (fun z : Lattice d => zVecR z)).subset hsSZ).fintype
  have hmem_ah : ∀ p : Fin d → ℝ, p ∈ affine_hyperplane_subspace a b ↔ (∑ r, a r * p r) + b = 0 :=
    fun _ => Iff.rfl
  have hy_not : zVecR y ∉ affineSpan ℝ SZ := fun hm =>
    hly.ne ((hmem_ah _).mp ((affineSpan_le (k := ℝ) (s := SZ) (Q := affine_hyperplane_subspace a b)).mpr
      (by rintro _ ⟨z, hz, rfl⟩; exact (hmem_ah _).mpr (hZ0 z hz)) hm))
  have hs_ne : s.Nonempty := by
    by_contra he; rw [Set.not_nonempty_iff_eq_empty] at he
    have hm : zVecR z₀ ∈ affineSpan ℝ (∅ : Set (Fin d → ℝ)) :=
      he ▸ hsp_s ▸ subset_affineSpan ℝ SZ ⟨z₀, hz₀, rfl⟩
    have hb : zVecR z₀ ∈ (⊥ : AffineSubspace ℝ (Fin d → ℝ)) :=
      (affineSpan_le (k := ℝ) (s := ∅) (Q := ⊥)).mpr (Set.empty_subset _) hm
    exact Set.notMem_empty (zVecR z₀) hb
  let s0 : s := ⟨hs_ne.some, hs_ne.some_mem⟩
  have hli_s : LinearIndependent ℝ (fun p : {q : s // q ≠ s0} => p.1.1 - s0.1) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (Subtype.val : s → Fin d → ℝ) s0).mp hind_s
  have hy_not_vs : zVecR y - s0.1 ∉ vectorSpan ℝ s := fun hvs => by
    have hdir : zVecR y -ᵥ s0.1 ∈ (affineSpan ℝ s).direction := by
      rw [direction_affineSpan]; exact hvs
    have hmy : zVecR y ∈ affineSpan ℝ s :=
      vsub_vadd (zVecR y) s0.1 ▸
        AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ s s0.2)
    exact hy_not (hsp_s ▸ hmy)
  have hsp_ins : affineSpan ℝ (insert (zVecR y) s) = ⊤ := by
    have heq : affineSpan ℝ (insert (zVecR y) s) = affineSpan ℝ (insert (zVecR y) SZ) :=
      le_antisymm (affineSpan_mono ℝ (Set.insert_subset_insert hsSZ))
        ((affineSpan_le (k := ℝ)).mpr (Set.insert_subset (subset_affineSpan ℝ _ (Set.mem_insert _ _))
          ((subset_affineSpan ℝ SZ).trans (hsp_s ▸ affineSpan_mono ℝ (Set.subset_insert _ _)))))
    rw [heq]
    exact AffineSubspace.ext_of_direction_eq
      (by rw [direction_affineSpan, hV, AffineSubspace.direction_top])
      ⟨zVecR y, subset_affineSpan ℝ _ (Set.mem_insert _ _), AffineSubspace.mem_top _ _ _⟩
  have _ : Nonempty s := ⟨s0⟩
  have hfr_s : Module.finrank ℝ (vectorSpan ℝ s) = Fintype.card s - 1 := by
    have h1 := AffineIndependent.finrank_vectorSpan hind_s
      (Nat.sub_add_cancel (Fintype.card_pos (α := s))).symm
    rwa [Subtype.range_coe] at h1
  have hvs_top : vectorSpan ℝ s ⊔ Submodule.span ℝ {zVecR y - s0.1} = ⊤ := top_unique (by
    rw [← AffineSubspace.direction_top ℝ (Fin d → ℝ) (Fin d → ℝ), ← hsp_ins, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert_of_mem _ s0.2), Submodule.span_le]
    rintro _ ⟨q, rfl | hqs, rfl⟩
    · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hqs s0.2))
  have hcs : Fintype.card s = d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ s)
      (Submodule.span ℝ {zVecR y - s0.1})
    have hinf : vectorSpan ℝ s ⊓ Submodule.span ℝ {zVecR y - s0.1} = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro u ⟨hu1, hu2⟩
      change u ∈ Submodule.span ℝ {zVecR y - s0.1} at hu2
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu2
      by_cases hc : c = 0
      · simp [hc]
      · exact absurd ((Submodule.smul_mem_iff _ hc).mp hu1) hy_not_vs
    have hsp1 : Module.finrank ℝ (Submodule.span ℝ {zVecR y - s0.1}) = 1 :=
      finrank_span_singleton fun h0 => hy_not_vs (h0 ▸ Submodule.zero_mem _)
    have _ : Nonempty s := ⟨s0⟩
    have hcp : 1 ≤ Fintype.card s := Fintype.card_pos
    rw [hvs_top, hinf, finrank_top, Module.finrank_fin_fun, finrank_bot, add_zero, hfr_s, hsp1] at h1
    omega
  let es : Fin d ≃ s := (Fintype.equivFinOfCardEq hcs).symm
  have hch : ∀ j : Fin d, ∃ z ∈ Z, zVecR z = (es j).1 := fun j => hsSZ (es j).2
  let w : Fin d → Lattice d := fun j => (hch j).choose
  refine ⟨w, fun j => (hch j).choose_spec.1, fun hdet0 => ?_⟩
  have hR0 : (edgeMatR (fun i => zVecR (Fin.cons (α := fun _ => Lattice d) y w i))).det = 0 := by
    rw [← det_homogMat_cast, hdet0, Int.cast_zero]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hR0
  have hcomb : ∑ j : Fin d, v j • ((es j).1 - zVecR y) = 0 := by
    ext r
    have hr := congrFun hv0 r
    simp only [edgeMatR, Fin.cons_succ, Fin.cons_zero, mulVec, dotProduct, Pi.zero_apply] at hr
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    refine (sum_congr rfl fun j _ => ?_).trans hr
    have hj : zVecR (w j) r = (es j).1 r := congrFun (hch j).choose_spec.2 r
    rw [← hj]; dsimp only [zVecR]; ring
  have hsplit : ∀ j, v j • ((es j).1 - zVecR y) =
      v j • ((es j).1 - s0.1) - v j • (zVecR y - s0.1) := fun j => by
    rw [← smul_sub]; exact congrArg (v j • ·) (by abel)
  have hsum_v0 : ∑ j : Fin d, v j = 0 := by
    by_contra hne
    have hsp : ∑ j : Fin d, v j • ((es j).1 - s0.1) = (∑ j : Fin d, v j) • (zVecR y - s0.1) := by
      have hc := hcomb; simp_rw [hsplit] at hc
      rw [sum_sub_distrib, ← sum_smul] at hc; exact sub_eq_zero.mp hc
    have hm : (∑ j : Fin d, v j) • (zVecR y - s0.1) ∈ vectorSpan ℝ s :=
      hsp ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (es j).2 s0.2)
    exact hy_not_vs ((Submodule.smul_mem_iff _ hne).mp hm)
  have hcomb_s0 : ∑ j : Fin d, v j • ((es j).1 - s0.1) = 0 := by
    simp_rw [hsplit] at hcomb
    rw [sum_sub_distrib, ← sum_smul, hsum_v0, zero_smul, sub_zero] at hcomb
    exact hcomb
  let j0 := es.symm s0
  have hcomb_ne : ∑ p : {q : s // q ≠ s0}, v (es.symm p.1) • (p.1.1 - s0.1) = 0 := by
    rw [← add_sum_erase univ (fun j => v j • ((es j).1 - s0.1)) (mem_univ j0),
      show (es j0).1 - s0.1 = 0 by simp [j0], smul_zero, zero_add] at hcomb_s0
    rw [← hcomb_s0]
    exact Finset.sum_bij (fun (p : {q : s // q ≠ s0}) _ => es.symm p.1)
      (fun p _ => mem_erase.mpr ⟨fun h => p.2 (es.symm.injective h), mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext (es.symm.injective h))
      (fun j hj => ⟨⟨es j, fun h => ne_of_mem_erase hj (by simp [j0, ← h])⟩, mem_univ _, by simp⟩)
      (fun _ _ => by simp)
  have hv_other : ∀ j ≠ j0, v j = 0 := fun j hj => by
    have hp : es j ≠ s0 := fun h => hj (by simp [j0, ← h])
    simpa using Fintype.linearIndependent_iff.mp hli_s _ hcomb_ne ⟨es j, hp⟩
  have hv_j0 : v j0 = 0 := by
    rw [← add_sum_erase univ v (mem_univ j0),
      sum_eq_zero fun j hj => hv_other j (ne_of_mem_erase hj), add_zero] at hsum_v0
    exact hsum_v0
  exact hv_ne (funext fun j => if h : j = j0 then h ▸ hv_j0 else hv_other j h)

private lemma normVolume_insert_outside {d : ℕ} (hd : 1 ≤ d) (Q : Points d)
    (hpos : 0 < normVolume Q) (y : Lattice d) (hy : zVecR y ∉ hull Q) :
    normVolume Q + 1 ≤ normVolume (insert y Q) := by
  classical
  have hQne : Q.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    subst he; unfold normVolume hull at hpos; simp at hpos
  let S : Set (Fin d → ℝ) := (fun z : Lattice d => zVecR z) '' (Q : Set (Lattice d))
  have hspan : affineSpan ℝ S = ⊤ := by
    by_contra hne
    have h0 := measure_mono_null (convexHull_subset_affineSpan S)
      (Measure.addHaar_affineSubspace volume _ hne)
    unfold normVolume hull at hpos; change (d.factorial : ℝ) * (volume (convexHull ℝ S)).toReal > 0 at hpos; simp [h0] at hpos
  have hcmp : IsCompact (hull Q) := (isCompact_hull Q)
  obtain ⟨f, u, hfy, hfu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hcmp.isClosed hy
  let l0 : (Fin d → ℝ) → ℝ := fun w => f w - (Q.image fun z => f (zVecR z)).min' (hQne.image _)
  have hl0_ge : ∀ z ∈ Q, 0 ≤ l0 (zVecR z) := fun z hz =>
    sub_nonneg.mpr (Finset.min'_le _ _ (mem_image_of_mem _ hz))
  have hl0_y : l0 (zVecR y) < 0 := by
    obtain ⟨z₀, hm, hmeq⟩ := Finset.mem_image.mp (Finset.min'_mem (Q.image fun z => f (zVecR z))
      (hQne.image _))
    have := hfu (zVecR z₀) (subset_convexHull ℝ S ⟨z₀, hm, rfl⟩)
    simp only [l0, ← hmeq]; linarith
  have hl0_zero : (Q.filter fun z => l0 (zVecR z) = 0).Nonempty := by
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (Finset.min'_mem (Q.image fun z => f (zVecR z))
      (hQne.image _))
    exact ⟨z, mem_filter.mpr ⟨hz, by simp [l0, hzeq]⟩⟩
  have hboost : ∀ (k : ℕ) (a : Fin d → ℝ) (b : ℝ),
      let l : (Fin d → ℝ) → ℝ := fun w => ∑ r, a r * w r + b
      let Z : Finset (Lattice d) := Q.filter fun z => l (zVecR z) = 0
      Q.card - Z.card ≤ k → Z.Nonempty → (∀ z ∈ Q, 0 ≤ l (zVecR z)) → l (zVecR y) < 0 →
      ∃ (a' : Fin d → ℝ) (b' : ℝ) (w : Fin d → Lattice d),
        (∀ j, w j ∈ Q) ∧
        (∀ j, ∑ r, a' r * (zVecR (w j)) r + b' = 0) ∧
        (∀ z ∈ Q, 0 ≤ ∑ r, a' r * (zVecR z) r + b') ∧
        (∑ r, a' r * (zVecR y) r + b' < 0) ∧
        (homogMat (Fin.cons y w)).det ≠ 0 := by
    intro k
    induction k with
    | zero =>
        intro a b l Z hk hZ hge hly
        have hZQ : Z = Q := eq_of_subset_of_card_le (filter_subset _ Q) (by omega)
        have hzero : ∀ p ∈ affineSpan ℝ S, l p = 0 := by
          intro p hp
          change p ∈ affine_hyperplane_subspace a b
          refine (affineSpan_le (k := ℝ) (s := S) (Q := affine_hyperplane_subspace a b)).mpr ?_ hp
          rintro _ ⟨z, hz, rfl⟩
          have hzZ : z ∈ Z := by rwa [hZQ]
          exact (mem_filter.mp hzZ).2
        exact absurd (hzero (zVecR y) (hspan ▸ AffineSubspace.mem_top _ _ _)) hly.ne
    | succ k ih =>
        intro a b l Z hk hZ hge hly
        let SZ : Set (Fin d → ℝ) := (fun z : Lattice d => zVecR z) '' (Z : Set (Lattice d))
        let V := vectorSpan ℝ (insert (zVecR y) SZ)
        by_cases hV : V = ⊤
        · obtain ⟨w, hwZ, hdet⟩ := exists_facet_simplex_of_span_top Z hZ y a b
            (fun z hz => (mem_filter.mp hz).2) hly hV
          exact ⟨a, b, w, fun j => (mem_filter.mp (hwZ j)).1,
            fun j => (mem_filter.mp (hwZ j)).2, hge, hly, hdet⟩
        · have hperp : ∃ c : Fin d → ℝ, c ≠ 0 ∧ ∀ v ∈ V, ∑ r, c r * v r = 0 := by
            have hlt : Module.finrank ℝ V < d := by
              simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hV
            let dualMap : (Fin d → ℝ) →ₗ[ℝ] Module.Dual ℝ V := {
              toFun := fun c => {
                toFun := fun v => ∑ r, c r * v.1 r
                map_add' := fun u v => by simp [mul_add, sum_add_distrib]
                map_smul' := fun s v => by simp [mul_left_comm, ← mul_sum] }
              map_add' := fun _ _ => LinearMap.ext fun _ => by simp [add_mul, sum_add_distrib]
              map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [mul_assoc, ← mul_sum] }
            have hker : 0 < Module.finrank ℝ (LinearMap.ker dualMap) := by
              have hrn := LinearMap.finrank_range_add_finrank_ker dualMap
              have hle : Module.finrank ℝ (LinearMap.range dualMap) ≤ Module.finrank ℝ V :=
                (Submodule.finrank_le _).trans_eq (Subspace.dual_finrank_eq)
              rw [Module.finrank_fin_fun] at hrn; omega
            obtain ⟨c, hcK, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
              (by intro (hb : LinearMap.ker dualMap = ⊥); rw [hb, finrank_bot] at hker; omega)
            have hcK0 : dualMap c = 0 := LinearMap.mem_ker.mp hcK
            exact ⟨c, hc0, fun v hv => by simpa [dualMap] using LinearMap.congr_fun hcK0 (⟨v, hv⟩ : V)⟩
          obtain ⟨c, hc0, hcv⟩ := hperp
          let d0 : ℝ := -∑ r, c r * (zVecR y) r
          let η : (Fin d → ℝ) → ℝ := fun p => ∑ r, c r * p r + d0
          have hη_y : η (zVecR y) = 0 := by simp [η, d0]
          have hη_Z : ∀ z ∈ Z, η (zVecR z) = 0 := fun z hz => by
            have hv : zVecR z - zVecR y ∈ V :=
              vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩) (Set.mem_insert _ _)
            have := hcv _ hv
            simp only [Pi.sub_apply, mul_sub, sum_sub_distrib] at this
            simp only [η, d0]; linarith
          have hex_nz : ∃ z ∈ Q, η (zVecR z) ≠ 0 := by
            by_contra hall; push_neg at hall
            have hH : ∀ p : Fin d → ℝ, η p = 0 := by
              intro p
              change p ∈ affine_hyperplane_subspace c d0
              exact (affineSpan_le (k := ℝ) (s := S) (Q := affine_hyperplane_subspace c d0)).mpr
                (by rintro _ ⟨z, hz, rfl⟩; exact hall z hz)
                (hspan ▸ AffineSubspace.mem_top _ _ p)
            obtain ⟨r, hr⟩ := Function.ne_iff.mp hc0
            have h1 : d0 = 0 := by simpa [η] using (hH 0 : η 0 = 0)
            have h2 : c r + d0 = 0 := by
              have hpr : η (Pi.single r 1) = 0 := hH (Pi.single r 1)
              dsimp only [η] at hpr
              rw [Finset.sum_eq_single r] at hpr
              · simpa using hpr
              · intro k _ hk; simp [Pi.single_apply, hk.symm]
              · simp
            have hcr : c r = 0 := by rw [h1, add_zero] at h2; exact h2
            exact hr hcr
          obtain ⟨z₁, hz₁, hη1⟩ := hex_nz
          let sgn : ℝ := if η (zVecR z₁) < 0 then 1 else -1
          let c' : Fin d → ℝ := sgn • c
          let d' : ℝ := sgn * d0
          let η' : (Fin d → ℝ) → ℝ := fun p => ∑ r, c' r * p r + d'
          have hη'_eq : ∀ p, η' p = sgn * η p := fun p => by
            simp [η', η, c', d', mul_add, mul_sum, mul_assoc]
          let negQ := Q.filter fun z => η' (zVecR z) < 0
          have hneg_ne : negQ.Nonempty := ⟨z₁, mem_filter.mpr ⟨hz₁, by
            rw [hη'_eq]; dsimp [sgn]; split_ifs with h
            · linarith
            · have : 0 < η (zVecR z₁) := lt_of_le_of_ne (not_lt.mp h) hη1.symm; linarith⟩⟩
          let ratios := negQ.image fun z => l (zVecR z) / (-η' (zVecR z))
          let t : ℝ := ratios.min' (hneg_ne.image _)
          obtain ⟨z_min, hz_min, ht_eq⟩ := Finset.mem_image.mp (ratios.min'_mem (hneg_ne.image _))
          have hz_minQ : z_min ∈ Q := (mem_filter.mp hz_min).1
          have hz_min_neg : η' (zVecR z_min) < 0 := (mem_filter.mp hz_min).2
          have hz_min_notZ : z_min ∉ Z := fun hm => by
            rw [hη'_eq, hη_Z z_min hm, mul_zero] at hz_min_neg; exact lt_irrefl _ hz_min_neg
          have hlt_pos : 0 < l (zVecR z_min) :=
            lt_of_le_of_ne (hge z_min hz_minQ) fun h0 =>
              hz_min_notZ (mem_filter.mpr ⟨hz_minQ, h0.symm⟩)
          have ht_eq' : l (zVecR z_min) / (-η' (zVecR z_min)) = t := ht_eq
          have ht_pos : 0 < t := by rw [← ht_eq']; exact div_pos hlt_pos (neg_pos.mpr hz_min_neg)
          let a₂ : Fin d → ℝ := fun r => a r + t * c' r
          let b₂ : ℝ := b + t * d'
          have hl2 : ∀ p, ∑ r, a₂ r * p r + b₂ = l p + t * η' p := fun p => by
            simp only [a₂, b₂, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, l, η']; ring
          let Z₂ := Q.filter fun z => ∑ r, a₂ r * (zVecR z) r + b₂ = 0
          have hZ_sub : Z ⊂ Z₂ := by
            rw [Finset.ssubset_iff_of_subset (fun z hz => mem_filter.mpr
              ⟨(mem_filter.mp hz).1, by
                rw [hl2, (mem_filter.mp hz).2, hη'_eq, hη_Z z hz, mul_zero, mul_zero, add_zero]⟩)]
            refine ⟨z_min, mem_filter.mpr ⟨hz_minQ, ?_⟩, hz_min_notZ⟩
            have hne_z : η' (zVecR z_min) ≠ 0 := ne_of_lt hz_min_neg
            have hmul_z : l (zVecR z_min) / (-η' (zVecR z_min)) * η' (zVecR z_min) = -l (zVecR z_min) := by
              rw [div_neg, neg_mul, div_mul_cancel₀ _ hne_z]
            rw [hl2, ← ht_eq', hmul_z, add_neg_cancel]
          have hcard_lt : Z.card < Z₂.card := card_lt_card hZ_sub
          have hZ_le : Z₂.card ≤ Q.card := card_le_card (filter_subset _ Q)
          have hk2 : Q.card - Z₂.card ≤ k := by omega
          refine ih a₂ b₂ hk2 (hZ.mono hZ_sub.subset) (fun z hz => ?_) ?_
          · dsimp only; rw [hl2]
            by_cases hn : η' (zVecR z) < 0
            · have htle : t ≤ l (zVecR z) / (-η' (zVecR z)) :=
                Finset.min'_le _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨hz, hn⟩))
              have := (le_div_iff₀ (neg_pos.mpr hn)).mp htle
              linarith
            · exact add_nonneg (hge z hz) (mul_nonneg ht_pos.le (not_lt.mp hn))
          · dsimp only; rw [hl2, hη'_eq, hη_y, mul_zero, mul_zero, add_zero]; exact hly
  have hf_lin : ∀ p : Fin d → ℝ, f p = ∑ r, f (Pi.single r 1) * p r := fun p => by
    conv_lhs => rw [show p = ∑ r : Fin d, p r • Pi.single r 1 by
      ext r; simp [Pi.single_apply]]
    simp [map_sum, map_smul, mul_comm]
  let a₀ : Fin d → ℝ := fun r => f (Pi.single r 1)
  let b₀ : ℝ := -(Q.image fun z => f (zVecR z)).min' (hQne.image _)
  have hl0_eq : ∀ p, ∑ r, a₀ r * p r + b₀ = l0 p := fun p => by dsimp only [l0, a₀, b₀]; rw [hf_lin p, sub_eq_add_neg]
  obtain ⟨a', b', w, hwQ, hw0, hge', hy', hdet⟩ := hboost Q.card a₀ b₀ (Nat.sub_le _ _)
    (by simpa only [hl0_eq] using hl0_zero)
    (fun z hz => by dsimp only; rw [hl0_eq]; exact hl0_ge z hz)
    (by dsimp only; rw [hl0_eq]; exact hl0_y)
  have _ := hd
  let Δ : Set (Fin d → ℝ) := convexHull ℝ (Set.range fun i => zVecR (Fin.cons (α := fun _ => Lattice d) y w i))
  have hΔ_sub : Δ ⊆ hull (insert y Q) := convexHull_mono (by
    rintro _ ⟨i, rfl⟩
    exact Fin.cases ⟨y, mem_insert_self y Q, rfl⟩
      (fun j => ⟨w j, mem_insert_of_mem (hwQ j), rfl⟩) i)
  have hQ_sub : hull Q ⊆ hull (insert y Q) :=
    convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (subset_insert y Q)))
  have ha'_ne : a' ≠ 0 := by
    intro h0
    have h1 := hw0 ⟨0, by omega⟩
    simp [h0] at h1 hy'
    linarith
  have hdisj : volume (hull Q ∩ Δ) = 0 := by
    refine measure_mono_null (fun p ⟨hpQ, hpΔ⟩ => ?_) (volume_affine_hyperplane a' (-b') ha'_ne)
    have h1 : 0 ≤ ∑ r, a' r * p r + b' := by
      refine convexHull_min (s := S) (t := {q | 0 ≤ ∑ r, a' r * q r + b'}) ?_ ?_ hpQ
      · rintro _ ⟨z, hz, rfl⟩; exact hge' z hz
      · intro u hu v hv s t hs ht hst
        simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
        have hlin : ∑ r, a' r * (s * u r + t * v r) =
            s * (∑ r, a' r * u r) + t * (∑ r, a' r * v r) := by
          calc ∑ r, a' r * (s * u r + t * v r)
              = ∑ r, (s * (a' r * u r) + t * (a' r * v r)) := sum_congr rfl fun r _ => by ring
            _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        rw [hlin]
        have hb' : b' = s * b' + t * b' := by rw [← add_mul, hst, one_mul]
        have hsu := mul_nonneg hs hu; have htv := mul_nonneg ht hv; linarith
    have h2 : ∑ r, a' r * p r + b' ≤ 0 := by
      refine convexHull_min (t := {q | ∑ r, a' r * q r + b' ≤ 0}) ?_ ?_ hpΔ
      · rintro _ ⟨i, rfl⟩
        exact Fin.cases hy'.le (fun j => (hw0 j).le) i
      · intro u hu v hv s t hs ht hst
        simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
        have hlin : ∑ r, a' r * (s * u r + t * v r) =
            s * (∑ r, a' r * u r) + t * (∑ r, a' r * v r) := by
          calc ∑ r, a' r * (s * u r + t * v r)
              = ∑ r, (s * (a' r * u r) + t * (a' r * v r)) := sum_congr rfl fun r _ => by ring
            _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        rw [hlin]
        have hb' : b' = s * b' + t * b' := by rw [← add_mul, hst, one_mul]
        have hsu := mul_nonpos_of_nonneg_of_nonpos hs hu
        have htv := mul_nonpos_of_nonneg_of_nonpos ht hv; linarith
    change ∑ r, a' r * p r = -b'; linarith
  have hfin : volume (hull (insert y Q)) ≠ ⊤ := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ) |>.mp
      ((isCompact_hull (insert y Q)).isBounded)
    exact ne_top_of_le_ne_top (ProperSpace.isCompact_closedBall _ R).measure_lt_top.ne
      (measure_mono hR)
  have hΔ_meas : MeasurableSet Δ :=
    (isCompact_convexHull_finite (Set.finite_range _)).isClosed.measurableSet
  have hle := ENNReal.toReal_mono hfin (measure_mono (Set.union_subset hQ_sub hΔ_sub))
  rw [measure_union₀ hΔ_meas.nullMeasurableSet hdisj,
    ENNReal.toReal_add (ne_top_of_le_ne_top hfin (measure_mono hQ_sub))
      (ne_top_of_le_ne_top hfin (measure_mono hΔ_sub))] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d.factorial)
  rw [mul_add, normVolume_simplexZ (Fin.cons y w)] at hmul
  have hge1 : (1 : ℝ) ≤ ((homogMat (Fin.cons y w)).det.natAbs : ℝ) :=
    Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hdet)
  unfold normVolume; linarith

/-! ### Part 4: Exact bijection `simplexLayer d q ≃ CodeClass q (d + 1)` and fiber permutations -/

private noncomputable def satPoints {d : ℕ} (S : Points d) : Points d := by
  classical
  let hbd := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp
    ((isCompact_hull S).isBounded)
  let B : ℤ := ⌈max hbd.choose 0⌉
  exact (Fintype.piFinset fun _ : Fin d => Finset.Icc (-B) B).filter fun z => zVecR z ∈ hull S

private lemma mem_satPoints {d : ℕ} (S : Points d) (z : Lattice d) :
    z ∈ satPoints S ↔ zVecR z ∈ hull S := by
  classical
  unfold satPoints
  set hbd := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp
    ((isCompact_hull S).isBounded)
  simp only [mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hz i
  have hball : zVecR z ∈ Metric.closedBall (0 : Fin d → ℝ) hbd.choose := hbd.choose_spec hz
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  rw [pi_norm_le_iff_of_nonneg ((norm_nonneg (zVecR z)).trans hball)] at hball
  have hi : |(z i : ℝ)| ≤ (⌈max hbd.choose 0⌉ : ℝ) :=
    (hball i).trans ((le_max_left _ _).trans (Int.le_ceil _))
  rw [abs_le] at hi
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

private lemma hull_satPoints {d : ℕ} (S : Points d) : hull (satPoints S) = hull S := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_satPoints S z).mp hz
  · refine convexHull_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, (mem_satPoints S z).mpr (subset_convexHull ℝ _ ⟨z, hz, rfl⟩), rfl⟩

private abbrev simplexQuot {d : ℕ} (x : Fin (d + 1) → Lattice d) :=
  (Fin (d + 1) → ℤ) ⧸ colRange (homogMat x)

private abbrev simplexDual {d : ℕ} (x : Fin (d + 1) → Lattice d) :=
  QDual (simplexQuot x)

private noncomputable def simplexChar {d : ℕ} (x : Fin (d + 1) → Lattice d)
    (hdet : (homogMat x).det ≠ 0) (i : Fin (d + 1)) : simplexDual x := by
  let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (homogMat x).map (Int.cast : ℤ → ℚ)
  have hMQ_det : MQ.det = ((homogMat x).det : ℚ) := by
    simpa [MQ, RingHom.mapMatrix_apply] using ((Int.castRingHom ℚ).map_det (homogMat x)).symm
  have hMQ_u : IsUnit MQ.det := isUnit_iff_ne_zero.mpr (by
    rw [hMQ_det]; exact Int.cast_ne_zero.mpr hdet)
  exact QuotientAddGroup.lift (colRange (homogMat x)) {
    toFun := fun z => ((MQ⁻¹.mulVec (zVecQ z)) i : QCircle)
    map_zero' := by show ((MQ⁻¹.mulVec 0) i : QCircle) = 0; simp
    map_add' := fun z₁ z₂ => by
      have : zVecQ (z₁ + z₂) = zVecQ z₁ + zVecQ z₂ := by ext k; simp [zVecQ]
      rw [this, mulVec_add, Pi.add_apply, QuotientAddGroup.mk_add] } (by
    rintro _ ⟨a, rfl⟩
    have : MQ⁻¹.mulVec (zVecQ ((homogMat x).mulVec a)) = zVecQ a := by
      have h1 : zVecQ ((homogMat x).mulVec a) = MQ.mulVec (zVecQ a) := by
        ext k; simp [MQ, zVecQ, mulVec, dotProduct]
      rw [h1, mulVec_mulVec, nonsing_inv_mul _ hMQ_u, one_mulVec]
    change ((MQ⁻¹.mulVec (zVecQ ((homogMat x).mulVec a))) i : QCircle) = 0
    rw [this, qcircle_eq_zero_iff]
    exact ⟨a i, rfl⟩)

private lemma simplexChar_mk {d : ℕ} (x : Fin (d + 1) → Lattice d)
    (hdet : (homogMat x).det ≠ 0) (i : Fin (d + 1)) (z : Fin (d + 1) → ℤ) :
    simplexChar x hdet i (QuotientAddGroup.mk z) =
      ((((homogMat x).map (Int.cast : ℤ → ℚ))⁻¹.mulVec (zVecQ z)) i : QCircle) := rfl

private lemma simplexChar_sum {d : ℕ} (x : Fin (d + 1) → Lattice d)
    (hdet : (homogMat x).det ≠ 0) :
    ∑ i : Fin (d + 1), simplexChar x hdet i = 0 := by
  let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (homogMat x).map (Int.cast : ℤ → ℚ)
  have hMQ_u : IsUnit MQ.det := isUnit_iff_ne_zero.mpr (by
    rw [show MQ.det = ((homogMat x).det : ℚ) by
      simpa [MQ, RingHom.mapMatrix_apply] using ((Int.castRingHom ℚ).map_det (homogMat x)).symm]
    exact Int.cast_ne_zero.mpr hdet)
  refine AddMonoidHom.ext (Quotient.ind fun z => ?_)
  simp only [AddMonoidHom.coe_finset_sum, Finset.sum_apply, AddMonoidHom.zero_apply,
    simplexChar_mk, ← QuotientAddGroup.mk_sum, qcircle_eq_zero_iff]
  refine ⟨z 0, ?_⟩
  have h0 := congrFun (show MQ.mulVec (MQ⁻¹.mulVec (zVecQ z)) = zVecQ z by
    rw [mulVec_mulVec, mul_nonsing_inv _ hMQ_u, one_mulVec]) 0
  simp only [MQ, homogMat, embedZ, zVecQ, mulVec, dotProduct, Fin.cons_zero, map_apply,
    Int.cast_one, one_mul] at h0 ⊢
  exact h0.symm

private lemma simplexChar_closure {d : ℕ} (x : Fin (d + 1) → Lattice d)
    (hdet : (homogMat x).det ≠ 0) :
    let _ : Finite (simplexQuot x) := finite_quotient_colRange (homogMat x) hdet
    AddSubgroup.closure (Set.range (simplexChar x hdet)) = ⊤ := by
  let _ : Finite (simplexQuot x) := finite_quotient_colRange (homogMat x) hdet
  let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (homogMat x).map (Int.cast : ℤ → ℚ)
  have hMQ_u : IsUnit MQ.det := isUnit_iff_ne_zero.mpr (by
    rw [show MQ.det = ((homogMat x).det : ℚ) by
      simpa [MQ, RingHom.mapMatrix_apply] using ((Int.castRingHom ℚ).map_det (homogMat x)).symm]
    exact Int.cast_ne_zero.mpr hdet)
  refine closure_eq_top_of_sep (simplexChar x hdet) (Quotient.ind fun z hz => ?_)
  rw [QuotientAddGroup.eq_zero_iff]
  have hint : ∀ i, ∃ a : ℤ, (a : ℚ) = (MQ⁻¹.mulVec (zVecQ z)) i :=
    fun i => (qcircle_eq_zero_iff _).mp (hz i)
  refine ⟨fun i => (hint i).choose, ?_⟩
  have hq : MQ.mulVec (fun i => ((hint i).choose : ℚ)) = zVecQ z := by
    rw [show (fun i => ((hint i).choose : ℚ)) = MQ⁻¹.mulVec (zVecQ z) from
      funext fun i => (hint i).choose_spec, mulVec_mulVec, mul_nonsing_inv _ hMQ_u, one_mulVec]
  ext r
  have hr := congrFun hq r
  simp only [MQ, zVecQ, mulVec, dotProduct, map_apply] at hr
  exact_mod_cast hr

private lemma exists_agl_of_char_iso {d : ℕ} (x x' : Fin (d + 1) → Lattice d)
    (hdet : (homogMat x).det ≠ 0) (hdet' : (homogMat x').det ≠ 0)
    (ψ : simplexDual x ≃+ simplexDual x') (σ : Equiv.Perm (Fin (d + 1)))
    (hχ : ∀ i, simplexChar x' hdet' (σ i) = ψ (simplexChar x hdet i)) :
    ∃ e : Lattice d ≃ᵃ[ℤ] Lattice d, ∀ i, e (x i) = x' (σ i) := by
  let _ : Finite (simplexQuot x) := finite_quotient_colRange (homogMat x) hdet
  let _ : Finite (simplexQuot x') := finite_quotient_colRange (homogMat x') hdet'
  let ev1 := AddEquiv.ofBijective (evalQDual (simplexQuot x)) (evalQDual_bijective _)
  let ev2 := AddEquiv.ofBijective (evalQDual (simplexQuot x')) (evalQDual_bijective _)
  let ψd : QDual (simplexDual x) ≃+ QDual (simplexDual x') := {
    toFun := fun f => f.comp ψ.symm.toAddMonoidHom
    invFun := fun g => g.comp ψ.toAddMonoidHom
    left_inv := fun f => AddMonoidHom.ext fun _ => by simp
    right_inv := fun g => AddMonoidHom.ext fun _ => by simp
    map_add' := fun _ _ => rfl }
  let Φ : simplexQuot x ≃+ simplexQuot x' := (ev1.trans ψd).trans ev2.symm
  have hΦ : ∀ (g : simplexQuot x) (i : Fin (d + 1)),
      simplexChar x' hdet' (σ i) (Φ g) = simplexChar x hdet i g := fun g i => by
    have h2 : ev2 (Φ g) = ψd (ev1 g) := ev2.apply_symm_apply (ψd (ev1 g))
    have h2i := DFunLike.congr_fun h2 (simplexChar x' hdet' (σ i))
    simpa [ev1, ev2, ψd, evalQDual, hχ i] using h2i
  let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (homogMat x).map (Int.cast : ℤ → ℚ)
  let MQ' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (homogMat x').map (Int.cast : ℤ → ℚ)
  have hMQ_u : IsUnit MQ.det := isUnit_iff_ne_zero.mpr (by
    rw [show MQ.det = ((homogMat x).det : ℚ) by
      simpa [MQ, RingHom.mapMatrix_apply] using ((Int.castRingHom ℚ).map_det (homogMat x)).symm]
    exact Int.cast_ne_zero.mpr hdet)
  have hMQ'_u : IsUnit MQ'.det := isUnit_iff_ne_zero.mpr (by
    rw [show MQ'.det = ((homogMat x').det : ℚ) by
      simpa [MQ', RingHom.mapMatrix_apply] using ((Int.castRingHom ℚ).map_det (homogMat x')).symm]
    exact Int.cast_ne_zero.mpr hdet')
  let Pσ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := fun j i => if j = σ i then 1 else 0
  let Pσ' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := fun i j => if j = σ i then 1 else 0
  have hPP1 : Pσ' * Pσ = 1 := by
    ext a b; rw [mul_apply]
    by_cases hab : a = b
    · subst hab; rw [Matrix.one_apply_eq, Finset.sum_eq_single (σ a)]
      · simp [Pσ, Pσ']
      · intro k _ hk; simp [Pσ, hk]
      · simp
    · rw [Matrix.one_apply_ne hab]; refine sum_eq_zero fun k _ => ?_
      by_cases h : k = σ a <;> simp [Pσ, Pσ', h, show σ a ≠ σ b from σ.injective.ne hab]
  have hPP2 : Pσ * Pσ' = 1 := by
    ext a b
    rw [mul_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single (σ.symm a)]
      · simp [Pσ, Pσ']
      · intro k _ hk; have : a ≠ σ k := fun h => hk (by simp [h]); simp [Pσ, this]
      · simp
    · rw [Matrix.one_apply_ne hab]; refine sum_eq_zero fun k _ => ?_
      by_cases h : a = σ k
      · subst h; have : b ≠ σ k := Ne.symm hab; simp [Pσ, Pσ', this]
      · simp [Pσ, h]
  let EQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := MQ' * Pσ * MQ⁻¹
  let EQ' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := MQ * Pσ' * MQ'⁻¹
  have hEE1 : EQ' * EQ = 1 := by
    calc (MQ * Pσ' * MQ'⁻¹) * (MQ' * Pσ * MQ⁻¹)
        = MQ * (Pσ' * ((MQ'⁻¹ * MQ') * Pσ)) * MQ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [nonsing_inv_mul _ hMQ'_u, Matrix.one_mul, hPP1, Matrix.mul_one,
            mul_nonsing_inv _ hMQ_u]
  have hEE2 : EQ * EQ' = 1 := by
    calc (MQ' * Pσ * MQ⁻¹) * (MQ * Pσ' * MQ'⁻¹)
        = MQ' * (Pσ * ((MQ⁻¹ * MQ) * Pσ')) * MQ'⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [nonsing_inv_mul _ hMQ_u, Matrix.one_mul, hPP2, Matrix.mul_one,
            mul_nonsing_inv _ hMQ'_u]
  have hint1 : ∀ z : Fin (d + 1) → ℤ, ∃ w : Fin (d + 1) → ℤ, zVecQ w = EQ.mulVec (zVecQ z) := by
    intro z
    obtain ⟨z', hz'⟩ := QuotientAddGroup.mk_surjective (Φ (QuotientAddGroup.mk z))
    have hdiff : ∀ j, ∃ a : ℤ,
        (a : ℚ) = (Pσ.mulVec (MQ⁻¹.mulVec (zVecQ z))) j - (MQ'⁻¹.mulVec (zVecQ z')) j := by
      intro j
      let i := σ.symm j
      have hP : (Pσ.mulVec (MQ⁻¹.mulVec (zVecQ z))) j = (MQ⁻¹.mulVec (zVecQ z)) i := by
        rw [mulVec, dotProduct, Finset.sum_eq_single i]
        · simp [Pσ, i]
        · intro k _ hk; have : j ≠ σ k := fun h => hk (by simp [i, h]); simp [Pσ, this]
        · simp
      have heq := hΦ (QuotientAddGroup.mk z) i
      rw [← hz', show σ i = j by simp [i], simplexChar_mk, simplexChar_mk, eq_comm,
        ← sub_eq_zero, ← QuotientAddGroup.mk_sub, qcircle_eq_zero_iff] at heq
      rwa [hP]
    let a : Fin (d + 1) → ℤ := fun j => (hdiff j).choose
    refine ⟨z' + (homogMat x').mulVec a, ?_⟩
    have ha : zVecQ a = Pσ.mulVec (MQ⁻¹.mulVec (zVecQ z)) - MQ'⁻¹.mulVec (zVecQ z') :=
      funext fun j => (hdiff j).choose_spec
    have hcast : zVecQ (z' + (homogMat x').mulVec a) = zVecQ z' + MQ'.mulVec (zVecQ a) := by
      ext r; simp [MQ', zVecQ, mulVec, dotProduct]
    rw [hcast, ha, mulVec_sub, mulVec_mulVec _ MQ' MQ'⁻¹, mul_nonsing_inv _ hMQ'_u, one_mulVec, add_sub_cancel]
    dsimp only [EQ]; rw [mulVec_mulVec, mulVec_mulVec]
  have hint2 : ∀ z' : Fin (d + 1) → ℤ, ∃ w : Fin (d + 1) → ℤ, zVecQ w = EQ'.mulVec (zVecQ z') := by
    intro z'
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (Φ.symm (QuotientAddGroup.mk z'))
    have hdiff : ∀ i, ∃ a : ℤ,
        (a : ℚ) = (Pσ'.mulVec (MQ'⁻¹.mulVec (zVecQ z'))) i - (MQ⁻¹.mulVec (zVecQ z)) i := by
      intro i
      have hP : (Pσ'.mulVec (MQ'⁻¹.mulVec (zVecQ z'))) i = (MQ'⁻¹.mulVec (zVecQ z')) (σ i) := by
        simp [Pσ', mulVec, dotProduct]
      have heq := hΦ (QuotientAddGroup.mk z) i
      have hΦz : Φ (QuotientAddGroup.mk z) = QuotientAddGroup.mk z' := by rw [hz, Φ.apply_symm_apply]
      rw [hΦz, simplexChar_mk, simplexChar_mk,
        ← sub_eq_zero, ← QuotientAddGroup.mk_sub, qcircle_eq_zero_iff] at heq
      rwa [hP]
    let a : Fin (d + 1) → ℤ := fun i => (hdiff i).choose
    refine ⟨z + (homogMat x).mulVec a, ?_⟩
    have ha : zVecQ a = Pσ'.mulVec (MQ'⁻¹.mulVec (zVecQ z')) - MQ⁻¹.mulVec (zVecQ z) :=
      funext fun i => (hdiff i).choose_spec
    have hcast : zVecQ (z + (homogMat x).mulVec a) = zVecQ z + MQ.mulVec (zVecQ a) := by
      ext r; simp [MQ, zVecQ, mulVec, dotProduct]
    rw [hcast, ha, mulVec_sub, mulVec_mulVec _ MQ MQ⁻¹, mul_nonsing_inv _ hMQ_u, one_mulVec, add_sub_cancel]
    dsimp only [EQ']; rw [mulVec_mulVec, mulVec_mulVec]
  have hzq_inj : Function.Injective (@zVecQ (d + 1)) := fun u v h =>
    funext fun i => Int.cast_injective (congrFun h i)
  let EZ : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] (Fin (d + 1) → ℤ) := {
    toFun := fun z => (hint1 z).choose
    invFun := fun z' => (hint2 z').choose
    map_add' := fun z₁ z₂ => hzq_inj (by
      rw [(hint1 _).choose_spec]
      have : zVecQ (z₁ + z₂) = zVecQ z₁ + zVecQ z₂ := by ext i; simp [zVecQ]
      have h2 : zVecQ ((hint1 z₁).choose + (hint1 z₂).choose) =
          zVecQ (hint1 z₁).choose + zVecQ (hint1 z₂).choose := by ext i; simp [zVecQ]
      rw [this, h2, (hint1 z₁).choose_spec, (hint1 z₂).choose_spec, mulVec_add])
    map_smul' := fun c z => hzq_inj (by
      rw [(hint1 _).choose_spec]
      have h1 : zVecQ (c • z) = (c : ℚ) • zVecQ z := by ext i; simp [zVecQ]
      have h2 : zVecQ (c • (hint1 z).choose) = (c : ℚ) • zVecQ (hint1 z).choose := by
        ext i; simp [zVecQ]
      dsimp only [RingHom.id_apply]; rw [h2, (hint1 z).choose_spec, h1, mulVec_smul])
    left_inv := fun z => hzq_inj (by
      rw [(hint2 _).choose_spec, (hint1 _).choose_spec, mulVec_mulVec, hEE1, one_mulVec])
    right_inv := fun z' => hzq_inj (by
      rw [(hint1 _).choose_spec, (hint2 _).choose_spec, mulVec_mulVec, hEE2, one_mulVec]) }
  have hdeg : ∀ z, EZ z 0 = z 0 := fun z => by
    have hq := congrFun (hint1 z).choose_spec 0
    have h1 : (EQ.mulVec (zVecQ z)) 0 = ∑ j, (Pσ.mulVec (MQ⁻¹.mulVec (zVecQ z))) j := by
      dsimp only [EQ]; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      simp [MQ', homogMat, embedZ, mulVec, dotProduct]
    have h2 : ∑ j, (Pσ.mulVec (MQ⁻¹.mulVec (zVecQ z))) j = ∑ i, (MQ⁻¹.mulVec (zVecQ z)) i := by
      calc ∑ j, (Pσ.mulVec (MQ⁻¹.mulVec (zVecQ z))) j
          = ∑ j, (MQ⁻¹.mulVec (zVecQ z)) (σ.symm j) :=
            sum_congr rfl fun j _ => by
              rw [mulVec, dotProduct, Finset.sum_eq_single (σ.symm j)]
              · simp [Pσ]
              · intro k _ hk; have : j ≠ σ k := fun h => hk (by simp [h]); simp [Pσ, this]
              · simp
        _ = ∑ i, (MQ⁻¹.mulVec (zVecQ z)) i := Equiv.sum_comp σ.symm _
    have h3 : ∑ i, (MQ⁻¹.mulVec (zVecQ z)) i = (z 0 : ℚ) := by
      have := congrFun (show MQ.mulVec (MQ⁻¹.mulVec (zVecQ z)) = zVecQ z by
        rw [mulVec_mulVec, mul_nonsing_inv _ hMQ_u, one_mulVec]) 0
      simpa [MQ, homogMat, embedZ, zVecQ, mulVec, dotProduct] using this
    rw [h1, h2, h3] at hq
    exact Int.cast_injective hq
  refine ⟨aglOfHomog EZ hdeg, fun i => ?_⟩
  have hemb := aglOfHomog_apply EZ hdeg (x i)
  have hcol : zVecQ (EZ (embedZ (x i))) = zVecQ (embedZ (x' (σ i))) := by
    change zVecQ (hint1 (embedZ (x i))).choose = _
    rw [(hint1 _).choose_spec]
    have h1 : zVecQ (embedZ (x i)) = MQ.mulVec (Pi.single i 1) := by
      ext r; simp [MQ, homogMat, zVecQ, mulVec, dotProduct, Pi.single_apply]
    have h2 : Pσ.mulVec (Pi.single i 1) = Pi.single (σ i) 1 := by
      ext j; simp [Pσ, mulVec, dotProduct, Pi.single_apply]
    dsimp only [EQ]
    rw [h1, Matrix.mul_assoc, ← mulVec_mulVec _ MQ', ← mulVec_mulVec _ Pσ,
      mulVec_mulVec _ MQ⁻¹ MQ, nonsing_inv_mul _ hMQ_u, one_mulVec, h2]
    ext r; simp [MQ', homogMat, zVecQ, mulVec, dotProduct, Pi.single_apply]
  have heq : embedZ (aglOfHomog EZ hdeg (x i)) = embedZ (x' (σ i)) :=
    hemb.trans (hzq_inj hcol)
  ext r; exact congrFun heq r.succ

private noncomputable def codeOfSimplex {d q : ℕ} (x : Fin (d + 1) → Lattice d)
    (hq : (homogMat x).det.natAbs = q) (hq0 : 0 < q) : CodeClass q (d + 1) := by
  classical
  have hdet : (homogMat x).det ≠ 0 := Int.natAbs_ne_zero.mp (hq.symm ▸ hq0.ne')
  let _ : Finite (simplexQuot x) := finite_quotient_colRange (homogMat x) hdet
  have hcard : Nat.card (simplexDual x) = q := by
    rw [card_qdual, card_quotient_colRange (homogMat x) hdet, hq]
  let _ : Finite (simplexDual x) := Nat.finite_of_card_ne_zero (hcard.symm ▸ hq0.ne')
  let _ : Fintype (simplexDual x) := Fintype.ofFinite _
  let e : Fin q ≃ simplexDual x :=
    (Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])).symm
  let t : Law q := ⟨fun a b => e.symm (e a + e b),
    ⟨fun a b c => by simp [add_assoc], fun a b => by simp [add_comm],
      e.symm 0, fun a => by simp, fun a => ⟨e.symm (-e a), by simp⟩⟩⟩
  have htz : tableZero t = e.symm 0 := by
    have := t.2.2.2.choose_spec.1 (e.symm 0)
    change e.symm (e (tableZero t) + e (e.symm 0)) = e.symm 0 at this
    simpa using this
  let φ : Label t ≃+ simplexDual x := {
    toEquiv := e
    map_add' := fun a b => by change e (e.symm (e a + e b)) = e a + e b; simp }
  let m : Fin q → ℕ := fun a => (univ.filter fun i : Fin (d + 1) => simplexChar x hdet i = e a).card
  have hms : ∑ a : Fin q, m a = d + 1 := by
    have : (∑ a : Fin q, (univ.filter fun i : Fin (d + 1) => e.symm (simplexChar x hdet i) = a).card) = Fintype.card (Fin (d + 1)) := by simpa using (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (d + 1)))) (t := (univ : Finset (Fin q))) (f := fun i => e.symm (simplexChar x hdet i)) (fun _ _ => mem_univ _)).symm
    rw [Fintype.card_fin] at this
    refine (sum_congr rfl fun a _ => congrArg Finset.card ?_).trans this
    ext i; simp [Equiv.symm_apply_eq]
  have hmw : weight t m = tableZero t := by
    change (∑ a : Fin q, m a • toL t a) = (0 : Label t)
    apply φ.injective
    rw [map_zero, map_sum]
    have : ∑ a : Fin q, φ (m a • toL t a) = ∑ i : Fin (d + 1), simplexChar x hdet i := by
      simp only [map_nsmul]
      change ∑ a : Fin q, m a • e a = _
      symm
      rw [← sum_fiberwise_of_maps_to (g := fun i => e.symm (simplexChar x hdet i))
        (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun a _ => ?_
      have heq : ∑ i ∈ univ.filter (fun i => e.symm (simplexChar x hdet i) = a),
          simplexChar x hdet i =
          ∑ _i ∈ univ.filter (fun i => simplexChar x hdet i = e a), e a := by
        refine sum_congr (by ext i; simp [Equiv.symm_apply_eq]) fun i hi => (mem_filter.mp hi).2
      rw [heq, sum_const]
    rw [this, simplexChar_sum]
  have hmg : generates t m := by
    rw [generates, AddSubgroup.eq_top_iff']
    intro a
    have hcl : φ a ∈ AddSubgroup.closure (Set.range (simplexChar x hdet)) := by
      rw [simplexChar_closure x hdet]; trivial
    have : a = φ.symm (φ a) := (φ.symm_apply_apply a).symm
    rw [this]
    refine AddSubgroup.closure_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add]; exact AddSubgroup.add_mem _ h1 h2)
      (fun _ _ h1 => by rw [map_neg]; exact AddSubgroup.neg_mem _ h1) hcl
    rintro _ ⟨i, rfl⟩
    refine AddSubgroup.subset_closure ?_
    change 0 < (univ.filter fun j => simplexChar x hdet j = e (e.symm (simplexChar x hdet i))).card
    rw [e.apply_symm_apply]
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩
  exact Quotient.mk (orbitRelation q (d + 1)) ⟨⟨t, ⟨m, hms, hmw⟩⟩, hmg⟩

private lemma codeOfSimplex_spec {d q : ℕ} (x : Fin (d + 1) → Lattice d)
    (hq : (homogMat x).det.natAbs = q) (hq0 : 0 < q) (p : Generating q (d + 1)) :
    codeOfSimplex x hq hq0 = Quotient.mk (orbitRelation q (d + 1)) p ↔
      have hdet : (homogMat x).det ≠ 0 := Int.natAbs_ne_zero.mp (hq.symm ▸ hq0.ne')
      ∃ ψ : Label p.1.1 ≃+ simplexDual x,
        ∀ a : Fin q,
          Nat.card {i : Fin (d + 1) // simplexChar x hdet i = ψ a} = p.1.2.1 a := by
  classical
  have hdet : (homogMat x).det ≠ 0 := Int.natAbs_ne_zero.mp (hq.symm ▸ hq0.ne')
  unfold codeOfSimplex
  rw [Quotient.eq]
  have hgen : ∀ (e : Fin q ≃ simplexDual x),
      (∃ π : Equiv.Perm (Fin q),
        (∀ a b, π (e.symm (e a + e b)) = p.1.1.1 (π a) (π b)) ∧
        (∀ a, (univ.filter fun i => simplexChar x hdet i = e a).card = p.1.2.1 (π a))) ↔
      ∃ ψ : Label p.1.1 ≃+ simplexDual x,
        ∀ a : Fin q, Nat.card {i : Fin (d + 1) // simplexChar x hdet i = ψ a} = p.1.2.1 a := by
    intro e; constructor
    · rintro ⟨π, hresp, hm⟩
      refine ⟨{
        toEquiv := π.symm.trans e
        map_add' := fun a b => by
          have h1 := hresp (π.symm a) (π.symm b)
          have hπa : π (π.symm a) = a := π.apply_symm_apply a
          have hπb : π (π.symm b) = b := π.apply_symm_apply b
          rw [hπa, hπb] at h1
          change e (π.symm (p.1.1.1 a b)) = e (π.symm a) + e (π.symm b)
          rw [← h1, Equiv.symm_apply_apply, Equiv.apply_symm_apply] }, fun a => ?_⟩
      have hma := hm (π.symm a); rw [show π (π.symm a) = a from π.apply_symm_apply a] at hma
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hma]; rfl
    · rintro ⟨ψ, hψ⟩
      let π : Equiv.Perm (Fin q) := e.trans ψ.toEquiv.symm
      refine ⟨π, fun a b => ψ.injective ?_, fun a => ?_⟩
      · have hpa : ∀ c, ψ (toL p.1.1 (π c)) = e c := fun c => ψ.apply_symm_apply (e c)
        have h1 : ψ (toL p.1.1 (p.1.1.1 (π a) (π b))) = ψ (toL p.1.1 (π a)) + ψ (toL p.1.1 (π b)) :=
          ψ.map_add (toL p.1.1 (π a)) (toL p.1.1 (π b))
        change ψ (toL p.1.1 (π (e.symm (e a + e b)))) = ψ (toL p.1.1 (p.1.1.1 (π a) (π b)))
        rw [hpa, e.apply_symm_apply, h1, hpa, hpa]
      · have h := hψ (π a); rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
        rw [← h]; exact congrArg Finset.card (by
          ext i; simp only [mem_filter, mem_univ, true_and]
          have hpe : ψ (π a) = e a := ψ.apply_symm_apply (e a)
          rw [hpe])
  exact ⟨fun ⟨π, h1, h2⟩ => (hgen _).mp ⟨π, h1, fun a => (h2 a).symm⟩,
    fun h => let ⟨π, h1, h2⟩ := (hgen _).mpr h; ⟨π, h1, fun a => (h2 a).symm⟩⟩

private lemma codeOfSimplex_eq_iff {d q : ℕ} (x x' : Fin (d + 1) → Lattice d)
    (hq : (homogMat x).det.natAbs = q) (hq' : (homogMat x').det.natAbs = q) (hq0 : 0 < q) :
    codeOfSimplex x hq hq0 = codeOfSimplex x' hq' hq0 ↔
      ∃ (e : Lattice d ≃ᵃ[ℤ] Lattice d) (σ : Equiv.Perm (Fin (d + 1))),
        ∀ i, e (x i) = x' (σ i) := by
  classical
  have hdet : (homogMat x).det ≠ 0 := Int.natAbs_ne_zero.mp (hq.symm ▸ hq0.ne')
  have hdet' : (homogMat x').det ≠ 0 := Int.natAbs_ne_zero.mp (hq'.symm ▸ hq0.ne')
  obtain ⟨p, hp⟩ := Quotient.exists_rep (codeOfSimplex x' hq' hq0)
  rw [← hp, codeOfSimplex_spec]
  obtain ⟨ψ', hψ'⟩ := (codeOfSimplex_spec x' hq' hq0 p).mp hp.symm
  constructor
  · rintro ⟨ψ, hψ⟩
    let α : simplexDual x ≃+ simplexDual x' := ψ.symm.trans ψ'
    have hfib : ∀ a : Fin q,
        (univ.filter fun i => simplexChar x hdet i = ψ a).card =
        (univ.filter fun i => simplexChar x' hdet' i = α (ψ a)).card := fun a => by
      have e1 := hψ a; have e2 := hψ' a
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at e1 e2
      have ha : α (ψ a) = ψ' a := congrArg ψ' (ψ.symm_apply_apply a)
      rw [ha, e1, e2]
    have hbij_a : ∀ χ : simplexDual x,
        ∃ f : {i // simplexChar x hdet i = χ} ≃ {i // simplexChar x' hdet' i = α χ}, True := by
      intro χ
      obtain ⟨a, rfl⟩ := ψ.surjective χ
      exact ⟨Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hfib a), trivial⟩
    let _ : Finite (simplexQuot x) := finite_quotient_colRange (homogMat x) hdet
    let _ : Finite (simplexDual x) :=
      Finite.of_equiv _ (Classical.choice (qdual_nonempty_equiv (simplexQuot x))).symm.toEquiv
    let σ : Equiv.Perm (Fin (d + 1)) := {
      toFun := fun i => ((hbij_a (simplexChar x hdet i)).choose ⟨i, rfl⟩).1
      invFun := fun j =>
        ((hbij_a (α.symm (simplexChar x' hdet' j))).choose.symm
          ⟨j, (α.apply_symm_apply _).symm⟩).1
      left_inv := fun i => by
        set χ := simplexChar x hdet i
        set k := (hbij_a χ).choose ⟨i, rfl⟩
        have hk : α.symm (simplexChar x' hdet' k.1) = χ := by rw [k.2, α.symm_apply_apply]
        have : ∀ (χ₁ : simplexDual x) (h : χ₁ = χ) (h' : simplexChar x' hdet' k.1 = α χ₁),
            ((hbij_a χ₁).choose.symm ⟨k.1, h'⟩).1 = i := by
          rintro _ rfl _; exact congrArg Subtype.val ((hbij_a χ).choose.symm_apply_apply ⟨i, rfl⟩)
        exact this _ hk (by simp)
      right_inv := fun j => by
        set χ := α.symm (simplexChar x' hdet' j)
        set k := (hbij_a χ).choose.symm ⟨j, (α.apply_symm_apply _).symm⟩
        have : ∀ (χ₁ : simplexDual x) (h : χ₁ = χ) (h' : simplexChar x hdet k.1 = χ₁),
            ((hbij_a χ₁).choose ⟨k.1, h'⟩).1 = j := by
          rintro _ rfl _
          exact congrArg Subtype.val ((hbij_a χ).choose.apply_symm_apply ⟨j, (α.apply_symm_apply _).symm⟩)
        exact this _ k.2 rfl }
    have hσ : ∀ i, simplexChar x' hdet' (σ i) = α (simplexChar x hdet i) :=
      fun i => ((hbij_a (simplexChar x hdet i)).choose ⟨i, rfl⟩).2
    obtain ⟨e, he⟩ := exists_agl_of_char_iso x x' hdet hdet' α σ hσ
    exact ⟨e, σ, he⟩
  · rintro ⟨e, σ, he⟩
    let E := homogOfAgl e
    have hEM : ∀ z, E ((homogMat x).mulVec z) = (homogMat x').mulVec (fun j => z (σ.symm j)) := by
      intro z
      have hz : (homogMat x).mulVec z = ∑ i, z i • embedZ (x i) := by
        ext r; simp [homogMat, mulVec, dotProduct, mul_comm]
      rw [hz, map_sum]
      have hs : ∀ i, E (z i • embedZ (x i)) = z i • embedZ (x' (σ i)) := fun i => by
        rw [map_zsmul, homogOfAgl_apply, he]
      simp_rw [hs]
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, homogMat, mulVec, dotProduct]
      rw [← Equiv.sum_comp σ (fun j => embedZ (x' j) r * z (σ.symm j))]
      exact sum_congr rfl fun i _ => by rw [σ.symm_apply_apply, mul_comm]
    let gIso : simplexQuot x ≃+ simplexQuot x' :=
      QuotientAddGroup.congr (colRange (homogMat x)) (colRange (homogMat x')) E (by
        ext w; simp only [AddSubgroup.mem_map, mem_colRange]
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
          exact ⟨fun j => a (σ.symm j), (hEM a).symm⟩
        · rintro ⟨b, rfl⟩
          refine ⟨(homogMat x).mulVec (fun i => b (σ i)), ⟨_, rfl⟩, ?_⟩
          exact (hEM (fun i => b (σ i))).trans (by congr 1; ext j; exact congrArg b (σ.apply_symm_apply j)))
    let dIso : simplexDual x' ≃+ simplexDual x := {
      toFun := fun χ => χ.comp gIso.toAddMonoidHom
      invFun := fun χ => χ.comp gIso.symm.toAddMonoidHom
      left_inv := fun χ => AddMonoidHom.ext fun g => congrArg χ (gIso.apply_symm_apply g)
      right_inv := fun χ => AddMonoidHom.ext fun g => congrArg χ (gIso.symm_apply_apply g)
      map_add' := fun _ _ => rfl }
    have hd_char : ∀ i, dIso (simplexChar x' hdet' (σ i)) = simplexChar x hdet i := fun i => by
      let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (homogMat x).map (Int.cast : ℤ → ℚ)
      let MQ' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (homogMat x').map (Int.cast : ℤ → ℚ)
      have hMQ_u : IsUnit MQ.det := isUnit_iff_ne_zero.mpr (by
        rw [show MQ.det = ((homogMat x).det : ℚ) by
          simpa [MQ, RingHom.mapMatrix_apply] using ((Int.castRingHom ℚ).map_det (homogMat x)).symm]
        exact Int.cast_ne_zero.mpr hdet)
      have hMQ'_u : IsUnit MQ'.det := isUnit_iff_ne_zero.mpr (by
        rw [show MQ'.det = ((homogMat x').det : ℚ) by
          simpa [MQ', RingHom.mapMatrix_apply] using ((Int.castRingHom ℚ).map_det (homogMat x')).symm]
        exact Int.cast_ne_zero.mpr hdet')
      let EM : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
        (LinearMap.toMatrix' E.toLinearMap).map (Int.cast : ℤ → ℚ)
      have hEz : ∀ z, zVecQ (E z) = EM.mulVec (zVecQ z) := fun z => by
        have hz : (LinearMap.toMatrix' E.toLinearMap).mulVec z = E z :=
          congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' E.toLinearMap)) z
        ext r; rw [← hz]; simp [EM, zVecQ, mulVec, dotProduct]
      have hEMq : ∀ u : Fin (d + 1) → ℚ,
          EM.mulVec (MQ.mulVec u) = MQ'.mulVec (fun j => u (σ.symm j)) := fun u => by
        have hcol : ∀ k, EM.mulVec (MQ.mulVec (Pi.single k 1)) =
            MQ'.mulVec (fun j => (Pi.single k (1 : ℚ) : Fin (d + 1) → ℚ) (σ.symm j)) := fun k => by
          have := congrArg zVecQ (hEM (Pi.single k 1))
          rw [hEz] at this
          convert this using 2
          · ext r; simp [MQ, zVecQ, mulVec, dotProduct, Pi.single_apply]
          · ext r; simp [MQ', zVecQ, mulVec, dotProduct, Pi.single_apply]
        have hu : u = ∑ k, u k • Pi.single k 1 := by ext k; simp [Pi.single_apply]
        conv_lhs => rw [hu, mulVec_sum, mulVec_sum]
        have hrhs : (fun j => u (σ.symm j)) =
            ∑ k, u k • (fun j => (Pi.single k (1 : ℚ) : Fin (d + 1) → ℚ) (σ.symm j)) := by
          ext j; rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
          · simp [Pi.single_apply]
          · intro k _ hk; simp [Pi.single_apply, Ne.symm hk]
          · simp
        rw [hrhs, mulVec_sum]
        exact sum_congr rfl fun k _ => by rw [mulVec_smul, mulVec_smul, hcol k, mulVec_smul]
      refine AddMonoidHom.ext (Quotient.ind fun z => ?_)
      change simplexChar x' hdet' (σ i) (QuotientAddGroup.mk (E z)) =
        simplexChar x hdet i (QuotientAddGroup.mk z)
      rw [simplexChar_mk, simplexChar_mk]; congr 1
      have := hEMq (MQ⁻¹.mulVec (zVecQ z))
      rw [mulVec_mulVec _ MQ MQ⁻¹, mul_nonsing_inv _ hMQ_u, one_mulVec, ← hEz z] at this
      have := congrArg MQ'⁻¹.mulVec this
      rw [mulVec_mulVec, nonsing_inv_mul _ hMQ'_u, one_mulVec] at this
      simpa using congrFun this (σ i)
    refine ⟨ψ'.trans dIso, fun a => ?_⟩
    rw [← hψ' a, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_)
      (fun _ _ _ _ h => σ.injective h) (fun j hj => ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact dIso.injective ((hd_char i).trans hi)
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      rw [← hd_char (σ.symm j), σ.apply_symm_apply, hj]; rfl

private lemma codeOfSimplex_surjective {d q : ℕ} (hd : 1 ≤ d) (hq0 : 0 < q) :
    ∀ c : CodeClass q (d + 1), ∃ x : Fin (d + 1) → Lattice d,
      ∃ hq : (homogMat x).det.natAbs = q, codeOfSimplex x hq hq0 = c := by
  classical
  have _ := hd
  refine Quotient.ind fun p => ?_
  let t := p.1.1
  let m := p.1.2
  have hsum : ∑ a : Fin q, m.1 a = Fintype.card (Fin (d + 1)) := by simp [m.2.1]
  let sigType := Σ a : Fin q, Fin (m.1 a)
  have hsc : Fintype.card sigType = d + 1 := by simp [sigType, m.2.1]
  let es : Fin (d + 1) ≃ sigType := (Fintype.equivFinOfCardEq hsc).symm
  let χ : Fin (d + 1) → Label t := fun i => (es i).1
  have hχ_card : ∀ a : Fin q, (univ.filter fun i => (χ i : Fin q) = a).card = m.1 a := fun a => by
    rw [← Fintype.card_coe, ← Fintype.card_fin (m.1 a)]
    refine Fintype.card_congr
      { toFun := fun i => Fin.cast (congrArg m.1 (show (es i.1).1 = a from (mem_filter.mp i.2).2)) (es i.1).2
        invFun := fun b => ⟨es.symm ⟨a, b⟩, mem_filter.mpr ⟨mem_univ _, by
          change (es (es.symm ⟨a, b⟩)).1 = a; rw [Equiv.apply_symm_apply]⟩⟩
        left_inv := fun ⟨i, hi⟩ => Subtype.ext (es.injective (by
          dsimp only; rw [Equiv.apply_symm_apply]
          have hgen : ∀ (p : sigType) (hp : p.1 = a),
              (⟨a, Fin.cast (congrArg m.1 hp) p.2⟩ : sigType) = p := by
            rintro ⟨_, _⟩ rfl; rfl
          exact hgen (es i) (mem_filter.mp hi).2))
        right_inv := fun b => Fin.ext (by
          dsimp only [Fin.val_cast]
          have hs : es (es.symm ⟨a, b⟩) = ⟨a, b⟩ := es.apply_symm_apply ⟨a, b⟩
          exact congrArg (fun p : sigType => p.2.1) hs) }
  have hχ_sum : ∑ i : Fin (d + 1), χ i = 0 := by
    have : ∑ i : Fin (d + 1), χ i = ∑ a : Fin q, m.1 a • toL t a := by
      rw [← sum_fiberwise_of_maps_to (g := fun i => (χ i : Fin q)) (fun _ _ => mem_univ _)]
      refine sum_congr rfl fun a _ => ?_
      calc ∑ i ∈ univ.filter (fun i => (χ i : Fin q) = a), χ i
          = ∑ _i ∈ univ.filter (fun i => χ i = a), toL t a :=
            sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = m.1 a • toL t a := by rw [sum_const, hχ_card a]
    rw [this]; exact m.2.2
  have hχ_gen : AddSubgroup.closure (Set.range χ) = ⊤ := by
    have hsub : {a : Label t | 0 < m.1 a} ⊆ Set.range χ := fun a ha => by
      change 0 < m.1 a at ha; rw [← hχ_card a, Finset.card_pos] at ha
      obtain ⟨i, hi⟩ := ha
      exact ⟨i, (mem_filter.mp hi).2⟩
    exact top_unique (p.2 ▸ AddSubgroup.closure_mono hsub)
  let K := QDual (Label t)
  have hKc : Nat.card K = q := by rw [card_qdual, Nat.card_eq_fintype_card]; exact Fintype.card_fin q
  let Λ : Submodule ℤ (Fin (d + 1) → ℚ) := {
    carrier := {w | ∃ κ : K, ∀ i, (w i : QCircle) = κ (χ i)}
    zero_mem' := ⟨0, fun _ => by change ((0 : ℚ) : QCircle) = 0; exact QuotientAddGroup.mk_zero _⟩
    add_mem' := by
      rintro w₁ w₂ ⟨κ₁, h1⟩ ⟨κ₂, h2⟩
      exact ⟨κ₁ + κ₂, fun i => by
        change ((w₁ i + w₂ i : ℚ) : QCircle) = κ₁ (χ i) + κ₂ (χ i)
        rw [QuotientAddGroup.mk_add, h1 i, h2 i]⟩
    smul_mem' := by
      rintro c w ⟨κ, h⟩
      exact ⟨c • κ, fun i => by
        change (((c : ℚ) * w i : ℚ) : QCircle) = c • κ (χ i)
        rw [← zsmul_eq_mul, QuotientAddGroup.mk_zsmul, h i]⟩ }
  let Z0 : Submodule ℤ (Fin (d + 1) → ℚ) := {
    carrier := Set.range zVecQ
    zero_mem' := ⟨0, by ext i; simp [zVecQ]⟩
    add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by ext i; simp [zVecQ]⟩
    smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨c • a, by ext i; simp [zVecQ]⟩ }
  let bigL : Submodule ℤ (Fin (d + 1) → ℚ) :=
    Submodule.span ℤ (Set.range fun i : Fin (d + 1) => Pi.single i (1 / (q : ℚ)))
  have hΛ_sub : Λ ≤ bigL := by
    rintro w ⟨κ, hκ⟩
    have hq_int : ∀ i, ∃ z : ℤ, w i = (z : ℚ) / (q : ℚ) := fun i => by
      have : ((q : ℚ) * w i : QCircle) = 0 := by
        rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul, hκ i, ← map_nsmul, v_nsmul_label, map_zero]
      obtain ⟨z, hz⟩ := (qcircle_eq_zero_iff _).mp this
      have hqq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
      exact ⟨z, by field_simp [hqq]; linarith⟩
    have hw : w = ∑ i, (hq_int i).choose • Pi.single i (1 / (q : ℚ)) := by
      ext i; rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul, mul_one_div]
        exact (hq_int i).choose_spec
      · intro j _ hj; simp [Pi.single_apply, hj.symm]
      · simp
    rw [hw]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have _ : Module.Finite ℤ bigL := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  have _ : Module.Finite ℤ Λ :=
    Module.Finite.of_injective (Submodule.inclusion hΛ_sub) (Submodule.inclusion_injective _)
  have hZ_sub : Z0 ≤ Λ := by
    rintro _ ⟨z, rfl⟩
    exact ⟨0, fun i => (qcircle_eq_zero_iff _).mpr ⟨z i, rfl⟩⟩
  have hσ_int : ∀ w ∈ Λ, ∃ z : ℤ, (z : ℚ) = ∑ i, w i := by
    rintro w ⟨κ, hκ⟩
    rw [← qcircle_eq_zero_iff, QuotientAddGroup.mk_sum]
    simp_rw [hκ]; rw [← map_sum, hχ_sum, map_zero]
  let σ : Λ →ₗ[ℤ] ℤ := {
    toFun := fun w => (hσ_int w.1 w.2).choose
    map_add' := fun w₁ w₂ => Int.cast_injective (α := ℚ) (by
      change ((hσ_int (w₁ + w₂).1 (w₁ + w₂).2).choose : ℚ) =
        (((hσ_int w₁.1 w₁.2).choose + (hσ_int w₂.1 w₂.2).choose : ℤ) : ℚ)
      rw [Int.cast_add, (hσ_int (w₁ + w₂).1 (w₁ + w₂).2).choose_spec,
        (hσ_int w₁.1 w₁.2).choose_spec, (hσ_int w₂.1 w₂.2).choose_spec]
      exact Finset.sum_add_distrib)
    map_smul' := fun c w => Int.cast_injective (α := ℚ) (by
      change ((hσ_int (c • w).1 (c • w).2).choose : ℚ) =
        ((c * (hσ_int w.1 w.2).choose : ℤ) : ℚ)
      rw [Int.cast_mul, (hσ_int (c • w).1 (c • w).2).choose_spec,
        (hσ_int w.1 w.2).choose_spec, mul_sum]
      exact sum_congr rfl fun i _ => by change c • w.1 i = (c : ℚ) * w.1 i; exact zsmul_eq_mul (w.1 i) c) }
  let e0 : Λ := ⟨zVecQ (Pi.single 0 1), hZ_sub ⟨Pi.single 0 1, rfl⟩⟩
  have hσ0 : σ e0 = 1 := Int.cast_injective (α := ℚ) (by
    change ((hσ_int e0.1 e0.2).choose : ℚ) = ((1 : ℤ) : ℚ)
    rw [(hσ_int e0.1 e0.2).choose_spec]; simp [e0, zVecQ, Pi.single_apply])
  let Λ0 := LinearMap.ker σ
  have _ : Module.Finite ℤ Λ0 :=
    Module.Finite.of_injective Λ0.subtype Subtype.val_injective
  have _ : Module.Free ℤ Λ0 := Module.free_of_finite_type_torsion_free'
  have _ : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  let splitEquiv : (ℤ × Λ0) ≃ₗ[ℤ] Λ := {
    toFun := fun p => p.1 • e0 + p.2.1
    invFun := fun w => (σ w, ⟨w - σ w • e0, by simp [Λ0, LinearMap.mem_ker, hσ0]⟩)
    map_add' := fun p₁ p₂ => by simp [add_smul]; abel
    map_smul' := fun c p => by simp [mul_smul, smul_add]
    left_inv := fun p => by
      have hs : σ (p.1 • e0 + p.2.1) = p.1 := by
        simp [hσ0, LinearMap.mem_ker.mp p.2.2]
      ext <;> simp [hs]
    right_inv := fun w => by simp }
  have hrank_Λ : Module.finrank ℤ Λ = d + 1 := by
    have h1 : Module.finrank ℤ Z0 = d + 1 := by
      let ezf : (Fin (d + 1) → ℤ) →ₗ[ℤ] Z0 :=
        { toFun := fun z => ⟨zVecQ z, ⟨z, rfl⟩⟩
          map_add' := fun a b => Subtype.ext (by ext i; simp [zVecQ])
          map_smul' := fun c a => Subtype.ext (by ext i; simp [zVecQ, smul_eq_mul]) }
      let ez : (Fin (d + 1) → ℤ) ≃ₗ[ℤ] Z0 := LinearEquiv.ofBijective ezf
        ⟨fun a b h => funext fun i => Int.cast_injective (congrFun (congrArg Subtype.val h) i),
          fun ⟨_, z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
      simpa using ez.finrank_eq.symm
    have h2 : Module.finrank ℤ bigL ≤ d + 1 := by
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
      let eb : (Fin (d + 1) → ℤ) →ₗ[ℤ] bigL := {
        toFun := fun z => ⟨∑ i, z i • Pi.single i (1 / (q : ℚ)),
          sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
        map_add' := fun a b => Subtype.ext (by simp [add_smul, sum_add_distrib])
        map_smul' := fun c a => Subtype.ext (by simp [mul_smul, smul_sum]) }
      have hsurj : Function.Surjective eb := fun ⟨w, hw⟩ => by
        refine Submodule.span_induction (by rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, Subtype.ext (by
            ext j; simp [eb, Pi.single_apply])⟩)
          ⟨0, Subtype.ext (by simp [eb])⟩
          (fun u v _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, Subtype.ext (by
            have := congrArg Subtype.val (eb.map_add a b); rw [ha, hb] at this; exact this)⟩)
          (fun c u _ ⟨a, ha⟩ => ⟨c • a, Subtype.ext (by
            have := congrArg Subtype.val (eb.map_smul c a); rw [ha] at this; exact this)⟩) hw
      have hinj : Function.Injective eb := fun a b h => funext fun i => by
        have h0 := congrFun (congrArg Subtype.val h) i
        have hev : ∀ f : Fin (d + 1) → ℤ, (eb f).1 i = (f i : ℚ) * (1 / (q : ℚ)) := fun f => by
          change (∑ c, f c • Pi.single c (1 / (q : ℚ))) i = _
          rw [Finset.sum_apply, Finset.sum_eq_single i]
          · rw [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul]
          · intro c _ hc; simp [Pi.single_apply, hc.symm]
          · simp
        rw [hev a, hev b] at h0
        exact Int.cast_injective (mul_right_cancel₀ (one_div_ne_zero hq_ne) h0)
      exact (LinearEquiv.ofBijective eb ⟨hinj, hsurj⟩).finrank_eq.symm.le.trans
        (by simp)
    have hle1 : Module.finrank ℤ Z0 ≤ Module.finrank ℤ Λ :=
      LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hZ_sub)
    have hle2 : Module.finrank ℤ Λ ≤ Module.finrank ℤ bigL :=
      LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hΛ_sub)
    omega
  have hrank_Λ0 : Module.finrank ℤ Λ0 = d := by
    have := splitEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, hrank_Λ] at this
    omega
  let bΛ0 : Module.Basis (Fin d) ℤ Λ0 := Module.finBasisOfFinrankEq ℤ Λ0 hrank_Λ0
  let Φ : Λ ≃ₗ[ℤ] (Fin (d + 1) → ℤ) :=
    splitEquiv.symm.trans
      { toFun := fun p => Fin.cons p.1 (fun r => bΛ0.repr p.2 r)
        invFun := fun z => (z 0, bΛ0.repr.symm (Finsupp.equivFunOnFinite.symm fun r : Fin d => z r.succ))
        map_add' := fun p₁ p₂ => by ext i; refine Fin.cases rfl (fun _ => by simp) i
        map_smul' := fun c p => by ext i; refine Fin.cases rfl (fun _ => by simp) i
        left_inv := fun ⟨a, u⟩ => Prod.ext rfl (by
          have : (Finsupp.equivFunOnFinite.symm fun r : Fin d => bΛ0.repr u r) = bΛ0.repr u := by
            ext r; rfl
          simp_rw [Fin.cons_succ]; rw [this, LinearEquiv.symm_apply_apply])
        right_inv := fun z => by
          ext i; refine Fin.cases rfl (fun r => ?_) i
          simp only [Fin.cons_succ, LinearEquiv.apply_symm_apply]; rfl }
  have hΦ_deg : ∀ w : Λ, Φ w 0 = σ w := fun _ => rfl
  let ei : Fin (d + 1) → Λ := fun i => ⟨zVecQ (Pi.single i 1), hZ_sub ⟨Pi.single i 1, rfl⟩⟩
  let x : Fin (d + 1) → Lattice d := fun i r => Φ (ei i) r.succ
  have hemb_x : ∀ i, embedZ (x i) = Φ (ei i) := fun i => by
    ext k; refine Fin.cases ?_ (fun _ => rfl) k
    have h1 : σ (ei i) = 1 := Int.cast_injective (α := ℚ) (by
      change ((hσ_int (ei i).1 (ei i).2).choose : ℚ) = ((1 : ℤ) : ℚ)
      rw [(hσ_int (ei i).1 (ei i).2).choose_spec]; simp [ei, zVecQ, Pi.single_apply])
    simp [embedZ, hΦ_deg, h1]
  have hrange_eq : ∀ z : Fin (d + 1) → ℤ, z ∈ colRange (homogMat x) ↔ (Φ.symm z).1 ∈ Z0 := by
    intro z; constructor
    · rintro ⟨a, rfl⟩
      have hma : (homogMat x).mulVec a = Φ ⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ := by
        have ha : (⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ : Λ) = ∑ i, a i • ei i := Subtype.ext (by
          ext k; simp [ei, zVecQ, Pi.single_apply])
        rw [ha, map_sum]; ext k
        simp [homogMat, hemb_x, mulVec, dotProduct, mul_comm]
      change (Φ.symm ((homogMat x).mulVec a)).1 ∈ Z0
      rw [hma, Φ.symm_apply_apply]; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have hma : (homogMat x).mulVec a = Φ ⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ := by
        have ha' : (⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ : Λ) = ∑ i, a i • ei i := Subtype.ext (by
          ext k; simp [ei, zVecQ, Pi.single_apply])
        rw [ha', map_sum]; ext k
        simp [homogMat, hemb_x, mulVec, dotProduct, mul_comm]
      change (homogMat x).mulVec a = z
      rw [hma, show (⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ : Λ) = Φ.symm z from Subtype.ext ha,
        Φ.apply_symm_apply]
  have hκ_uniq : ∀ (κ₁ κ₂ : K), (∀ i, κ₁ (χ i) = κ₂ (χ i)) → κ₁ = κ₂ := fun κ₁ κ₂ h => by
    refine AddMonoidHom.ext fun a => ?_
    have ha : a ∈ AddSubgroup.closure (Set.range χ) := by rw [hχ_gen]; trivial
    exact AddSubgroup.closure_induction (by rintro _ ⟨i, rfl⟩; exact h i)
      (by simp) (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ h1 => by simp [h1]) ha
  let qToK : simplexQuot x →+ K := QuotientAddGroup.lift (colRange (homogMat x))
    { toFun := fun z => (Φ.symm z).2.choose
      map_zero' := hκ_uniq _ _ fun i => by
        have h0 : (((Φ.symm 0).1 i : ℚ) : QCircle) = 0 := by
          have : (Φ.symm 0).1 i = 0 := congrFun (congrArg Subtype.val Φ.symm.map_zero) i
          rw [this]; exact (QuotientAddGroup.mk' _).map_zero
        exact ((Φ.symm 0).2.choose_spec i).symm.trans h0
      map_add' := fun z₁ z₂ => hκ_uniq _ _ fun i => by
        have h12 := (Φ.symm (z₁ + z₂)).2.choose_spec i
        have hsum : (Φ.symm (z₁ + z₂)).1 i = (Φ.symm z₁).1 i + (Φ.symm z₂).1 i :=
          congrFun (congrArg Subtype.val (Φ.symm.map_add z₁ z₂)) i
        have hq : (((Φ.symm (z₁ + z₂)).1 i : ℚ) : QCircle) =
            (((Φ.symm z₁).1 i : ℚ) : QCircle) + (((Φ.symm z₂).1 i : ℚ) : QCircle) := by
          rw [hsum]; exact (QuotientAddGroup.mk' _).map_add _ _
        exact h12.symm.trans (hq.trans (congrArg₂ (· + ·)
          ((Φ.symm z₁).2.choose_spec i) ((Φ.symm z₂).2.choose_spec i))) }
    (fun z hz => hκ_uniq _ _ fun i => by
      obtain ⟨a, ha⟩ := (hrange_eq z).mp hz
      have h0 : (((Φ.symm z).1 i : ℚ) : QCircle) = 0 := by
        rw [← congrFun ha i, qcircle_eq_zero_iff]; exact ⟨a i, rfl⟩
      exact ((Φ.symm z).2.choose_spec i).symm.trans h0)
  have hqK_bij : Function.Bijective qToK := by
    refine ⟨(injective_iff_map_eq_zero _).mpr (Quotient.ind fun z hz => ?_), fun κ => ?_⟩
    · rw [QuotientAddGroup.eq_zero_iff, hrange_eq]
      have hall : ∀ i, ∃ a : ℤ, (a : ℚ) = (Φ.symm z).1 i := fun i => by
        rw [← qcircle_eq_zero_iff, (Φ.symm z).2.choose_spec i]
        exact DFunLike.congr_fun hz (χ i)
      exact ⟨fun i => (hall i).choose, funext fun i => (hall i).choose_spec⟩
    · have hlift : ∀ i, ∃ r : ℚ, (r : QCircle) = κ (χ i) :=
        fun i => QuotientAddGroup.mk_surjective (κ (χ i))
      let w : Λ := ⟨fun i => (hlift i).choose, κ, fun i => (hlift i).choose_spec⟩
      refine ⟨QuotientAddGroup.mk (Φ w), hκ_uniq _ _ fun i => ?_⟩
      change (Φ.symm (Φ w)).2.choose (χ i) = κ (χ i)
      have hw : (Φ.symm (Φ w)).1 i = (hlift i).choose :=
        congrFun (congrArg Subtype.val (Φ.symm_apply_apply w)) i
      exact ((Φ.symm (Φ w)).2.choose_spec i).symm.trans (by rw [hw]; exact (hlift i).choose_spec)
  have hdet : (homogMat x).det ≠ 0 := by
    intro h0
    let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (homogMat x).map (Int.cast : ℤ → ℚ)
    have hMQ0 : MQ.det = 0 := by
      rw [show MQ.det = ((homogMat x).det : ℚ) by
        simpa [MQ, RingHom.mapMatrix_apply] using ((Int.castRingHom ℚ).map_det (homogMat x)).symm, h0, Int.cast_zero]
    obtain ⟨v, hvn, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMQ0
    let D : ℕ := ∏ i : Fin (d + 1), (v i).den
    have hDp : (D : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (v i).den_nz)
    have hint : ∀ i, ∃ a : ℤ, (a : ℚ) = (D : ℚ) * v i := fun i => by
      have hdvd : (v i).den ∣ D := Finset.dvd_prod_of_mem _ (mem_univ i)
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(v i).num * k, ?_⟩
      rw [hk]; push_cast
      have := Rat.mul_den_eq_num (v i)
      have hdn : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
      calc ((v i).num : ℚ) * (k : ℚ) = (v i * (v i).den) * k := by rw [this]
        _ = ((v i).den * k) * v i := by ring
    let a : Fin (d + 1) → ℤ := fun i => (hint i).choose
    have hma : (homogMat x).mulVec a = 0 := by
      ext r
      have : ((homogMat x).mulVec a r : ℚ) = (MQ.mulVec ((D : ℚ) • v)) r := by
        simp only [MQ, mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
          Int.cast_mul]
        exact sum_congr rfl fun i _ => by rw [(hint i).choose_spec]
      rw [mulVec_smul, hv0, smul_zero, Pi.zero_apply] at this
      exact_mod_cast this
    have hΦa : Φ ⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ = 0 := by
      have ha : (⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ : Λ) = ∑ i, a i • ei i := Subtype.ext (by
        ext k; simp [ei, zVecQ, Pi.single_apply])
      rw [← hma, ha, map_sum]; ext k
      simp [homogMat, hemb_x, mulVec, dotProduct, mul_comm]
    have ha0 : zVecQ a = 0 := congrArg Subtype.val (Φ.injective (hΦa.trans Φ.map_zero.symm))
    apply hvn; ext i
    have h0 : (a i : ℚ) = 0 := congrFun ha0 i
    rw [(hint i).choose_spec, mul_eq_zero] at h0
    exact h0.resolve_left hDp
  have hq : (homogMat x).det.natAbs = q := by
    rw [← card_quotient_colRange (homogMat x) hdet]
    exact (Nat.card_congr (Equiv.ofBijective qToK hqK_bij)).trans hKc
  refine ⟨x, hq, (codeOfSimplex_spec x hq hq0 p).mpr ?_⟩
  let qIso : simplexQuot x ≃+ K := AddEquiv.ofBijective qToK hqK_bij
  let evL : Label t ≃+ QDual K :=
    AddEquiv.ofBijective (evalQDual (Label t)) (evalQDual_bijective (Label t))
  let ψ : Label t ≃+ simplexDual x := evL.trans
    { toFun := fun f => f.comp qIso.toAddMonoidHom
      invFun := fun g => g.comp qIso.symm.toAddMonoidHom
      left_inv := fun f => AddMonoidHom.ext fun _ => by simp
      right_inv := fun g => AddMonoidHom.ext fun _ => by simp
      map_add' := fun _ _ => rfl }
  have hchar_eq : ∀ i, simplexChar x hdet i = ψ (χ i) := fun i => by
    let MQ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ := (homogMat x).map (Int.cast : ℤ → ℚ)
    have hMQ_u : IsUnit MQ.det := isUnit_iff_ne_zero.mpr (by
      rw [show MQ.det = ((homogMat x).det : ℚ) by
        simpa [MQ, RingHom.mapMatrix_apply] using ((Int.castRingHom ℚ).map_det (homogMat x)).symm]
      exact Int.cast_ne_zero.mpr hdet)
    refine AddMonoidHom.ext (Quotient.ind fun z => ?_)
    have h1 : ψ (χ i) (QuotientAddGroup.mk z) = ((Φ.symm z).1 i : QCircle) :=
      ((Φ.symm z).2.choose_spec i).symm
    rw [h1, simplexChar_mk]; congr 1
    have hmul : (Φ.symm z).1 = MQ⁻¹.mulVec (zVecQ z) := by
      let u := (Φ.symm z).1
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
      have hqu : ∃ a : Fin (d + 1) → ℤ, zVecQ a = (q : ℚ) • u := by
        have hall : ∀ k, ∃ ak : ℤ, (ak : ℚ) = (q : ℚ) * u k := fun k => by
          rw [← qcircle_eq_zero_iff, ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul,
            (Φ.symm z).2.choose_spec k, ← map_nsmul, v_nsmul_label, map_zero]
        exact ⟨fun k => (hall k).choose, funext fun k => (hall k).choose_spec⟩
      obtain ⟨a, ha⟩ := hqu
      have hΦa : Φ ⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ = (q : ℤ) • z := by
        have hsub : (⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ : Λ) = (q : ℤ) • Φ.symm z :=
          Subtype.ext (funext fun k => (congrFun ha k).trans (zsmul_eq_mul (u k) (q : ℤ)).symm)
        rw [hsub, map_smul, Φ.apply_symm_apply]
      have hma : (homogMat x).mulVec a = (q : ℤ) • z := by
        rw [← hΦa]
        have ha' : (⟨zVecQ a, hZ_sub ⟨a, rfl⟩⟩ : Λ) = ∑ k, a k • ei k := Subtype.ext (by
          ext k; simp [ei, zVecQ, Pi.single_apply])
        rw [ha', map_sum]; ext k
        simp [homogMat, hemb_x, mulVec, dotProduct, mul_comm]
      have hmaq : MQ.mulVec ((q : ℚ) • u) = (q : ℚ) • zVecQ z := by
        rw [← ha]; ext r
        have := congrFun hma r
        simp only [MQ, zVecQ, mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        exact_mod_cast this
      rw [mulVec_smul] at hmaq
      have hmu : MQ.mulVec u = zVecQ z :=
        funext fun r => mul_left_cancel₀ hq_ne (congrFun hmaq r)
      rw [← hmu, mulVec_mulVec, nonsing_inv_mul _ hMQ_u, one_mulVec]
    exact congrFun hmul.symm i
  refine ⟨ψ, fun a => ?_⟩
  rw [← hχ_card a, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext i; simp only [mem_filter, mem_univ, true_and, hchar_eq i]; exact ψ.injective.eq_iff

private lemma simplex_vertices_unique {d : ℕ} (x : Fin (d + 1) → Lattice d)
    (hdet : (homogMat x).det ≠ 0) (T' : Points d) (hcard : T'.card = d + 1)
    (hhull : hull T' = convexHull ℝ (Set.range fun i => zVecR (x i))) :
    T' = univ.image x := by
  classical
  obtain ⟨L, _, _, _, hsum1, hcomb, huniq, _⟩ := bary_functional x hdet
  have hsub : univ.image x ⊆ T' := by
    rintro _ hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hmem : zVecR (x i) ∈ hull T' := hhull.symm ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
    rw [hull, _root_.convexHull_eq] at hmem
    obtain ⟨ι, s, w, p, hw0, hws, hpT, hcm⟩ := hmem
    simp only [Finset.centerMass, hws, inv_one, one_smul] at hcm
    have hp_hull : ∀ k ∈ s, 0 ≤ L i (p k) ∧ L i (p k) ≤ 1 := fun k hk => by
      have hpk : p k ∈ convexHull ℝ (Set.range fun j => zVecR (x j)) :=
        hhull ▸ subset_convexHull ℝ _ (hpT k hk)
      obtain ⟨μ, hμ0, hμs, hμc⟩ := (mem_simplex_bary _ _).mp hpk
      have he := (huniq μ (p k) hμs hμc i).symm
      rw [he]
      exact ⟨hμ0 i, (single_le_sum (fun j _ => hμ0 j) (mem_univ i)).trans_eq hμs⟩
    have hLi_xi : L i (zVecR (x i)) = 1 :=
      ((huniq (fun j => if j = i then 1 else 0) (zVecR (x i)) (by simp) (by simp [ite_smul]) i).symm).trans (if_pos rfl)
    have hLi_sum : ∑ k ∈ s, w k * L i (p k) = 1 := by
      let μ : Fin (d + 1) → ℝ := fun j => ∑ k ∈ s, w k * L j (p k)
      have hμs : ∑ j, μ j = 1 := by
        simp only [μ]; rw [sum_comm]
        simp_rw [← mul_sum, hsum1, mul_one]; exact hws
      have hμc : ∑ j, μ j • zVecR (x j) = zVecR (x i) := by
        simp only [μ, sum_smul]; rw [sum_comm]
        simp_rw [mul_smul, ← smul_sum, hcomb]; exact hcm
      rw [← huniq μ _ hμs hμc i] at hLi_xi; exact hLi_xi
    have hex : ∃ k ∈ s, 0 < w k ∧ L i (p k) = 1 := by
      have ⟨k₀, hk₀, hwk₀⟩ : ∃ k ∈ s, 0 < w k := by
        by_contra hall; push_neg at hall
        have : ∑ k ∈ s, w k = 0 := sum_eq_zero fun k hk => le_antisymm (hall k hk) (hw0 k hk)
        linarith
      refine ⟨k₀, hk₀, hwk₀, ?_⟩
      by_contra hne
      have hlt : w k₀ * L i (p k₀) < w k₀ * 1 :=
        mul_lt_mul_of_pos_left (lt_of_le_of_ne (hp_hull k₀ hk₀).2 hne) hwk₀
      have hle : ∀ k ∈ s.erase k₀, w k * L i (p k) ≤ w k * 1 := fun k hk =>
        mul_le_mul_of_nonneg_left (hp_hull k (mem_of_mem_erase hk)).2 (hw0 k (mem_of_mem_erase hk))
      have := add_lt_add_of_lt_of_le hlt (sum_le_sum hle)
      rw [add_sum_erase s (fun k => w k * L i (p k)) hk₀, add_sum_erase s (fun k => w k * 1) hk₀] at this
      simp only [mul_one] at this; linarith
    obtain ⟨k, hk, _, hLk⟩ := hex
    have hpk : p k ∈ convexHull ℝ (Set.range fun j => zVecR (x j)) :=
      hhull ▸ subset_convexHull ℝ _ (hpT k hk)
    obtain ⟨μ, hμ0, hμs, hμc⟩ := (mem_simplex_bary _ _).mp hpk
    have hμi : μ i = 1 := (huniq μ (p k) hμs hμc i).trans hLk
    have hμj : ∀ j ≠ i, μ j = 0 := fun j hj => by
      have : μ i + μ j ≤ ∑ l, μ l := by
        rw [← add_sum_erase _ _ (mem_univ i)]
        have hle := single_le_sum (f := μ) (fun l _ => hμ0 l) (mem_erase.mpr ⟨hj, mem_univ j⟩)
        linarith
      linarith [hμ0 j]
    have hpeq : p k = zVecR (x i) := by
      rw [← hμc, ← add_sum_erase _ _ (mem_univ i), hμi, one_smul,
        sum_eq_zero fun j hj => by simp [hμj j (ne_of_mem_erase hj)], add_zero]
    obtain ⟨z, hzT, hzp⟩ := hpT k hk
    have hzx : z = x i := funext fun r => Int.cast_injective (congrFun (hzp.trans hpeq) r)
    exact hzx ▸ hzT
  have hxi : Function.Injective x := fun i j hij => by
    by_contra hne
    refine hdet (Matrix.det_zero_of_column_eq hne fun r => by simp [homogMat, hij])
  exact (eq_of_subset_of_card_le hsub (by rw [hcard, card_image_of_injective _ hxi, card_univ, Fintype.card_fin])).symm

private lemma simplexLayer_rep {d q : ℕ} (hq0 : 0 < q) {c : Quotient (latticeEquiv d)}
    (hc : c ∈ simplexLayer d q) :
    ∃ x : Fin (d + 1) → Lattice d,
      (homogMat x).det.natAbs = q ∧
      Quotient.mk (latticeEquiv d) (satPoints (univ.image x)) = c := by
  classical
  obtain ⟨⟨P₀, hP₀c, hP₀sat, _, _⟩, P, T, hPc, hvol, hTcard, hThull⟩ := hc
  have hTe : Fintype.card T = d + 1 := by simp [hTcard]
  let eT : Fin (d + 1) ≃ T := (Fintype.equivFinOfCardEq hTe).symm
  let x : Fin (d + 1) → Lattice d := fun i => (eT i).1
  have himg : univ.image x = T := by
    ext z; simp only [mem_image, mem_univ, true_and, x]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (eT i).2, fun hz => ⟨eT.symm ⟨z, hz⟩, by simp⟩⟩
  have hrange : Set.range (fun i => zVecR (x i)) =
      (fun z : Lattice d => zVecR z) '' (T : Set (Lattice d)) := by
    rw [← himg]; ext w; simp [zVecR]
  have hnv : ((homogMat x).det.natAbs : ℝ) = (q : ℝ) := by
    rw [← normVolume_simplexZ x, hrange]
    change normVolume T = (q : ℝ)
    unfold normVolume at hvol ⊢; rwa [hThull]
  have hq : (homogMat x).det.natAbs = q := by exact_mod_cast hnv
  refine ⟨x, hq, ?_⟩
  rw [himg, ← hP₀c]
  obtain ⟨e, he⟩ := Quotient.exact (hPc.trans hP₀c.symm)
  apply Quotient.sound
  refine ⟨e, fun z => ?_⟩
  rw [mem_satPoints, hThull, hP₀sat, ← hull_image_agl e P P₀ he]
  refine ⟨fun hz => ⟨zVecR z, hz, aglReal_zVec e z⟩, ?_⟩
  rintro ⟨w, hw, hwe⟩
  have hinj : Function.Injective (aglReal e) := fun u v huv => by
    have hinv : ∀ p, aglReal e.symm (aglReal e p) = p := fun p => by
      let M : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix' e.linear.toLinearMap
      let N : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix' e.symm.linear.toLinearMap
      have hNM : N * M = 1 := by
        rw [← LinearMap.toMatrix'_comp]
        have : e.symm.linear.toLinearMap.comp e.linear.toLinearMap = LinearMap.id :=
          LinearMap.ext e.linear.symm_apply_apply
        rw [this, LinearMap.toMatrix'_id]
      have hNM_R : (N.map (Int.cast : ℤ → ℝ)) * (M.map (Int.cast : ℤ → ℝ)) = 1 := by
        change (Int.castRingHom ℝ).mapMatrix N * (Int.castRingHom ℝ).mapMatrix M = 1
        rw [← RingHom.map_mul, hNM, map_one]
      have h0 : (N.map (Int.cast : ℤ → ℝ)).mulVec (zVecR (e 0)) + zVecR (e.symm 0) = 0 := by
        have := aglReal_zVec e.symm (e 0); rw [e.symm_apply_apply] at this
        exact this.trans (by ext r; simp [zVecR])
      change (N.map (Int.cast : ℤ → ℝ)).mulVec ((M.map (Int.cast : ℤ → ℝ)).mulVec p + zVecR (e 0)) + zVecR (e.symm 0) = p
      rw [mulVec_add, mulVec_mulVec, hNM_R, one_mulVec, add_assoc, h0, add_zero]
    rw [← hinv u, ← hinv v, huv]
  rwa [← hinj (hwe.trans (aglReal_zVec e z).symm)]

private lemma simplexLayer_finite_and_ncard {d q : ℕ} (hd : 1 ≤ d) (hq0 : 0 < q) :
    (simplexLayer d q).Finite ∧ (simplexLayer d q).ncard = codeCount q (d + 1) := by
  classical
  let toCode : simplexLayer d q → CodeClass q (d + 1) := fun c =>
    let r := simplexLayer_rep hq0 c.2
    codeOfSimplex r.choose r.choose_spec.1 hq0
  have hbij : Function.Bijective toCode := by
    constructor
    · intro c₁ c₂ h
      set r₁ := simplexLayer_rep hq0 c₁.2
      set r₂ := simplexLayer_rep hq0 c₂.2
      obtain ⟨e, σ, he⟩ := (codeOfSimplex_eq_iff r₁.choose r₂.choose
        r₁.choose_spec.1 r₂.choose_spec.1 hq0).mp h
      apply Subtype.ext
      rw [← r₁.choose_spec.2, ← r₂.choose_spec.2]
      apply Quotient.sound
      have himg : ∀ z, z ∈ univ.image r₁.choose ↔ e z ∈ univ.image r₂.choose := fun z => by
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨σ i, (he i).symm⟩
        · rintro ⟨j, hj⟩
          refine ⟨σ.symm j, e.injective ?_⟩
          rw [he, σ.apply_symm_apply, hj]
      have hhull := hull_image_agl e _ _ himg
      refine ⟨e, fun z => ?_⟩
      rw [mem_satPoints, mem_satPoints, ← hhull]
      refine ⟨fun hz => ⟨zVecR z, hz, aglReal_zVec e z⟩, ?_⟩
      rintro ⟨w, hw, hwe⟩
      have hsym := hull_image_agl e.symm (univ.image r₂.choose) (univ.image r₁.choose) fun u => by
        simpa using (himg (e.symm u)).symm
      rw [← hsym]
      exact ⟨zVecR (e z), hhull ▸ ⟨w, hw, hwe⟩, by rw [aglReal_zVec, e.symm_apply_apply]⟩
    · intro code
      obtain ⟨x, hq, hcode⟩ := codeOfSimplex_surjective hd hq0 code
      let T : Points d := univ.image x
      let P : Points d := satPoints T
      have hnv : normVolume P = (q : ℝ) := by
        unfold normVolume
        rw [hull_satPoints]
        have hr : hull T = convexHull ℝ (Set.range fun i => zVecR (x i)) := by
          unfold hull; congr 1; ext w; simp only [T, Set.mem_image, Finset.mem_coe, mem_image, mem_univ, true_and, Set.mem_range]; exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
        rw [hr, normVolume_simplexZ, hq]
      have hdet : (homogMat x).det ≠ 0 := Int.natAbs_ne_zero.mp (hq.symm ▸ hq0.ne')
      have hxi : Function.Injective x := fun i j hij => by
        by_contra hne
        exact hdet (Matrix.det_zero_of_column_eq hne fun r => by simp [homogMat, hij])
      have hmem : Quotient.mk (latticeEquiv d) P ∈ simplexLayer d q :=
        ⟨⟨P, rfl, fun z => by rw [mem_satPoints, hull_satPoints]; rfl,
          by rw [hnv]; positivity, by rw [hnv]⟩,
          P, T, rfl, hnv, by simp [T, card_image_of_injective _ hxi], (hull_satPoints T).symm⟩
      refine ⟨⟨_, hmem⟩, ?_⟩
      set r := simplexLayer_rep hq0 hmem
      rw [← hcode, codeOfSimplex_eq_iff]
      obtain ⟨e, he⟩ := Quotient.exact r.choose_spec.2
      have hTeq : T.image e.symm = univ.image r.choose := by
        refine simplex_vertices_unique r.choose
          (Int.natAbs_ne_zero.mp (r.choose_spec.1.symm ▸ hq0.ne')) (T.image e.symm)
          (by rw [card_image_of_injective _ e.symm.injective,
              show T.card = d + 1 by simp [T, card_image_of_injective _ hxi]]) ?_
        have h1 : hull (T.image e.symm) = aglReal e.symm '' hull T :=
          (hull_image_agl e.symm T (T.image e.symm) fun z => by
            simp [e.symm.injective.eq_iff]).symm
        have h2 : aglReal e.symm '' hull P = hull (satPoints (univ.image r.choose)) :=
          hull_image_agl e.symm P (satPoints (univ.image r.choose)) fun z => by
            simpa using (he (e.symm z)).symm
        rw [h1, ← hull_satPoints T, h2, hull_satPoints]
        unfold hull; congr 1; ext w; simp only [Set.mem_image, Finset.mem_coe, mem_image, mem_univ, true_and, Set.mem_range]; exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
      have hrx_inj : Function.Injective r.choose := fun i j hij => by
        by_contra hne
        exact (Int.natAbs_ne_zero.mp (r.choose_spec.1.symm ▸ hq0.ne'))
          (Matrix.det_zero_of_column_eq hne fun s => by simp [homogMat, hij])
      have hmap : ∀ i, ∃ j, e (r.choose i) = x j := fun i => by
        have : r.choose i ∈ T.image e.symm := hTeq.symm ▸ mem_image_of_mem _ (mem_univ i)
        obtain ⟨_, ht, heq⟩ := mem_image.mp this
        obtain ⟨j, _, rfl⟩ := mem_image.mp ht
        exact ⟨j, by rw [← heq, e.apply_symm_apply]⟩
      let σf : Fin (d + 1) → Fin (d + 1) := fun i => (hmap i).choose
      have hσ_inj : Function.Injective σf := fun i₁ i₂ h =>
        hrx_inj (e.injective (((hmap i₁).choose_spec).trans
          ((congrArg x h).trans (hmap i₂).choose_spec.symm)))
      exact ⟨e, Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ_inj),
        fun i => (hmap i).choose_spec⟩
  let _ : Finite (CodeClass q (d + 1)) := inferInstance
  have hfin : (simplexLayer d q).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (Equiv.ofBijective toCode hbij).symm)
  exact ⟨hfin, by rw [← Nat.card_coe_set_eq, codeCount,
    Nat.card_congr (Equiv.ofBijective toCode hbij)]⟩

/-! ### Part 5: Non-simplex fiber-profile bound, finiteness, and main limit theorem -/

private lemma greedy_extra_vertices {d v : ℕ} (hd : 1 ≤ d) (P : Points d)
    (hvol : normVolume P ≤ v) (x : Fin (d + 1) → Lattice d) (hxP : ∀ i, x i ∈ P)
    (hdet : (homogMat x).det ≠ 0) :
    ∃ y : Fin v → Lattice d, (∀ j, y j ∈ P) ∧
      hull (univ.image x ∪ univ.image y) = hull P := by
  classical
  have hstep : ∀ (k : ℕ) (Q : Points d), univ.image x ⊆ Q → Q ⊆ P →
      v - Nat.floor (normVolume Q) ≤ k →
      ∃ (l : List (Lattice d)), l.length ≤ k ∧ (∀ z ∈ l, z ∈ P) ∧
        hull (Q ∪ l.toFinset) = hull P := by
    intro k
    induction k with
    | zero =>
        intro Q hxQ hQP hk
        refine ⟨[], by simp, by simp, ?_⟩
        simp only [List.toFinset_nil, union_empty]
        apply Set.Subset.antisymm
          (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hQP)))
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨y, hyP, rfl⟩
        by_contra hnot
        have hposQ : 0 < normVolume Q := by
          have hsub : convexHull ℝ (Set.range fun i => zVecR (x i)) ⊆ hull Q :=
            convexHull_mono (by rintro _ ⟨i, rfl⟩; exact ⟨x i, hxQ (mem_image_of_mem _ (mem_univ i)), rfl⟩)
          have hfin : volume (hull Q) ≠ ⊤ := by
            obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ) |>.mp
              ((isCompact_hull Q).isBounded)
            exact ne_top_of_le_ne_top (ProperSpace.isCompact_closedBall _ R).measure_lt_top.ne
              (measure_mono hR)
          have h1 := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (measure_mono hsub))
            (Nat.cast_nonneg d.factorial)
          rw [normVolume_simplexZ x] at h1
          have : (1 : ℝ) ≤ ((homogMat x).det.natAbs : ℝ) :=
            Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hdet)
          unfold normVolume; linarith
        have hins := normVolume_insert_outside hd Q hposQ y hnot
        have hleP : normVolume (insert y Q) ≤ v := by
          have hsub : hull (insert y Q) ⊆ hull P :=
            convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (insert_subset_iff.mpr ⟨hyP, hQP⟩)))
          have hfin : volume (hull P) ≠ ⊤ := by
            obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ) |>.mp
              ((isCompact_hull P).isBounded)
            exact ne_top_of_le_ne_top (ProperSpace.isCompact_closedBall _ R).measure_lt_top.ne
              (measure_mono hR)
          have h1 := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (measure_mono hsub))
            (Nat.cast_nonneg d.factorial)
          exact h1.trans hvol
        have hv_le : v ≤ Nat.floor (normVolume Q) := by omega
        have hvr : (v : ℝ) ≤ normVolume Q :=
          Nat.le_floor_iff (by unfold normVolume; positivity) |>.mp hv_le
        linarith
    | succ k ih =>
        intro Q hxQ hQP hk
        by_cases hall : ∀ y ∈ P, zVecR y ∈ hull Q
        · refine ⟨[], Nat.zero_le _, by simp, ?_⟩
          simp only [List.toFinset_nil, union_empty]
          exact Set.Subset.antisymm
            (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hQP)))
            (convexHull_min (by rintro _ ⟨y, hy, rfl⟩; exact hall y hy) (convex_convexHull ℝ _))
        · push_neg at hall
          obtain ⟨y, hyP, hnot⟩ := hall
          have hposQ : 0 < normVolume Q := by
            have hsub : convexHull ℝ (Set.range fun i => zVecR (x i)) ⊆ hull Q :=
              convexHull_mono (by
                rintro _ ⟨i, rfl⟩; exact ⟨x i, hxQ (mem_image_of_mem _ (mem_univ i)), rfl⟩)
            have hfin : volume (hull Q) ≠ ⊤ := by
              obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ) |>.mp
                ((isCompact_hull Q).isBounded)
              exact ne_top_of_le_ne_top (ProperSpace.isCompact_closedBall _ R).measure_lt_top.ne
                (measure_mono hR)
            have h1 := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin (measure_mono hsub))
              (Nat.cast_nonneg d.factorial)
            rw [normVolume_simplexZ x] at h1
            have : (1 : ℝ) ≤ ((homogMat x).det.natAbs : ℝ) :=
              Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hdet)
            unfold normVolume; linarith
          have hins := normVolume_insert_outside hd Q hposQ y hnot
          have hfl_inc : Nat.floor (normVolume Q) + 1 ≤ Nat.floor (normVolume (insert y Q)) := by
            refine Nat.le_floor ?_
            push_cast
            exact (add_le_add_left (Nat.floor_le hposQ.le) 1).trans hins
          obtain ⟨l, hlen, hlP, hhl⟩ := ih (insert y Q)
            (hxQ.trans (subset_insert y Q)) (insert_subset_iff.mpr ⟨hyP, hQP⟩) (by omega)
          refine ⟨y :: l, Nat.succ_le_succ hlen, ?_, ?_⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hyP
            · exact hlP z hz
          · convert hhl using 2; ext z; simp [or_left_comm]
  obtain ⟨l, hlen, hlP, hhl⟩ := hstep v (univ.image x) Subset.rfl
    (by rintro _ h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact hxP i) (Nat.sub_le _ _)
  let y : Fin v → Lattice d := fun j => if hj : j.1 < l.length then l.get ⟨j.1, hj⟩ else x 0
  refine ⟨y, fun j => by
    dsimp [y]; split_ifs with hj
    · exact hlP _ (List.get_mem l ⟨j.1, hj⟩)
    · exact hxP 0, ?_⟩
  rw [← hhl]; congr 1; ext z
  simp only [mem_union, mem_image, mem_univ, true_and, List.mem_toFinset, y]
  constructor
  · rintro (h | ⟨j, rfl⟩)
    · exact Or.inl h
    · split_ifs with hj
      · exact Or.inr (List.get_mem l ⟨j.1, hj⟩)
      · exact Or.inl ⟨0, rfl⟩
  · rintro (h | hz)
    · exact Or.inl h
    · obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hz
      exact Or.inr ⟨⟨idx.1, lt_of_lt_of_le idx.2 hlen⟩, by simp [idx.2]⟩

private lemma exists_perm_of_profile_eq {n q v : ℕ}
    (χ : Fin n → Fin q) (cm1 cm2 : Fin v → Fin n → ℤ)
    (h1 : ∀ j i, cm1 j i ∈ Finset.Icc (-(v : ℤ)) v)
    (h2 : ∀ j i, cm2 j i ∈ Finset.Icc (-(v : ℤ)) v)
    (htab : ∀ (h : Fin q) (u : {u : Fin v → Finset.Icc (-(v : ℤ)) v // ∃ j, (u j).1 ≠ 0}),
      (univ.filter fun i : Fin n => χ i = h ∧ ∀ j, cm1 j i = (u.1 j).1).card =
      (univ.filter fun i : Fin n => χ i = h ∧ ∀ j, cm2 j i = (u.1 j).1).card) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i, χ (σ i) = χ i) ∧ (∀ j i, cm2 j (σ i) = cm1 j i) := by
  classical
  let SBox := Finset.Icc (-(v : ℤ)) (v : ℤ)
  let Prof := {u : Fin v → SBox // ∃ j, (u j).1 ≠ 0}
  let tag1 : Fin n → Fin q × (Fin v → SBox) := fun i => (χ i, fun j => ⟨cm1 j i, h1 j i⟩)
  let tag2 : Fin n → Fin q × (Fin v → SBox) := fun i => (χ i, fun j => ⟨cm2 j i, h2 j i⟩)
  have hflt : ∀ (cm : Fin v → Fin n → ℤ) (hc : ∀ j i, cm j i ∈ SBox) (h : Fin q) (u : Fin v → SBox),
      (univ.filter fun i : Fin n => (χ i, fun j => (⟨cm j i, hc j i⟩ : SBox)) = (h, u)) =
      (univ.filter fun i : Fin n => χ i = h ∧ ∀ j, cm j i = (u j).1) := fun _ _ _ _ => by
    ext i; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, funext_iff, Subtype.ext_iff]
  have hpart : ∀ (tag : Fin n → Fin q × (Fin v → SBox)), (∀ i, (tag i).1 = χ i) →
      ∀ (h : Fin q) (u : Fin v → SBox), (∀ j, (u j).1 = 0) →
      (univ.filter fun i => χ i = h).card =
        (univ.filter fun i => tag i = (h, u)).card +
        ∑ pr : Prof, (univ.filter fun i => tag i = (h, pr.1)).card := by
    intro tag hfst h u hnz
    have hu0 : ∀ u' : Fin v → SBox, u' = u ↔ ¬ ∃ j, (u' j).1 ≠ 0 := fun u' => by
      simp only [not_exists, not_not, funext_iff, Subtype.ext_iff]
      exact ⟨fun he j => (he j).trans (hnz j), fun h0 j => (h0 j).trans (hnz j).symm⟩
    have hfw := Finset.card_eq_sum_card_fiberwise (s := univ.filter fun i => χ i = h)
      (t := (univ : Finset (Fin v → SBox))) (f := fun i => (tag i).2) (fun _ _ => mem_univ _)
    have hcell : ∀ w : Fin v → SBox,
        ((univ.filter fun i => χ i = h).filter fun i => (tag i).2 = w) =
        (univ.filter fun i => tag i = (h, w)) := fun w => by
      ext i; simp only [mem_filter, mem_univ, true_and, Prod.ext_iff, hfst i]
    rw [hfw, ← add_sum_erase _ _ (mem_univ u), hcell u]
    refine congrArg ((univ.filter fun i => tag i = (h, u)).card + ·) (Eq.symm ?_)
    refine Finset.sum_bij (fun (pr : Prof) _ => pr.1)
      (fun pr _ => mem_erase.mpr ⟨fun he => pr.2.elim fun j hj => hj (he ▸ hnz j), mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun u' hu' => ⟨⟨u', not_not.mp fun hn => (ne_of_mem_erase hu') ((hu0 u').mpr hn)⟩, mem_univ _, rfl⟩)
      (fun pr _ => congrArg Finset.card (hcell pr.1).symm)
  have hfib_eq : ∀ p : Fin q × (Fin v → SBox),
      (univ.filter fun i => tag1 i = p).card = (univ.filter fun i => tag2 i = p).card := by
    rintro ⟨h, u⟩
    by_cases hnz : ∃ j, (u j).1 ≠ 0
    · rw [hflt cm1 h1 h u, hflt cm2 h2 h u]; exact htab h ⟨u, hnz⟩
    · push_neg at hnz
      have p1 := hpart tag1 (fun _ => rfl) h u hnz
      have p2 := hpart tag2 (fun _ => rfl) h u hnz
      have hs : ∑ pr : Prof, (univ.filter fun i => tag1 i = (h, pr.1)).card =
          ∑ pr : Prof, (univ.filter fun i => tag2 i = (h, pr.1)).card :=
        sum_congr rfl fun pr _ => by rw [hflt cm1 h1 h pr.1, hflt cm2 h2 h pr.1]; exact htab h pr
      omega
  have hbij_p : ∀ p, {i // tag1 i = p} ≃ {i // tag2 i = p} := fun p =>
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using hfib_eq p)
  refine ⟨{
    toFun := fun i => (hbij_p (tag1 i) ⟨i, rfl⟩).1
    invFun := fun k => ((hbij_p (tag2 k)).symm ⟨k, rfl⟩).1
    left_inv := fun i => by
      have hgen : ∀ (p p' : Fin q × (Fin v → SBox)) (hp : p' = p) (k : {i // tag2 i = p})
          (hk : tag2 k.1 = p'), ((hbij_p p').symm ⟨k.1, hk⟩).1 = ((hbij_p p).symm k).1 := by
        rintro p _ rfl k _; rfl
      exact (hgen (tag1 i) _ (hbij_p (tag1 i) ⟨i, rfl⟩).2 (hbij_p (tag1 i) ⟨i, rfl⟩) rfl).trans
        (congrArg Subtype.val ((hbij_p (tag1 i)).symm_apply_apply ⟨i, rfl⟩))
    right_inv := fun k => by
      have hgen : ∀ (p p' : Fin q × (Fin v → SBox)) (hp : p' = p) (i : {i // tag1 i = p})
          (hi : tag1 i.1 = p'), (hbij_p p' ⟨i.1, hi⟩).1 = (hbij_p p i).1 := by
        rintro p _ rfl i _; rfl
      exact (hgen (tag2 k) _ ((hbij_p (tag2 k)).symm ⟨k, rfl⟩).2
        ((hbij_p (tag2 k)).symm ⟨k, rfl⟩) rfl).trans
        (congrArg Subtype.val ((hbij_p (tag2 k)).apply_symm_apply ⟨k, rfl⟩)) },
    fun i => congrArg Prod.fst (hbij_p (tag1 i) ⟨i, rfl⟩).2,
    fun j i => congrArg (fun p => (p.2 j).1) (hbij_p (tag1 i) ⟨i, rfl⟩).2⟩

private lemma nonSimplex_finite_and_bound {d v : ℕ} (hd : 1 ≤ d) (hv : 1 ≤ v) :
    (classes d v \ simplexLayer d v).Finite ∧
      (classes d v \ simplexLayer d v).ncard ≤
        ∑ q ∈ Finset.Icc 1 (v - 1),
          codeCount q (d + 1) * (2 * v ^ 2 + 1) ^ (q * (2 * v + 1) ^ v) := by
  classical
  let Box := Finset.Icc (-(2 * v : ℤ)) (2 * v : ℤ)
  have hBox_card : Fintype.card Box = 4 * v + 1 := by simp [Box]; omega
  -- Use tighter box [-v, v] on each coordinate since ∑ |c i| ≤ 2*v; in fact let's check |c i| ≤ v?
  -- Wait: c i can have |c i| ≤ v (since if c i > 0, c i ≤ ∑_{pos} c ≤ v; if c i < 0, -c i ≤ v - q < v)!
  let SBox := Finset.Icc (-(v : ℤ)) (v : ℤ)
  have hSBox_card : Fintype.card SBox = 2 * v + 1 := by simp [SBox]; omega
  let Prof := {u : Fin v → SBox // ∃ j, (u j).1 ≠ 0}
  have hProf_le : Fintype.card Prof ≤ (2 * v + 1) ^ v :=
    (Fintype.card_subtype_le _).trans_eq (by simp [hSBox_card])
  let Target := Σ q : Finset.Icc 1 (v - 1),
    simplexLayer d q.1 × (Fin q.1 → Prof → Fin (2 * v ^ 2 + 1))
  -- Fix a canonical simplex representative and dual enumeration for each (q, sc)
  have hcanon : ∀ (q : Finset.Icc 1 (v - 1)) (sc : simplexLayer d q.1),
      ∃ (x : Fin (d + 1) → Lattice d) (hdet : (homogMat x).det ≠ 0),
        (homogMat x).det.natAbs = q.1 ∧
        Quotient.mk (latticeEquiv d) (satPoints (univ.image x)) = sc.1 ∧
        ∃ (χ : Fin (d + 1) → Fin q.1),
          ∀ σ : Equiv.Perm (Fin (d + 1)), (∀ i, χ (σ i) = χ i) →
            ∃ e : Lattice d ≃ᵃ[ℤ] Lattice d, ∀ i, e (x i) = x (σ i) := by
    intro q sc
    have hq0 : 0 < q.1 := (Finset.mem_Icc.mp q.2).1
    obtain ⟨x, hqx, hsc⟩ := simplexLayer_rep hq0 sc.2
    have hdet : (homogMat x).det ≠ 0 := Int.natAbs_ne_zero.mp (hqx.symm ▸ hq0.ne')
    let _ : Finite (simplexQuot x) := finite_quotient_colRange (homogMat x) hdet
    have hcd : Nat.card (simplexDual x) = q.1 := by
      rw [card_qdual, card_quotient_colRange (homogMat x) hdet, hqx]
    let _ : Finite (simplexDual x) := Nat.finite_of_card_ne_zero (hcd.symm ▸ hq0.ne')
    let _ : Fintype (simplexDual x) := Fintype.ofFinite _
    let ed : simplexDual x ≃ Fin q.1 := Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])
    refine ⟨x, hdet, hqx, hsc, fun i => ed (simplexChar x hdet i), fun σ hσ => ?_⟩
    exact exists_agl_of_char_iso x x hdet hdet (AddEquiv.refl _) σ
      (fun i => ed.injective (hσ i))
  have hdecomp : ∀ c : ↑(classes d v \ simplexLayer d v),
      ∃ (q : Finset.Icc 1 (v - 1)) (sc : simplexLayer d q.1)
        (P : Points d) (y : Fin v → Lattice d),
        let x := (hcanon q sc).choose
        Quotient.mk (latticeEquiv d) P = c.1 ∧
        (∀ z, z ∈ P ↔ zVecR z ∈ hull P) ∧
        normVolume P ≤ v ∧
        (∀ i, x i ∈ P) ∧ (∀ j, y j ∈ P) ∧
        hull (univ.image x ∪ univ.image y) = hull P := by
    rintro ⟨c, hc_cl, hc_ns⟩
    obtain ⟨P₀, hP₀c, hP₀sat, hP₀pos, hP₀le⟩ := hc_cl
    obtain ⟨x₀, hx₀P, hdet₀⟩ := hull_subset_has_simplex P₀ hP₀pos
    let q₀ : ℕ := (homogMat x₀).det.natAbs
    have hq₀_pos : 0 < q₀ := Int.natAbs_pos.mpr hdet₀
    have hfl_le : Nat.floor (normVolume P₀) ≤ v := Nat.floor_le_of_le hP₀le
    have hq₀_le : q₀ ≤ v := by
      have hcint := (bary_functional x₀ hdet₀).choose_spec.choose_spec.choose_spec.2.2.2.2
      have hb := beyond_facet_bound x₀ hdet₀ P₀ hx₀P (x₀ 0) (hx₀P 0)
        (fun i => (hcint (x₀ 0) i).choose) (fun i => (hcint (x₀ 0) i).choose_spec)
      exact (Nat.le_add_right _ _).trans (hb.2.1.trans hfl_le)
    have hq₀_lt : q₀ ≤ v - 1 := by
      by_contra hgt
      have hqv : q₀ = v := by omega
      apply hc_ns
      have hhull_eq : hull (univ.image x₀) = hull P₀ := by
        apply Set.Subset.antisymm
          (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (by
            rintro _ h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact hx₀P i))))
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨y, hyP, rfl⟩
        have hcint := (bary_functional x₀ hdet₀).choose_spec.choose_spec.choose_spec.2.2.2.2
        have hb := beyond_facet_bound x₀ hdet₀ P₀ hx₀P y hyP
          (fun i => (hcint y i).choose) (fun i => (hcint y i).choose_spec)
        have hsum0 : ∑ i ∈ univ.filter (fun i => (hcint y i).choose < 0),
            (-(hcint y i).choose).toNat = 0 := by
          have h0 : q₀ + ∑ i ∈ univ.filter (fun i => (hcint y i).choose < 0),
              (-(hcint y i).choose).toNat ≤ v := hb.2.1.trans hfl_le
          rw [hqv] at h0; omega
        have hnn : ∀ i, 0 ≤ (hcint y i).choose := fun i => by
          by_contra hlt; push_neg at hlt
          have hmem : i ∈ univ.filter (fun k => (hcint y k).choose < 0) :=
            mem_filter.mpr ⟨mem_univ i, hlt⟩
          have := single_le_sum (f := fun k => (-(hcint y k).choose).toNat)
            (fun _ _ => Nat.zero_le _) hmem
          rw [hsum0] at this; omega
        have hmem := hb.2.2.2 hnn
        have heq_h : hull (univ.image x₀) = convexHull ℝ (Set.range fun i => zVecR (x₀ i)) := by
          unfold hull; congr 1; ext w
          simp only [Set.mem_image, Finset.mem_coe, mem_image, mem_univ, true_and, Set.mem_range]
          exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
        change zVecR y ∈ hull (univ.image x₀); rwa [heq_h]
      have hxi : Function.Injective x₀ := fun i j hij => by
        by_contra hne
        exact hdet₀ (Matrix.det_zero_of_column_eq hne fun r => by simp [homogMat, hij])
      have hnvP : normVolume P₀ = (v : ℝ) := by
        unfold normVolume
        rw [← hhull_eq, show hull (univ.image x₀) =
          convexHull ℝ (Set.range fun i => zVecR (x₀ i)) by unfold hull; congr 1; ext w; simp only [Set.mem_image, Finset.mem_coe, mem_image, mem_univ, true_and, Set.mem_range]; exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩,
          normVolume_simplexZ, show (homogMat x₀).det.natAbs = v from hqv]
      exact ⟨⟨P₀, hP₀c, hP₀sat, hP₀pos, hP₀le⟩, P₀, univ.image x₀, hP₀c, hnvP,
        by rw [card_image_of_injective _ hxi, card_univ, Fintype.card_fin], hhull_eq⟩
    let q : Finset.Icc 1 (v - 1) := ⟨q₀, Finset.mem_Icc.mpr ⟨hq₀_pos, hq₀_lt⟩⟩
    have hx₀_inj : Function.Injective x₀ := fun i j hij => by
      by_contra hne
      exact hdet₀ (Matrix.det_zero_of_column_eq hne fun r => by simp [homogMat, hij])
    have hsc_mem : Quotient.mk (latticeEquiv d) (satPoints (univ.image x₀)) ∈ simplexLayer d q.1 := by
      have hnv : normVolume (satPoints (univ.image x₀)) = (q.1 : ℝ) := by
        unfold normVolume
        rw [hull_satPoints, show hull (univ.image x₀) =
          convexHull ℝ (Set.range fun i => zVecR (x₀ i)) by unfold hull; congr 1; ext w; simp only [Set.mem_image, Finset.mem_coe, mem_image, mem_univ, true_and, Set.mem_range]; exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩,
          normVolume_simplexZ]
      exact ⟨⟨_, rfl, fun z => by rw [mem_satPoints, hull_satPoints]; rfl,
        by rw [hnv]; exact Nat.cast_pos.mpr hq₀_pos, by rw [hnv]⟩,
        _, univ.image x₀, rfl, hnv, by simp [card_image_of_injective _ hx₀_inj],
        (hull_satPoints _).symm⟩
    let sc : simplexLayer d q.1 := ⟨_, hsc_mem⟩
    set x := (hcanon q sc).choose
    obtain ⟨hdet, hqx, hsc_eq, _⟩ := (hcanon q sc).choose_spec
    obtain ⟨e, he⟩ := Quotient.exact hsc_eq
    have hTeq : (univ.image x₀).image e.symm = univ.image x := by
      refine simplex_vertices_unique x hdet _
        (by rw [card_image_of_injective _ e.symm.injective, card_image_of_injective _ hx₀_inj,
            card_univ, Fintype.card_fin]) ?_
      have h1 := (hull_image_agl e.symm (univ.image x₀) ((univ.image x₀).image e.symm)
        fun z => by simp [e.symm.injective.eq_iff]).symm
      have h2 := hull_image_agl e.symm (satPoints (univ.image x₀)) (satPoints (univ.image x))
        fun z => by have := (he (e.symm z)).symm; rwa [AffineEquiv.apply_symm_apply] at this
      rw [h1, ← hull_satPoints (univ.image x₀), h2, hull_satPoints]
      unfold hull; congr 1; ext w; simp only [Set.mem_image, Finset.mem_coe, mem_image, mem_univ, true_and, Set.mem_range]; exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨_, ⟨i, rfl⟩, h⟩⟩
    let P : Points d := P₀.image e.symm
    have hP₀P : ∀ z, z ∈ P₀ ↔ e.symm z ∈ P := fun z => by simp [P, e.symm.injective.eq_iff]
    have hPc : Quotient.mk (latticeEquiv d) P = c := by
      rw [← hP₀c]; symm; exact Quotient.sound ⟨e.symm, hP₀P⟩
    have hPsat : ∀ z, z ∈ P ↔ zVecR z ∈ hull P := fun z => by
      have hz : z ∈ P ↔ e z ∈ P₀ := by
        simp only [P, mem_image]
        exact ⟨fun ⟨w, hw, heq⟩ => by rwa [← heq, e.apply_symm_apply],
          fun h => ⟨e z, h, e.symm_apply_apply z⟩⟩
      rw [hz, hP₀sat, ← hull_image_agl e.symm P₀ P hP₀P]
      refine ⟨fun h => ⟨zVecR (e z), h, by rw [aglReal_zVec, e.symm_apply_apply]⟩, ?_⟩
      rintro ⟨w, hw, hwe⟩
      have : zVecR (e z) = w := by
        have hinv : ∀ p, aglReal e (aglReal e.symm p) = p := fun p => by
          let M : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix' e.symm.linear.toLinearMap
          let N : Matrix (Fin d) (Fin d) ℤ := LinearMap.toMatrix' e.linear.toLinearMap
          have hNM : N * M = 1 := by
            rw [← LinearMap.toMatrix'_comp]
            have : e.linear.toLinearMap.comp e.symm.linear.toLinearMap = LinearMap.id :=
              LinearMap.ext e.linear.apply_symm_apply
            rw [this, LinearMap.toMatrix'_id]
          have hNM_R : (N.map (Int.cast : ℤ → ℝ)) * (M.map (Int.cast : ℤ → ℝ)) = 1 := by
            change (Int.castRingHom ℝ).mapMatrix N * (Int.castRingHom ℝ).mapMatrix M = 1
            rw [← RingHom.map_mul, hNM, map_one]
          have h0 : (N.map (Int.cast : ℤ → ℝ)).mulVec (zVecR (e.symm 0)) + zVecR (e 0) = 0 := by
            have := aglReal_zVec e (e.symm 0); rw [e.apply_symm_apply] at this
            exact this.trans (by ext r; simp [zVecR])
          change (N.map (Int.cast : ℤ → ℝ)).mulVec ((M.map (Int.cast : ℤ → ℝ)).mulVec p + zVecR (e.symm 0)) + zVecR (e 0) = p
          rw [mulVec_add, mulVec_mulVec, hNM_R, one_mulVec, add_assoc, h0, add_zero]
        have hz2 := congrArg (aglReal e) hwe
        rw [hinv, aglReal_zVec] at hz2; exact hz2.symm
      change zVecR (e z) ∈ hull P₀; rwa [this]
    have hPle : normVolume P ≤ v := (normVolume_agl e.symm P₀ P hP₀P).symm.trans_le hP₀le
    have hxP : ∀ i, x i ∈ P := fun i => by
      have : x i ∈ (univ.image x₀).image e.symm := hTeq.symm ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨_, hw, hwe⟩ := mem_image.mp this
      obtain ⟨k, _, rfl⟩ := mem_image.mp hw
      exact hwe ▸ mem_image_of_mem _ (hx₀P k)
    obtain ⟨y, hyP, hhl⟩ := greedy_extra_vertices hd P hPle x hxP hdet
    exact ⟨q, sc, P, y, hPc, hPsat, hPle, hxP, hyP, hhl⟩
  let encode : ↑(classes d v \ simplexLayer d v) → Target := fun c =>
    let D := hdecomp c
    let q := D.choose
    let sc := D.choose_spec.choose
    let P := D.choose_spec.choose_spec.choose
    let y := D.choose_spec.choose_spec.choose_spec.choose
    let hD := D.choose_spec.choose_spec.choose_spec.choose_spec
    let x := (hcanon q sc).choose
    let hdet := (hcanon q sc).choose_spec.1
    let hqx := (hcanon q sc).choose_spec.2.1
    let χ := (hcanon q sc).choose_spec.2.2.2.choose
    let hcint := (bary_functional x hdet).choose_spec.choose_spec.choose_spec.2.2.2.2
    let cmat : Fin v → Fin (d + 1) → ℤ := fun j i => (hcint (y j) i).choose
    have hc_bound : ∀ j i, cmat j i ∈ SBox := fun j i => by
      have hb := beyond_facet_bound x hdet P hD.2.2.2.1 (y j) (hD.2.2.2.2.1 j) (cmat j)
        (fun k => (hcint (y j) k).choose_spec)
      have hfl : Nat.floor (normVolume P) ≤ v := Nat.floor_le_of_le hD.2.2.1
      rw [Finset.mem_Icc]
      by_cases hneg : cmat j i < 0
      · have hle : (-cmat j i).toNat ≤ ∑ k ∈ univ.filter (fun k => cmat j k < 0),
            (-cmat j k).toNat :=
          single_le_sum (f := fun k => (-cmat j k).toNat) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ i, hneg⟩)
        have h1 := hb.2.1.trans hfl
        have : ((-cmat j i).toNat : ℤ) = -cmat j i := Int.toNat_of_nonneg (by omega)
        omega
      · have hpos : 0 ≤ cmat j i := not_lt.mp hneg
        let pos := univ.filter fun k => 0 ≤ cmat j k
        let neg := univ.filter fun k => cmat j k < 0
        have hpart : ∑ k, cmat j k = ∑ k ∈ pos, cmat j k + ∑ k ∈ neg, cmat j k := by
          rw [← sum_union (disjoint_filter.mpr fun _ _ a b => by omega)]
          congr 1; ext k; simp only [pos, neg, mem_union, mem_filter, mem_univ, true_and]; exact ⟨fun _ => le_or_gt 0 (cmat j k), fun _ => trivial⟩
        have hns : (∑ k ∈ neg, (-cmat j k).toNat : ℤ) = -∑ k ∈ neg, cmat j k := by
          push_cast; rw [← sum_neg_distrib]
          exact sum_congr rfl fun k hk => Int.toNat_of_nonneg (by have := (mem_filter.mp hk).2; omega)
        have hci_le : cmat j i ≤ ∑ k ∈ pos, cmat j k :=
          single_le_sum (fun k hk => (mem_filter.mp hk).2) (mem_filter.mpr ⟨mem_univ i, hpos⟩)
        have h1 : (q.1 : ℤ) + (∑ k ∈ neg, (-cmat j k).toNat : ℤ) ≤ (v : ℤ) := by
          exact_mod_cast (hqx ▸ hb.2.1.trans hfl)
        have h2 : ∑ k, cmat j k = (q.1 : ℤ) := hqx ▸ hb.1
        exact ⟨by omega, by omega⟩
    have hsupp_le : (univ.filter fun i : Fin (d + 1) => ∃ j, cmat j i ≠ 0).card ≤ 2 * v ^ 2 := by
      have hsub : (univ.filter fun i => ∃ j, cmat j i ≠ 0) ⊆
          univ.biUnion fun j : Fin v => univ.filter fun i => cmat j i ≠ 0 := by
        intro i hi; obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
        exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨mem_univ i, hj⟩⟩
      have hper : ∀ j : Fin v, (univ.filter fun i => cmat j i ≠ 0).card ≤ 2 * v := fun j => by
        have hb := beyond_facet_bound x hdet P hD.2.2.2.1 (y j) (hD.2.2.2.2.1 j) (cmat j)
          (fun k => (hcint (y j) k).choose_spec)
        have hfl : Nat.floor (normVolume P) ≤ v := Nat.floor_le_of_le hD.2.2.1
        calc (univ.filter fun i => cmat j i ≠ 0).card
            = ∑ _i ∈ univ.filter (fun i => cmat j i ≠ 0), 1 := by simp
          _ ≤ ∑ i ∈ univ.filter (fun i => cmat j i ≠ 0), (cmat j i).natAbs :=
              sum_le_sum fun i hi => Int.natAbs_pos.mpr (mem_filter.mp hi).2
          _ ≤ ∑ i, (cmat j i).natAbs := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ ≤ 2 * v := hb.2.2.1.trans (Nat.mul_le_mul_left 2 hfl)
      calc (univ.filter fun i => ∃ j, cmat j i ≠ 0).card
          ≤ ∑ j : Fin v, (univ.filter fun i => cmat j i ≠ 0).card :=
            (card_le_card hsub).trans card_biUnion_le
        _ ≤ ∑ _j : Fin v, (2 * v) := sum_le_sum fun j _ => hper j
        _ = 2 * v ^ 2 := by simp; ring
    ⟨q, sc, fun h u =>
      ⟨(univ.filter fun i : Fin (d + 1) => χ i = h ∧ ∀ j, cmat j i = (u.1 j).1).card,
        Nat.lt_succ_of_le ((card_le_card fun i hi => by
          obtain ⟨_, hu⟩ := (mem_filter.mp hi).2
          obtain ⟨j, hj⟩ := u.2
          exact mem_filter.mpr ⟨mem_univ i, j, by rw [hu j]; exact hj⟩).trans hsupp_le)⟩⟩
  have henc_inj : Function.Injective encode := by
    intro c₁ c₂ heq
    have hq_eq : (hdecomp c₁).choose = (hdecomp c₂).choose := congrArg Sigma.fst heq
    set D₁ := hdecomp c₁; set D₂ := hdecomp c₂
    set q := D₁.choose
    have hpair : HEq (encode c₁).2 (encode c₂).2 := (Sigma.ext_iff.mp heq).2
    have hsc_heq : HEq D₁.choose_spec.choose D₂.choose_spec.choose := by
      have : ∀ (q₁ q₂ : Finset.Icc 1 (v - 1)) (_ : q₁ = q₂)
          (a : simplexLayer d q₁.1 × (Fin q₁.1 → Prof → Fin (2 * v ^ 2 + 1)))
          (b : simplexLayer d q₂.1 × (Fin q₂.1 → Prof → Fin (2 * v ^ 2 + 1))),
          HEq a b → HEq a.1 b.1 := by rintro _ _ rfl _ _ h; exact heq_of_eq (congrArg Prod.fst (eq_of_heq h))
      exact this _ _ hq_eq _ _ hpair
    have hsame : ∀ (q₂ : Finset.Icc 1 (v - 1)) (hq : q = q₂)
        (sc₁ : simplexLayer d q.1) (sc₂ : simplexLayer d q₂.1) (hsc : HEq sc₁ sc₂)
        (P₁ P₂ : Points d) (y₁ y₂ : Fin v → Lattice d)
        (h1 : Quotient.mk (latticeEquiv d) P₁ = c₁.1 ∧ (∀ z, z ∈ P₁ ↔ zVecR z ∈ hull P₁) ∧
          normVolume P₁ ≤ v ∧ (∀ i, (hcanon q sc₁).choose i ∈ P₁) ∧ (∀ j, y₁ j ∈ P₁) ∧
          hull (univ.image (hcanon q sc₁).choose ∪ univ.image y₁) = hull P₁)
        (h2 : Quotient.mk (latticeEquiv d) P₂ = c₂.1 ∧ (∀ z, z ∈ P₂ ↔ zVecR z ∈ hull P₂) ∧
          normVolume P₂ ≤ v ∧ (∀ i, (hcanon q₂ sc₂).choose i ∈ P₂) ∧ (∀ j, y₂ j ∈ P₂) ∧
          hull (univ.image (hcanon q₂ sc₂).choose ∪ univ.image y₂) = hull P₂)
        (htab : ∀ (h : Fin q.1) (u : Prof),
          let x := (hcanon q sc₁).choose
          let hdet := (hcanon q sc₁).choose_spec.1
          let χ := (hcanon q sc₁).choose_spec.2.2.2.choose
          let hcint := (bary_functional x hdet).choose_spec.choose_spec.choose_spec.2.2.2.2
          (univ.filter fun i => χ i = h ∧ ∀ j, (hcint (y₁ j) i).choose = (u.1 j).1).card =
          (univ.filter fun i => χ i = h ∧ ∀ j, (hcint (y₂ j) i).choose = (u.1 j).1).card),
        c₁ = c₂ := by
      rintro _ rfl sc _ rfl P₁ P₂ y₁ y₂ h1 h2 htab
      let x := (hcanon q sc).choose
      have hdet : (homogMat x).det ≠ 0 := (hcanon q sc).choose_spec.1
      let χ : Fin (d + 1) → Fin q.1 := (hcanon q sc).choose_spec.2.2.2.choose
      have hχ_perm : ∀ σ : Equiv.Perm (Fin (d + 1)), (∀ i, χ (σ i) = χ i) →
          ∃ e : Lattice d ≃ᵃ[ℤ] Lattice d, ∀ i, e (x i) = x (σ i) :=
        (hcanon q sc).choose_spec.2.2.2.choose_spec
      set L := (bary_functional x hdet).choose
      obtain ⟨_, _, _, hsum1, hcomb, _, hcint⟩ := (bary_functional x hdet).choose_spec
      let cm1 : Fin v → Fin (d + 1) → ℤ := fun j i => (hcint (y₁ j) i).choose
      let cm2 : Fin v → Fin (d + 1) → ℤ := fun j i => (hcint (y₂ j) i).choose
      have hinS : ∀ (P : Points d) (y : Fin v → Lattice d),
          normVolume P ≤ v → (∀ i, x i ∈ P) → (∀ j, y j ∈ P) →
          ∀ j i, (hcint (y j) i).choose ∈ SBox := fun P y hPl hxp hyp j i => by
        have hb := beyond_facet_bound x hdet P hxp (y j) (hyp j)
          (fun k => (hcint (y j) k).choose) (fun k => (hcint (y j) k).choose_spec)
        have hfl : Nat.floor (normVolume P) ≤ v := Nat.floor_le_of_le hPl
        rw [Finset.mem_Icc]
        by_cases hn : (hcint (y j) i).choose < 0
        · have hle := single_le_sum (f := fun k => (-(hcint (y j) k).choose).toNat)
            (fun _ _ => Nat.zero_le _)
            (show i ∈ univ.filter (fun k => (hcint (y j) k).choose < 0) from mem_filter.mpr ⟨mem_univ i, hn⟩)
          have := hb.2.1.trans hfl
          have : ((-(hcint (y j) i).choose).toNat : ℤ) = -(hcint (y j) i).choose :=
            Int.toNat_of_nonneg (by omega)
          omega
        · have hp : 0 ≤ (hcint (y j) i).choose := not_lt.mp hn
          let pos := univ.filter fun k => 0 ≤ (hcint (y j) k).choose
          let neg := univ.filter fun k => (hcint (y j) k).choose < 0
          have hpart : ∑ k, (hcint (y j) k).choose =
              ∑ k ∈ pos, (hcint (y j) k).choose + ∑ k ∈ neg, (hcint (y j) k).choose := by
            rw [← sum_union (disjoint_filter.mpr fun _ _ a b => by omega)]
            congr 1; ext k; simp only [pos, neg, mem_union, mem_filter, mem_univ, true_and]; exact ⟨fun _ => le_or_gt 0 ((hcint (y j) k).choose), fun _ => trivial⟩
          have hns : (∑ k ∈ neg, (-(hcint (y j) k).choose).toNat : ℤ) =
              -∑ k ∈ neg, (hcint (y j) k).choose := by
            push_cast; rw [← sum_neg_distrib]
            exact sum_congr rfl fun k hk => Int.toNat_of_nonneg (by have := (mem_filter.mp hk).2; omega)
          have hci := single_le_sum (f := fun k => (hcint (y j) k).choose)
            (fun k hk => (mem_filter.mp hk).2) (mem_filter.mpr ⟨mem_univ i, hp⟩)
          have ha : ((homogMat x).det.natAbs : ℤ) +
              (∑ k ∈ neg, (-(hcint (y j) k).choose).toNat : ℤ) ≤ (v : ℤ) := by
            exact_mod_cast (hb.2.1.trans hfl)
          have hb1 : ∑ k, (hcint (y j) k).choose = ((homogMat x).det.natAbs : ℤ) := hb.1
          exact ⟨by linarith, by linarith⟩
      obtain ⟨σ, hσ_χ, hσ_cm⟩ := exists_perm_of_profile_eq χ cm1 cm2
        (hinS P₁ y₁ h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1)
        (hinS P₂ y₂ h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1) (fun h u => htab h u)
      obtain ⟨e, he⟩ := hχ_perm σ hσ_χ
      have hey : ∀ j, e (y₁ j) = y₂ j := fun j => by
        have hqr : ((homogMat x).det.natAbs : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Int.natAbs_pos.mpr hdet).ne'
        have hL1 : ∀ i, L i (zVecR (y₁ j)) = (cm1 j i : ℝ) / ((homogMat x).det.natAbs : ℝ) :=
          fun i => by rw [(hcint (y₁ j) i).choose_spec, mul_div_cancel_left₀ _ hqr]
        have hL2 : ∀ i, L i (zVecR (y₂ j)) = (cm2 j i : ℝ) / ((homogMat x).det.natAbs : ℝ) :=
          fun i => by rw [(hcint (y₂ j) i).choose_spec, mul_div_cancel_left₀ _ hqr]
        have haf : ∀ (μ : Fin (d + 1) → ℝ), ∑ i, μ i = 1 →
            aglReal e (∑ i, μ i • zVecR (x i)) = ∑ i, μ i • aglReal e (zVecR (x i)) := by
          intro μ hμ
          let MR : Matrix (Fin d) (Fin d) ℝ :=
            (LinearMap.toMatrix' e.linear.toLinearMap).map (Int.cast : ℤ → ℝ)
          change MR.mulVec (∑ i, μ i • zVecR (x i)) + zVecR (e 0) =
            ∑ i, μ i • (MR.mulVec (zVecR (x i)) + zVecR (e 0))
          simp only [mulVec_sum, mulVec_smul, smul_add, sum_add_distrib, ← sum_smul, hμ, one_smul]
        have hR : zVecR (e (y₁ j)) = zVecR (y₂ j) := by
          rw [← aglReal_zVec, ← hcomb (zVecR (y₁ j)), haf _ (hsum1 _)]
          have hstep : ∑ i, L i (zVecR (y₁ j)) • aglReal e (zVecR (x i)) =
              ∑ i, L (σ i) (zVecR (y₂ j)) • zVecR (x (σ i)) :=
            sum_congr rfl fun i _ => by
              rw [aglReal_zVec, he, hL1 i, hL2 (σ i), hσ_cm j i]
          rw [hstep]
          calc ∑ i, L (σ i) (zVecR (y₂ j)) • zVecR (x (σ i))
              = ∑ k, L k (zVecR (y₂ j)) • zVecR (x k) :=
                Equiv.sum_comp σ (fun k => L k (zVecR (y₂ j)) • zVecR (x k))
            _ = zVecR (y₂ j) := hcomb _
        exact funext fun r => Int.cast_injective (congrFun hR r)
      have hU : ∀ z, z ∈ univ.image x ∪ univ.image y₁ ↔ e z ∈ univ.image x ∪ univ.image y₂ := by
        intro z; simp only [mem_union, mem_image, mem_univ, true_and]
        constructor
        · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · exact Or.inl ⟨σ i, (he i).symm⟩
          · exact Or.inr ⟨j, (hey j).symm⟩
        · rintro (⟨k, hk⟩ | ⟨j, hj⟩)
          · exact Or.inl ⟨σ.symm k, e.injective ((he (σ.symm k)).trans ((congrArg x (σ.apply_symm_apply k)).trans hk))⟩
          · exact Or.inr ⟨j, e.injective ((hey j).trans hj)⟩
      have hhull_e : aglReal e '' hull P₁ = hull P₂ := by
        rw [← h1.2.2.2.2.2, ← h2.2.2.2.2.2]; exact hull_image_agl e _ _ hU
      have hhull_es : aglReal e.symm '' hull P₂ = hull P₁ := by
        rw [← h1.2.2.2.2.2, ← h2.2.2.2.2.2]
        exact hull_image_agl e.symm _ _ fun z => by
          have h0 := (hU (e.symm z)).symm; rwa [AffineEquiv.apply_symm_apply] at h0
      apply Subtype.ext
      rw [← h1.1, ← h2.1]
      refine Quotient.sound ⟨e, fun z => ?_⟩
      rw [h1.2.1, h2.2.1]
      exact ⟨fun hz => hhull_e ▸ ⟨zVecR z, hz, aglReal_zVec e z⟩,
        fun hz => hhull_es ▸ ⟨zVecR (e z), hz, by rw [aglReal_zVec, e.symm_apply_apply]⟩⟩
    refine hsame D₂.choose hq_eq D₁.choose_spec.choose D₂.choose_spec.choose hsc_heq _ _ _ _
      D₁.choose_spec.choose_spec.choose_spec.choose_spec
      D₂.choose_spec.choose_spec.choose_spec.choose_spec ?_
    have htab_gen : ∀ (q₁ q₂ : Finset.Icc 1 (v - 1)) (hq : q₁ = q₂)
        (sc₁ : simplexLayer d q₁.1) (sc₂ : simplexLayer d q₂.1) (_ : HEq sc₁ sc₂)
        (f₁ : Fin q₁.1 → Prof → Fin (2 * v ^ 2 + 1))
        (f₂ : Fin q₂.1 → Prof → Fin (2 * v ^ 2 + 1))
        (_ : HEq ((sc₁, f₁) : simplexLayer d q₁.1 × _) ((sc₂, f₂) : simplexLayer d q₂.1 × _))
        (y₁ y₂ : Fin v → Lattice d)
        (_ : ∀ h u, (f₁ h u).1 = (univ.filter fun i =>
          (hcanon q₁ sc₁).choose_spec.2.2.2.choose i = h ∧
          ∀ j, ((bary_functional (hcanon q₁ sc₁).choose (hcanon q₁ sc₁).choose_spec.1).choose_spec.choose_spec.choose_spec.2.2.2.2 (y₁ j) i).choose = (u.1 j).1).card)
        (_ : ∀ h u, (f₂ h u).1 = (univ.filter fun i =>
          (hcanon q₂ sc₂).choose_spec.2.2.2.choose i = h ∧
          ∀ j, ((bary_functional (hcanon q₂ sc₂).choose (hcanon q₂ sc₂).choose_spec.1).choose_spec.choose_spec.choose_spec.2.2.2.2 (y₂ j) i).choose = (u.1 j).1).card)
        (h : Fin q₁.1) (u : Prof),
        (univ.filter fun i =>
          (hcanon q₁ sc₁).choose_spec.2.2.2.choose i = h ∧
          ∀ j, ((bary_functional (hcanon q₁ sc₁).choose (hcanon q₁ sc₁).choose_spec.1).choose_spec.choose_spec.choose_spec.2.2.2.2 (y₁ j) i).choose = (u.1 j).1).card =
        (univ.filter fun i =>
          (hcanon q₁ sc₁).choose_spec.2.2.2.choose i = h ∧
          ∀ j, ((bary_functional (hcanon q₁ sc₁).choose (hcanon q₁ sc₁).choose_spec.1).choose_spec.choose_spec.choose_spec.2.2.2.2 (y₂ j) i).choose = (u.1 j).1).card := by
      rintro _ _ rfl _ _ rfl f₁ f₂ hf y₁ y₂ e1 e2 h u
      rw [← e1 h u, ← e2 h u]
      exact congrArg Fin.val (congrFun (congrFun (congrArg Prod.snd (eq_of_heq hf)) h) u)
    exact htab_gen D₁.choose D₂.choose hq_eq D₁.choose_spec.choose D₂.choose_spec.choose hsc_heq
      (encode c₁).2.2 (encode c₂).2.2 hpair _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  let _ : ∀ q : Finset.Icc 1 (v - 1), Finite (simplexLayer d q.1) :=
    fun q => (simplexLayer_finite_and_ncard hd (Finset.mem_Icc.mp q.2).1).1
  let _ : ∀ q : Finset.Icc 1 (v - 1), Fintype (simplexLayer d q.1) := fun _ => Fintype.ofFinite _
  let _ : Fintype Target := Fintype.ofFinite _
  have hfin : (classes d v \ simplexLayer d v).Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective encode henc_inj)
  refine ⟨hfin, ?_⟩
  let _ : Fintype ↑(classes d v \ simplexLayer d v) := hfin.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  calc Fintype.card ↑(classes d v \ simplexLayer d v)
      ≤ Fintype.card Target := Fintype.card_le_of_injective encode henc_inj
    _ = ∑ q : Finset.Icc 1 (v - 1),
          Fintype.card (simplexLayer d q.1) * (2 * v ^ 2 + 1) ^ (q.1 * Fintype.card Prof) := by
        have hsig : Fintype.card Target = ∑ q : Finset.Icc 1 (v - 1),
            Fintype.card (simplexLayer d q.1 × (Fin q.1 → Prof → Fin (2 * v ^ 2 + 1))) := by
          convert (@Fintype.card_sigma (Finset.Icc 1 (v - 1))
            (fun q => simplexLayer d q.1 × (Fin q.1 → Prof → Fin (2 * v ^ 2 + 1))) _ _)
        rw [hsig]
        refine sum_congr rfl fun q _ => ?_
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, ← pow_mul, mul_comm (Fintype.card Prof)]
    _ = ∑ q ∈ Finset.Icc 1 (v - 1),
          codeCount q (d + 1) * (2 * v ^ 2 + 1) ^ (q * Fintype.card Prof) := by
        rw [← sum_attach (Finset.Icc 1 (v - 1))]
        refine sum_congr rfl fun q _ => ?_
        congr 1
        have := (simplexLayer_finite_and_ncard hd (Finset.mem_Icc.mp q.2).1).2
        rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at this
    _ ≤ ∑ q ∈ Finset.Icc 1 (v - 1),
          codeCount q (d + 1) * (2 * v ^ 2 + 1) ^ (q * (2 * v + 1) ^ v) :=
        sum_le_sum fun q _ => Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left q hProf_le))

private lemma classes_zero_finite (v : ℕ) : (classes 0 v).Finite :=
  Set.toFinite _

private lemma lawCount_one : lawCount 1 = 1 := by
  unfold lawCount
  have : Unique {op : Fin 1 → Fin 1 → Fin 1 // abelianLaw op} := {
    default := ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ => rfl, 0, fun _ => Subsingleton.elim _ _, fun _ => ⟨0, rfl⟩⟩
    uniq := fun ⟨op, _⟩ => Subtype.ext (funext fun a => funext fun b => Subsingleton.elim _ _) }
  exact Nat.card_unique

private lemma codeCount_one (D : ℕ) (hD : 1 ≤ D) : codeCount 1 D = 1 := by
  have _ := hD
  let op0 : Fin 1 → Fin 1 → Fin 1 := fun _ _ => 0
  let t0 : Law 1 := ⟨op0, fun _ _ _ => rfl, fun _ _ => rfl, 0, fun _ => Subsingleton.elim _ _, fun _ => ⟨0, rfl⟩⟩
  let m0 : ZeroHist t0 D := ⟨fun _ => D, by simp, Subsingleton.elim _ _⟩
  have hg0 : generates t0 m0.1 := by
    rw [generates, AddSubgroup.eq_top_iff']
    intro x
    have hx0 : x = (0 : Label t0) := (Fin.eq_zero (x : Fin 1)).trans (Fin.eq_zero (tableZero t0)).symm
    rw [hx0]; exact AddSubgroup.zero_mem _
  let _ : Unique (CodeClass 1 D) :=
    { default := Quotient.mk _ ⟨⟨t0, m0⟩, hg0⟩
      uniq := Quotient.ind fun p => Quotient.sound
        ⟨Equiv.refl _, fun _ _ => Subsingleton.elim _ _, fun x => by
          have s1 := p.1.2.2.1
          simp [Fin.eq_zero x, m0] at s1 ⊢; omega⟩ }
  exact Nat.card_unique

theorem main_proof : type_of% @OMA.S_mo_394854.main := by
  intro v hv
  have hfin : ∀ d : ℕ, (classes d v).Finite := fun d => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact classes_zero_finite v
    · have h1 := (simplexLayer_finite_and_ncard hd hv).1
      have h2 := (nonSimplex_finite_and_bound hd hv).1
      have hunion : classes d v = simplexLayer d v ∪ (classes d v \ simplexLayer d v) :=
        (Set.union_diff_cancel fun _ hc => hc.1).symm
      rw [hunion]; exact h1.union h2
  refine ⟨hfin, ?_⟩
  have hncard : ∀ d : ℕ, 1 ≤ d →
      (classes d v).ncard = codeCount v (d + 1) + (classes d v \ simplexLayer d v).ncard := by
    intro d hd
    have h1 := simplexLayer_finite_and_ncard hd hv
    have h2 := (nonSimplex_finite_and_bound hd hv).1
    have hunion : classes d v = simplexLayer d v ∪ (classes d v \ simplexLayer d v) :=
      (Set.union_diff_cancel fun _ hc => hc.1).symm
    conv_lhs => rw [hunion]
    rw [Set.ncard_union_eq disjoint_sdiff_self_right h1.1 h2, h1.2]
  by_cases hv1 : v = 1
  · subst hv1
    simp only [Nat.sub_self, pow_zero, div_one, lawCount_one, Nat.factorial_one, Nat.cast_one,
      one_pow]
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun d hd => ?_⟩)
    have hns : (classes d 1 \ simplexLayer d 1).ncard = 0 := Nat.eq_zero_of_le_zero (by simpa using (nonSimplex_finite_and_bound hd le_rfl).2)
    dsimp only; rw [hncard d hd, hns, add_zero, codeCount_one (d + 1) (by omega), Nat.cast_one]
  · have hv2 : 2 ≤ v := by omega
    have hmain : Tendsto (fun d : ℕ => (codeCount v (d + 1) : ℝ) / ((d : ℝ) + 1) ^ (v - 1))
        atTop (𝓝 ((lawCount v : ℝ) / (v.factorial : ℝ) ^ 2)) := by
      have := (tendsto_codeCount_div hv2).comp (tendsto_add_atTop_nat 1)
      exact this.congr fun d => by simp [Function.comp_apply, Nat.cast_add]
    let C : ℝ := ∑ q ∈ Finset.Icc 1 (v - 1),
      (lawCount q : ℝ) * ((2 * v ^ 2 + 1 : ℕ) : ℝ) ^ (q * (2 * v + 1) ^ v)
    have hrem : Tendsto (fun d : ℕ =>
        ((classes d v \ simplexLayer d v).ncard : ℝ) / ((d : ℝ) + 1) ^ (v - 1))
        atTop (𝓝 0) := by
      have hdecay : Tendsto (fun d : ℕ =>
          C * (((d : ℝ) + 2) ^ (v - 2) / ((d : ℝ) + 1) ^ (v - 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun d : ℕ =>
            C * ((1 + 1 / ((d : ℝ) + 1)) ^ (v - 2) * (1 / ((d : ℝ) + 1))))
            atTop (𝓝 (C * ((1 + 0) ^ (v - 2) * 0))) :=
          tendsto_const_nhds.mul
            (((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).pow (v - 2)).mul
              (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        simp only [add_zero, mul_zero] at h1
        refine h1.congr fun d => ?_
        have hdp : ((d : ℝ) + 1) ≠ 0 := by positivity
        have hsp : ((d : ℝ) + 1) ^ (v - 1) = ((d : ℝ) + 1) ^ (v - 2) * ((d : ℝ) + 1) := by
          rw [← pow_succ, show v - 2 + 1 = v - 1 by omega]
        rw [hsp, show 1 + 1 / ((d : ℝ) + 1) = ((d : ℝ) + 2) / ((d : ℝ) + 1) by
          field_simp [hdp]; ring, div_pow]
        field_simp [hdp]
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ => by positivity⟩)
        (eventually_atTop.mpr ⟨1, fun d hd => ?_⟩) hdecay
      have hle_nat : (classes d v \ simplexLayer d v).ncard ≤
          ∑ q ∈ Finset.Icc 1 (v - 1),
            (lawCount q * (2 * v ^ 2 + 1) ^ (q * (2 * v + 1) ^ v)) * (d + 2) ^ (v - 2) := by
        refine (nonSimplex_finite_and_bound hd hv).2.trans (sum_le_sum fun q hq => ?_)
        have hq1 := (Finset.mem_Icc.mp hq).1
        have hq2 := (Finset.mem_Icc.mp hq).2
        have hcc : codeCount q (d + 1) ≤ lawCount q * (d + 2) ^ (v - 2) :=
          (codeCount_le hq1 (d + 1)).trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by omega) (by omega)))
        calc codeCount q (d + 1) * (2 * v ^ 2 + 1) ^ (q * (2 * v + 1) ^ v)
            ≤ (lawCount q * (d + 2) ^ (v - 2)) * (2 * v ^ 2 + 1) ^ (q * (2 * v + 1) ^ v) :=
              Nat.mul_le_mul_right _ hcc
          _ = (lawCount q * (2 * v ^ 2 + 1) ^ (q * (2 * v + 1) ^ v)) * (d + 2) ^ (v - 2) := by
              ring
      have hle_r : ((classes d v \ simplexLayer d v).ncard : ℝ) ≤ C * ((d : ℝ) + 2) ^ (v - 2) := by
        refine (show _ ≤ ((∑ q ∈ Finset.Icc 1 (v - 1),
          (lawCount q * (2 * v ^ 2 + 1) ^ (q * (2 * v + 1) ^ v)) * (d + 2) ^ (v - 2) : ℕ) : ℝ)
          by exact_mod_cast hle_nat).trans_eq ?_
        rw [← sum_mul]; simp only [C, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      calc ((classes d v \ simplexLayer d v).ncard : ℝ) / ((d : ℝ) + 1) ^ (v - 1)
          ≤ (C * ((d : ℝ) + 2) ^ (v - 2)) / ((d : ℝ) + 1) ^ (v - 1) :=
            div_le_div_of_nonneg_right hle_r (by positivity)
        _ = C * (((d : ℝ) + 2) ^ (v - 2) / ((d : ℝ) + 1) ^ (v - 1)) := mul_div_assoc _ _ _
    have hsum := hmain.add hrem
    rw [add_zero] at hsum
    refine hsum.congr' (eventually_atTop.mpr ⟨1, fun d hd => ?_⟩)
    dsimp only; rw [hncard d hd, Nat.cast_add, add_div]

end Mo394854Proof

theorem OMA.solution : type_of% @OMA.S_mo_394854.main :=
  Mo394854Proof.main_proof
