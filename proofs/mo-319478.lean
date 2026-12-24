import OMAStatements.S_mo_319478
import Mathlib

open OMA.S_mo_319478

namespace OMAMo319478Proof

/-! ### Part 0: Basic `ℤ[v, v⁻¹]` and `barR` lemmas -/

private lemma v_mul_vi : v * vi = 1 := by
  unfold v vi
  rw [AddMonoidAlgebra.single_mul_single]
  norm_num

private lemma vi_mul_v : vi * v = 1 := (mul_comm vi v).trans v_mul_vi

private lemma v_pow3 : v * v * v = AddMonoidAlgebra.single (3 : ℤ) (1 : ℤ) := by
  unfold v
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
  norm_num

private lemma vi_pow2 : vi * vi = AddMonoidAlgebra.single (-2 : ℤ) (1 : ℤ) := by
  unfold vi
  rw [AddMonoidAlgebra.single_mul_single]
  norm_num

private lemma vi_pow3 : vi * vi * vi = AddMonoidAlgebra.single (-3 : ℤ) (1 : ℤ) := by
  rw [vi_pow2]; unfold vi
  rw [AddMonoidAlgebra.single_mul_single]
  norm_num

private lemma barR_single (d c : ℤ) :
    barR (AddMonoidAlgebra.single d c) = AddMonoidAlgebra.single (-d) c := by
  change AddMonoidAlgebra.mapDomain (AddEquiv.neg ℤ).toAddMonoidHom (AddMonoidAlgebra.single d c) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma coeff_eq (p : R) (d : ℤ) : AddMonoidAlgebra.coeffEquiv p d = p.coeff d := rfl

private lemma barR_apply (p : R) (d : ℤ) :
    AddMonoidAlgebra.coeffEquiv (barR p) d = AddMonoidAlgebra.coeffEquiv p (-d) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add]
    change (barR a + barR b).coeff d = (a + b).coeff (-d)
    rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply]
    exact congrArg₂ (· + ·) ha hb
  | single k c =>
    rw [barR_single]
    change (Finsupp.single (-k) c) d = (Finsupp.single k c) (-d)
    simp only [Finsupp.single_apply]
    by_cases hk : k = -d
    · subst hk; simp
    · have hne : -k ≠ d := by omega
      simp [hk, hne]

private lemma barR_v : barR v = vi := by
  simpa [v, vi] using barR_single 1 1

private lemma barR_vi : barR vi = v := by
  simpa [v, vi] using barR_single (-1) 1

private lemma barR_barR (p : R) : barR (barR p) = p := by
  apply AddMonoidAlgebra.coeffEquiv.injective; ext d; rw [barR_apply, barR_apply, neg_neg]

private lemma single_apply_eq (k d c : ℤ) :
    AddMonoidAlgebra.coeffEquiv (AddMonoidAlgebra.single k c : R) d = if k = d then c else 0 :=
  Finsupp.single_apply

private lemma v_apply (d : ℤ) : AddMonoidAlgebra.coeffEquiv v d = if 1 = d then 1 else 0 :=
  single_apply_eq 1 d 1
private lemma vi_apply (d : ℤ) : AddMonoidAlgebra.coeffEquiv vi d = if -1 = d then 1 else 0 :=
  single_apply_eq (-1) d 1

private lemma one_R_apply (d : ℤ) : AddMonoidAlgebra.coeffEquiv (1 : R) d = if 0 = d then 1 else 0 := by
  rw [AddMonoidAlgebra.one_def]; exact single_apply_eq 0 d 1

private lemma isNonnegPal_zero : IsNonnegPal 0 :=
  ⟨fun _ => le_refl 0, map_zero barR⟩

private lemma isNonnegPal_one : IsNonnegPal 1 := by
  refine ⟨fun d => ?_, map_one barR⟩
  rw [one_R_apply]; split_ifs <;> omega

private lemma isNonnegPal_delta : IsNonnegPal (v + vi) := by
  refine ⟨fun d => ?_, ?_⟩
  · change 0 ≤ AddMonoidAlgebra.coeffEquiv v d + AddMonoidAlgebra.coeffEquiv vi d
    rw [v_apply, vi_apply]; split_ifs <;> omega
  · rw [map_add, barR_v, barR_vi, add_comm]

private lemma isNonnegPal_add {p q : R} (hp : IsNonnegPal p) (hq : IsNonnegPal q) :
    IsNonnegPal (p + q) :=
  ⟨fun d => add_nonneg (hp.1 d) (hq.1 d), by rw [map_add, hp.2, hq.2]⟩

private lemma isNonnegPal_mul {p q : R} (hp : IsNonnegPal p) (hq : IsNonnegPal q) :
    IsNonnegPal (p * q) := by
  refine ⟨fun d => ?_, by rw [map_mul, hp.2, hq.2]⟩
  change 0 ≤ (p * q).coeff d
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (hp.1 x) (hq.1 y)
  · exact le_refl 0

private lemma isNonnegPal_delta3_sub : IsNonnegPal ((v + vi) * (v + vi) * (v + vi) - (v + vi)) := by
  have hv := v_mul_vi
  have heq : (v + vi) * (v + vi) * (v + vi) - (v + vi) =
      (v * v * v + vi * vi * vi) + (2 : R) * (v + vi) := by
    calc (v + vi) * (v + vi) * (v + vi) - (v + vi)
        = v * v * v + 3 * (v * (v * vi)) + 3 * (vi * (v * vi)) + vi * vi * vi - (v + vi) := by ring
      _ = v * v * v + 3 * v + 3 * vi + vi * vi * vi - (v + vi) := by rw [hv, mul_one, mul_one]
      _ = (v * v * v + vi * vi * vi) + (2 : R) * (v + vi) := by ring
  rw [heq]
  have h2_np : IsNonnegPal (2 : R) := by
    simpa [one_add_one_eq_two] using isNonnegPal_add isNonnegPal_one isNonnegPal_one
  have hv3_vi3 : IsNonnegPal (v * v * v + vi * vi * vi) := by
    refine ⟨fun d => ?_, ?_⟩
    · rw [v_pow3, vi_pow3]
      change 0 ≤ AddMonoidAlgebra.coeffEquiv (AddMonoidAlgebra.single (3 : ℤ) (1 : ℤ) : R) d +
        AddMonoidAlgebra.coeffEquiv (AddMonoidAlgebra.single (-3 : ℤ) (1 : ℤ) : R) d
      rw [single_apply_eq, single_apply_eq]; split_ifs <;> omega
    · rw [v_pow3, vi_pow3, map_add, barR_single, barR_single]; simp [add_comm]
  exact isNonnegPal_add hv3_vi3 (isNonnegPal_mul h2_np isNonnegPal_delta)

/-! ### Part 1: Associativity, unit, quadratic, and braid relations -/

private lemma heckeMul_assoc (a b c : Hecke) :
    heckeMul (heckeMul a b) c = heckeMul a (heckeMul b c) := by
  funext w
  cases w <;> simp only [heckeMul, mulSL, mulTL] <;> ring

private lemma part1 :
    (∀ a b c : Hecke, heckeMul (heckeMul a b) c = heckeMul a (heckeMul b c)) ∧
    (∀ a : Hecke, heckeMul (stdH .e) a = a ∧ heckeMul a (stdH .e) = a) ∧
    (∀ w : A2El,
      heckeMul (stdH .s) (stdH .s) w = (v - vi) * stdH .s w + stdH .e w ∧
      heckeMul (stdH .t) (stdH .t) w = (v - vi) * stdH .t w + stdH .e w) ∧
    heckeMul (heckeMul (stdH .s) (stdH .t)) (stdH .s) =
      heckeMul (heckeMul (stdH .t) (stdH .s)) (stdH .t) := by
  refine ⟨heckeMul_assoc, ?_, ?_, ?_⟩
  · intro a
    constructor
    · funext w; simp [heckeMul, stdH]
    · funext w; cases w <;> simp [heckeMul, stdH, mulSL, mulTL]
  · intro w
    cases w <;> simp [heckeMul, stdH, mulSL, mulTL]
  · funext w; cases w <;> simp [heckeMul, stdH, mulSL, mulTL]

/-! ### Part 2: Bar involution (explicit formulas for fast elaboration!) -/

private lemma barH_formula (h : Hecke) (w : A2El) :
    barH h w =
      let d := v - vi
      let be := barR (h .e); let bs := barR (h .s); let bt := barR (h .t)
      let bst := barR (h .st); let bts := barR (h .ts); let bsts := barR (h .sts)
      match w with
      | .e => be - d * bs - d * bt + d ^ 2 * bst + d ^ 2 * bts - (d ^ 3 + d) * bsts
      | .s => bs - d * bst - d * bts + d ^ 2 * bsts
      | .t => bt - d * bst - d * bts + d ^ 2 * bsts
      | .st => bst - d * bsts
      | .ts => bts - d * bsts
      | .sts => bsts := by
  cases w <;> simp only [barH, heckeMul, stdH, mulSL, mulTL, if_true, if_false, reduceCtorEq] <;> ring

private lemma barH_add (a b : Hecke) :
    barH (fun w => a w + b w) = fun w => barH a w + barH b w := by
  funext w; rw [barH_formula, barH_formula, barH_formula]
  cases w <;> simp only [map_add] <;> ring

private lemma barH_smul (r : R) (a : Hecke) :
    barH (fun w => r * a w) = fun w => barR r * barH a w := by
  funext w; rw [barH_formula, barH_formula]
  cases w <;> simp only [map_mul] <;> ring

private lemma barH_mul (a b : Hecke) :
    barH (heckeMul a b) = heckeMul (barH a) (barH b) := by
  funext w
  rw [barH_formula]
  have h1 : ∀ x, barH a x = _ := fun x => barH_formula a x
  have h2 : ∀ x, barH b x = _ := fun x => barH_formula b x
  cases w <;>
    simp only [heckeMul, mulSL, mulTL, h1, h2, map_add, map_mul, map_sub, barR_v, barR_vi] <;>
    ring

private lemma barH_barH (a : Hecke) : barH (barH a) = a := by
  funext w
  rw [barH_formula]
  have h1 : ∀ x, barH a x = _ := fun x => barH_formula a x
  cases w <;>
    simp only [h1, map_add, map_sub, map_mul, map_pow, barR_v, barR_vi, barR_barR] <;>
    ring

private lemma part2 :
    (∀ a b : Hecke, barH (fun w => a w + b w) = fun w => barH a w + barH b w) ∧
    (∀ a b : Hecke, barH (heckeMul a b) = heckeMul (barH a) (barH b)) ∧
    (∀ a : Hecke, barH (barH a) = a) ∧
    (∀ (r : R) (a : Hecke), barH (fun w => r * a w) = fun w => barR r * barH a w) :=
  ⟨barH_add, barH_mul, barH_barH, barH_smul⟩

/-! ### Part 3: Kazhdan-Lusztig basis property and uniqueness -/

private lemma klC_neg_apply1 (d : ℤ) (hd : 0 ≤ d) : AddMonoidAlgebra.coeffEquiv vi d = 0 := by
  rw [vi_apply, if_neg (by omega)]

private lemma klC_neg_apply2 (d : ℤ) (hd : 0 ≤ d) : AddMonoidAlgebra.coeffEquiv (vi * vi) d = 0 := by
  rw [vi_pow2, single_apply_eq, if_neg (by omega)]

private lemma klC_neg_apply3 (d : ℤ) (hd : 0 ≤ d) :
    AddMonoidAlgebra.coeffEquiv (vi * vi * vi) d = 0 := by
  rw [vi_pow3, single_apply_eq, if_neg (by omega)]

private lemma vv_11 : v * vi = 1 := v_mul_vi
private lemma vv_12 : v * vi ^ 2 = vi := by rw [sq, ← mul_assoc, v_mul_vi, one_mul]
private lemma vv_21 : v ^ 2 * vi = v := by rw [sq, mul_assoc, v_mul_vi, mul_one]
private lemma vv_22 : v ^ 2 * vi ^ 2 = 1 := by rw [← mul_pow, v_mul_vi, one_pow]
private lemma vv_23 : v ^ 2 * vi ^ 3 = vi := by
  rw [show v ^ 2 * vi ^ 3 = (v * vi) ^ 2 * vi by ring, v_mul_vi, one_pow, one_mul]
private lemma vv_32 : v ^ 3 * vi ^ 2 = v := by
  rw [show v ^ 3 * vi ^ 2 = (v * vi) ^ 2 * v by ring, v_mul_vi, one_pow, one_mul]
private lemma vv_33 : v ^ 3 * vi ^ 3 = 1 := by rw [← mul_pow, v_mul_vi, one_pow]
private lemma vv_13 : v * vi ^ 3 = vi ^ 2 := by
  rw [show v * vi ^ 3 = (v * vi) * vi ^ 2 by ring, v_mul_vi, one_mul]
private lemma vv_14 : v * vi ^ 4 = vi ^ 3 := by
  rw [show v * vi ^ 4 = (v * vi) * vi ^ 3 by ring, v_mul_vi, one_mul]
private lemma vv_15 : v * vi ^ 5 = vi ^ 4 := by
  rw [show v * vi ^ 5 = (v * vi) * vi ^ 4 by ring, v_mul_vi, one_mul]
private lemma vv_24 : v ^ 2 * vi ^ 4 = vi ^ 2 := by
  rw [show v ^ 2 * vi ^ 4 = (v * vi) ^ 2 * vi ^ 2 by ring, v_mul_vi, one_pow, one_mul]
private lemma vv_25 : v ^ 2 * vi ^ 5 = vi ^ 3 := by
  rw [show v ^ 2 * vi ^ 5 = (v * vi) ^ 2 * vi ^ 3 by ring, v_mul_vi, one_pow, one_mul]
private lemma vv_34 : v ^ 3 * vi ^ 4 = vi := by
  rw [show v ^ 3 * vi ^ 4 = (v * vi) ^ 3 * vi by ring, v_mul_vi, one_pow, one_mul]
private lemma vv_35 : v ^ 3 * vi ^ 5 = vi ^ 2 := by
  rw [show v ^ 3 * vi ^ 5 = (v * vi) ^ 3 * vi ^ 2 by ring, v_mul_vi, one_pow, one_mul]
private lemma vv_36 : v ^ 3 * vi ^ 6 = vi ^ 3 := by
  rw [show v ^ 3 * vi ^ 6 = (v * vi) ^ 3 * vi ^ 3 by ring, v_mul_vi, one_pow, one_mul]

private lemma barH_klC (w : A2El) : barH (klC w) = klC w := by
  funext y
  rw [barH_formula]
  cases w <;> cases y <;>
    simp only [klC, map_one, map_zero, map_mul, barR_vi, if_true, if_false, reduceCtorEq] <;>
    ring_nf <;>
    try simp only [vv_12, vv_21] <;>
    ring

private lemma barH_diag_of_higher_zero (h : Hecke) (y : A2El)
    (hhi : ∀ z : A2El, a2Len y < a2Len z → h z = 0) :
    barH h y = barR (h y) := by
  rw [barH_formula]
  cases y
  · simp [hhi .s (by decide), hhi .t (by decide), hhi .st (by decide),
      hhi .ts (by decide), hhi .sts (by decide)]
  · simp [hhi .st (by decide), hhi .ts (by decide), hhi .sts (by decide)]
  · simp [hhi .st (by decide), hhi .ts (by decide), hhi .sts (by decide)]
  · simp [hhi .sts (by decide)]
  · simp [hhi .sts (by decide)]
  · simp

private lemma eq_zero_of_bar_neg (p : R) (hbar : barR p = p)
    (hnonneg : ∀ d : ℤ, 0 ≤ d → AddMonoidAlgebra.coeffEquiv p d = 0) :
    p = 0 := by
  apply AddMonoidAlgebra.coeffEquiv.injective; ext d
  by_cases hd : 0 ≤ d
  · exact hnonneg d hd
  · have hneg : 0 ≤ -d := by omega
    calc AddMonoidAlgebra.coeffEquiv p d
        = AddMonoidAlgebra.coeffEquiv (barR p) d :=
            (congrArg (fun q : R => AddMonoidAlgebra.coeffEquiv q d) hbar).symm
      _ = AddMonoidAlgebra.coeffEquiv p (-d) := barR_apply p d
      _ = 0 := hnonneg (-d) hneg

private lemma part3 :
    (∀ h : Hecke, fromKL (toKL h) = h) ∧
    (∀ c : A2El → R, toKL (fromKL c) = c) ∧
    (∀ w : A2El,
      barH (klC w) = klC w ∧
      klC w w = 1 ∧
      (∀ y : A2El, y ≠ w → a2Len w ≤ a2Len y → klC w y = 0) ∧
      (∀ y : A2El, a2Len y < a2Len w → ∀ d : ℤ, 0 ≤ d → AddMonoidAlgebra.coeffEquiv (klC w y) d = 0)) ∧
    (∀ (w : A2El) (h : Hecke),
      barH h = h →
      h w = 1 →
      (∀ y : A2El, y ≠ w → a2Len w ≤ a2Len y → h y = 0) →
      (∀ y : A2El, a2Len y < a2Len w → ∀ d : ℤ, 0 ≤ d → AddMonoidAlgebra.coeffEquiv (h y) d = 0) →
      h = klC w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; funext y; cases y <;> simp [fromKL, toKL, klC] <;> ring
  · intro c; funext y; cases y <;> simp [fromKL, toKL, klC] <;> ring
  · intro w
    refine ⟨barH_klC w, by cases w <;> simp [klC], ?_, ?_⟩
    · intro y hne hle
      cases w <;> cases y <;> simp [a2Len] at hle <;> first | exact (hne rfl).elim | simp [klC]
    · intro y hlt d hd
      cases w <;> cases y <;> simp [a2Len] at hlt <;>
        first
        | exact klC_neg_apply1 d hd
        | exact klC_neg_apply2 d hd
        | exact klC_neg_apply3 d hd
        | simp [klC]
  · intro w h hbar hw hhi hlow
    let diff : Hecke := fun y => h y - klC w y
    have hdiff_bar : barH diff = diff := by
      funext y
      have : barH (fun z => h z + (-(1 : R)) * klC w z) y = barH h y + barR (-1) * barH (klC w) y := by
        rw [barH_add, barH_smul]
      have hdeq : diff = fun z => h z + (-(1 : R)) * klC w z := by
        funext z; simp [diff, sub_eq_add_neg]
      rw [hdeq, this, hbar, barH_klC w, map_neg, map_one]
    have hdiff_hi : ∀ y : A2El, a2Len w ≤ a2Len y → diff y = 0 := by
      intro y hle
      by_cases hyw : y = w
      · subst hyw; simp [diff, hw, show klC y y = 1 by cases y <;> simp [klC]]
      · have hcl : klC w y = 0 := by
          cases w <;> cases y <;> simp [a2Len] at hle <;> first | exact (hyw rfl).elim | simp [klC]
        simp [diff, hhi y hyw hle, hcl]
    have hdiff_nonneg : ∀ y : A2El, a2Len y < a2Len w → ∀ d : ℤ, 0 ≤ d →
        AddMonoidAlgebra.coeffEquiv (diff y) d = 0 := by
      intro y hlt d hd
      have hcl : AddMonoidAlgebra.coeffEquiv (klC w y) d = 0 := by
        cases w <;> cases y <;> simp [a2Len] at hlt <;>
          first
          | exact klC_neg_apply1 d hd
          | exact klC_neg_apply2 d hd
          | exact klC_neg_apply3 d hd
          | simp [klC]
      change (h y - klC w y).coeff d = 0
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      exact sub_eq_zero.mpr ((hlow y hlt d hd).trans hcl.symm)
    have hstep : ∀ k : ℕ, (∀ z : A2El, k < a2Len z → diff z = 0) →
        (∀ y : A2El, a2Len y = k → diff y = 0) := by
      intro k hk y hy
      by_cases hlt : a2Len y < a2Len w
      · have hd := barH_diag_of_higher_zero diff y (fun z hz => hk z (by omega))
        rw [hdiff_bar] at hd
        exact eq_zero_of_bar_neg (diff y) hd.symm (hdiff_nonneg y hlt)
      · exact hdiff_hi y (by omega)
    have hlen3 : ∀ z : A2El, 3 ≤ a2Len z → diff z = 0 := by
      intro z hz; exact hdiff_hi z (by cases w <;> cases z <;> simp [a2Len] at hz ⊢ <;> omega)
    have hlen2 : ∀ z : A2El, a2Len z = 2 → diff z = 0 :=
      hstep 2 (fun z hz => hlen3 z (by omega))
    have hlen1 : ∀ z : A2El, a2Len z = 1 → diff z = 0 :=
      hstep 1 (fun z hz => by
        by_cases h2 : a2Len z = 2
        · exact hlen2 z h2
        · exact hlen3 z (by omega))
    have hlen0 : ∀ z : A2El, a2Len z = 0 → diff z = 0 :=
      hstep 0 (fun z hz => by
        by_cases h1 : a2Len z = 1
        · exact hlen1 z h1
        · by_cases h2 : a2Len z = 2
          · exact hlen2 z h2
          · exact hlen3 z (by omega))
    funext y
    have hy0 : diff y = 0 := by
      cases y
      · exact hlen0 .e rfl
      · exact hlen1 .s rfl
      · exact hlen1 .t rfl
      · exact hlen2 .st rfl
      · exact hlen2 .ts rfl
      · exact hlen3 .sts (by decide)
    exact sub_eq_zero.mp hy0

/-! ### Part 4 & 5: Kazhdan-Lusztig positivity and Deodhar monomial positivity -/

private noncomputable def klRHS (w x : A2El) : A2El → R :=
  match w, x with
  | .e, z => fun y => if y = z then 1 else 0
  | z, .e => fun y => if y = z then 1 else 0
  | .s, .s => fun y => if y = .s then v + vi else 0
  | .t, .t => fun y => if y = .t then v + vi else 0
  | .s, .t => fun y => if y = .st then 1 else 0
  | .t, .s => fun y => if y = .ts then 1 else 0
  | .s, .st => fun y => if y = .st then v + vi else 0
  | .st, .t => fun y => if y = .st then v + vi else 0
  | .t, .ts => fun y => if y = .ts then v + vi else 0
  | .ts, .s => fun y => if y = .ts then v + vi else 0
  | .s, .ts => fun y => if y = .sts then 1 else if y = .s then 1 else 0
  | .st, .s => fun y => if y = .sts then 1 else if y = .s then 1 else 0
  | .t, .st => fun y => if y = .sts then 1 else if y = .t then 1 else 0
  | .ts, .t => fun y => if y = .sts then 1 else if y = .t then 1 else 0
  | .s, .sts => fun y => if y = .sts then v + vi else 0
  | .sts, .s => fun y => if y = .sts then v + vi else 0
  | .t, .sts => fun y => if y = .sts then v + vi else 0
  | .sts, .t => fun y => if y = .sts then v + vi else 0
  | .st, .st => fun y => if y = .sts then v + vi else if y = .st then 1 else 0
  | .ts, .ts => fun y => if y = .sts then v + vi else if y = .ts then 1 else 0
  | .st, .ts => fun y => if y = .sts then v + vi else if y = .s then v + vi else 0
  | .ts, .st => fun y => if y = .sts then v + vi else if y = .t then v + vi else 0
  | .st, .sts => fun y => if y = .sts then (v + vi) * (v + vi) else 0
  | .sts, .st => fun y => if y = .sts then (v + vi) * (v + vi) else 0
  | .ts, .sts => fun y => if y = .sts then (v + vi) * (v + vi) else 0
  | .sts, .ts => fun y => if y = .sts then (v + vi) * (v + vi) else 0
  | .sts, .sts => fun y => if y = .sts then (v + vi) * (v + vi) * (v + vi) - (v + vi) else 0

private lemma iv_31 : vi * v ^ 3 = v ^ 2 := by
  rw [show vi * v ^ 3 = (vi * v) * v ^ 2 by ring, vi_mul_v, one_mul]
private lemma iv_11 : vi * v = 1 := vi_mul_v
private lemma iv_12 : vi ^ 2 * v = vi := by rw [mul_comm]; exact vv_12
private lemma iv_21 : vi * v ^ 2 = v := by rw [mul_comm]; exact vv_21
private lemma iv_22 : vi ^ 2 * v ^ 2 = 1 := by rw [mul_comm]; exact vv_22
private lemma iv_23 : vi ^ 3 * v ^ 2 = vi := by rw [mul_comm]; exact vv_23
private lemma iv_32 : vi ^ 2 * v ^ 3 = v := by rw [mul_comm]; exact vv_32
private lemma iv_33 : vi ^ 3 * v ^ 3 = 1 := by rw [mul_comm]; exact vv_33
private lemma iv_13 : vi ^ 3 * v = vi ^ 2 := by rw [mul_comm]; exact vv_13
private lemma iv_14 : vi ^ 4 * v = vi ^ 3 := by rw [mul_comm]; exact vv_14
private lemma iv_15 : vi ^ 5 * v = vi ^ 4 := by rw [mul_comm]; exact vv_15
private lemma iv_24 : vi ^ 4 * v ^ 2 = vi ^ 2 := by rw [mul_comm]; exact vv_24
private lemma iv_25 : vi ^ 5 * v ^ 2 = vi ^ 3 := by rw [mul_comm]; exact vv_25
private lemma iv_34 : vi ^ 4 * v ^ 3 = vi := by rw [mul_comm]; exact vv_34
private lemma iv_35 : vi ^ 5 * v ^ 3 = vi ^ 2 := by rw [mul_comm]; exact vv_35
private lemma iv_36 : vi ^ 6 * v ^ 3 = vi ^ 3 := by rw [mul_comm]; exact vv_36

private lemma kl_mul_fromKL_e (x : A2El) : heckeMul (klC .e) (klC x) = fromKL (klRHS .e x) := by
  funext z
  cases x <;> cases z <;>
    simp only [heckeMul, fromKL, klRHS, klC, mulSL, mulTL, if_true, if_false, reduceCtorEq] <;>
    ring

private lemma kl_mul_fromKL_s (x : A2El) : heckeMul (klC .s) (klC x) = fromKL (klRHS .s x) := by
  funext z
  cases x <;> cases z <;>
    simp only [heckeMul, fromKL, klRHS, klC, mulSL, mulTL, if_true, if_false, reduceCtorEq] <;>
    ring_nf <;>
    try simp only [iv_31, iv_11, iv_12, iv_21, iv_22, iv_23, iv_32, iv_33, iv_13, iv_14, iv_15, iv_24, iv_25, iv_34, iv_35, iv_36] <;>
    ring

private lemma kl_mul_fromKL_t (x : A2El) : heckeMul (klC .t) (klC x) = fromKL (klRHS .t x) := by
  funext z
  cases x <;> cases z <;>
    simp only [heckeMul, fromKL, klRHS, klC, mulSL, mulTL, if_true, if_false, reduceCtorEq] <;>
    ring_nf <;>
    try simp only [iv_31, iv_11, iv_12, iv_21, iv_22, iv_23, iv_32, iv_33, iv_13, iv_14, iv_15, iv_24, iv_25, iv_34, iv_35, iv_36] <;>
    ring

private lemma kl_mul_fromKL_st (x : A2El) : heckeMul (klC .st) (klC x) = fromKL (klRHS .st x) := by
  funext z
  cases x <;> cases z <;>
    simp only [heckeMul, fromKL, klRHS, klC, mulSL, mulTL, if_true, if_false, reduceCtorEq] <;>
    ring_nf <;>
    try simp only [iv_31, iv_11, iv_12, iv_21, iv_22, iv_23, iv_32, iv_33, iv_13, iv_14, iv_15, iv_24, iv_25, iv_34, iv_35, iv_36] <;>
    ring

private lemma kl_mul_fromKL_ts (x : A2El) : heckeMul (klC .ts) (klC x) = fromKL (klRHS .ts x) := by
  funext z
  cases x <;> cases z <;>
    simp only [heckeMul, fromKL, klRHS, klC, mulSL, mulTL, if_true, if_false, reduceCtorEq] <;>
    ring_nf <;>
    try simp only [iv_31, iv_11, iv_12, iv_21, iv_22, iv_23, iv_32, iv_33, iv_13, iv_14, iv_15, iv_24, iv_25, iv_34, iv_35, iv_36] <;>
    ring

private lemma kl_mul_fromKL_sts (x : A2El) : heckeMul (klC .sts) (klC x) = fromKL (klRHS .sts x) := by
  funext z
  cases x <;> cases z <;>
    simp only [heckeMul, fromKL, klRHS, klC, mulSL, mulTL, if_true, if_false, reduceCtorEq] <;>
    ring_nf <;>
    try simp only [iv_31, iv_11, iv_12, iv_21, iv_22, iv_23, iv_32, iv_33, iv_13, iv_14, iv_15, iv_24, iv_25, iv_34, iv_35, iv_36] <;>
    ring

private lemma kl_mul_eq (w x : A2El) :
    toKL (heckeMul (klC w) (klC x)) = klRHS w x := by
  have h : heckeMul (klC w) (klC x) = fromKL (klRHS w x) := by
    cases w
    · exact kl_mul_fromKL_e x
    · exact kl_mul_fromKL_s x
    · exact kl_mul_fromKL_t x
    · exact kl_mul_fromKL_st x
    · exact kl_mul_fromKL_ts x
    · exact kl_mul_fromKL_sts x
  rw [h, part3.2.1]

private lemma kl_mul_table (w x y : A2El) : IsNonnegPal (toKL (heckeMul (klC w) (klC x)) y) := by
  rw [kl_mul_eq]
  have h0 := isNonnegPal_zero
  have h1 := isNonnegPal_one
  have hd := isNonnegPal_delta
  have hd2 := isNonnegPal_mul hd hd
  have hd3 := isNonnegPal_delta3_sub
  cases w <;> cases x <;> dsimp only [klRHS] <;> split_ifs <;>
    first | exact h0 | exact h1 | exact hd | exact hd2 | exact hd3

private lemma kl_explicit1 :
    heckeMul (heckeMul (klC .s) (klC .t)) (klC .s) = fun y => klC .sts y + klC .s y := by
  have hst : heckeMul (klC .s) (klC .t) = klC .st := by
    have := kl_mul_eq .s .t
    have hf := (part3.1 (heckeMul (klC .s) (klC .t))).symm
    rw [this] at hf; funext y; rw [hf]; simp [fromKL, klRHS]
  rw [hst]
  have hsts : heckeMul (klC .st) (klC .s) = fun y => klC .sts y + klC .s y := by
    have := kl_mul_eq .st .s
    have hf := (part3.1 (heckeMul (klC .st) (klC .s))).symm
    rw [this] at hf; funext y; rw [hf]; simp [fromKL, klRHS]; rw [add_comm]
  exact hsts

private lemma kl_explicit2 :
    heckeMul (klC .st) (klC .ts) = fun y => (v + vi) * (klC .sts y + klC .s y) := by
  have := kl_mul_eq .st .ts
  have hf := (part3.1 (heckeMul (klC .st) (klC .ts))).symm
  rw [this] at hf; funext y; rw [hf]; simp [fromKL, klRHS]; ring

private lemma isNonnegPal_sum {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, IsNonnegPal (f i)) : IsNonnegPal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNonnegPal_zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isNonnegPal_add (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma kl_monomial_pos (ws : List Bool) :
    ∀ y : A2El, IsNonnegPal (toKL (klMonomial ws) y) := by
  induction ws with
  | nil =>
    intro y
    change IsNonnegPal (toKL (stdH .e) y)
    cases y <;> simp [toKL, stdH] <;> first | exact isNonnegPal_one | exact isNonnegPal_zero
  | cons b rest ih =>
    intro y
    let g : A2El := if b then .t else .s
    have hstep : klMonomial (b :: rest) = heckeMul (klC g) (klMonomial rest) := by
      cases b <;> rfl
    rw [hstep]
    have hexp : klMonomial rest = fromKL (toKL (klMonomial rest)) := (part3.1 _).symm
    have hrew : toKL (heckeMul (klC g) (klMonomial rest)) y =
        toKL (heckeMul (klC g) (fromKL (toKL (klMonomial rest)))) y := by
      rw [← hexp]
    rw [hrew]
    have hlin : toKL (heckeMul (klC g) (fromKL (toKL (klMonomial rest)))) y =
        ∑ x ∈ ([A2El.e, .s, .t, .st, .ts, .sts] : List A2El).toFinset,
          toKL (klMonomial rest) x * toKL (heckeMul (klC g) (klC x)) y := by
      have heq_f : heckeMul (klC g) (fromKL (toKL (klMonomial rest))) =
          fun w =>
            toKL (klMonomial rest) .e * heckeMul (klC g) (klC .e) w +
            toKL (klMonomial rest) .s * heckeMul (klC g) (klC .s) w +
            toKL (klMonomial rest) .t * heckeMul (klC g) (klC .t) w +
            toKL (klMonomial rest) .st * heckeMul (klC g) (klC .st) w +
            toKL (klMonomial rest) .ts * heckeMul (klC g) (klC .ts) w +
            toKL (klMonomial rest) .sts * heckeMul (klC g) (klC .sts) w := by
        funext w; cases w <;> simp [fromKL, heckeMul, mulSL, mulTL] <;> ring
      rw [heq_f]
      cases y <;> simp [toKL] <;> ring
    rw [hlin]
    refine isNonnegPal_sum _ _ fun x _ => isNonnegPal_mul (ih x) (kl_mul_table g x y)

private lemma sharpness_std :
    AddMonoidAlgebra.coeffEquiv (heckeMul (stdH .s) (stdH .s) .s) (-1) = -1 := by
  have h : heckeMul (stdH .s) (stdH .s) .s = v - vi := by
    simp [heckeMul, stdH, mulSL]
  have hv1 : AddMonoidAlgebra.coeffEquiv v (-1) = 0 := by rw [v_apply]; norm_num
  have hvi1 : AddMonoidAlgebra.coeffEquiv vi (-1) = 1 := by rw [vi_apply]; norm_num
  rw [h]
  change (v - vi).coeff (-1) = -1
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  change AddMonoidAlgebra.coeffEquiv v (-1) - AddMonoidAlgebra.coeffEquiv vi (-1) = -1
  rw [hv1, hvi1]; norm_num

end OMAMo319478Proof

theorem OMA.solution : type_of% @OMA.S_mo_319478.main :=
  ⟨OMAMo319478Proof.part1,
   OMAMo319478Proof.part2,
   OMAMo319478Proof.part3,
   ⟨OMAMo319478Proof.kl_mul_table, OMAMo319478Proof.kl_explicit1, OMAMo319478Proof.kl_explicit2⟩,
   OMAMo319478Proof.kl_monomial_pos,
   OMAMo319478Proof.sharpness_std⟩
