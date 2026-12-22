/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 278a5ea15d26e6430583e7fd4d5c36f0f26d3da1).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-401621.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_401621

open MeasureTheory ProbabilityTheory Finset Filter
namespace Finger
abbrev Cube (n : ℕ) := Fin n → Bool
abbrev sg := OMA.S_mo_401621.sign
def pref {n} (k : ℕ) (x : Cube n) : Cube n := fun j => if j.val < k then x j else false
def flip {n} (i : Fin n) : Cube n ≃ Cube n where
  toFun x j := if i = j then !(x j) else x j
  invFun x j := if i = j then !(x j) else x j
  left_inv x := by ext j; by_cases e : i = j <;> simp [e]
  right_inv x := by ext j; by_cases e : i = j <;> simp [e]
def walk {n} (s : Finset (Fin n)) (w : Cube n) := ∑ i ∈ s, sg (w i)
def bound4 {n} (w : Cube n) := 128 + 8 * ∑ k : Fin (n+1), walk (univ.filter (fun i : Fin n => i.val < k.val)) w ^ 4

open Polynomial in
lemma hashes (n q : ℕ) [Fact q.Prime] : ∃ h : ℕ → Cube n → ZMod q → ZMod q,
    (∀ k x y, (∀ i : Fin n, i.val < k → x i = y i) → h k x = h k y) ∧
    ∀ k x y (i : Fin n), i.val < k → x i ≠ y i → (univ.filter (fun r => h k x r = h k y r)).card ≤ n := by
  classical
  let P (k : ℕ) (x : Cube n) : Polynomial (ZMod q) := ∑ j : Fin n, if j.val < k ∧ x j = true then X ^ j.val else 0
  have deg (k) (x) : (P k x).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    split_ifs <;> simp [j.isLt.le]
  have coeff (k) (x) (i : Fin n) : (P k x).coeff i.val = if i.val < k ∧ x i = true then 1 else 0 := by
    simp only [P, finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · split_ifs <;> simp_all
    · intro j _ h
      have h' : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
      split_ifs <;> simp [coeff_X_pow, h']
    · simp
  refine ⟨fun k x r => (P k x).eval r, ?_, ?_⟩
  · intro k x y e
    have he : P k x = P k y := by
      unfold P
      apply sum_congr rfl
      intro j _
      by_cases hj : j.val < k <;> simp [hj, e]
    simp [he]
  · intro k x y i hi hd
    have hxy : P k x ≠ P k y := by
      intro he
      have hc := congrArg (fun Q : Polynomial (ZMod q) => Q.coeff i.val) he
      simp only [coeff, hi, true_and] at hc
      cases hx : x i <;> cases hy : y i <;> simp_all
    refine (card_le_degree_of_subset_roots (p := P k x - P k y) ?_).trans ?_
    · intro r hr
      rw [mem_roots (sub_ne_zero.mpr hxy)]
      simpa [IsRoot, sub_eq_zero] using (Finset.mem_filter.mp hr).2
    · simpa using natDegree_sub_le_of_le (deg k x) (deg k y)

lemma rows {n q : ℕ} [Fact q.Prime] (h : ℕ → Cube n → ZMod q → ZMod q) :
    ∃ (V : Submodule ℝ (Cube n → ℝ)) (Y : Fin n → Cube n → V), Module.finrank ℝ V ≤ n * q * q ∧ ∀ i x t,
    (Y i x).val t = sg (x i) * sg (t i) * ((univ.filter (fun r => h i.val x r = h i.val t r)).card : ℝ) := by
  classical
  let f (a : Fin n × ZMod q × ZMod q) (t : Cube n) := if a.2.2 = h a.1.val t a.2.1 then sg (t a.1) else 0
  let V := Submodule.span ℝ (Set.range f)
  let v (i : Fin n) (r s : ZMod q) : V := ⟨f (i,r,s), Submodule.subset_span ⟨(i,r,s),rfl⟩⟩
  refine ⟨V, fun i x => sg (x i) • ∑ r, v i r (h i.val x r), ?_, ?_⟩
  · simpa [V, mul_assoc, Set.finrank] using finrank_range_le_card (R := ℝ) f
  · intro i x t
    simp only [Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    change sg (x i) * (∑ r, if h i.val x r = h i.val t r then sg (t i) else 0) = _
    rw [← Finset.sum_filter]
    simp [mul_comm, mul_assoc]

lemma cut {n : ℕ} (x t : Cube n) : ∃ k ≤ n, (∀ i : Fin n, i.val < k → x i = t i) ∧
    (∀ i : Fin n, k < i.val → ∃ j : Fin n, j.val < i.val ∧ x j ≠ t j) := by
  classical
  let P (k : ℕ) := k = n ∨ ∃ j : Fin n, j.val = k ∧ x j ≠ t j
  have ex : ∃ k, P k := ⟨n, Or.inl rfl⟩
  refine ⟨Nat.find ex, Nat.find_min' ex (show P n from Or.inl rfl), ?_, ?_⟩
  · intro i hi
    by_contra e
    exact Nat.find_min ex hi (Or.inr ⟨i,rfl,e⟩)
  · intro i hi
    rcases (Nat.find_spec ex : P _) with h | ⟨j,hj,ne⟩
    · omega
    · exact ⟨j,hj.trans_lt hi,ne⟩

lemma trunc {n q : ℕ} [Fact q.Prime] (h : ℕ → Cube n → ZMod q → ZMod q)
    (same : ∀ k x y, (∀ i : Fin n, i.val < k → x i = y i) → h k x = h k y)
    (coll : ∀ k x y (i : Fin n), i.val < k → x i ≠ y i → (univ.filter (fun r => h k x r = h k y r)).card ≤ n)
    (w x t : Cube n) : ∃ k ≤ n,
    |(∑ i : Fin n, sg (w i) * (sg (x i) * sg (t i) * ((univ.filter (fun r => h i.val x r = h i.val t r)).card : ℝ))) -
      (∑ i : Fin n, if i.val < k then sg (w i) * q else 0)| ≤ (n : ℝ)^2 + q := by
  classical
  obtain ⟨k, hkn, hp, hd⟩ := cut x t
  refine ⟨k, hkn, ?_⟩
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i : Fin n, ((n : ℝ) + (if i.val = k then (q : ℝ) else 0)) := by
      apply sum_le_sum
      intro i _
      have ha (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg, OMA.S_mo_401621.sign]
      rcases lt_trichotomy i.val k with hl|he|hg
      · have hh := same i.val x t (fun j hj => hp j (hj.trans hl))
        have hi := hp i hl
        simp [hl,hh,hi,show sg (t i) * sg (t i) = 1 by cases t i <;> norm_num [sg, OMA.S_mo_401621.sign],hl.ne]
      · have card := (card_filter_le univ (fun r => h i.val x r = h i.val t r))
        simp only [card_univ,ZMod.card,he] at card
        simp only [he, lt_irrefl, if_false, if_true, sub_zero, abs_mul, ha, one_mul,Nat.abs_cast]
        exact_mod_cast card.trans (Nat.le_add_left q n)
      · obtain ⟨j,hj,ne⟩ := hd i hg
        have card := coll i.val x t j hj ne
        simp only [not_lt.mpr hg.le,if_false,hg.ne',add_zero,sub_zero,abs_mul,ha,one_mul,Nat.abs_cast]
        exact_mod_cast card
    _ ≤ _ := by
      rw [sum_add_distrib]
      by_cases hk : k < n
      · have he (i : Fin n) : i.val = k ↔ i = ⟨k,hk⟩ := by
          constructor
          · intro h; apply Fin.ext; exact h
          · rintro rfl; rfl
        simp [he,sq]
      · have he (i : Fin n) : i.val ≠ k := by have := i.isLt; omega
        simp [he,sq]

lemma treeEst {n q : ℕ} [Fact q.Prime] (hq : n^2 ≤ q) (h : ℕ → Cube n → ZMod q → ZMod q)
    (same : ∀ k x y, (∀ i : Fin n, i.val < k → x i = y i) → h k x = h k y)
    (coll : ∀ k x y (i : Fin n), i.val < k → x i ≠ y i → (univ.filter (fun r => h k x r = h k y r)).card ≤ n)
    (V : Submodule ℝ (Cube n → ℝ)) (Y : Fin n → Cube n → V)
    (hy : ∀ i x t, (Y i x).val t = sg (x i) * sg (t i) * ((univ.filter (fun r => h i.val x r = h i.val t r)).card : ℝ)) :
    (∀ i x, Y i (pref (i.val+1) x) = Y i x) ∧ (∀ i x, Y i (flip i x) = -Y i x) ∧
    (∀ x, (n:ℝ)*q ≤ ‖∑ i, Y i x‖) ∧ (∀ w x, ‖∑ i, sg (w i) • Y i x‖^4 ≤ (q:ℝ)^4 * bound4 w) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro i x
    ext t
    have hs := same i.val (pref (i.val+1) x) x (by intro j hj; simp [pref,show j.val < i.val+1 by omega])
    simp [hy,hs,pref]
  · intro i x
    have hs := same i.val (flip i x) x (by intro j hj; simp [flip,ne_of_gt (show i > j from hj)])
    ext t
    change (Y i ((flip i) x)).val t = -(Y i x).val t
    rw [hy,hy,hs]
    cases he : x i <;> cases ht : t i <;> simp [flip, he, sg, OMA.S_mo_401621.sign]
  · intro x
    have hh := norm_le_pi_norm ((∑ i, Y i x).val) x
    change _ ≤ ‖(∑ i, Y i x).val‖
    convert hh using 1
    simp only [Submodule.coe_sum, Finset.sum_apply,hy,Real.norm_eq_abs]
    have hs (b) : sg b * sg b = 1 := by cases b <;> norm_num [sg, OMA.S_mo_401621.sign]
    simp [hs,abs_of_nonneg, mul_nonneg]
  · intro w x
    let z := ∑ i, sg (w i) • Y i x
    obtain ⟨t,ht⟩ := (IsGreatest.pi_norm z.val).1
    change ‖z.val t‖ = ‖z.val‖ at ht
    change ‖z.val‖ ^4 ≤ _
    rw [←ht, Real.norm_eq_abs]
    obtain ⟨k,hkn,hk⟩ := trunc h same coll w x t
    let s := univ.filter (fun i : Fin n => i.val < k)
    have e : |z.val t - walk s w*q| ≤ (n:ℝ)^2+q := by simpa [z,s,walk,Finset.sum_mul,Finset.sum_filter,hy] using hk
    have hq' : (n:ℝ)^2 ≤ q := by exact_mod_cast hq
    have h1 := abs_sub_abs_le_abs_sub (z.val t) (walk s w *q)
    rw [abs_mul, Nat.abs_cast] at h1
    have h2 : |z.val t| ≤ q*(|walk s w|+2) := by linarith
    have h3 : (|walk s w|+2)^4 ≤ 128 + 8*(walk s w)^4 := by
      have ha : (|walk s w|+2)^2 ≤ 2*((walk s w)^2+4) := by nlinarith [sq_nonneg (|walk s w|-2), sq_abs (walk s w)]
      nlinarith [pow_le_pow_left₀ (sq_nonneg _) ha 2, sq_nonneg ((walk s w)^2-4)]
    have hm := single_le_sum (s := univ) (f := fun k : Fin (n+1) => walk (univ.filter (fun i : Fin n => i.val < k.val)) w ^ 4) (fun i _ => by positivity) (mem_univ (⟨k,by omega⟩ : Fin (n+1)))
    calc
      _ ≤ (q*(|walk s w|+2))^4 := by gcongr
      _ ≤ (q:ℝ)^4 * bound4 w := by rw [mul_pow]; gcongr; dsimp [bound4]; change walk s w ^4 ≤ _ at hm; linarith

lemma cross {n} {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (k : ℕ) : ∑ w : Cube n, sg (w i) * walk s w ^ k = 0 := by
  have eq := (flip i).sum_comp (fun w => sg (w i) * walk s w ^ k)
  have hw (w : Cube n) : walk s (flip i w) = walk s w := by
    apply sum_congr rfl
    intro j hj
    simp [flip,show i ≠ j by rintro rfl; exact hi hj]
  have hg (w : Cube n) : sg (flip i w i) = -sg (w i) := by cases e : w i <;> simp [flip,sg,e, OMA.S_mo_401621.sign]
  simpa only [hg,hw,neg_mul,sum_neg_distrib,neg_eq_self] using eq

lemma moments {n} (s : Finset (Fin n)) : (∑ w : Cube n, walk s w ^ 2) = (Fintype.card (Cube n) : ℝ)*s.card ∧
    (∑ w : Cube n, walk s w ^ 4) = (Fintype.card (Cube n) : ℝ)*(3*(s.card : ℝ)^2-2*s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [walk]
  | @insert i s hi ih =>
    have hw (w : Cube n) : walk (insert i s) w = sg (w i) + walk s w := by simp [walk,hi]
    have quad (w : Cube n) : (sg (w i) + walk s w)^2 = 1 + 2*(sg (w i)*walk s w ^ 1) + walk s w ^ 2 := by cases e : w i <;> simp [sg, OMA.S_mo_401621.sign] <;> ring
    have quart (w : Cube n) : (sg (w i) + walk s w)^4 = 1 + 4*(sg (w i)*walk s w ^ 1) + 6*(walk s w)^2 + 4*(sg (w i)*walk s w ^ 3) + walk s w ^ 4 := by cases e : w i <;> simp [sg, OMA.S_mo_401621.sign] <;> ring
    simp only [hw,quad,quart,sum_add_distrib,← mul_sum,cross hi,ih.1,ih.2,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,sum_const,card_univ,nsmul_eq_mul]
    constructor <;> ring

lemma finiteLp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω] [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] (p) (f : Ω → E) : MemLp f p μ :=
  MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable (∑ x, ‖f x‖)
    (Filter.Eventually.of_forall fun x => single_le_sum (fun i _ => norm_nonneg (f i)) (mem_univ x))
lemma finInt {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω] [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → E) : Integrable f μ := memLp_one_iff_integrable.mp (finiteLp 1 f)
lemma unifInt {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω] [Nonempty Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) :
    ∫ x, f x ∂uniformOn Set.univ = (Fintype.card Ω : ℝ)⁻¹ • ∑ x, f x := by
  rw [integral_fintype (finInt f), smul_sum]
  simp [measureReal_def,uniformOn_univ]
lemma oddInt {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω] [Nonempty Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Ω → E) (e : Ω ≃ Ω)
    (he : ∀ x, f (e x) = -f x) : ∫ x, f x ∂uniformOn Set.univ = 0 := by
  have eq := e.sum_comp f
  simp only [he,sum_neg_distrib] at eq
  let := IsAddTorsionFree.of_isTorsionFree ℝ E
  rw [unifInt, neg_eq_self.mp eq, smul_zero]
lemma cubeFilt {n : ℕ} {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω] [Nonempty Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (e : Ω ≃ Cube n) (Y : Fin n → Cube n → E)
    (had : ∀ i x, Y i (pref (i.val + 1) x) = Y i x) (hod : ∀ i x, Y i (flip i x) = -Y i x) :
    ∃ G : Filtration (Fin (n+1)) m, (∀ i, StronglyMeasurable[G (Fin.succ i)] (Y i ∘ e)) ∧
      ∀ i, condExp (G (Fin.castSucc i)) (uniformOn Set.univ) (Y i ∘ e) =ᵐ[uniformOn Set.univ] fun _ => 0 := by
  classical
  let g (k : Fin (n+1)) := MeasurableSpace.comap (pref k.val ∘ e) inferInstance
  let G : Filtration (Fin (n+1)) m := { seq := g, mono' := ?_, le' := fun k => (measurable_of_countable _).comap_le }
  case refine_1 =>
    intro i j hij s hs
    obtain ⟨t,ht,rfl⟩ := hs
    refine ⟨pref i.val ⁻¹' t, (measurable_of_countable _) ht, ?_⟩
    ext x
    change pref i.val (pref j.val (e x)) ∈ t ↔ pref i.val (e x) ∈ t
    have he : pref i.val (pref j.val (e x)) = pref i.val (e x) := by
      ext k
      by_cases hk : k.val < i.val
      · simp [pref,hk,hk.trans_le (show i.val ≤ j.val from hij)]
      · simp [pref,hk]
    rw [he]
  refine ⟨G, ?_, ?_⟩
  · intro i
    have hm := (StronglyMeasurable.of_discrete (f := Y i)).comp_measurable (Measurable.of_comap_le (le_refl (g i.succ)))
    simpa [Function.comp_def,had] using hm
  · intro i
    refine (ae_eq_condExp_of_forall_setIntegral_eq (G.le i.castSucc) (finInt _) (by simp) ?_ stronglyMeasurable_const.aestronglyMeasurable).symm
    intro s hs _
    rw [integral_zero, ← integral_indicator (G.le _ _ hs)]
    obtain ⟨t, ht, rfl⟩ := hs
    apply Eq.symm
    apply oddInt _ ((e.trans (flip i)).trans e.symm)
    intro x
    have hp : pref i.val (flip i (e x)) = pref i.val (e x) := by
      funext j
      by_cases he : i = j <;> simp [pref,flip,he]
    by_cases hs : pref i.val (e x) ∈ t <;> simp [Set.indicator, Function.comp_def,hp,hod,hs]

lemma averageEst {n : ℕ} (hn : 1 ≤ n) :
    ∫ w : Cube n, bound4 w ∂uniformOn Set.univ ≤ 256*(n:ℝ)^3 := by
  classical
  let ν : Measure (Cube n) := uniformOn Set.univ
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (uniformOn Set.univ : Measure (Cube n)))
  change ∫ w : Cube n, bound4 w ∂ν ≤ _
  simp only [bound4]
  rw [integral_add (integrable_const _) (finInt _),integral_const_mul,integral_finsetSum _ (fun _ _ => finInt _)]
  simp only [integral_const,probReal_univ,one_smul]
  have mom (s : Finset (Fin n)) : ∫ w : Cube n, walk s w ^ 4 ∂ν ≤ 3*(n:ℝ)^2 := by
    rw [show ν = uniformOn Set.univ from rfl, unifInt, smul_eq_mul, (moments s).2, ← mul_assoc, inv_mul_cancel₀ (by positivity),one_mul]
    have hs : (s.card : ℝ) ≤ n := by exact_mod_cast (show s.card ≤ n by simpa using s.card_le_univ)
    nlinarith [sq_nonneg (n-s.card : ℝ), mul_nonneg (show 0 ≤ (s.card:ℝ) by positivity) (sub_nonneg.mpr hs)]
  have hle := sum_le_sum (s := (univ : Finset (Fin (n+1)))) (f := fun k => ∫ w : Cube n, walk (univ.filter (fun i : Fin n => i.val < k.val)) w^4 ∂ν) (fun k _ => mom _)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hle
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [show (1:ℝ) ≤ (n:ℝ)^3 by exact one_le_pow₀ hn',show (n:ℝ)^2 ≤ (n:ℝ)^3 by exact pow_le_pow_right₀ hn' (by decide)]

lemma force (n q : ℕ) (hq : 0 < q) (hn : 0 < n) (T A B : ℝ)
    (hA : ((n:ℝ)*q)^4 ≤ A) (hB : B ≤ (q:ℝ)^4 * (256*n^3)) (hp : 0 ≤ B)
    (hm : A^(1/(4:ℝ)) ≤ T*B^(1/(4:ℝ))) : (n:ℝ) ≤ 256*T^4 := by
  have ha : 0 ≤ A := le_trans (by positivity) hA
  have pow4 (x : ℝ) (hx : 0 ≤ x) : (x^(1/(4:ℝ)))^4 = x := by rw [← Real.rpow_natCast,←Real.rpow_mul hx]; norm_num
  have z := pow_le_pow_left₀ (Real.rpow_nonneg ha _) hm 4
  rw [mul_pow,pow4 A ha,pow4 B hp] at z
  have aux := hA.trans (z.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
  have hx : (0:ℝ) < (n:ℝ)^3*(q:ℝ)^4 := by positivity
  apply le_of_mul_le_mul_right (a := (n:ℝ)^3*(q:ℝ)^4) _ hx
  nlinarith only [aux]

lemma bigN (C a : ℝ) (hC : 0 < C) (ha : 0 ≤ a) : ∃ n : ℕ, 8 ≤ n ∧
    ∀ d : ℕ, d ≤ 4*n^5 → 256 * (C*(1+Real.log ((d:ℝ)+1))^a)^4 < (n:ℝ) := by
  let M := 256 * (C * (7:ℝ)^a)^4
  have hm : 0 < M := by dsimp [M]; positivity
  have ev := ((isLittleO_log_rpow_rpow_atTop (a*4) (s := 1) zero_lt_one).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < (2*M)⁻¹ by positivity)
  obtain ⟨n,hn,h,hl⟩ := ((eventually_ge_atTop (8:ℕ)).and (ev.and ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1))).exists
  have hn' : 8 ≤ (n : ℝ) := by exact_mod_cast hn
  change 1 ≤ Real.log (n:ℝ) at hl
  change ‖Real.log (n:ℝ) ^ (a*4)‖ ≤ (2*M)⁻¹ * ‖(n:ℝ)^ (1:ℝ)‖ at h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_one, Real.norm_of_nonneg (by positivity)] at h
  have hh : M*(Real.log n ^ (a*4)) < (n:ℝ) := by
    have := (le_div_iff₀ (show 0 < 2*M by positivity)).mp (show Real.log n ^ (a*4) ≤ n / (2*M) by simpa [div_eq_inv_mul] using h)
    linarith
  refine ⟨n,hn,fun d hd => ?_⟩
  have ed : (d:ℝ) ≤ 4*(n:ℝ)^5 := by exact_mod_cast hd
  have en : (d:ℝ)+1 ≤ n^6 := by nlinarith [show 1 ≤ (n:ℝ)^5 by exact one_le_pow₀ (by linarith),mul_nonneg (show 0 ≤ (n:ℝ)^5 by positivity) (show 0 ≤ (n:ℝ)-5 by linarith)]
  have he := Real.log_le_log (by positivity) en
  rw [Real.log_pow] at he
  norm_num at he
  have hb : 1+Real.log ((d:ℝ)+1) ≤ 7*Real.log n := by linarith
  have hz : 0 ≤ 1+Real.log ((d:ℝ)+1) := by have := Real.log_nonneg (show 1 ≤ (d:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) d]); linarith
  calc
    _ ≤ 256 * (C*(7*Real.log n)^a)^4 := by gcongr
    _ = M*(Real.log n ^ (a*4)) := by
      rw [Real.mul_rpow (by positivity) (by linarith), Real.rpow_mul (by linarith : 0 ≤ Real.log n)]
      norm_num [M,Real.rpow_ofNat]; ring
    _ < n := hh
end Finger

open Finger
set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401621.main) := by
  classical
  intro H
  obtain ⟨C,hC,k,H⟩ := H 4 (by norm_num)
  unfold OMA.S_mo_401621.BoundsOneSidedUMD at H
  obtain ⟨n,hn,hl⟩ := bigN C (k:ℝ) hC (by positivity)
  have hn' : 0 < n := by omega
  obtain ⟨q,pq,hq,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (n^2) (by positivity)
  have : Fact q.Prime := ⟨pq⟩
  obtain ⟨h,same,coll⟩ := hashes n q
  obtain ⟨V,Y,dim,hy⟩ := rows h
  obtain ⟨had,hod,lo,hi⟩ := treeEst hq.le h same coll V Y hy
  let μ : Measure (Cube n) := uniformOn Set.univ
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (uniformOn Set.univ : Measure (Cube n)))
  obtain ⟨G,hm,hz⟩ := cubeFilt (Equiv.refl (Cube n)) Y had hod
  specialize H V (Cube n) μ n G Y (fun i => finiteLp _ _) hm hz
  have h4 (x : ℝ) : x ^ (4:ℝ) = x ^ (4:ℕ) := Real.rpow_ofNat x 4
  simp only [h4] at H
  have lower : ((n:ℝ)*q)^4 ≤ ∫ x, ‖∑ i, Y i x‖^4 ∂μ := by
    calc
      _ = ∫ _x : Cube n, ((n:ℝ)*q)^4 ∂μ := by simp
      _ ≤ _ := by
        apply integral_mono (integrable_const _) (finInt _)
        intro x
        exact pow_le_pow_left₀ (by positivity) (lo x) 4
  let F (w : Cube n) := ∫ x, ‖∑ i, sg (w i) • Y i x‖^4 ∂μ
  have eq (f : Cube n → ℝ) : (∑ w, f w) / (2:ℝ)^n = ∫ w, f w ∂μ := by
    rw [unifInt, smul_eq_mul, div_eq_inv_mul]
    simp [Cube]
  have upper : (∑ w, F w) / (2:ℝ)^n ≤ (q:ℝ)^4 * (256*(n:ℝ)^3) := by
    rw [eq]
    calc
      _ ≤ ∫ w : Cube n, (q:ℝ)^4 * bound4 w ∂μ := by
        apply integral_mono (finInt _) (finInt _)
        intro w
        calc
          F w ≤ ∫ _x : Cube n, (q:ℝ)^4 * bound4 w ∂μ :=
            integral_mono (finInt _) (integrable_const _) (hi w)
          _ = _ := by simp
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (averageEst hn') (by positivity)
  have hp : 0 ≤ (∑ w, F w) / (2:ℝ)^n := by
    rw [eq]
    exact integral_nonneg fun w => integral_nonneg fun x => by positivity
  have hd : n*q*q ≤ 4*n^5 := by calc
    _ ≤ n*(2*n^2)*(2*n^2) := by gcongr
    _ = _ := by ring
  have lt := hl _ (dim.trans hd)
  rw [Real.rpow_natCast, add_comm (Module.finrank ℝ V : ℝ) 1] at lt
  exact lt.not_ge (force n q pq.pos hn' _ _ _ lower upper hp H)
