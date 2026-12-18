/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit fb93d7ccd88f58cefaee2888220b7efb45da777a).
Proof from @samuelkahessay (PR #184506, commit a9ef6a088ac4df4cc0e2c7f22e4fc6b4843e0526).
Source: https://github.com/samuelkahessay/open-math-agents/blob/a9ef6a088ac4df4cc0e2c7f22e4fc6b4843e0526/proofs/mo-317210.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_317210
import Mathlib


open Polynomial Finset

namespace OMA317210

abbrev Pt := ℤ × ℤ

/-- `I` is an order ideal of `S`. -/
def IsIdeal (S I : Finset Pt) : Prop := I ⊆ S ∧ ∀ a ∈ I, ∀ b ∈ S, b ≤ a → b ∈ I

instance (S : Finset Pt) : DecidablePred (IsIdeal S) := fun _ => by unfold IsIdeal; infer_instance

def ideals (S : Finset Pt) : Finset (Finset Pt) := S.powerset.filter (IsIdeal S)

/-- functions vanishing off `S` with values below `t` on `S`. -/
def extFun (S : Finset Pt) (f : (a : Pt) → a ∈ S → ℕ) : Pt → ℕ :=
  fun a => if h : a ∈ S then f a h else 0

theorem extFun_injective (S : Finset Pt) : Function.Injective (extFun S) := by
  intro f g h
  funext a ha
  have := congrFun h a
  simp only [extFun, ha, dite_true] at this
  exact this

def funBox (S : Finset Pt) (t : ℕ) : Finset (Pt → ℕ) :=
  (S.pi fun _ => range t).map ⟨extFun S, extFun_injective S⟩

def IsMono (S : Finset Pt) (f : Pt → ℕ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f a ≤ f b

instance (S : Finset Pt) : DecidablePred (IsMono S) := fun _ => by unfold IsMono; infer_instance

def monoSet (S : Finset Pt) (t : ℕ) : Finset (Pt → ℕ) := (funBox S t).filter (IsMono S)

/-- number of order preserving maps from `S` to a `t`-chain. -/
def cnt (S : Finset Pt) (t : ℕ) : ℕ := (monoSet S t).card

def sur : ℕ → Finset Pt → ℕ
  | 0, S => if S = ∅ then 1 else 0
  | m + 1, S => ∑ I ∈ (ideals S).erase S, sur m I

noncomputable def choosePoly (m : ℕ) : ℚ[X] := ((m.factorial : ℚ)⁻¹) • descPochhammer ℚ m

/-- the order polynomial. -/
noncomputable def ordPoly (S : Finset Pt) : ℚ[X] :=
  ∑ m ∈ range (S.card + 1), (sur m S : ℚ) • choosePoly m

theorem mem_ideals {S I : Finset Pt} : I ∈ ideals S ↔ IsIdeal S I := by
  unfold ideals
  rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem mem_funBox {S : Finset Pt} {t : ℕ} {f : Pt → ℕ} :
    f ∈ funBox S t ↔ (∀ a, a ∉ S → f a = 0) ∧ ∀ a ∈ S, f a < t := by
  unfold funBox
  rw [mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_pi] at hg
    refine ⟨fun a ha => by simp [extFun, ha], fun a ha => ?_⟩
    simp only [Function.Embedding.coeFn_mk, extFun, ha, dite_true]
    exact mem_range.1 (hg a ha)
  · rintro ⟨h0, hlt⟩
    refine ⟨fun a _ => f a, ?_, ?_⟩
    · rw [mem_pi]
      intro a ha
      exact mem_range.2 (hlt a ha)
    · funext a
      by_cases ha : a ∈ S
      · simp [extFun, ha]
      · simp [extFun, ha, h0 a ha]

theorem mem_monoSet {S : Finset Pt} {t : ℕ} {f : Pt → ℕ} :
    f ∈ monoSet S t ↔ (∀ a, a ∉ S → f a = 0) ∧ (∀ a ∈ S, f a < t) ∧ IsMono S f := by
  unfold monoSet
  rw [mem_filter, mem_funBox, and_assoc]

theorem self_mem_ideals (S : Finset Pt) : S ∈ ideals S :=
  mem_ideals.2 ⟨subset_refl _, fun _ _ _b hb _ => hb⟩

theorem empty_mem_ideals (S : Finset Pt) : ∅ ∈ ideals S :=
  mem_ideals.2 ⟨empty_subset _, fun a ha => absurd ha (notMem_empty a)⟩

theorem cnt_zero (S : Finset Pt) : cnt S 0 = if S = ∅ then 1 else 0 := by
  unfold cnt
  split_ifs with h
  · subst h
    rw [card_eq_one]
    refine ⟨fun _ => 0, ?_⟩
    ext f
    rw [mem_monoSet, mem_singleton]
    constructor
    · rintro ⟨h0, -, -⟩
      funext a
      exact h0 a (notMem_empty a)
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun a ha => absurd ha (notMem_empty a),
        fun a ha => absurd ha (notMem_empty a)⟩
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 h
    exact absurd ((mem_monoSet.1 hf).2.1 a ha) (Nat.not_lt_zero _)

theorem cnt_empty (t : ℕ) : cnt ∅ t = 1 := by
  unfold cnt
  rw [card_eq_one]
  refine ⟨fun _ => 0, ?_⟩
  ext f
  rw [mem_monoSet, mem_singleton]
  constructor
  · rintro ⟨h0, -, -⟩
    funext a
    exact h0 a (notMem_empty a)
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun a ha => absurd ha (notMem_empty a),
      fun a ha => absurd ha (notMem_empty a)⟩

theorem cnt_succ (S : Finset Pt) (t : ℕ) : cnt S (t + 1) = ∑ I ∈ ideals S, cnt I t := by
  unfold cnt
  rw [card_eq_sum_card_fiberwise (f := fun f => S.filter (fun a => f a < t)) (t := ideals S)]
  · refine sum_congr rfl fun I hI => ?_
    have hI' := mem_ideals.1 hI
    refine card_nbij' (fun f a => if a ∈ I then f a else 0)
      (fun g a => if a ∈ I then g a else if a ∈ S then t else 0) ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_coe, mem_filter, mem_monoSet] at hf
      obtain ⟨⟨h0, hlt, hmono⟩, hfib⟩ := hf
      rw [mem_coe, mem_monoSet]
      refine ⟨fun a ha => by simp [ha], fun a ha => ?_, fun a ha b hb hab => ?_⟩
      · simp only [ha, if_true]
        rw [← hfib] at ha
        exact (mem_filter.1 ha).2
      · simp only [ha, hb, if_true]
        exact hmono a (hI'.1 ha) b (hI'.1 hb) hab
    · intro g hg
      rw [mem_coe, mem_monoSet] at hg
      obtain ⟨h0, hlt, hmono⟩ := hg
      rw [mem_coe, mem_filter, mem_monoSet]
      refine ⟨⟨fun a ha => ?_, fun a ha => ?_, fun a ha b hb hab => ?_⟩, ?_⟩
      · have : a ∉ I := fun h => ha (hI'.1 h)
        simp [this, ha]
      · by_cases haI : a ∈ I
        · simp only [haI, if_true]
          exact Nat.lt_succ_of_lt (hlt a haI)
        · simp [haI, ha]
      · by_cases hbI : b ∈ I
        · have haI : a ∈ I := hI'.2 b hbI a ha hab
          simp only [haI, hbI, if_true]
          exact hmono a haI b hbI hab
        · by_cases haI : a ∈ I
          · simp only [haI, hbI, hb, if_true, if_false]
            exact (hlt a haI).le
          · simp [haI, hbI, ha, hb]
      · ext a
        rw [mem_filter]
        constructor
        · rintro ⟨haS, hlt'⟩
          by_contra haI
          simp [haI, haS] at hlt'
        · intro haI
          refine ⟨hI'.1 haI, ?_⟩
          simp only [haI, if_true]
          exact hlt a haI
    · intro f hf
      rw [mem_coe, mem_filter, mem_monoSet] at hf
      obtain ⟨⟨h0, hlt, hmono⟩, hfib⟩ := hf
      funext a
      by_cases haI : a ∈ I
      · simp [haI]
      · by_cases haS : a ∈ S
        · simp only [haI, haS, if_false, if_true]
          have h1 := hlt a haS
          have h2 : ¬ f a < t := by
            intro h
            apply haI
            rw [← hfib]
            exact mem_filter.2 ⟨haS, h⟩
          omega
        · simp [haI, haS, h0 a haS]
    · intro g hg
      rw [mem_coe, mem_monoSet] at hg
      funext a
      by_cases haI : a ∈ I
      · simp [haI]
      · simp [haI, hg.1 a haI]
  · intro f hf
    rw [mem_coe, mem_monoSet] at hf
    obtain ⟨h0, hlt, hmono⟩ := hf
    rw [mem_coe, mem_ideals]
    refine ⟨filter_subset _ _, fun a ha b hb hba => ?_⟩
    rw [mem_filter] at ha ⊢
    exact ⟨hb, lt_of_le_of_lt (hmono b hb a ha.1 hba) ha.2⟩

theorem ideal_trans {S K I : Finset Pt} (hK : K ∈ ideals S) (hI : I ∈ ideals K) : I ∈ ideals S := by
  rw [mem_ideals] at *
  refine ⟨hI.1.trans hK.1, fun a ha b hb hba => ?_⟩
  exact hI.2 a ha b (hK.2 a (hI.1 ha) b hb hba) hba

theorem ideal_sdiff {S K I : Finset Pt} (hK : K ∈ ideals S) (_hI : I ∈ ideals K) :
    K \ I ∈ ideals (S \ I) := by
  rw [mem_ideals] at *
  refine ⟨sdiff_subset_sdiff hK.1 (subset_refl _), fun a ha b hb hba => ?_⟩
  rw [mem_sdiff] at ha hb ⊢
  exact ⟨hK.2 a ha.1 b hb.1 hba, hb.2⟩

theorem ideal_union {S I L : Finset Pt} (hI : I ∈ ideals S) (hL : L ∈ ideals (S \ I)) :
    I ∪ L ∈ ideals S := by
  rw [mem_ideals] at *
  refine ⟨union_subset hI.1 (hL.1.trans sdiff_subset), fun a ha b hb hba => ?_⟩
  rw [mem_union] at ha ⊢
  rcases ha with ha | ha
  · exact Or.inl (hI.2 a ha b hb hba)
  · by_cases hbI : b ∈ I
    · exact Or.inl hbI
    · exact Or.inr (hL.2 a ha b (mem_sdiff.2 ⟨hb, hbI⟩) hba)

theorem ideal_left {S I L : Finset Pt} (hI : I ∈ ideals S) (hL : L ∈ ideals (S \ I)) :
    I ∈ ideals (I ∪ L) := by
  rw [mem_ideals] at *
  refine ⟨subset_union_left, fun a ha b hb hba => ?_⟩
  rw [mem_union] at hb
  rcases hb with hb | hb
  · exact hb
  · exact hI.2 a ha b ((hL.1 hb) |> mem_sdiff.1 |>.1) hba

theorem cnt_add (S : Finset Pt) (x y : ℕ) :
    cnt S (x + y) = ∑ I ∈ ideals S, cnt I x * cnt (S \ I) y := by
  induction y generalizing S with
  | zero =>
    rw [Nat.add_zero, sum_eq_single S]
    · rw [Finset.sdiff_self, cnt_empty, mul_one]
    · intro I hI hIS
      have hsub := (mem_ideals.1 hI).1
      have : S \ I ≠ ∅ := by
        intro h
        apply hIS
        exact Subset.antisymm hsub (sdiff_eq_empty_iff_subset.1 h)
      rw [cnt_zero, if_neg this, mul_zero]
    · intro h
      exact absurd (self_mem_ideals S) h
  | succ y ih =>
    rw [← Nat.add_assoc, cnt_succ]
    simp_rw [ih, cnt_succ, mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun p _ => ⟨p.2, p.1 \ p.2⟩) (fun p _ => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨K, I⟩ h
      rw [mem_sigma] at h ⊢
      exact ⟨ideal_trans h.1 h.2, ideal_sdiff h.1 h.2⟩
    · rintro ⟨I, L⟩ h
      rw [mem_sigma] at h ⊢
      exact ⟨ideal_union h.1 h.2, ideal_left h.1 h.2⟩
    · rintro ⟨K, I⟩ h
      rw [mem_sigma] at h
      have hIK := (mem_ideals.1 h.2).1
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      exact union_sdiff_of_subset hIK
    · rintro ⟨I, L⟩ h
      rw [mem_sigma] at h
      have hL := (mem_ideals.1 h.2).1
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_left hL disjoint_sdiff_self_left)
    · rintro ⟨K, I⟩ h
      rfl

theorem sur_eq_zero (m : ℕ) (S : Finset Pt) (h : S.card < m) : sur m S = 0 := by
  induction m generalizing S with
  | zero => omega
  | succ m ih =>
    simp only [sur]
    refine sum_eq_zero fun I hI => ih I ?_
    rw [mem_erase] at hI
    have hIS : I ⊂ S := ssubset_of_subset_of_ne (mem_ideals.1 hI.2).1 hI.1
    have := card_lt_card hIS
    omega

theorem cnt_eq_sum_sur (S : Finset Pt) (t : ℕ) :
    cnt S t = ∑ m ∈ range (t + 1), sur m S * t.choose m := by
  induction t generalizing S with
  | zero =>
    simp [cnt_zero, sur]
  | succ t ih =>
    rw [cnt_succ]
    simp_rw [ih]
    rw [sum_comm]
    rw [sum_range_succ' _ (t + 1)]
    simp only [Nat.choose_succ_succ, mul_add, sum_add_distrib]
    have h1 : ∑ m ∈ range (t + 1), sur (m + 1) S * t.choose (m + 1) + sur 0 S * (t + 1).choose 0 =
        ∑ m ∈ range (t + 1), sur m S * t.choose m := by
      rw [sum_range_succ (fun m => sur (m + 1) S * t.choose (m + 1)), Nat.choose_succ_self, mul_zero,
        add_zero, sum_range_succ' (fun m => sur m S * t.choose m)]
      simp
    rw [add_assoc, h1, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [← add_mul]
    rw [← insert_erase (self_mem_ideals S), sum_insert (notMem_erase S _)]
    simp only [sur]
    rw [add_mul, Finset.sum_mul]
    ring

theorem choosePoly_eval (m t : ℕ) : (choosePoly m).eval (t : ℚ) = (t.choose m : ℚ) := by
  unfold choosePoly
  rw [eval_smul, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    smul_eq_mul]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

theorem ordPoly_eval (S : Finset Pt) (t : ℕ) : (ordPoly S).eval (t : ℚ) = cnt S t := by
  unfold ordPoly
  rw [eval_finsetSum, cnt_eq_sum_sur]
  simp only [eval_smul, choosePoly_eval, smul_eq_mul]
  push_cast
  have key : ∀ N, S.card + 1 ≤ N → t + 1 ≤ N →
      ∑ m ∈ range N, (sur m S : ℚ) * (t.choose m : ℚ) =
        ∑ m ∈ range (S.card + 1), (sur m S : ℚ) * (t.choose m : ℚ) ∧
      ∑ m ∈ range N, (sur m S : ℚ) * (t.choose m : ℚ) =
        ∑ m ∈ range (t + 1), (sur m S : ℚ) * (t.choose m : ℚ) := by
    intro N h1 h2
    constructor
    · symm
      refine sum_subset (range_subset_range.2 h1) fun m hm hm' => ?_
      rw [mem_range] at hm hm'
      rw [sur_eq_zero m S (by omega)]
      simp
    · symm
      refine sum_subset (range_subset_range.2 h2) fun m hm hm' => ?_
      rw [mem_range] at hm hm'
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  obtain ⟨k1, k2⟩ := key (S.card + 1 + t + 1) (by omega) (by omega)
  rw [← k1, k2]

theorem ordPoly_empty : ordPoly (∅ : Finset Pt) = 1 := by
  unfold ordPoly choosePoly
  simp [sur]

theorem eq_of_eval_nat {p q : ℚ[X]} (h : ∀ t : ℕ, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := Set.range (fun t : ℕ => (t : ℚ)))
  · rintro _ ⟨t, rfl⟩
    exact h t
  · exact Set.infinite_range_of_injective Nat.cast_injective

theorem ordPoly_coproduct (S : Finset Pt) :
    (ordPoly S).comp (C 2 * X) = ∑ I ∈ ideals S, ordPoly I * ordPoly (S \ I) := by
  apply eq_of_eval_nat
  intro t
  rw [eval_comp, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_X, ordPoly_eval]
  have : (2 : ℚ) * t = ((t + t : ℕ) : ℚ) := by push_cast; ring
  rw [this, ordPoly_eval, cnt_add]
  push_cast
  rfl

theorem ordPoly_coeff_zero (S : Finset Pt) : (ordPoly S).coeff 0 = if S = ∅ then 1 else 0 := by
  rw [coeff_zero_eq_eval_zero]
  have := ordPoly_eval S 0
  push_cast at this
  rw [this, cnt_zero]
  split_ifs <;> simp

theorem coeff_coproduct (S : Finset Pt) (k : ℕ) :
    (ordPoly S).coeff k * 2 ^ k =
      ∑ I ∈ ideals S, ∑ x ∈ antidiagonal k, (ordPoly I).coeff x.1 * (ordPoly (S \ I)).coeff x.2 := by
  have h := congrArg (fun p => p.coeff k) (ordPoly_coproduct S)
  simp only [comp_C_mul_X_coeff, finsetSum_coeff, coeff_mul] at h
  exact h

theorem coeff_self_term (S : Finset Pt) (k : ℕ) :
    ∑ x ∈ antidiagonal k, (ordPoly (∅ : Finset Pt)).coeff x.1 * (ordPoly (S \ ∅)).coeff x.2 =
      (ordPoly S).coeff k := by
  rw [ordPoly_empty, sdiff_empty]
  rw [sum_eq_single (0, k)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    have : a ≠ 0 := by
      intro ha
      apply hne
      subst ha
      simp at hab
      rw [hab]
    simp [coeff_one, this]
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

theorem coeff_self_term' (S : Finset Pt) (k : ℕ) :
    ∑ x ∈ antidiagonal k, (ordPoly S).coeff x.1 * (ordPoly (S \ S)).coeff x.2 =
      (ordPoly S).coeff k := by
  rw [Finset.sdiff_self, ordPoly_empty]
  rw [sum_eq_single (k, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    have : b ≠ 0 := by
      intro hb
      apply hne
      subst hb
      simp at hab
      rw [hab]
    simp [coeff_one, this]
  · intro h
    exact absurd (HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

theorem fmp_nonneg (F : Finset Pt → Prop)
    (hcl : ∀ S, F S → ∀ I ∈ ideals S, F I ∧ F (S \ I))
    (h1 : ∀ S, F S → 0 ≤ (ordPoly S).coeff 1) :
    ∀ S, F S → ∀ k, 0 ≤ (ordPoly S).coeff k := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  intro hS k
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · rw [ordPoly_coeff_zero]
      split_ifs <;> norm_num
    · exact h1 S hS
  · by_cases hSe : S = ∅
    · subst hSe
      rw [ordPoly_empty, coeff_one]
      split_ifs <;> norm_num
    have hc := coeff_coproduct S k
    have h0 : (∅ : Finset Pt) ∈ ideals S := empty_mem_ideals S
    have hSS : S ∈ ideals S := self_mem_ideals S
    have hne : (∅ : Finset Pt) ≠ S := fun h => hSe h.symm
    rw [← insert_erase h0, sum_insert (notMem_erase _ _), coeff_self_term,
      ← insert_erase (mem_erase.2 ⟨hne.symm, hSS⟩), sum_insert (notMem_erase _ _),
      coeff_self_term'] at hc
    have hrest : 0 ≤ ∑ I ∈ ((ideals S).erase ∅).erase S,
        ∑ x ∈ antidiagonal k, (ordPoly I).coeff x.1 * (ordPoly (S \ I)).coeff x.2 := by
      refine sum_nonneg fun I hI => sum_nonneg fun x _ => ?_
      rw [mem_erase, mem_erase] at hI
      obtain ⟨hIS, hI0, hI⟩ := hI
      have hsub := (mem_ideals.1 hI).1
      have hlt1 : I.card < n := by
        rw [← hn]
        exact card_lt_card (ssubset_of_subset_of_ne hsub hIS)
      have hlt2 : (S \ I).card < n := by
        rw [← hn]
        apply card_lt_card
        refine ssubset_of_subset_of_ne sdiff_subset ?_
        intro h
        apply hI0
        rw [Finset.sdiff_eq_self_iff_disjoint] at h
        have hII : Disjoint I I := Finset.disjoint_of_subset_right hsub h.symm
        exact Finset.disjoint_self_iff_empty _ |>.1 hII
      have hF := hcl S hS I hI
      exact mul_nonneg (ih _ hlt1 I rfl hF.1 _) (ih _ hlt2 (S \ I) rfl hF.2 _)
    have h2k : (2 : ℚ) < 2 ^ k := by
      calc (2 : ℚ) < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    by_contra hneg
    rw [not_le] at hneg
    have : (ordPoly S).coeff k * 2 ^ k < (ordPoly S).coeff k * 2 :=
      mul_lt_mul_of_neg_left h2k hneg
    linarith

theorem cnt_union (A B : Finset Pt) (hd : Disjoint A B)
    (hinc : ∀ a ∈ A, ∀ b ∈ B, ¬ a ≤ b ∧ ¬ b ≤ a) (t : ℕ) :
    cnt (A ∪ B) t = cnt A t * cnt B t := by
  unfold cnt
  rw [← card_product]
  refine card_nbij' (fun f => (fun a => if a ∈ A then f a else 0, fun a => if a ∈ B then f a else 0))
    (fun p a => p.1 a + p.2 a) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_coe, mem_monoSet] at hf
    obtain ⟨h0, hlt, hmono⟩ := hf
    rw [mem_coe, mem_product, mem_monoSet, mem_monoSet]
    refine ⟨⟨fun a ha => by simp [ha], fun a ha => ?_, fun a ha b hb hab => ?_⟩,
      ⟨fun a ha => by simp [ha], fun a ha => ?_, fun a ha b hb hab => ?_⟩⟩
    · simp only [ha, if_true]
      exact hlt a (mem_union_left _ ha)
    · simp only [ha, hb, if_true]
      exact hmono a (mem_union_left _ ha) b (mem_union_left _ hb) hab
    · simp only [ha, if_true]
      exact hlt a (mem_union_right _ ha)
    · simp only [ha, hb, if_true]
      exact hmono a (mem_union_right _ ha) b (mem_union_right _ hb) hab
  · rintro ⟨g, h⟩ hp
    rw [mem_coe, mem_product, mem_monoSet, mem_monoSet] at hp
    obtain ⟨⟨g0, glt, gm⟩, ⟨h0, hlt, hm⟩⟩ := hp
    dsimp only at g0 glt gm h0 hlt hm
    rw [mem_coe, mem_monoSet]
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · rw [mem_union, not_or] at ha
      simp [g0 a ha.1, h0 a ha.2]
    · rw [mem_union] at ha
      rcases ha with ha | ha
      · have : a ∉ B := fun hb => disjoint_left.1 hd ha hb
        simp only [h0 a this, add_zero]
        exact glt a ha
      · have : a ∉ A := fun ha' => disjoint_left.1 hd ha' ha
        simp only [g0 a this, zero_add]
        exact hlt a ha
    · rw [mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · have ha' : a ∉ B := fun h => disjoint_left.1 hd ha h
        have hb' : b ∉ B := fun h => disjoint_left.1 hd hb h
        simp only [h0 a ha', h0 b hb', add_zero]
        exact gm a ha b hb hab
      · exact absurd hab (hinc a ha b hb).1
      · exact absurd hab (hinc b hb a ha).2
      · have ha' : a ∉ A := fun h => disjoint_left.1 hd h ha
        have hb' : b ∉ A := fun h => disjoint_left.1 hd h hb
        simp only [g0 a ha', g0 b hb', zero_add]
        exact hm a ha b hb hab
  · intro f hf
    rw [mem_coe, mem_monoSet] at hf
    funext a
    by_cases ha : a ∈ A
    · have : a ∉ B := fun h => disjoint_left.1 hd ha h
      simp [ha, this]
    · by_cases hb : a ∈ B
      · simp [ha, hb]
      · simp [ha, hb, hf.1 a (by rw [mem_union, not_or]; exact ⟨ha, hb⟩)]
  · rintro ⟨g, h⟩ hp
    rw [mem_coe, mem_product, mem_monoSet, mem_monoSet] at hp
    obtain ⟨⟨g0, glt, gm⟩, ⟨h0, hlt, hm⟩⟩ := hp
    dsimp only at g0 glt gm h0 hlt hm
    simp only [Prod.mk.injEq]
    constructor
    · funext a
      by_cases ha : a ∈ A
      · have : a ∉ B := fun h => disjoint_left.1 hd ha h
        simp [ha, h0 a this]
      · simp [ha, g0 a ha]
    · funext a
      by_cases hb : a ∈ B
      · have : a ∉ A := fun h => disjoint_left.1 hd h hb
        simp [hb, g0 a this]
      · simp [hb, h0 a hb]

theorem ordPoly_union (A B : Finset Pt) (hd : Disjoint A B)
    (hinc : ∀ a ∈ A, ∀ b ∈ B, ¬ a ≤ b ∧ ¬ b ≤ a) :
    ordPoly (A ∪ B) = ordPoly A * ordPoly B := by
  apply eq_of_eval_nat
  intro t
  rw [eval_mul, ordPoly_eval, ordPoly_eval, ordPoly_eval, cnt_union A B hd hinc]
  push_cast
  rfl

end OMA317210


open Finset

noncomputable section

namespace OMA317210

/-- diagonal index of a lattice point. -/
def dg (A : Pt) : ℤ := A.1 + A.2

/-- north-east lattice paths from `A` to `B`, encoded by the diagonals of their east steps. -/
def pathSet (A B : Pt) : Finset (Finset ℤ) :=
  if A.1 ≤ B.1 ∧ A.2 ≤ B.2 then (Ico (dg A) (dg B)).powersetCard (B.1 - A.1).toNat else ∅

/-- x-coordinate of the path starting at `A` with east-step set `E` on diagonal `d`. -/
def pos (A : Pt) (E : Finset ℤ) (d : ℤ) : ℤ := A.1 + ((E.filter (· < d)).card : ℤ)

theorem mem_pathSet {A B : Pt} {E : Finset ℤ} :
    E ∈ pathSet A B ↔ A.1 ≤ B.1 ∧ A.2 ≤ B.2 ∧ E ⊆ Ico (dg A) (dg B) ∧ (E.card : ℤ) = B.1 - A.1 := by
  unfold pathSet
  split_ifs with h
  · rw [mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h.1, h.2, h1, ?_⟩
      rw [h2, Int.toNat_of_nonneg (by omega)]
    · rintro ⟨-, -, h1, h2⟩
      refine ⟨h1, ?_⟩
      have : ((B.1 - A.1).toNat : ℤ) = B.1 - A.1 := Int.toNat_of_nonneg (by omega)
      omega
  · simp only [notMem_empty, false_iff]
    rintro ⟨h1, h2, -⟩
    exact h ⟨h1, h2⟩

theorem card_filter_lt_le_sub (E : Finset ℤ) (a d : ℤ) (hE : ∀ x ∈ E, a ≤ x) :
    ((E.filter (· < d)).card : ℤ) ≤ max (d - a) 0 := by
  have hsub : E.filter (· < d) ⊆ Ico a d := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_Ico]
    exact ⟨hE x hx.1, hx.2⟩
  have := card_le_card hsub
  rw [Int.card_Ico] at this
  have h2 : ((d - a).toNat : ℤ) ≤ max (d - a) 0 := by
    rcases le_or_gt 0 (d - a) with h | h
    · rw [Int.toNat_of_nonneg h]; exact le_max_left _ _
    · rw [Int.toNat_of_nonpos h.le]; simp
  omega

theorem pos_ge_start (A : Pt) (E : Finset ℤ) (d : ℤ) : A.1 ≤ pos A E d := by
  unfold pos
  omega

theorem pos_le_end {A B : Pt} {E : Finset ℤ} (hE : E ∈ pathSet A B) (d : ℤ) : pos A E d ≤ B.1 := by
  obtain ⟨-, -, -, hc⟩ := mem_pathSet.1 hE
  unfold pos
  have := card_filter_le E (· < d)
  omega

theorem pos_le_y {A B : Pt} {E : Finset ℤ} (hE : E ∈ pathSet A B) {d : ℤ} (hd : dg A ≤ d) :
    pos A E d ≤ d - A.2 := by
  obtain ⟨-, -, hs, -⟩ := mem_pathSet.1 hE
  have := card_filter_lt_le_sub E (dg A) d (fun x hx => (mem_Ico.1 (hs hx)).1)
  unfold pos
  unfold dg at hd this
  have : max (d - (A.1 + A.2)) 0 = d - (A.1 + A.2) := max_eq_left (by omega)
  omega

theorem card_filter_lt_add_ge (E : Finset ℤ) (d : ℤ) :
    (E.filter (· < d)).card + (E.filter (fun x => d ≤ x)).card = E.card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro h
      rcases lt_or_ge x d with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h, h'⟩
  · rw [disjoint_left]
    intro x h1 h2
    rw [mem_filter] at h1 h2
    omega

theorem pos_ge_y {A B : Pt} {E : Finset ℤ} (hE : E ∈ pathSet A B) {d : ℤ} (hd : d ≤ dg B) :
    d - B.2 ≤ pos A E d := by
  obtain ⟨-, -, hs, hc⟩ := mem_pathSet.1 hE
  have hsub : E.filter (fun x => d ≤ x) ⊆ Ico d (dg B) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_Ico]
    exact ⟨hx.2, (mem_Ico.1 (hs hx.1)).2⟩
  have h1 : ((E.filter (fun x => d ≤ x)).card : ℤ) ≤ dg B - d := by
    have := card_le_card hsub
    rw [Int.card_Ico] at this
    have h3 : ((dg B - d).toNat : ℤ) = dg B - d := Int.toNat_of_nonneg (by omega)
    have h5 : ((E.filter (fun x => d ≤ x)).card : ℤ) ≤ ((dg B - d).toNat : ℤ) := by
      exact_mod_cast this
    omega
  have h2 := card_filter_lt_add_ge E d
  have h4 : ((E.filter (· < d)).card : ℤ) + ((E.filter (fun x => d ≤ x)).card : ℤ) =
      (E.card : ℤ) := by exact_mod_cast h2
  unfold pos
  unfold dg at h1
  linarith

theorem pos_succ (A : Pt) (E : Finset ℤ) (d : ℤ) :
    pos A E (d + 1) = pos A E d + if d ∈ E then 1 else 0 := by
  unfold pos
  have : E.filter (· < d + 1) = if d ∈ E then insert d (E.filter (· < d)) else E.filter (· < d) := by
    split_ifs with h
    · ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hlt) with h' | h'
        · exact Or.inr ⟨hx, h'⟩
        · exact Or.inl h'
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact ⟨h, by omega⟩
        · exact ⟨hx, by omega⟩
    · ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        refine ⟨hx, ?_⟩
        rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hlt) with h' | h'
        · exact h'
        · subst h'; exact absurd hx h
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, by omega⟩
  rw [this]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
    push_cast
    ring
  · ring

theorem pos_mono (A : Pt) (E : Finset ℤ) {d e : ℤ} (h : d ≤ e) : pos A E d ≤ pos A E e := by
  unfold pos
  have : E.filter (· < d) ⊆ E.filter (· < e) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩
  have := card_le_card this
  omega

theorem pos_start {A B : Pt} {E : Finset ℤ} (hE : E ∈ pathSet A B) {d : ℤ} (hd : d ≤ dg A) :
    pos A E d = A.1 := by
  obtain ⟨-, -, hs, -⟩ := mem_pathSet.1 hE
  unfold pos
  have : E.filter (· < d) = ∅ := by
    rw [filter_eq_empty_iff]
    intro x hx
    have := (mem_Ico.1 (hs hx)).1
    omega
  rw [this]
  simp

theorem pos_end {A B : Pt} {E : Finset ℤ} (hE : E ∈ pathSet A B) {d : ℤ} (hd : dg B ≤ d) :
    pos A E d = B.1 := by
  obtain ⟨-, -, hs, hc⟩ := mem_pathSet.1 hE
  unfold pos
  have : E.filter (· < d) = E := by
    rw [filter_eq_self]
    intro x hx
    have := (mem_Ico.1 (hs hx)).2
    omega
  rw [this, hc]
  ring

/-! ### tail swapping -/

def tswap (E F : Finset ℤ) (d : ℤ) : Finset ℤ := E.filter (· < d) ∪ F.filter (fun x => d ≤ x)

theorem pos_tswap_le (A : Pt) (E F : Finset ℤ) {d e : ℤ} (h : e ≤ d) :
    pos A (tswap E F d) e = pos A E e := by
  unfold pos tswap
  congr 3
  ext x
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨(⟨hx, -⟩ | ⟨-, hx⟩), hlt⟩
    · exact ⟨hx, hlt⟩
    · omega
  · rintro ⟨hx, hlt⟩
    exact ⟨Or.inl ⟨hx, by omega⟩, hlt⟩

theorem card_filter_lt_split (F : Finset ℤ) {d e : ℤ} (h : d ≤ e) :
    ((F.filter (· < e)).card : ℤ) = (F.filter (· < d)).card + (F.filter (fun x => d ≤ x ∧ x < e)).card := by
  rw [← Nat.cast_add, ← card_union_of_disjoint]
  · congr 2
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx, hlt⟩
      rcases lt_or_ge x d with h' | h'
      · exact Or.inl ⟨hx, h'⟩
      · exact Or.inr ⟨hx, h', hlt⟩
    · rintro (⟨hx, hlt⟩ | ⟨hx, -, hlt⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hx, hlt⟩
  · rw [disjoint_left]
    intro x h1 h2
    rw [mem_filter] at h1 h2
    omega

theorem pos_tswap_ge (A A' : Pt) (E F : Finset ℤ) {d e : ℤ} (h : d ≤ e)
    (heq : pos A E d = pos A' F d) : pos A (tswap E F d) e = pos A' F e := by
  have key : (tswap E F d).filter (· < e) =
      E.filter (· < d) ∪ F.filter (fun x => d ≤ x ∧ x < e) := by
    unfold tswap
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨(⟨hx, hlt⟩ | ⟨hx, hle⟩), hlt'⟩
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hle, hlt'⟩
    · rintro (⟨hx, hlt⟩ | ⟨hx, hle, hlt⟩)
      · exact ⟨Or.inl ⟨hx, hlt⟩, by omega⟩
      · exact ⟨Or.inr ⟨hx, hle⟩, hlt⟩
  have hdisj : Disjoint (E.filter (· < d)) (F.filter (fun x => d ≤ x ∧ x < e)) := by
    rw [disjoint_left]
    intro x h1 h2
    rw [mem_filter] at h1 h2
    omega
  have h1 := card_filter_lt_split F h
  unfold pos at heq ⊢
  rw [key, card_union_of_disjoint hdisj]
  push_cast
  omega

theorem tswap_tswap (E F : Finset ℤ) (d : ℤ) : tswap (tswap E F d) (tswap F E d) d = E := by
  unfold tswap
  ext x
  simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨(⟨hx, -⟩ | ⟨-, hx⟩), hlt⟩ | ⟨(⟨-, hx⟩ | ⟨hx, -⟩), hle⟩)
    · exact hx
    · omega
    · omega
    · exact hx
  · intro hx
    rcases lt_or_ge x d with h | h
    · exact Or.inl ⟨Or.inl ⟨hx, h⟩, h⟩
    · exact Or.inr ⟨Or.inr ⟨hx, h⟩, h⟩

theorem tswap_mem {A B A' B' : Pt} {E F : Finset ℤ} (hE : E ∈ pathSet A B) (hF : F ∈ pathSet A' B')
    {d : ℤ} (hd1 : dg A ≤ d) (_hd2 : d ≤ dg B) (_hd3 : dg A' ≤ d) (hd4 : d ≤ dg B')
    (heq : pos A E d = pos A' F d) : tswap E F d ∈ pathSet A B' := by
  have e1 := pos_ge_start A E d
  have e2 := pos_le_end hF d
  have e3 := pos_le_y hE hd1
  have e4 := pos_ge_y hF hd4
  obtain ⟨-, -, hsE, hcE⟩ := mem_pathSet.1 hE
  obtain ⟨-, -, hsF, hcF⟩ := mem_pathSet.1 hF
  rw [mem_pathSet]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro x hx
    unfold tswap at hx
    rw [mem_union, mem_filter, mem_filter] at hx
    rw [mem_Ico]
    rcases hx with ⟨hx, hlt⟩ | ⟨hx, hle⟩
    · have := mem_Ico.1 (hsE hx)
      exact ⟨this.1, by omega⟩
    · have := mem_Ico.1 (hsF hx)
      exact ⟨by omega, this.2⟩
  · unfold tswap
    rw [card_union_of_disjoint]
    · have h1 := card_filter_lt_add_ge F d
      unfold pos at heq
      push_cast
      omega
    · rw [disjoint_left]
      intro x h1 h2
      rw [mem_filter] at h1 h2
      omega

/-! ### families of paths and the involution -/

section Fam

variable {ℓ : ℕ}

def Meet (A B : Fin ℓ → Pt) (σ : Equiv.Perm (Fin ℓ)) (P : Fin ℓ → Finset ℤ) (i j : Fin ℓ)
    (d : ℤ) : Prop :=
  dg (A i) ≤ d ∧ d ≤ dg (B (σ i)) ∧ dg (A j) ≤ d ∧ d ≤ dg (B (σ j)) ∧
    pos (A i) (P i) d = pos (A j) (P j) d

instance (A B : Fin ℓ → Pt) (σ : Equiv.Perm (Fin ℓ)) (P : Fin ℓ → Finset ℤ) (i j : Fin ℓ) (d : ℤ) :
    Decidable (Meet A B σ P i j d) := by
  unfold Meet
  infer_instance

def NonInt (A B : Fin ℓ → Pt) (σ : Equiv.Perm (Fin ℓ)) (P : Fin ℓ → Finset ℤ) : Prop :=
  ∀ i j : Fin ℓ, i ≠ j → ∀ d ∈ Icc (dg (A i)) (dg (B (σ i))), ¬ Meet A B σ P i j d

instance (A B : Fin ℓ → Pt) (σ : Equiv.Perm (Fin ℓ)) : DecidablePred (NonInt A B σ) := by
  intro P
  unfold NonInt
  infer_instance

def famSet (A B : Fin ℓ → Pt) (σ : Equiv.Perm (Fin ℓ)) : Finset (Fin ℓ → Finset ℤ) :=
  Fintype.piFinset fun i => pathSet (A i) (B (σ i))

theorem nonInt_iff {A B : Fin ℓ → Pt} {σ : Equiv.Perm (Fin ℓ)} {P : Fin ℓ → Finset ℤ} :
    NonInt A B σ P ↔ ∀ i j : Fin ℓ, i ≠ j → ∀ d, ¬ Meet A B σ P i j d := by
  unfold NonInt
  constructor
  · intro h i j hij d hm
    exact h i j hij d (mem_Icc.2 ⟨hm.1, hm.2.1⟩) hm
  · intro h i j hij d _ hm
    exact h i j hij d hm

theorem Meet.symm {A B : Fin ℓ → Pt} {σ : Equiv.Perm (Fin ℓ)} {P : Fin ℓ → Finset ℤ} {i j : Fin ℓ}
    {d : ℤ} (h : Meet A B σ P i j d) : Meet A B σ P j i d :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩

structure IsTriple (A B : Fin ℓ → Pt) (σ : Equiv.Perm (Fin ℓ)) (P : Fin ℓ → Finset ℤ) (i0 : Fin ℓ)
    (d0 : ℤ) (j0 : Fin ℓ) : Prop where
  ne : j0 ≠ i0
  meet : Meet A B σ P i0 j0 d0
  min_i : ∀ i j d, i ≠ j → Meet A B σ P i j d → i0 ≤ i
  min_d : ∀ j d, j ≠ i0 → Meet A B σ P i0 j d → d0 ≤ d
  min_j : ∀ j, j ≠ i0 → Meet A B σ P i0 j d0 → j0 ≤ j

theorem IsTriple.unique {A B : Fin ℓ → Pt} {σ : Equiv.Perm (Fin ℓ)} {P : Fin ℓ → Finset ℤ}
    {i0 i1 : Fin ℓ} {d0 d1 : ℤ} {j0 j1 : Fin ℓ} (h0 : IsTriple A B σ P i0 d0 j0)
    (h1 : IsTriple A B σ P i1 d1 j1) : i0 = i1 ∧ d0 = d1 ∧ j0 = j1 := by
  have hi : i0 = i1 := le_antisymm (h0.min_i _ _ _ h1.ne.symm h1.meet) (h1.min_i _ _ _ h0.ne.symm h0.meet)
  subst hi
  have hd : d0 = d1 := le_antisymm (h0.min_d _ _ h1.ne h1.meet) (h1.min_d _ _ h0.ne h0.meet)
  subst hd
  exact ⟨rfl, rfl, le_antisymm (h0.min_j _ h1.ne h1.meet) (h1.min_j _ h0.ne h0.meet)⟩

theorem exists_triple {A B : Fin ℓ → Pt} {σ : Equiv.Perm (Fin ℓ)} {P : Fin ℓ → Finset ℤ}
    (h : ¬ NonInt A B σ P) : ∃ t : Fin ℓ × ℤ × Fin ℓ, IsTriple A B σ P t.1 t.2.1 t.2.2 := by
  rw [nonInt_iff] at h
  push Not at h
  obtain ⟨i, j, hij, d, hm⟩ := h
  set bad : Finset (Fin ℓ) := univ.filter fun i =>
    ∃ j, j ≠ i ∧ ∃ d ∈ Icc (dg (A i)) (dg (B (σ i))), Meet A B σ P i j d with hbad
  have hbadne : bad.Nonempty := ⟨i, by
    rw [hbad, mem_filter]
    exact ⟨mem_univ _, j, hij.symm, d, mem_Icc.2 ⟨hm.1, hm.2.1⟩, hm⟩⟩
  set i0 := bad.min' hbadne with hi0
  have hi0mem : i0 ∈ bad := min'_mem _ _
  rw [hbad, mem_filter] at hi0mem
  obtain ⟨-, j', hj', d', hd', hm'⟩ := hi0mem
  set Dset : Finset ℤ := (Icc (dg (A i0)) (dg (B (σ i0)))).filter fun d =>
    ∃ j, j ≠ i0 ∧ Meet A B σ P i0 j d with hDset
  have hDne : Dset.Nonempty := ⟨d', by rw [hDset, mem_filter]; exact ⟨hd', j', hj', hm'⟩⟩
  set d0 := Dset.min' hDne with hd0
  have hd0mem : d0 ∈ Dset := min'_mem _ _
  rw [hDset, mem_filter] at hd0mem
  obtain ⟨-, j'', hj'', hm''⟩ := hd0mem
  set Jset : Finset (Fin ℓ) := univ.filter fun j => j ≠ i0 ∧ Meet A B σ P i0 j d0 with hJset
  have hJne : Jset.Nonempty := ⟨j'', by rw [hJset, mem_filter]; exact ⟨mem_univ _, hj'', hm''⟩⟩
  set j0 := Jset.min' hJne with hj0
  have hj0mem : j0 ∈ Jset := min'_mem _ _
  rw [hJset, mem_filter] at hj0mem
  refine ⟨(i0, d0, j0), ⟨hj0mem.2.1, hj0mem.2.2, ?_, ?_, ?_⟩⟩
  · intro i1 j1 d1 hne hm1
    apply min'_le
    rw [hbad, mem_filter]
    exact ⟨mem_univ _, j1, hne.symm, d1, mem_Icc.2 ⟨hm1.1, hm1.2.1⟩, hm1⟩
  · intro j1 d1 hne hm1
    apply min'_le
    rw [hDset, mem_filter]
    exact ⟨mem_Icc.2 ⟨hm1.1, hm1.2.1⟩, j1, hne, hm1⟩
  · intro j1 hne hm1
    apply min'_le
    rw [hJset, mem_filter]
    exact ⟨mem_univ _, hne, hm1⟩

def swapFam (P : Fin ℓ → Finset ℤ) (i0 j0 : Fin ℓ) (d0 : ℤ) : Fin ℓ → Finset ℤ :=
  fun k => if k = i0 then tswap (P i0) (P j0) d0 else if k = j0 then tswap (P j0) (P i0) d0 else P k

theorem swapFam_swapFam (P : Fin ℓ → Finset ℤ) {i0 j0 : Fin ℓ} (hne : j0 ≠ i0) (d0 : ℤ) :
    swapFam (swapFam P i0 j0 d0) i0 j0 d0 = P := by
  funext k
  unfold swapFam
  by_cases hk : k = i0
  · subst hk
    simp only [if_true, if_neg hne]
    exact tswap_tswap _ _ _
  · by_cases hk' : k = j0
    · subst hk'
      simp only [if_neg hk, if_true]
      exact tswap_tswap _ _ _
    · simp [hk, hk']

/-- the transfer: in the swapped family, path `k` on diagonal `e` sits where the old path
`tr k e` sits. -/
theorem transfer {A B : Fin ℓ → Pt} {σ : Equiv.Perm (Fin ℓ)} {P : Fin ℓ → Finset ℤ} {i0 j0 : Fin ℓ}
    {d0 : ℤ} (ht : IsTriple A B σ P i0 d0 j0) (k : Fin ℓ) (e : ℤ)
    (he1 : dg (A k) ≤ e) (he2 : e ≤ dg (B ((σ * Equiv.swap i0 j0) k))) :
    let k' := if e ≤ d0 then k else Equiv.swap i0 j0 k
    dg (A k') ≤ e ∧ e ≤ dg (B (σ k')) ∧
      pos (A k) (swapFam P i0 j0 d0 k) e = pos (A k') (P k') e := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := ht.meet
  have hne := ht.ne
  intro k'
  rw [Equiv.Perm.mul_apply] at he2
  by_cases hk : k = i0
  · subst hk
    rw [Equiv.swap_apply_left] at he2
    by_cases hed : e ≤ d0
    · have hk' : k' = k := if_pos hed
      rw [hk']
      refine ⟨he1, by omega, ?_⟩
      unfold swapFam
      rw [if_pos rfl]
      exact pos_tswap_le _ _ _ hed
    · have hk' : k' = j0 := by
        show (if e ≤ d0 then k else Equiv.swap k j0 k) = j0
        rw [if_neg hed, Equiv.swap_apply_left]
      rw [hk']
      refine ⟨by omega, he2, ?_⟩
      unfold swapFam
      rw [if_pos rfl]
      exact pos_tswap_ge _ _ _ _ (by omega) m5
  · by_cases hk2 : k = j0
    · subst hk2
      rw [Equiv.swap_apply_right] at he2
      by_cases hed : e ≤ d0
      · have hk' : k' = k := if_pos hed
        rw [hk']
        refine ⟨he1, by omega, ?_⟩
        unfold swapFam
        rw [if_neg hk, if_pos rfl]
        exact pos_tswap_le _ _ _ hed
      · have hk' : k' = i0 := by
          show (if e ≤ d0 then k else Equiv.swap i0 k k) = i0
          rw [if_neg hed, Equiv.swap_apply_right]
        rw [hk']
        refine ⟨by omega, he2, ?_⟩
        unfold swapFam
        rw [if_neg hk, if_pos rfl]
        exact pos_tswap_ge _ _ _ _ (by omega) m5.symm
    · have hsw : Equiv.swap i0 j0 k = k := Equiv.swap_apply_of_ne_of_ne hk hk2
      have hk' : k' = k := by
        show (if e ≤ d0 then k else Equiv.swap i0 j0 k) = k
        split_ifs
        · rfl
        · exact hsw
      rw [hk']
      rw [hsw] at he2
      refine ⟨he1, he2, ?_⟩
      unfold swapFam
      rw [if_neg hk, if_neg hk2]

theorem meet_transfer {A B : Fin ℓ → Pt} {σ : Equiv.Perm (Fin ℓ)} {P : Fin ℓ → Finset ℤ}
    {i0 j0 : Fin ℓ} {d0 : ℤ} (ht : IsTriple A B σ P i0 d0 j0) {k1 k2 : Fin ℓ} {e : ℤ}
    (hk : k1 ≠ k2) (hm : Meet A B (σ * Equiv.swap i0 j0) (swapFam P i0 j0 d0) k1 k2 e) :
    let k1' := if e ≤ d0 then k1 else Equiv.swap i0 j0 k1
    let k2' := if e ≤ d0 then k2 else Equiv.swap i0 j0 k2
    k1' ≠ k2' ∧ Meet A B σ P k1' k2' e := by
  intro k1' k2'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  obtain ⟨a1, a2, a3⟩ := transfer ht k1 e h1 h2
  obtain ⟨b1, b2, b3⟩ := transfer ht k2 e h3 h4
  refine ⟨?_, a1, a2, b1, b2, ?_⟩
  · show (if e ≤ d0 then k1 else Equiv.swap i0 j0 k1) ≠ (if e ≤ d0 then k2 else Equiv.swap i0 j0 k2)
    split_ifs
    · exact hk
    · exact fun h => hk ((Equiv.swap i0 j0).injective h)
  · rw [← a3, ← b3]
    exact h5

theorem triple_swap {A B : Fin ℓ → Pt} {σ : Equiv.Perm (Fin ℓ)} {P : Fin ℓ → Finset ℤ}
    {i0 j0 : Fin ℓ} {d0 : ℤ} (ht : IsTriple A B σ P i0 d0 j0) :
    IsTriple A B (σ * Equiv.swap i0 j0) (swapFam P i0 j0 d0) i0 d0 j0 := by
  have hne := ht.ne
  have hij : i0 ≤ j0 := ht.min_i _ _ _ hne ht.meet.symm
  obtain ⟨m1, m2, m3, m4, m5⟩ := ht.meet
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · refine ⟨m1, ?_, m3, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact m4
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      exact m2
    · unfold swapFam
      rw [if_pos rfl, if_neg hne, if_pos rfl, pos_tswap_le _ _ _ le_rfl,
        pos_tswap_le _ _ _ le_rfl]
      exact m5
  · intro i j d hne' hm
    by_cases hi : i = i0
    · rw [hi]
    by_cases hi2 : i = j0
    · rw [hi2]; exact hij
    obtain ⟨hdiff, hm'⟩ := meet_transfer ht hne' hm
    have : (if d ≤ d0 then i else Equiv.swap i0 j0 i) = i := by
      split_ifs
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne hi hi2
    rw [this] at hdiff hm'
    exact ht.min_i _ _ _ hdiff hm'
  · intro j d hne' hm
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨hdiff, hm'⟩ := meet_transfer ht hne'.symm hm
    simp only [if_pos hlt.le] at hdiff hm'
    exact absurd (ht.min_d _ _ hne' hm') (by omega)
  · intro j hne' hm
    by_cases hj : j = j0
    · rw [hj]
    obtain ⟨hdiff, hm'⟩ := meet_transfer ht hne'.symm hm
    simp only [le_refl, if_true] at hdiff hm'
    exact ht.min_j _ hne' hm'

theorem swapFam_mem {A B : Fin ℓ → Pt} {σ : Equiv.Perm (Fin ℓ)} {P : Fin ℓ → Finset ℤ}
    {i0 j0 : Fin ℓ} {d0 : ℤ} (ht : IsTriple A B σ P i0 d0 j0) (hP : P ∈ famSet A B σ) :
    swapFam P i0 j0 d0 ∈ famSet A B (σ * Equiv.swap i0 j0) := by
  unfold famSet at hP ⊢
  rw [Fintype.mem_piFinset] at hP ⊢
  obtain ⟨m1, m2, m3, m4, m5⟩ := ht.meet
  have hne := ht.ne
  intro k
  rw [Equiv.Perm.mul_apply]
  unfold swapFam
  by_cases hk : k = i0
  · subst hk
    rw [if_pos rfl, Equiv.swap_apply_left]
    exact tswap_mem (hP k) (hP j0) m1 m2 m3 m4 m5
  · by_cases hk2 : k = j0
    · subst hk2
      rw [if_neg hk, if_pos rfl, Equiv.swap_apply_right]
      exact tswap_mem (hP k) (hP i0) m3 m4 m1 m2 m5.symm
    · rw [if_neg hk, if_neg hk2, Equiv.swap_apply_of_ne_of_ne hk hk2]
      exact hP k

open Classical in
noncomputable def invol (A B : Fin ℓ → Pt) (x : (_ : Equiv.Perm (Fin ℓ)) × (Fin ℓ → Finset ℤ)) :
    (_ : Equiv.Perm (Fin ℓ)) × (Fin ℓ → Finset ℤ) :=
  if h : ∃ t : Fin ℓ × ℤ × Fin ℓ, IsTriple A B x.1 x.2 t.1 t.2.1 t.2.2 then
    ⟨x.1 * Equiv.swap (Classical.choose h).1 (Classical.choose h).2.2,
      swapFam x.2 (Classical.choose h).1 (Classical.choose h).2.2 (Classical.choose h).2.1⟩
  else x

theorem invol_eq {A B : Fin ℓ → Pt} {σ : Equiv.Perm (Fin ℓ)} {P : Fin ℓ → Finset ℤ} {i0 j0 : Fin ℓ}
    {d0 : ℤ} (ht : IsTriple A B σ P i0 d0 j0) :
    invol A B ⟨σ, P⟩ = ⟨σ * Equiv.swap i0 j0, swapFam P i0 j0 d0⟩ := by
  have h : ∃ t : Fin ℓ × ℤ × Fin ℓ, IsTriple A B σ P t.1 t.2.1 t.2.2 := ⟨(i0, d0, j0), ht⟩
  unfold invol
  rw [dif_pos h]
  obtain ⟨e1, e2, e3⟩ := IsTriple.unique (Classical.choose_spec h) ht
  simp only [e1, e2, e3]

theorem lgv (A B : Fin ℓ → Pt) :
    (Matrix.of fun i j : Fin ℓ => ((pathSet (A j) (B i)).card : ℤ)).det =
      ∑ σ : Equiv.Perm (Fin ℓ), (Equiv.Perm.sign σ : ℤ) *
        ((famSet A B σ).filter (NonInt A B σ)).card := by
  rw [Matrix.det_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin ℓ),
      Equiv.Perm.sign σ • ∏ i, (Matrix.of fun i j : Fin ℓ => ((pathSet (A j) (B i)).card : ℤ)) (σ i) i =
        (Equiv.Perm.sign σ : ℤ) * ((famSet A B σ).filter (NonInt A B σ)).card +
        (Equiv.Perm.sign σ : ℤ) * ((famSet A B σ).filter (fun P => ¬ NonInt A B σ P)).card := by
    intro σ
    rw [Units.smul_def, ← mul_add]
    congr 1
    simp only [Matrix.of_apply]
    rw [← Nat.cast_add, card_filter_add_card_filter_not]
    unfold famSet
    rw [Fintype.card_piFinset]
    push_cast
    rfl
  simp_rw [h1]
  rw [sum_add_distrib]
  suffices h2 : ∑ σ : Equiv.Perm (Fin ℓ), (Equiv.Perm.sign σ : ℤ) *
      ((famSet A B σ).filter (fun P => ¬ NonInt A B σ P)).card = 0 by
    rw [h2, add_zero]
  have h3 : ∀ σ : Equiv.Perm (Fin ℓ), (Equiv.Perm.sign σ : ℤ) *
      ((famSet A B σ).filter (fun P => ¬ NonInt A B σ P)).card =
      ∑ _P ∈ (famSet A B σ).filter (fun P => ¬ NonInt A B σ P), (Equiv.Perm.sign σ : ℤ) := by
    intro σ
    rw [sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [h3]
  rw [sum_sigma']
  refine sum_involution (fun x _ => invol A B x) ?_ ?_ ?_ ?_
  · rintro ⟨σ, P⟩ hx
    rw [mem_sigma, mem_filter] at hx
    obtain ⟨t, ht⟩ := exists_triple hx.2.2
    rw [invol_eq ht]
    simp only
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap ht.ne.symm]
    push_cast
    ring
  · rintro ⟨σ, P⟩ hx _
    rw [mem_sigma, mem_filter] at hx
    obtain ⟨t, ht⟩ := exists_triple hx.2.2
    rw [invol_eq ht]
    intro h
    have h' := congrArg Sigma.fst h
    simp only at h'
    have : Equiv.swap t.1 t.2.2 = 1 := by
      have := congrArg (fun τ => σ⁻¹ * τ) h'
      simpa using this
    have := congrArg (fun τ : Equiv.Perm (Fin ℓ) => τ t.1) this
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
    exact ht.ne this
  · rintro ⟨σ, P⟩ hx
    rw [mem_sigma, mem_filter] at hx
    obtain ⟨t, ht⟩ := exists_triple hx.2.2
    rw [invol_eq ht, mem_sigma, mem_filter]
    refine ⟨mem_univ _, swapFam_mem ht hx.2.1, ?_⟩
    rw [nonInt_iff]
    push Not
    exact ⟨t.1, t.2.2, ht.ne.symm, t.2.1, (triple_swap ht).meet⟩
  · rintro ⟨σ, P⟩ hx
    rw [mem_sigma, mem_filter] at hx
    obtain ⟨t, ht⟩ := exists_triple hx.2.2
    rw [invol_eq ht, invol_eq (triple_swap ht), mul_assoc, Equiv.swap_mul_self, mul_one,
      swapFam_swapFam _ ht.ne]

end Fam

end OMA317210

end


open Finset

noncomputable section

namespace OMA317210

def krA {ℓ : ℕ} (mu : ℕ → ℤ) (j : Fin ℓ) : Pt := (mu j - j, j)

def krB {ℓ : ℕ} (lam : ℕ → ℤ) (w : ℕ) (i : Fin ℓ) : Pt := (lam i - i, (w : ℤ) - 1 + i)

def skewCells (a0 : ℤ) (ℓ : ℕ) (lam mu : ℕ → ℤ) : Finset Pt :=
  (range ℓ).biUnion fun i => (Ioc (mu i) (lam i)).image fun c => (a0 + i, c)

structure SkewOK (ℓ : ℕ) (lam mu : ℕ → ℤ) : Prop where
  le : ∀ i, i < ℓ → mu i ≤ lam i
  lam_anti : ∀ i j, i ≤ j → j < ℓ → lam j ≤ lam i
  mu_anti : ∀ i j, i ≤ j → j < ℓ → mu j ≤ mu i

theorem dg_krA {ℓ : ℕ} (mu : ℕ → ℤ) (j : Fin ℓ) : dg (krA mu j) = mu j := by
  unfold dg krA
  ring

theorem dg_krB {ℓ : ℕ} (lam : ℕ → ℤ) (w : ℕ) (i : Fin ℓ) : dg (krB lam w i) = lam i + w - 1 := by
  unfold dg krB
  ring

theorem mem_skewCells {a0 : ℤ} {ℓ : ℕ} {lam mu : ℕ → ℤ} {p : Pt} :
    p ∈ skewCells a0 ℓ lam mu ↔ ∃ i, i < ℓ ∧ p.1 = a0 + i ∧ mu i < p.2 ∧ p.2 ≤ lam i := by
  unfold skewCells
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, hi, hp⟩
    rw [mem_image] at hp
    obtain ⟨c, hc, rfl⟩ := hp
    rw [mem_Ioc] at hc
    exact ⟨i, mem_range.1 hi, rfl, hc.1, hc.2⟩
  · rintro ⟨i, hi, h1, h2, h3⟩
    refine ⟨i, mem_range.2 hi, mem_image.2 ⟨p.2, mem_Ioc.2 ⟨h2, h3⟩, ?_⟩⟩
    rw [← h1]

theorem mk_mem_skewCells {a0 : ℤ} {ℓ : ℕ} {lam mu : ℕ → ℤ} {i : ℕ} {c : ℤ} :
    (a0 + i, c) ∈ skewCells a0 ℓ lam mu ↔ i < ℓ ∧ mu i < c ∧ c ≤ lam i := by
  rw [mem_skewCells]
  constructor
  · rintro ⟨j, hj, h1, h2, h3⟩
    have h1' : a0 + (i : ℤ) = a0 + (j : ℤ) := h1
    have : j = i := by omega
    subst this
    exact ⟨hj, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨i, h1, rfl, h2, h3⟩

/-! ### discrete intermediate value theorem -/

theorem ivt_int (h : ℤ → ℤ) {a b : ℤ} (hab : a ≤ b) (ha : 0 ≤ h a) (hb : h b ≤ 0)
    (hstep : ∀ d, a ≤ d → d < b → h d ≤ h (d + 1) + 1) : ∃ d, a ≤ d ∧ d ≤ b ∧ h d = 0 := by
  set X := (Icc a b).filter (fun d => 0 ≤ h d) with hX
  have hXne : X.Nonempty := ⟨a, by rw [hX, mem_filter, mem_Icc]; exact ⟨⟨le_rfl, hab⟩, ha⟩⟩
  set x := X.max' hXne with hx
  have hxmem : x ∈ X := max'_mem _ _
  rw [hX, mem_filter, mem_Icc] at hxmem
  obtain ⟨⟨hax, hxb⟩, hx0⟩ := hxmem
  rcases eq_or_lt_of_le hxb with hxb' | hxb'
  · refine ⟨x, hax, hxb, le_antisymm ?_ hx0⟩
    rw [hxb']
    exact hb
  · have hnot : x + 1 ∉ X := by
      intro hmem
      have := le_max' X (x + 1) hmem
      rw [← hx] at this
      omega
    rw [hX, mem_filter, mem_Icc] at hnot
    have h1 : h (x + 1) < 0 := by
      by_contra hc
      exact hnot ⟨⟨by omega, by omega⟩, by omega⟩
    have := hstep x hax hxb'
    exact ⟨x, hax, hxb, by omega⟩

theorem pos_diff_step (A A' : Pt) (E F : Finset ℤ) (d : ℤ) :
    pos A E d - pos A' F d ≤ (pos A E (d + 1) - pos A' F (d + 1)) + 1 := by
  rw [pos_succ A E d, pos_succ A' F d]
  split_ifs <;> omega

theorem exists_inversion {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) (hσ : σ ≠ 1) :
    ∃ a b : Fin ℓ, a < b ∧ σ b < σ a := by
  by_contra hcon
  push Not at hcon
  apply hσ
  have hmono : StrictMono σ := by
    intro a b hab
    rcases lt_or_eq_of_le (hcon a b hab) with h | h
    · exact h
    · exact absurd (σ.injective h) (ne_of_lt hab)
  have := (StrictMono.range_inj hmono strictMono_id).1 (by rw [Set.range_id]; exact σ.surjective.range_eq)
  ext x
  exact congrArg Fin.val (congrFun this x)

theorem nonInt_eq_empty {ℓ : ℕ} {lam mu : ℕ → ℤ} (h : SkewOK ℓ lam mu) (w : ℕ)
    (σ : Equiv.Perm (Fin ℓ)) (hσ : σ ≠ 1) :
    (famSet (krA mu) (krB lam w) σ).filter (NonInt (krA mu) (krB lam w) σ) = ∅ := by
  rw [filter_eq_empty_iff]
  intro P hP hNI
  obtain ⟨a, b, hab, hba⟩ := exists_inversion σ hσ
  unfold famSet at hP
  rw [Fintype.mem_piFinset] at hP
  have hPa := hP a
  have hPb := hP b
  have hab' : (a : ℕ) < b := hab
  have hba' : ((σ b : Fin ℓ) : ℕ) < σ a := hba
  have hmu : mu b ≤ mu a := h.mu_anti a b (le_of_lt hab') b.2
  have hlam : lam (σ a) ≤ lam (σ b) := h.lam_anti (σ b) (σ a) (le_of_lt hba') (σ a).2
  obtain ⟨hA1, hA2, -, -⟩ := mem_pathSet.1 hPa
  have hstart : dg (krA mu a) ≤ dg (krB lam w (σ a)) := by unfold dg; omega
  have hA : 0 ≤ pos (krA mu a) (P a) (dg (krA mu a)) - pos (krA mu b) (P b) (dg (krA mu a)) := by
    rw [pos_start hPa le_rfl]
    have h1 := pos_le_y hPb (d := dg (krA mu a)) (by rw [dg_krA, dg_krA]; exact hmu)
    rw [dg_krA] at h1 ⊢
    rw [show (krA mu b).2 = ((b : ℕ) : ℤ) from rfl] at h1
    rw [show (krA mu a).1 = mu a - ((a : ℕ) : ℤ) from rfl]
    omega
  have hB : pos (krA mu a) (P a) (dg (krB lam w (σ a))) -
      pos (krA mu b) (P b) (dg (krB lam w (σ a))) ≤ 0 := by
    rw [pos_end hPa le_rfl]
    have h1 := pos_ge_y hPb (d := dg (krB lam w (σ a))) (by rw [dg_krB, dg_krB]; omega)
    rw [dg_krB] at h1 ⊢
    rw [show (krB lam w (σ b)).2 = (w : ℤ) - 1 + (((σ b : Fin ℓ) : ℕ) : ℤ) from rfl] at h1
    rw [show (krB lam w (σ a)).1 = lam (σ a) - (((σ a : Fin ℓ) : ℕ) : ℤ) from rfl]
    omega
  obtain ⟨d, hd1, hd2, hd0⟩ := ivt_int (fun d => pos (krA mu a) (P a) d - pos (krA mu b) (P b) d)
    hstart hA hB (fun d _ _ => pos_diff_step _ _ _ _ d)
  have hd0' : pos (krA mu a) (P a) d - pos (krA mu b) (P b) d = 0 := hd0
  rw [nonInt_iff] at hNI
  apply hNI a b (ne_of_lt hab) d
  refine ⟨hd1, hd2, ?_, ?_, by omega⟩
  · rw [dg_krA] at hd1 ⊢
    omega
  · rw [dg_krB] at hd2 ⊢
    omega

/-! ### one row: stars and bars -/

def rowE (m M : ℤ) (f : ℤ → ℕ) : Finset ℤ := (Ioc m M).image fun c => c + (f c : ℤ) - 1

def RowMono (m M : ℤ) (f : ℤ → ℕ) : Prop := ∀ c ∈ Ioc m M, ∀ c' ∈ Ioc m M, c ≤ c' → f c ≤ f c'

theorem rowE_injOn {m M : ℤ} {f : ℤ → ℕ} (hf : RowMono m M f) :
    Set.InjOn (fun c => c + (f c : ℤ) - 1) (Ioc m M : Set ℤ) := by
  intro c hc c' hc' heq
  simp only at heq
  rcases lt_trichotomy c c' with h | h | h
  · have := hf c hc c' hc' h.le
    omega
  · exact h
  · have := hf c' hc' c hc h.le
    omega

theorem rowE_card {m M : ℤ} {f : ℤ → ℕ} (hf : RowMono m M f) :
    (rowE m M f).card = (Ioc m M).card :=
  card_image_of_injOn (rowE_injOn hf)

theorem rowE_filter_card {m M : ℤ} {f : ℤ → ℕ} (hf : RowMono m M f) (d : ℤ) :
    ((rowE m M f).filter (· < d)).card = ((Ioc m M).filter fun c => c + (f c : ℤ) ≤ d).card := by
  unfold rowE
  rw [filter_image]
  rw [card_image_of_injOn]
  · congr 1
    ext c
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  · intro c hc c' hc' heq
    exact rowE_injOn hf (mem_filter.1 hc).1 (mem_filter.1 hc').1 heq

theorem rowE_subset {m M : ℤ} {f : ℤ → ℕ} {w : ℕ} (hw : ∀ c ∈ Ioc m M, f c < w) :
    rowE m M f ⊆ Ico m (M + w - 1) := by
  intro x hx
  unfold rowE at hx
  rw [mem_image] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  have := hw c hc
  rw [mem_Ioc] at hc
  rw [mem_Ico]
  omega

theorem prefix_ge {m M : ℤ} {f : ℤ → ℕ} (hf : RowMono m M f) {c : ℤ} (hc : c ∈ Ioc m M) (d : ℤ) :
    c - m ≤ (((Ioc m M).filter fun c' => c' + (f c' : ℤ) ≤ d).card : ℤ) ↔ c + (f c : ℤ) ≤ d := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hsub : (Ioc m M).filter (fun c' => c' + (f c' : ℤ) ≤ d) ⊆ Ioc m (c - 1) := by
      intro c' hc'
      rw [mem_filter] at hc'
      rw [mem_Ioc]
      refine ⟨(mem_Ioc.1 hc'.1).1, ?_⟩
      by_contra hcc
      rw [not_le] at hcc
      have := hf c hc c' hc'.1 (by omega)
      omega
    have := card_le_card hsub
    rw [Int.card_Ioc] at this
    have h2 : ((c - 1 - m).toNat : ℤ) = c - 1 - m := Int.toNat_of_nonneg (by rw [mem_Ioc] at hc; omega)
    have h3 : ((((Ioc m M).filter fun c' => c' + (f c' : ℤ) ≤ d).card : ℕ) : ℤ) ≤
        ((c - 1 - m).toNat : ℤ) := by exact_mod_cast this
    omega
  · intro h
    have hsub : Ioc m c ⊆ (Ioc m M).filter (fun c' => c' + (f c' : ℤ) ≤ d) := by
      intro c' hc'
      rw [mem_Ioc] at hc'
      have hc'' : c' ∈ Ioc m M := by rw [mem_Ioc] at hc ⊢; omega
      rw [mem_filter]
      refine ⟨hc'', ?_⟩
      have := hf c' hc'' c hc hc'.2
      omega
    have := card_le_card hsub
    rw [Int.card_Ioc] at this
    have h2 : ((c - m).toNat : ℤ) = c - m := Int.toNat_of_nonneg (by rw [mem_Ioc] at hc; omega)
    have h3 : ((c - m).toNat : ℤ) ≤
        ((((Ioc m M).filter fun c' => c' + (f c' : ℤ) ≤ d).card : ℕ) : ℤ) := by exact_mod_cast this
    omega

def rowF (m U : ℤ) (E : Finset ℤ) (c : ℤ) : ℤ :=
  (((Ico m U).filter fun d => ((E.filter (· < d)).card : ℤ) < c - m).card : ℤ) + m - c

theorem downClosed_mem (X : Finset ℤ) (m U : ℤ) (hX : X ⊆ Ico m U)
    (hdown : ∀ d ∈ X, ∀ d', m ≤ d' → d' ≤ d → d' ∈ X) :
    ∀ d, m ≤ d → (d ∈ X ↔ d < m + X.card) := by
  rcases X.eq_empty_or_nonempty with hX0 | hXne
  · intro d hd
    rw [hX0]
    simp only [notMem_empty, card_empty, Nat.cast_zero, add_zero, false_iff, not_lt]
    exact hd
  · set x := X.max' hXne with hx
    have hxmem : x ∈ X := max'_mem _ _
    have hxm : m ≤ x := (mem_Ico.1 (hX hxmem)).1
    have hXeq : X = Icc m x := by
      ext d
      rw [mem_Icc]
      constructor
      · intro hd
        exact ⟨(mem_Ico.1 (hX hd)).1, le_max' X d hd⟩
      · rintro ⟨h1, h2⟩
        exact hdown x hxmem d h1 h2
    have hcard : (X.card : ℤ) = x + 1 - m := by
      rw [hXeq, Int.card_Icc]
      exact Int.toNat_of_nonneg (by omega)
    intro d hd
    constructor
    · intro hdX
      have := le_max' X d hdX
      rw [← hx] at this
      omega
    · intro hlt
      rw [hXeq, mem_Icc]
      omega

theorem rowF_rowE {m M : ℤ} {f : ℤ → ℕ} {w : ℕ} (hf : RowMono m M f) (hw : ∀ c ∈ Ioc m M, f c < w)
    {c : ℤ} (hc : c ∈ Ioc m M) : rowF m (M + w) (rowE m M f) c = f c := by
  unfold rowF
  have hfc := hw c hc
  have hc' := mem_Ioc.1 hc
  have key : (Ico m (M + w)).filter (fun d => (((rowE m M f).filter (· < d)).card : ℤ) < c - m) =
      Ico m (c + f c) := by
    ext d
    rw [mem_filter, mem_Ico, mem_Ico, rowE_filter_card hf]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      by_contra hcon
      rw [not_lt] at hcon
      have := (prefix_ge hf hc d).2 hcon
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, by omega⟩, ?_⟩
      by_contra hcon
      rw [not_lt] at hcon
      have := (prefix_ge hf hc d).1 hcon
      omega
  rw [key, Int.card_Ico, Int.toNat_of_nonneg (by omega)]
  ring

/-- the counting function of an east-step set. -/
theorem filter_lt_diff_le (E : Finset ℤ) {d d' : ℤ} (h : d ≤ d') :
    ((E.filter (· < d')).card : ℤ) - (E.filter (· < d)).card ≤ d' - d := by
  rw [card_filter_lt_split E h]
  have hsub : E.filter (fun x => d ≤ x ∧ x < d') ⊆ Ico d d' := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_Ico]
    exact hx.2
  have := card_le_card hsub
  rw [Int.card_Ico] at this
  have h2 : ((d' - d).toNat : ℤ) = d' - d := Int.toNat_of_nonneg (by omega)
  have h3 : ((E.filter (fun x => d ≤ x ∧ x < d')).card : ℤ) ≤ ((d' - d).toNat : ℤ) := by
    exact_mod_cast this
  omega

theorem filter_lt_mono (E : Finset ℤ) {d d' : ℤ} (h : d ≤ d') :
    ((E.filter (· < d)).card : ℤ) ≤ (E.filter (· < d')).card := by
  rw [card_filter_lt_split E h]
  omega

theorem filter_lt_succ (E : Finset ℤ) (d : ℤ) :
    ((E.filter (· < d + 1)).card : ℤ) = (E.filter (· < d)).card + if d ∈ E then 1 else 0 := by
  have := pos_succ (0, 0) E d
  unfold pos at this
  simp only at this
  omega

/-- the key facts about the `k`-th east step of a path. -/
theorem kth_step (m M : ℤ) (w : ℕ) (E : Finset ℤ) (hE : E ⊆ Ico m (M + w - 1))
    (hcard : (E.card : ℤ) = M - m) (k : ℤ) (hk1 : 1 ≤ k) (hk2 : k ≤ M - m) :
    let X := (Ico m (M + w)).filter fun d => ((E.filter (· < d)).card : ℤ) < k
    let D := m + (X.card : ℤ)
    D - 1 ∈ E ∧ ((E.filter (· < D - 1)).card : ℤ) = k - 1 ∧ ((E.filter (· < D)).card : ℤ) = k ∧
      m + k ≤ D ∧ D ≤ k + m + w - 1 := by
  intro X D
  have hF0 : ∀ d, d ≤ m → ((E.filter (· < d)).card : ℤ) = 0 := by
    intro d hd
    have : E.filter (· < d) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx
      have := (mem_Ico.1 (hE hx)).1
      omega
    rw [this]
    simp
  have hFtop : ((E.filter (· < M + w - 1)).card : ℤ) = M - m := by
    rw [← hcard]
    congr 2
    rw [filter_eq_self]
    intro x hx
    exact (mem_Ico.1 (hE hx)).2
  have hdown : ∀ d ∈ X, ∀ d', m ≤ d' → d' ≤ d → d' ∈ X := by
    intro d hd d' h1 h2
    rw [mem_filter, mem_Ico] at hd ⊢
    refine ⟨⟨h1, by omega⟩, ?_⟩
    have := filter_lt_mono E h2
    omega
  have hXsub : X ⊆ Ico m (M + w) := filter_subset _ _
  have hmem := downClosed_mem X m (M + w) hXsub hdown
  have hmX : m ∈ X := by
    rw [mem_filter, mem_Ico]
    refine ⟨⟨le_rfl, by omega⟩, ?_⟩
    rw [hF0 m le_rfl]
    omega
  have hD1 : m < D := (hmem m le_rfl).1 hmX
  have htopX : M + w - 1 ∉ X := by
    rw [mem_filter]
    rintro ⟨-, h⟩
    rw [hFtop] at h
    omega
  have hD2 : D ≤ M + w - 1 := by
    by_contra hc
    rw [not_le] at hc
    exact htopX ((hmem (M + w - 1) (by omega)).2 hc)
  have hDm1 : D - 1 ∈ X := (hmem (D - 1) (by omega)).2 (by omega)
  have hDnot : D ∉ X := fun h => by have := (hmem D (by omega)).1 h; omega
  rw [mem_filter, mem_Ico] at hDm1
  have hDF : ¬ (((E.filter (· < D)).card : ℤ) < k) := by
    intro h
    apply hDnot
    rw [mem_filter, mem_Ico]
    exact ⟨⟨by omega, by omega⟩, h⟩
  have hsucc := filter_lt_succ E (D - 1)
  rw [show D - 1 + 1 = D by ring] at hsucc
  have hin : D - 1 ∈ E := by
    by_contra hn
    rw [if_neg hn] at hsucc
    omega
  rw [if_pos hin] at hsucc
  have hFD : ((E.filter (· < D)).card : ℤ) = k := by omega
  refine ⟨hin, by omega, hFD, ?_, ?_⟩
  · have := filter_lt_diff_le E (show m ≤ D by omega)
    rw [hF0 m le_rfl] at this
    omega
  · have h1 := card_filter_lt_add_ge E (D - 1)
    have hsub : E.filter (fun x => D - 1 ≤ x) ⊆ Ico (D - 1) (M + w - 1) := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_Ico]
      exact ⟨hx.2, (mem_Ico.1 (hE hx.1)).2⟩
    have h2 := card_le_card hsub
    rw [Int.card_Ico] at h2
    have h3 : ((M + w - 1 - (D - 1)).toNat : ℤ) = M + w - 1 - (D - 1) :=
      Int.toNat_of_nonneg (by omega)
    have h4 : ((E.filter (fun x => D - 1 ≤ x)).card : ℤ) ≤ ((M + w - 1 - (D - 1)).toNat : ℤ) := by
      exact_mod_cast h2
    have h5 : ((E.filter (· < D - 1)).card : ℤ) + ((E.filter (fun x => D - 1 ≤ x)).card : ℤ) =
        (E.card : ℤ) := by exact_mod_cast h1
    omega

theorem rowF_eq (m M : ℤ) (w : ℕ) (E : Finset ℤ) (c : ℤ) :
    rowF m (M + w) E c = (m + (((Ico m (M + w)).filter fun d =>
      ((E.filter (· < d)).card : ℤ) < c - m).card : ℤ)) - c := by
  unfold rowF
  ring

theorem rowF_props (m M : ℤ) (w : ℕ) (E : Finset ℤ) (hE : E ⊆ Ico m (M + w - 1))
    (hcard : (E.card : ℤ) = M - m) :
    (∀ c ∈ Ioc m M, 0 ≤ rowF m (M + w) E c ∧ rowF m (M + w) E c < w) ∧
    (∀ c ∈ Ioc m M, ∀ c' ∈ Ioc m M, c ≤ c' → rowF m (M + w) E c ≤ rowF m (M + w) E c') ∧
    rowE m M (fun c => (rowF m (M + w) E c).toNat) = E := by
  have hb : ∀ c ∈ Ioc m M, 0 ≤ rowF m (M + w) E c ∧ rowF m (M + w) E c < w := by
    intro c hc
    rw [mem_Ioc] at hc
    obtain ⟨-, -, -, h4, h5⟩ := kth_step m M w E hE hcard (c - m) (by omega) (by omega)
    rw [rowF_eq]
    constructor <;> omega
  have hmono : ∀ c ∈ Ioc m M, ∀ c' ∈ Ioc m M, c ≤ c' →
      rowF m (M + w) E c ≤ rowF m (M + w) E c' := by
    intro c hc c' hc' hcc
    rw [mem_Ioc] at hc hc'
    obtain ⟨-, a2, a3, -, -⟩ := kth_step m M w E hE hcard (c - m) (by omega) (by omega)
    obtain ⟨-, b2, b3, -, -⟩ := kth_step m M w E hE hcard (c' - m) (by omega) (by omega)
    rw [rowF_eq, rowF_eq]
    set D := m + ((((Ico m (M + w)).filter fun d =>
      ((E.filter (· < d)).card : ℤ) < c - m)).card : ℤ) with hD
    set D' := m + ((((Ico m (M + w)).filter fun d =>
      ((E.filter (· < d)).card : ℤ) < c' - m)).card : ℤ) with hD'
    rcases eq_or_lt_of_le hcc with hcc' | hcc'
    · subst hcc'
      exact le_rfl
    · have hDD : D < D' := by
        by_contra hcon
        rw [not_lt] at hcon
        have := filter_lt_mono E (show D' - 1 ≤ D - 1 by omega)
        omega
      have := filter_lt_diff_le E (show D ≤ D' - 1 by omega)
      omega
  refine ⟨hb, hmono, ?_⟩
  have hf : RowMono m M (fun c => (rowF m (M + w) E c).toNat) := by
    intro c hc c' hc' hcc
    have h1 := hmono c hc c' hc' hcc
    have h2 := (hb c hc).1
    exact Int.toNat_le_toNat h1
  apply eq_of_subset_of_card_le
  · intro x hx
    unfold rowE at hx
    rw [mem_image] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    have hc' := mem_Ioc.1 hc
    obtain ⟨a1, -, -, -, -⟩ := kth_step m M w E hE hcard (c - m) (by omega) (by omega)
    have h2 := (hb c hc).1
    rw [Int.toNat_of_nonneg h2, rowF_eq]
    convert a1 using 1
    ring
  · rw [rowE_card hf, Int.card_Ioc]
    have : ((M - m).toNat : ℤ) = M - m := Int.toNat_of_nonneg (by
      have := E.card.cast_nonneg (α := ℤ)
      omega)
    omega

/-! ### the bijection between plane partitions and non-intersecting families -/

section Bij

variable {ℓ : ℕ} {lam mu : ℕ → ℤ}

def famOf (a0 : ℤ) (lam mu : ℕ → ℤ) (g : Pt → ℕ) : Fin ℓ → Finset ℤ :=
  fun i => rowE (mu i) (lam i) (fun c => g (a0 + i, c))

def extP (P : Fin ℓ → Finset ℤ) (r : ℕ) : Finset ℤ := if h : r < ℓ then P ⟨r, h⟩ else ∅

def ppOf (a0 : ℤ) (ℓ : ℕ) (lam mu : ℕ → ℤ) (w : ℕ) (P : Fin ℓ → Finset ℤ) : Pt → ℕ :=
  fun p => if p ∈ skewCells a0 ℓ lam mu then
    (rowF (mu (p.1 - a0).toNat) (lam (p.1 - a0).toNat + w) (extP P (p.1 - a0).toNat) p.2).toNat
  else 0

theorem ppOf_apply (a0 : ℤ) (w : ℕ) (P : Fin ℓ → Finset ℤ) (i : Fin ℓ) (c : ℤ)
    (hc : c ∈ Ioc (mu i) (lam i)) :
    ppOf a0 ℓ lam mu w P (a0 + i, c) = (rowF (mu i) (lam i + w) (P i) c).toNat := by
  unfold ppOf
  have hmem : (a0 + (i : ℕ), c) ∈ skewCells a0 ℓ lam mu := by
    rw [mk_mem_skewCells, mem_Ioc] at *
    exact ⟨i.2, hc.1, hc.2⟩
  rw [if_pos hmem]
  have hr : ((a0 + ((i : ℕ) : ℤ)) - a0).toNat = (i : ℕ) := by omega
  simp only [hr]
  unfold extP
  rw [dif_pos i.2]

theorem rowMono_of_mono {a0 : ℤ} {g : Pt → ℕ} (hg : IsMono (skewCells a0 ℓ lam mu) g) (i : ℕ)
    (hi : i < ℓ) : RowMono (mu i) (lam i) (fun c => g (a0 + i, c)) := by
  intro c hc c' hc' hcc
  apply hg
  · rw [mk_mem_skewCells, mem_Ioc] at *
    exact ⟨hi, hc.1, hc.2⟩
  · rw [mk_mem_skewCells, mem_Ioc] at *
    exact ⟨hi, hc'.1, hc'.2⟩
  · rw [Prod.le_def]
    exact ⟨le_rfl, hcc⟩

theorem pos_famOf {a0 : ℤ} {g : Pt → ℕ} (hg : IsMono (skewCells a0 ℓ lam mu) g) (i : Fin ℓ) (d : ℤ) :
    pos (krA mu i) (famOf (ℓ := ℓ) a0 lam mu g i) d =
      mu i - i + (((Ioc (mu i) (lam i)).filter fun c => c + (g (a0 + i, c) : ℤ) ≤ d).card : ℤ) := by
  unfold pos famOf krA
  rw [rowE_filter_card (rowMono_of_mono hg i i.2)]

theorem famOf_mem {a0 : ℤ} (h : SkewOK ℓ lam mu) {w : ℕ} (hw : 1 ≤ w) {g : Pt → ℕ}
    (hg : g ∈ monoSet (skewCells a0 ℓ lam mu) w) :
    famOf (ℓ := ℓ) a0 lam mu g ∈
      (famSet (krA mu) (krB lam w) 1).filter (NonInt (krA mu) (krB lam w) 1) := by
  rw [mem_monoSet] at hg
  obtain ⟨g0, glt, gm⟩ := hg
  rw [mem_filter]
  constructor
  · unfold famSet
    rw [Fintype.mem_piFinset]
    intro i
    rw [Equiv.Perm.one_apply, mem_pathSet]
    have hle := h.le i i.2
    have hrm := rowMono_of_mono gm i i.2
    have hwr : ∀ c ∈ Ioc (mu i) (lam i), g (a0 + i, c) < w := by
      intro c hc
      apply glt
      rw [mk_mem_skewCells, mem_Ioc] at *
      exact ⟨i.2, hc.1, hc.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [krA, krB]
      omega
    · simp only [krA, krB]
      omega
    · rw [dg_krA, dg_krB]
      exact rowE_subset hwr
    · unfold famOf
      rw [rowE_card hrm, Int.card_Ioc, Int.toNat_of_nonneg (by omega)]
      simp only [krA, krB]
      ring
  · rw [nonInt_iff]
    have key : ∀ i j : Fin ℓ, i < j → ∀ d,
        pos (krA mu j) (famOf a0 lam mu g j) d < pos (krA mu i) (famOf a0 lam mu g i) d := by
      intro i j hij d
      have hij' : (i : ℕ) < j := hij
      rw [pos_famOf gm, pos_famOf gm]
      have hsub : (Ioc (mu j) (lam j)).filter (fun c => c + (g (a0 + j, c) : ℤ) ≤ d) ⊆
          Ioc (mu j) (mu i) ∪ (Ioc (mu i) (lam i)).filter (fun c => c + (g (a0 + i, c) : ℤ) ≤ d) := by
        intro c hc
        rw [mem_filter, mem_Ioc] at hc
        rw [mem_union, mem_Ioc, mem_filter, mem_Ioc]
        by_cases hcm : c ≤ mu i
        · exact Or.inl ⟨hc.1.1, hcm⟩
        · rw [not_le] at hcm
          have hlj := h.lam_anti i j hij'.le j.2
          right
          refine ⟨⟨hcm, by omega⟩, ?_⟩
          have : g (a0 + i, c) ≤ g (a0 + j, c) := by
            apply gm
            · rw [mk_mem_skewCells]
              exact ⟨i.2, hcm, by omega⟩
            · rw [mk_mem_skewCells]
              exact ⟨j.2, hc.1.1, hc.1.2⟩
            · rw [Prod.le_def]
              exact ⟨by push_cast; omega, le_rfl⟩
          omega
      have h1 := card_le_card hsub
      have h2 := card_union_le (Ioc (mu j) (mu i))
        ((Ioc (mu i) (lam i)).filter (fun c => c + (g (a0 + i, c) : ℤ) ≤ d))
      rw [Int.card_Ioc] at h2
      have hmu := h.mu_anti i j hij'.le j.2
      have h3 : ((mu i - mu j).toNat : ℤ) = mu i - mu j := Int.toNat_of_nonneg (by omega)
      have h4 : (((Ioc (mu j) (lam j)).filter (fun c => c + (g (a0 + j, c) : ℤ) ≤ d)).card : ℤ) ≤
          ((mu i - mu j).toNat : ℤ) +
            (((Ioc (mu i) (lam i)).filter (fun c => c + (g (a0 + i, c) : ℤ) ≤ d)).card : ℤ) := by
        exact_mod_cast h1.trans h2
      omega
    intro i j hij d hm
    have := hm.2.2.2.2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := key i j hlt d
      omega
    · have := key j i hlt d
      omega

theorem ppOf_famOf {a0 : ℤ} {w : ℕ} {g : Pt → ℕ} (hg : g ∈ monoSet (skewCells a0 ℓ lam mu) w) :
    ppOf a0 ℓ lam mu w (famOf a0 lam mu g) = g := by
  rw [mem_monoSet] at hg
  obtain ⟨g0, glt, gm⟩ := hg
  funext p
  by_cases hp : p ∈ skewCells a0 ℓ lam mu
  · obtain ⟨i, hi, h1, h2, h3⟩ := mem_skewCells.1 hp
    have hpe : p = (a0 + ((⟨i, hi⟩ : Fin ℓ) : ℕ), p.2) := by
      ext
      · exact h1
      · rfl
    rw [hpe, ppOf_apply a0 w _ ⟨i, hi⟩ p.2 (mem_Ioc.2 ⟨h2, h3⟩)]
    unfold famOf
    have hwr : ∀ c ∈ Ioc (mu i) (lam i), g (a0 + i, c) < w := by
      intro c hc
      apply glt
      rw [mk_mem_skewCells, mem_Ioc] at *
      exact ⟨hi, hc.1, hc.2⟩
    rw [rowF_rowE (rowMono_of_mono gm i hi) hwr (mem_Ioc.2 ⟨h2, h3⟩)]
    simp
  · unfold ppOf
    rw [if_neg hp, g0 p hp]

theorem famOf_ppOf {a0 : ℤ} (_h : SkewOK ℓ lam mu) {w : ℕ} {P : Fin ℓ → Finset ℤ}
    (hP : P ∈ famSet (krA mu) (krB lam w) 1) :
    famOf a0 lam mu (ppOf a0 ℓ lam mu w P) = P := by
  funext i
  unfold famSet at hP
  rw [Fintype.mem_piFinset] at hP
  have hPi := hP i
  rw [Equiv.Perm.one_apply, mem_pathSet, dg_krA, dg_krB] at hPi
  obtain ⟨-, -, hs, hc⟩ := hPi
  simp only [krA, krB] at hc
  have hc' : ((P i).card : ℤ) = lam i - mu i := by omega
  obtain ⟨-, -, h3⟩ := rowF_props (mu i) (lam i) w (P i) hs hc'
  unfold famOf
  rw [← h3]
  unfold rowE
  refine image_congr fun c hc => ?_
  simp only
  rw [ppOf_apply a0 w P i c hc]

theorem ppOf_mem {a0 : ℤ} (h : SkewOK ℓ lam mu) {w : ℕ} (_hw : 1 ≤ w) {P : Fin ℓ → Finset ℤ}
    (hP : P ∈ (famSet (krA mu) (krB lam w) 1).filter (NonInt (krA mu) (krB lam w) 1)) :
    ppOf a0 ℓ lam mu w P ∈ monoSet (skewCells a0 ℓ lam mu) w := by
  rw [mem_filter] at hP
  obtain ⟨hfam, hNI⟩ := hP
  have hfam' := hfam
  unfold famSet at hfam'
  rw [Fintype.mem_piFinset] at hfam'
  have hrow : ∀ i : Fin ℓ, (P i) ⊆ Ico (mu i) (lam i + w - 1) ∧ ((P i).card : ℤ) = lam i - mu i := by
    intro i
    have hPi := hfam' i
    rw [Equiv.Perm.one_apply, mem_pathSet, dg_krA, dg_krB] at hPi
    obtain ⟨-, -, hs, hc⟩ := hPi
    simp only [krA, krB] at hc
    exact ⟨hs, by omega⟩
  set g := ppOf a0 ℓ lam mu w P with hgdef
  -- values and row monotonicity
  have hval : ∀ i : Fin ℓ, ∀ c ∈ Ioc (mu i) (lam i), g (a0 + i, c) < w := by
    intro i c hc
    rw [hgdef, ppOf_apply a0 w P i c hc]
    obtain ⟨h1, -, -⟩ := rowF_props (mu i) (lam i) w (P i) (hrow i).1 (hrow i).2
    have := h1 c hc
    omega
  have hrowm : ∀ i : Fin ℓ, RowMono (mu i) (lam i) (fun c => g (a0 + i, c)) := by
    intro i c hc c' hc' hcc
    simp only
    rw [hgdef, ppOf_apply a0 w P i c hc, ppOf_apply a0 w P i c' hc']
    obtain ⟨-, h2, -⟩ := rowF_props (mu i) (lam i) w (P i) (hrow i).1 (hrow i).2
    exact Int.toNat_le_toNat (h2 c hc c' hc' hcc)
  have hPeq : ∀ i : Fin ℓ, rowE (mu i) (lam i) (fun c => g (a0 + i, c)) = P i := by
    intro i
    have := famOf_ppOf (a0 := a0) h hfam
    exact congrFun this i
  have hposP : ∀ (i : Fin ℓ) (d : ℤ), pos (krA mu i) (P i) d =
      mu i - i + (((Ioc (mu i) (lam i)).filter fun c => c + (g (a0 + i, c) : ℤ) ≤ d).card : ℤ) := by
    intro i d
    rw [← hPeq i]
    unfold pos krA
    rw [rowE_filter_card (hrowm i)]
  -- adjacent column monotonicity
  have hcol : ∀ (I J : Fin ℓ), (J : ℕ) = I + 1 → ∀ c : ℤ, mu I < c → c ≤ lam J →
      g (a0 + I, c) ≤ g (a0 + J, c) := by
    intro I J hJI c hc1 hc2
    by_contra hcon
    rw [not_le] at hcon
    have hlamJ := h.lam_anti I J (by omega) J.2
    have hmuJ := h.mu_anti I J (by omega) J.2
    have hcI : c ∈ Ioc (mu I) (lam I) := by rw [mem_Ioc]; exact ⟨hc1, by omega⟩
    have hcJ : c ∈ Ioc (mu J) (lam J) := by rw [mem_Ioc]; exact ⟨by omega, hc2⟩
    have hgJ := hval J c hcJ
    set dstar := c + (g (a0 + J, c) : ℤ) with hdstar
    have hNJ := (prefix_ge (hrowm J) hcJ dstar).2 le_rfl
    have hNI' : ¬ (c - mu I ≤ (((Ioc (mu I) (lam I)).filter fun c' =>
        c' + (g (a0 + I, c') : ℤ) ≤ dstar).card : ℤ)) := by
      intro hcon2
      have := (prefix_ge (hrowm I) hcI dstar).1 hcon2
      omega
    have hend : pos (krA mu I) (P I) dstar - pos (krA mu J) (P J) dstar ≤ 0 := by
      rw [hposP, hposP]
      omega
    have hstartI : pos (krA mu I) (P I) (mu I) = mu I - I := by
      rw [pos_start (hfam' I) (d := mu I) (by rw [dg_krA])]
      rfl
    have hstartJ : pos (krA mu J) (P J) (mu I) ≤ mu I - J := by
      have := pos_le_y (hfam' J) (d := mu I) (by rw [dg_krA]; exact hmuJ)
      rw [show (krA mu J).2 = ((J : ℕ) : ℤ) from rfl] at this
      exact this
    have hA : 0 ≤ pos (krA mu I) (P I) (mu I) - pos (krA mu J) (P J) (mu I) := by omega
    obtain ⟨d, hd1, hd2, hd0⟩ := ivt_int (fun d => pos (krA mu I) (P I) d - pos (krA mu J) (P J) d)
      (show mu I ≤ dstar by omega) hA hend (fun d _ _ => pos_diff_step _ _ _ _ d)
    have hd0' : pos (krA mu I) (P I) d - pos (krA mu J) (P J) d = 0 := hd0
    rw [nonInt_iff] at hNI
    apply hNI I J (fun hh => by rw [hh] at hJI; omega) d
    refine ⟨?_, ?_, ?_, ?_, by omega⟩
    · rw [dg_krA]; exact hd1
    · rw [Equiv.Perm.one_apply, dg_krB]; omega
    · rw [dg_krA]; omega
    · rw [Equiv.Perm.one_apply, dg_krB]; omega
  rw [mem_monoSet]
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
  · rw [hgdef]
    unfold ppOf
    rw [if_neg hp]
  · obtain ⟨i, hi, h1, h2, h3⟩ := mem_skewCells.1 hp
    have hpe : p = (a0 + ((⟨i, hi⟩ : Fin ℓ) : ℕ), p.2) := by
      ext
      · exact h1
      · rfl
    rw [hpe]
    exact hval ⟨i, hi⟩ p.2 (mem_Ioc.2 ⟨h2, h3⟩)
  · intro p hp q hq hpq
    obtain ⟨i, hi, h1, h2, h3⟩ := mem_skewCells.1 hp
    obtain ⟨j, hj, h1', h2', h3'⟩ := mem_skewCells.1 hq
    rw [Prod.le_def] at hpq
    have hij : i ≤ j := by omega
    have hpe : p = (a0 + i, p.2) := by
      ext
      · exact h1
      · rfl
    have hqe : q = (a0 + j, q.2) := by
      ext
      · exact h1'
      · rfl
    rw [hpe, hqe]
    -- go down the column then along the row
    have hcolchain : ∀ t, i + t ≤ j → g (a0 + i, p.2) ≤ g (a0 + (i + t : ℕ), p.2) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        refine (ih (by omega)).trans ?_
        have := hcol ⟨i + t, by omega⟩ ⟨i + (t + 1), by omega⟩ rfl p.2 ?_ ?_
        · exact this
        · have := h.mu_anti i (i + t) (by omega) (by omega)
          show mu (i + t) < p.2
          omega
        · have := h.lam_anti (i + (t + 1)) j (by omega) hj
          show p.2 ≤ lam (i + (t + 1))
          omega
    have hstep1 := hcolchain (j - i) (by omega)
    rw [show i + (j - i) = j by omega] at hstep1
    refine hstep1.trans ?_
    have hmj := h.mu_anti i j hij hj
    exact hrowm ⟨j, hj⟩ p.2 (mem_Ioc.2 ⟨by simp; omega, by simp; omega⟩) q.2
      (mem_Ioc.2 ⟨h2', h3'⟩) hpq.2

theorem cnt_skew_eq (h : SkewOK ℓ lam mu) (a0 : ℤ) (w : ℕ) (hw : 1 ≤ w) :
    cnt (skewCells a0 ℓ lam mu) w =
      ((famSet (krA (ℓ := ℓ) mu) (krB lam w) 1).filter (NonInt (krA mu) (krB lam w) 1)).card := by
  unfold cnt
  refine card_nbij' (famOf a0 lam mu) (ppOf a0 ℓ lam mu w) ?_ ?_ ?_ ?_
  · intro g hg
    exact famOf_mem h hw hg
  · intro P hP
    exact ppOf_mem h hw hP
  · intro g hg
    exact ppOf_famOf hg
  · intro P hP
    exact famOf_ppOf h (mem_filter.1 hP).1

theorem kreweras (h : SkewOK ℓ lam mu) (a0 : ℤ) (w : ℕ) (hw : 1 ≤ w) :
    (cnt (skewCells a0 ℓ lam mu) w : ℤ) =
      (Matrix.of fun i j : Fin ℓ => ((pathSet (krA mu j) (krB lam w i)).card : ℤ)).det := by
  rw [lgv, sum_eq_single 1]
  · rw [Equiv.Perm.sign_one, cnt_skew_eq h a0 w hw]
    simp
  · intro σ _ hσ
    rw [nonInt_eq_empty h w σ hσ]
    simp
  · intro h1
    exact absurd (mem_univ _) h1

end Bij

end OMA317210

end


open Finset Polynomial

noncomputable section

namespace OMA317210

structure ConnSkew (ℓ : ℕ) (lam mu : ℕ → ℤ) : Prop where
  ok : SkewOK ℓ lam mu
  pos : 0 < ℓ
  row : ∀ i, i < ℓ → mu i < lam i
  conn : ∀ i, i + 1 < ℓ → mu i < lam (i + 1)

/-- polynomial entries of the Kreweras matrix. -/
def kPoly (lam mu : ℕ → ℤ) (i j : ℕ) : ℚ[X] :=
  if lam i - mu j - i + j < 0 then 0
  else (((lam i - mu j - i + j).toNat.factorial : ℚ)⁻¹) •
    ∏ t ∈ range (lam i - mu j - i + j).toNat, (X + C (((lam i - mu j - 1 : ℤ) : ℚ) - t))

theorem prod_range_sub_cast (n m : ℕ) : ∏ t ∈ range m, ((n : ℚ) - t) = (n.descFactorial m : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt m n with h | h
    · push_cast [Nat.cast_sub h]
      ring
    · have : n.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.2 h
      rw [this]
      simp

theorem lam_sub_mu_pos {ℓ : ℕ} {lam mu : ℕ → ℤ} (hS : ConnSkew ℓ lam mu) {i j : ℕ} (_hi : i < ℓ)
    (hj : j < ℓ) (hm : 0 ≤ lam i - mu j - i + j) : 1 ≤ lam i - mu j := by
  rcases le_or_gt i j with h | h
  · have := hS.ok.lam_anti i j h hj
    have := hS.row j hj
    omega
  · omega

theorem kPoly_eval {ℓ : ℕ} {lam mu : ℕ → ℤ} (hS : ConnSkew ℓ lam mu) {w : ℕ} (hw : 1 ≤ w)
    (i j : Fin ℓ) :
    (kPoly lam mu i j).eval (w : ℚ) = ((pathSet (krA mu j) (krB lam w i)).card : ℚ) := by
  unfold kPoly
  split_ifs with hm
  · rw [eval_zero]
    unfold pathSet
    rw [if_neg]
    · simp
    · simp only [krA, krB]
      omega
  · rw [not_lt] at hm
    have hpos := lam_sub_mu_pos hS i.2 j.2 hm
    have htop' : (((lam i - mu j + w - 1).toNat : ℕ) : ℤ) = lam i - mu j + w - 1 :=
      Int.toNat_of_nonneg (by omega)
    have hm' : (((lam i - mu j - i + j).toNat : ℕ) : ℤ) = lam i - mu j - i + j :=
      Int.toNat_of_nonneg hm
    rw [eval_smul, eval_prod]
    have hprod : ∏ t ∈ range (lam i - mu j - i + j).toNat,
        eval (w : ℚ) (X + C (((lam i - mu j - 1 : ℤ) : ℚ) - t)) =
        ∏ t ∈ range (lam i - mu j - i + j).toNat, (((lam i - mu j + w - 1).toNat : ℚ) - t) := by
      refine prod_congr rfl fun t _ => ?_
      simp only [eval_add, eval_X, eval_C]
      have : (((lam i - mu j + w - 1).toNat : ℕ) : ℚ) = ((lam i - mu j + w - 1 : ℤ) : ℚ) := by
        exact_mod_cast htop'
      rw [this]
      push_cast
      ring
    rw [hprod, prod_range_sub_cast, Nat.descFactorial_eq_factorial_mul_choose, smul_eq_mul]
    have hfac : (((lam i - mu j - i + j).toNat.factorial : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    unfold pathSet
    have hdg : dg (krB lam w i) - dg (krA mu j) = lam i - mu j + w - 1 := by
      rw [dg_krA, dg_krB]
      ring
    have hx : (krB lam w i).1 - (krA mu j).1 = lam i - mu j - i + j := by
      simp only [krA, krB]
      ring
    split_ifs with hc
    · rw [card_powersetCard, Int.card_Ico, hdg, hx]
    · simp only [card_empty, Nat.cast_zero]
      rw [Nat.choose_eq_zero_of_lt]
      · simp
      · simp only [krA, krB, not_and_or, not_le] at hc
        rcases hc with hc | hc
        · omega
        · omega

theorem ordPoly_skew {ℓ : ℕ} {lam mu : ℕ → ℤ} (hS : ConnSkew ℓ lam mu) (a0 : ℤ) :
    ordPoly (skewCells a0 ℓ lam mu) = (Matrix.of fun i j : Fin ℓ => kPoly lam mu i j).det := by
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := Set.range (fun t : ℕ => ((t + 1 : ℕ) : ℚ)))
  · rintro _ ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [ordPoly_eval]
    have hk := kreweras hS.ok a0 (t + 1) (by omega)
    have hk' : ((cnt (skewCells a0 ℓ lam mu) (t + 1) : ℤ) : ℚ) =
        ((Matrix.of fun i j : Fin ℓ => ((pathSet (krA mu j) (krB lam (t + 1) i)).card : ℤ)).det : ℚ) := by
      rw [hk]
    rw [Int.cast_det] at hk'
    push_cast at hk'
    rw [hk']
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom]
    rw [kPoly_eval hS (w := t + 1) (by omega) i j]
    push_cast
    rfl
  · exact Set.infinite_range_of_injective (fun a b h => by simpa using h)

/-! ### the linear coefficient -/

theorem X_dvd_kPoly {ℓ : ℕ} {lam mu : ℕ → ℤ} (hS : ConnSkew ℓ lam mu) {i j : ℕ} (hi : i < ℓ)
    (hj : j < ℓ) (hij : i ≤ j) : X ∣ kPoly lam mu i j := by
  have hmu := hS.ok.mu_anti i j hij hj
  have hrow := hS.row i hi
  unfold kPoly
  rw [if_neg (by omega), Polynomial.smul_eq_C_mul]
  apply Dvd.dvd.mul_left
  have hmem : (lam i - mu j - 1).toNat ∈ range (lam i - mu j - i + j).toNat := by
    rw [mem_range]
    omega
  rw [← mul_prod_erase _ _ hmem]
  apply Dvd.dvd.mul_right
  have : (((lam i - mu j - 1 : ℤ) : ℚ) - (((lam i - mu j - 1).toNat : ℕ) : ℚ)) = 0 := by
    have h1 : (((lam i - mu j - 1).toNat : ℕ) : ℤ) = lam i - mu j - 1 := Int.toNat_of_nonneg (by omega)
    have h2 : (((lam i - mu j - 1).toNat : ℕ) : ℚ) = ((lam i - mu j - 1 : ℤ) : ℚ) := by
      exact_mod_cast h1
    rw [h2, sub_self]
  rw [this, C_0, add_zero]

theorem kPoly_succ_eval_zero {ℓ : ℕ} {lam mu : ℕ → ℤ} (hS : ConnSkew ℓ lam mu) {i : ℕ}
    (hi : i + 1 < ℓ) : (kPoly lam mu (i + 1) i).eval 0 = 1 := by
  have hc := hS.conn i hi
  unfold kPoly
  have hm : ¬ (lam (i + 1) - mu i - ((i + 1 : ℕ) : ℤ) + (i : ℤ) < 0) := by push_cast; omega
  rw [if_neg hm, eval_smul, eval_prod]
  have hmeq : (lam (i + 1) - mu i - ((i + 1 : ℕ) : ℤ) + (i : ℤ)).toNat = (lam (i + 1) - mu i - 1).toNat := by
    congr 1
    push_cast
    ring
  rw [hmeq]
  have hprod : ∏ t ∈ range (lam (i + 1) - mu i - 1).toNat,
      eval (0 : ℚ) (X + C (((lam (i + 1) - mu i - 1 : ℤ) : ℚ) - t)) =
      ∏ t ∈ range (lam (i + 1) - mu i - 1).toNat, (((lam (i + 1) - mu i - 1).toNat : ℚ) - t) := by
    refine prod_congr rfl fun t _ => ?_
    simp only [eval_add, eval_X, eval_C, zero_add]
    have h1 : (((lam (i + 1) - mu i - 1).toNat : ℕ) : ℤ) = lam (i + 1) - mu i - 1 :=
      Int.toNat_of_nonneg (by omega)
    have h2 : (((lam (i + 1) - mu i - 1).toNat : ℕ) : ℚ) = ((lam (i + 1) - mu i - 1 : ℤ) : ℚ) := by
      exact_mod_cast h1
    rw [h2]
  rw [hprod, prod_range_sub_cast, Nat.descFactorial_self, smul_eq_mul]
  have hfac : (((lam (i + 1) - mu i - 1).toNat.factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  exact inv_mul_cancel₀ hfac

theorem prod_neg_eq {s : Finset ℕ} (f : ℕ → ℚ) :
    ∏ t ∈ s, (-f t) = (-1) ^ s.card * ∏ t ∈ s, f t := by
  rw [← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  ring

/-- the corner entry factors as `X` times a polynomial whose constant term has sign `(-1)^n`. -/
theorem kPoly_corner {n : ℕ} {lam mu : ℕ → ℤ} (hS : ConnSkew (n + 1) lam mu) :
    ∃ R : ℚ[X], kPoly lam mu 0 n = X * R ∧ 0 < (-1) ^ n * R.eval 0 := by
  have hlam := hS.ok.lam_anti 0 n (Nat.zero_le _) (by omega)
  have hrow := hS.row n (by omega)
  set t0 := (lam 0 - mu n - 1).toNat with ht0
  set m := (lam 0 - mu n - ((0 : ℕ) : ℤ) + (n : ℤ)).toNat with hmdef
  have ht0' : (t0 : ℤ) = lam 0 - mu n - 1 := Int.toNat_of_nonneg (by omega)
  have hm' : (m : ℤ) = lam 0 - mu n + n := by
    rw [hmdef, Int.toNat_of_nonneg (by push_cast; omega)]
    push_cast
    ring
  have hmt : m = t0 + 1 + n := by omega
  have hmem : t0 ∈ range m := by rw [mem_range]; omega
  refine ⟨((m.factorial : ℚ)⁻¹) • ∏ t ∈ (range m).erase t0, (X + C (((lam 0 - mu n - 1 : ℤ) : ℚ) - t)), ?_, ?_⟩
  · unfold kPoly
    rw [if_neg (by push_cast; omega)]
    rw [← hmdef, ← mul_prod_erase _ _ hmem]
    have : (((lam 0 - mu n - 1 : ℤ) : ℚ) - (t0 : ℚ)) = 0 := by
      have h2 : ((t0 : ℕ) : ℚ) = ((lam 0 - mu n - 1 : ℤ) : ℚ) := by exact_mod_cast ht0'
      rw [h2, sub_self]
    rw [this, C_0, add_zero, mul_smul_comm]
  · rw [eval_smul, eval_prod, smul_eq_mul]
    have hq : ∀ t, eval (0 : ℚ) (X + C (((lam 0 - mu n - 1 : ℤ) : ℚ) - t)) = (t0 : ℚ) - t := by
      intro t
      simp only [eval_add, eval_X, eval_C, zero_add]
      have h2 : ((t0 : ℕ) : ℚ) = ((lam 0 - mu n - 1 : ℤ) : ℚ) := by exact_mod_cast ht0'
      rw [h2]
    simp_rw [hq]
    have hsplit : (range m).erase t0 = range t0 ∪ Ioo t0 m := by
      ext t
      simp only [mem_erase, mem_range, mem_union, mem_Ioo]
      omega
    have hdisj : Disjoint (range t0) (Ioo t0 m) := by
      rw [disjoint_left]
      intro t h1 h2
      rw [mem_range] at h1
      rw [mem_Ioo] at h2
      omega
    rw [hsplit, prod_union hdisj]
    have hneg : ∏ t ∈ Ioo t0 m, ((t0 : ℚ) - t) = (-1) ^ n * ∏ t ∈ Ioo t0 m, ((t : ℚ) - t0) := by
      have : ∏ t ∈ Ioo t0 m, ((t0 : ℚ) - t) = ∏ t ∈ Ioo t0 m, (-((t : ℚ) - t0)) := by
        refine prod_congr rfl fun t _ => ?_
        ring
      rw [this, prod_neg_eq, Nat.card_Ioo, show m - t0 - 1 = n by omega]
    rw [hneg]
    have hp1 : 0 < ∏ t ∈ range t0, ((t0 : ℚ) - t) := prod_pos fun t ht => by
      rw [mem_range] at ht
      have : (t : ℚ) < t0 := by exact_mod_cast ht
      linarith
    have hp2 : 0 < ∏ t ∈ Ioo t0 m, ((t : ℚ) - t0) := prod_pos fun t ht => by
      rw [mem_Ioo] at ht
      have : (t0 : ℚ) < t := by exact_mod_cast ht.1
      linarith
    have hf : 0 < ((m.factorial : ℚ)⁻¹) := by positivity
    have hsq : ((-1 : ℚ) ^ n) * ((-1) ^ n) = 1 := by rw [← mul_pow]; norm_num
    have heq : (-1 : ℚ) ^ n * ((m.factorial : ℚ)⁻¹ * ((∏ t ∈ range t0, ((t0 : ℚ) - t)) *
        ((-1) ^ n * ∏ t ∈ Ioo t0 m, ((t : ℚ) - t0)))) =
        (m.factorial : ℚ)⁻¹ * ((∏ t ∈ range t0, ((t0 : ℚ) - t)) * ∏ t ∈ Ioo t0 m, ((t : ℚ) - t0)) *
          (((-1 : ℚ) ^ n) * ((-1) ^ n)) := by ring
    rw [heq, hsq, mul_one]
    exact mul_pos hf (mul_pos hp1 hp2)

theorem exists_le_of_ne_finRotate {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : σ ≠ finRotate (n + 1)) : ∃ i : Fin (n + 1), i ≠ Fin.last n ∧ (σ i : ℕ) ≤ i := by
  by_contra hcon
  push Not at hcon
  apply hσ
  have hsum : ∑ i : Fin (n + 1), ((σ i : ℕ) : ℤ) = ∑ i : Fin (n + 1), ((i : ℕ) : ℤ) :=
    Equiv.sum_comp σ (fun i => ((i : ℕ) : ℤ))
  have h2 : ∑ i : Fin (n + 1), (if i = Fin.last n then (0 : ℤ) else ((i : ℕ) : ℤ) + 1) =
      ∑ i : Fin (n + 1), ((i : ℕ) : ℤ) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => ((i : ℕ) : ℤ))]
    simp only [Fin.castSucc_ne_last, if_false, if_true, Fin.val_castSucc, Fin.val_last, add_zero]
    rw [sum_add_distrib]
    simp
  have key : ∑ i : Fin (n + 1), (((σ i : ℕ) : ℤ) -
      (if i = Fin.last n then (0 : ℤ) else ((i : ℕ) : ℤ) + 1)) = 0 := by
    rw [sum_sub_distrib, hsum, h2, sub_self]
  have hnn : ∀ i ∈ (univ : Finset (Fin (n + 1))), 0 ≤ ((σ i : ℕ) : ℤ) -
      (if i = Fin.last n then (0 : ℤ) else ((i : ℕ) : ℤ) + 1) := by
    intro i _
    split_ifs with h
    · simp
    · have := hcon i h
      omega
  have hz := (sum_eq_zero_iff_of_nonneg hnn).1 key
  ext i
  have := hz i (mem_univ _)
  rw [coe_finRotate]
  split_ifs at this ⊢ with h <;> omega

theorem det_kPoly_coeff_one_pos {ℓ : ℕ} {lam mu : ℕ → ℤ} (hS : ConnSkew ℓ lam mu) :
    0 < (Matrix.of fun i j : Fin ℓ => kPoly lam mu i j).det.coeff 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by have := hS.pos; omega⟩
  rw [Matrix.det_apply, finsetSum_coeff]
  rw [sum_eq_single (finRotate (n + 1))]
  · obtain ⟨R, hR, hpos⟩ := kPoly_corner hS
    rw [Units.smul_def, coeff_smul, sign_finRotate, Fin.prod_univ_castSucc]
    simp only [Matrix.of_apply]
    have hlast : ((finRotate (n + 1) (Fin.last n) : Fin (n + 1)) : ℕ) = 0 := by
      rw [coe_finRotate, if_pos rfl]
    have hcs : ∀ i : Fin n, ((finRotate (n + 1) (Fin.castSucc i) : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := by
      intro i
      rw [coe_finRotate, if_neg (Fin.castSucc_ne_last i), Fin.val_castSucc]
    simp only [hlast, hcs, Fin.val_castSucc, Fin.val_last]
    rw [hR, mul_comm, mul_assoc, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_zero_eq_eval_zero,
      eval_mul, eval_prod]
    have hone : ∀ i : Fin n, (kPoly lam mu ((i : ℕ) + 1) i).eval 0 = 1 :=
      fun i => kPoly_succ_eval_zero hS (by omega)
    simp only [hone, prod_const_one, mul_one]
    rw [zsmul_eq_mul]
    push_cast
    exact hpos
  · intro σ _ hσ
    obtain ⟨i, hi, hle⟩ := exists_le_of_ne_finRotate σ hσ
    have h1 : X ∣ (Matrix.of fun i j : Fin (n + 1) => kPoly lam mu i j) (σ i) i :=
      X_dvd_kPoly hS (σ i).2 i.2 hle
    have h2 : X ∣ (Matrix.of fun i j : Fin (n + 1) => kPoly lam mu i j) (σ (Fin.last n)) (Fin.last n) :=
      X_dvd_kPoly hS (σ (Fin.last n)).2 (Fin.last n).2 (by
        have := (σ (Fin.last n)).2
        simp only [Fin.val_last]
        omega)
    have h3 : X ^ 2 ∣ ∏ k, (Matrix.of fun i j : Fin (n + 1) => kPoly lam mu i j) (σ k) k := by
      have hsub : ({i, Fin.last n} : Finset (Fin (n + 1))) ⊆ univ := subset_univ _
      refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ hsub)
      rw [prod_pair hi, pow_two]
      exact mul_dvd_mul h1 h2
    rw [Units.smul_def, coeff_smul, (X_pow_dvd_iff.1 h3) 1 (by norm_num), smul_zero]
  · intro h
    exact absurd (mem_univ _) h

end OMA317210

end


open Finset Polynomial

noncomputable section

namespace OMA317210

/-- finite subsets of the plane that are skew shapes: closed under intervals. -/
def BoxConvex (S : Finset Pt) : Prop := ∀ p ∈ S, ∀ q ∈ S, ∀ r : Pt, p ≤ r → r ≤ q → r ∈ S

theorem boxConvex_ideal {S I : Finset Pt} (hS : BoxConvex S) (hI : I ∈ ideals S) : BoxConvex I := by
  have hI' := mem_ideals.1 hI
  intro p hp q hq r hpr hrq
  exact hI'.2 q hq r (hS p (hI'.1 hp) q (hI'.1 hq) r hpr hrq) hrq

theorem boxConvex_sdiff {S I : Finset Pt} (hS : BoxConvex S) (hI : I ∈ ideals S) :
    BoxConvex (S \ I) := by
  have hI' := mem_ideals.1 hI
  intro p hp q hq r hpr hrq
  rw [mem_sdiff] at hp hq ⊢
  have hr := hS p hp.1 q hq.1 r hpr hrq
  refine ⟨hr, fun hrI => hp.2 (hI'.2 r hrI p hp.1 hpr)⟩

def rowSet (S : Finset Pt) (a : ℤ) : Finset ℤ := (S.filter fun p => p.1 = a).image Prod.snd

theorem mem_rowSet {S : Finset Pt} {a c : ℤ} : c ∈ rowSet S a ↔ (a, c) ∈ S := by
  unfold rowSet
  rw [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_filter] at hp
    have : p = (a, p.2) := by ext <;> simp [hp.2]
    rw [← this]
    exact hp.1
  · intro h
    exact ⟨(a, c), mem_filter.2 ⟨h, rfl⟩, rfl⟩

def rowMax (S : Finset Pt) (a : ℤ) : ℤ := if h : (rowSet S a).Nonempty then (rowSet S a).max' h else 0

def rowMin (S : Finset Pt) (a : ℤ) : ℤ := if h : (rowSet S a).Nonempty then (rowSet S a).min' h else 0

theorem rowMin_le {S : Finset Pt} {a c : ℤ} (h : (a, c) ∈ S) : rowMin S a ≤ c := by
  have hc : c ∈ rowSet S a := mem_rowSet.2 h
  unfold rowMin
  rw [dif_pos ⟨c, hc⟩]
  exact min'_le _ _ hc

theorem le_rowMax {S : Finset Pt} {a c : ℤ} (h : (a, c) ∈ S) : c ≤ rowMax S a := by
  have hc : c ∈ rowSet S a := mem_rowSet.2 h
  unfold rowMax
  rw [dif_pos ⟨c, hc⟩]
  exact le_max' _ _ hc

theorem rowMin_mem {S : Finset Pt} {a : ℤ} (h : (rowSet S a).Nonempty) : (a, rowMin S a) ∈ S := by
  unfold rowMin
  rw [dif_pos h]
  exact mem_rowSet.1 (min'_mem _ _)

theorem rowMax_mem {S : Finset Pt} {a : ℤ} (h : (rowSet S a).Nonempty) : (a, rowMax S a) ∈ S := by
  unfold rowMax
  rw [dif_pos h]
  exact mem_rowSet.1 (max'_mem _ _)

theorem split_or_skew (S : Finset Pt) (hS : BoxConvex S) (hne : S.Nonempty) :
    (∃ a : ℤ, (S.filter fun p => p.1 ≤ a).Nonempty ∧ (S.filter fun p => a < p.1).Nonempty ∧
      ∀ p ∈ S, ∀ q ∈ S, p.1 ≤ a → a < q.1 → ¬ p ≤ q) ∨
    ∃ (a0 : ℤ) (ℓ : ℕ) (lam mu : ℕ → ℤ), ConnSkew ℓ lam mu ∧ S = skewCells a0 ℓ lam mu := by
  have hF : (S.image Prod.fst).Nonempty := hne.image _
  set a0 := (S.image Prod.fst).min' hF with ha0
  set a1 := (S.image Prod.fst).max' hF with ha1
  obtain ⟨p0, hp0, hp0e⟩ := mem_image.1 (min'_mem (S.image Prod.fst) hF)
  obtain ⟨p1, hp1, hp1e⟩ := mem_image.1 (max'_mem (S.image Prod.fst) hF)
  have hp0e' : p0.1 = a0 := hp0e
  have hp1e' : p1.1 = a1 := hp1e
  have hbound : ∀ p ∈ S, a0 ≤ p.1 ∧ p.1 ≤ a1 := by
    intro p hp
    have hm : p.1 ∈ S.image Prod.fst := mem_image_of_mem _ hp
    exact ⟨min'_le _ _ hm, le_max' _ _ hm⟩
  have ha01 : a0 ≤ a1 := by
    have := hbound p0 hp0
    omega
  by_cases hsplit : ∃ a, a0 ≤ a ∧ a < a1 ∧ ∀ p ∈ S, ∀ q ∈ S, p.1 ≤ a → a < q.1 → ¬ p ≤ q
  · obtain ⟨a, h1, h2, h3⟩ := hsplit
    left
    refine ⟨a, ⟨p0, mem_filter.2 ⟨hp0, by rw [hp0e']; exact h1⟩⟩,
      ⟨p1, mem_filter.2 ⟨hp1, by rw [hp1e']; exact h2⟩⟩, h3⟩
  · right
    push Not at hsplit
    set ℓ := (a1 - a0 + 1).toNat with hℓ
    have hℓ' : (ℓ : ℤ) = a1 - a0 + 1 := Int.toNat_of_nonneg (by omega)
    -- every row in range is nonempty
    have hrow_ne : ∀ a, a0 ≤ a → a ≤ a1 → (rowSet S a).Nonempty := by
      intro a h1 h2
      rcases eq_or_lt_of_le h2 with h2 | h2
      · subst h2
        have hpe : p1 = (a1, p1.2) := by
          ext
          · exact hp1e'
          · rfl
        exact ⟨p1.2, mem_rowSet.2 (by rw [← hpe]; exact hp1)⟩
      · obtain ⟨p, hp, q, hq, hpa, haq, hpq⟩ := hsplit a h1 h2
        refine ⟨p.2, mem_rowSet.2 (hS p hp q hq (a, p.2) ?_ ?_)⟩
        · rw [Prod.le_def]
          exact ⟨hpa, le_rfl⟩
        · rw [Prod.le_def] at hpq ⊢
          exact ⟨by omega, hpq.2⟩
    -- rows are intervals
    have hint : ∀ a c, a0 ≤ a → a ≤ a1 → rowMin S a ≤ c → c ≤ rowMax S a → (a, c) ∈ S := by
      intro a c h1 h2 h3 h4
      have hne' := hrow_ne a h1 h2
      refine hS _ (rowMin_mem hne') _ (rowMax_mem hne') (a, c) ?_ ?_
      · rw [Prod.le_def]
        exact ⟨le_rfl, h3⟩
      · rw [Prod.le_def]
        exact ⟨le_rfl, h4⟩
    have hminmax : ∀ a, a0 ≤ a → a ≤ a1 → rowMin S a ≤ rowMax S a := by
      intro a h1 h2
      have hne' := hrow_ne a h1 h2
      exact rowMin_le (rowMax_mem hne')
    refine ⟨a0, ℓ, fun i => rowMax S (a0 + i), fun i => rowMin S (a0 + i) - 1, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi
      have := hminmax (a0 + i) (by omega) (by omega)
      omega
    · intro i j hij hj
      by_contra hcon
      rw [not_le] at hcon
      have hne1 := hrow_ne (a0 + i) (by omega) (by omega)
      have hne2 := hrow_ne (a0 + j) (by omega) (by omega)
      have hm1 := hminmax (a0 + i) (by omega) (by omega)
      have hr := hS _ (rowMin_mem hne1) _ (rowMax_mem hne2) (a0 + i, rowMax S (a0 + j))
        (by rw [Prod.le_def]; exact ⟨le_rfl, by simp only; omega⟩)
        (by rw [Prod.le_def]; exact ⟨by simp only; omega, le_rfl⟩)
      have := le_rowMax hr
      omega
    · intro i j hij hj
      by_contra hcon
      rw [not_le] at hcon
      have hne1 := hrow_ne (a0 + i) (by omega) (by omega)
      have hne2 := hrow_ne (a0 + j) (by omega) (by omega)
      have hr := hS _ (rowMin_mem hne1) _ (rowMin_mem hne2) (a0 + j, rowMin S (a0 + i))
        (by rw [Prod.le_def]; exact ⟨by simp only; omega, le_rfl⟩)
        (by rw [Prod.le_def]; exact ⟨le_rfl, by simp only; omega⟩)
      have := rowMin_le hr
      omega
    · omega
    · intro i hi
      have := hminmax (a0 + i) (by omega) (by omega)
      omega
    · intro i hi
      obtain ⟨p, hp, q, hq, hpa, haq, hpq⟩ := hsplit (a0 + i) (by omega) (by omega)
      rw [Prod.le_def] at hpq
      have hr1 := hS p hp q hq (a0 + i, p.2)
        (by rw [Prod.le_def]; exact ⟨hpa, le_rfl⟩)
        (by rw [Prod.le_def]; exact ⟨by omega, hpq.2⟩)
      have hr2 := hS p hp q hq (a0 + (i + 1 : ℕ), q.2)
        (by rw [Prod.le_def]; exact ⟨by push_cast; omega, hpq.2⟩)
        (by rw [Prod.le_def]; exact ⟨by push_cast; omega, le_rfl⟩)
      have := rowMin_le hr1
      have := le_rowMax hr2
      omega
    · ext p
      rw [mem_skewCells]
      constructor
      · intro hp
        have hb := hbound p hp
        refine ⟨(p.1 - a0).toNat, by omega, by omega, ?_, ?_⟩
        · have : a0 + (((p.1 - a0).toNat : ℕ) : ℤ) = p.1 := by omega
          simp only [this]
          have := rowMin_le (S := S) (a := p.1) (c := p.2) (by simpa using hp)
          omega
        · have : a0 + (((p.1 - a0).toNat : ℕ) : ℤ) = p.1 := by omega
          simp only [this]
          exact le_rowMax (S := S) (a := p.1) (c := p.2) (by simpa using hp)
      · rintro ⟨i, hi, h1, h2, h3⟩
        have hpe : p = (a0 + i, p.2) := by
          ext
          · exact h1
          · rfl
        rw [hpe]
        exact hint (a0 + i) p.2 (by omega) (by omega) (by omega) h3

theorem coeff_one_nonneg_of_boxConvex (S : Finset Pt) (hS : BoxConvex S) :
    0 ≤ (ordPoly S).coeff 1 := by
  rcases S.eq_empty_or_nonempty with h | h
  · subst h
    rw [ordPoly_empty, coeff_one]
    simp
  rcases split_or_skew S hS h with ⟨a, hA, hB, hinc⟩ | ⟨a0, ℓ, lam, mu, hc, rfl⟩
  · set A := S.filter fun p => p.1 ≤ a with hAdef
    set B := S.filter fun p => a < p.1 with hBdef
    have hAB : A ∪ B = S := by
      ext p
      rw [mem_union, mem_filter, mem_filter]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hp
        rcases le_or_gt p.1 a with h' | h'
        · exact Or.inl ⟨hp, h'⟩
        · exact Or.inr ⟨hp, h'⟩
    have hd : Disjoint A B := by
      rw [disjoint_left]
      intro p h1 h2
      rw [mem_filter] at h1 h2
      omega
    have hinc' : ∀ x ∈ A, ∀ y ∈ B, ¬ x ≤ y ∧ ¬ y ≤ x := by
      intro x hx y hy
      rw [mem_filter] at hx hy
      refine ⟨hinc x hx.1 y hy.1 hx.2 hy.2, fun hyx => ?_⟩
      rw [Prod.le_def] at hyx
      omega
    rw [← hAB, ordPoly_union A B hd hinc', coeff_mul]
    have h0A : (ordPoly A).coeff 0 = 0 := by
      rw [ordPoly_coeff_zero, if_neg hA.ne_empty]
    have h0B : (ordPoly B).coeff 0 = 0 := by
      rw [ordPoly_coeff_zero, if_neg hB.ne_empty]
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp [h0A, h0B]
  · rw [ordPoly_skew hc a0]
    exact (det_kPoly_coeff_one_pos hc).le

theorem boxConvex_coeff_nonneg (S : Finset Pt) (hS : BoxConvex S) (k : ℕ) :
    0 ≤ (ordPoly S).coeff k :=
  fmp_nonneg BoxConvex (fun _ hS' _ hI => ⟨boxConvex_ideal hS' hI, boxConvex_sdiff hS' hI⟩)
    coeff_one_nonneg_of_boxConvex S hS k

end OMA317210

end


open Finset Polynomial

noncomputable section

namespace OMA317210

/-- integer extensions of the dilated marking `n * val` from `A` to `P`. -/
def markedSet (P A : Finset Pt) (val : Pt → ℕ) (n : ℕ) : Finset (Pt → ℕ) :=
  (funBox P (n * A.sup val + 1)).filter fun x => IsMono P x ∧ ∀ a ∈ A, x a = n * val a

theorem mem_markedSet {P A : Finset Pt} {val : Pt → ℕ} {n : ℕ} {x : Pt → ℕ} :
    x ∈ markedSet P A val n ↔ (∀ p, p ∉ P → x p = 0) ∧ (∀ p ∈ P, x p < n * A.sup val + 1) ∧
      IsMono P x ∧ ∀ a ∈ A, x a = n * val a := by
  unfold markedSet
  rw [mem_filter, mem_funBox, and_assoc]

theorem markedSet_const (P A : Finset Pt) (val : Pt → ℕ) (v : ℕ) (hAP : A ⊆ P)
    (hlow : ∀ p ∈ P, ∃ a ∈ A, a ≤ p) (hv : ∀ a ∈ A, val a = v) (n : ℕ) :
    (markedSet P A val n).card = 1 := by
  rw [card_eq_one]
  refine ⟨fun p => if p ∈ P then n * v else 0, ?_⟩
  ext x
  rw [mem_markedSet, mem_singleton]
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hP : P = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨a, ha, -⟩ := hlow p hp
      rw [hA] at ha
      exact notMem_empty a ha
    subst hP
    constructor
    · rintro ⟨h0, -, -, -⟩
      funext p
      simp [h0 p (notMem_empty p)]
    · rintro rfl
      exact ⟨fun p _ => by simp, fun p hp => absurd hp (notMem_empty p),
        fun p hp => absurd hp (notMem_empty p), fun a ha => absurd ha (by rw [hA]; exact notMem_empty a)⟩
  · have hsup : A.sup val = v := by
      apply le_antisymm
      · exact Finset.sup_le fun a ha => (hv a ha).le
      · obtain ⟨a, ha⟩ := hA
        rw [← hv a ha]
        exact le_sup ha
    rw [hsup]
    constructor
    · rintro ⟨h0, hlt, hm, hb⟩
      funext p
      by_cases hp : p ∈ P
      · rw [if_pos hp]
        obtain ⟨a, ha, hap⟩ := hlow p hp
        have h1 := hm a (hAP ha) p hp hap
        rw [hb a ha, hv a ha] at h1
        have h2 := hlt p hp
        omega
      · rw [if_neg hp, h0 p hp]
    · rintro rfl
      refine ⟨fun p hp => by simp [hp], fun p hp => by simp [hp], fun a ha b hb _ => by simp [ha, hb],
        fun a ha => by simp [hAP ha, hv a ha]⟩

/-- one step of the layer decomposition: peel off the top boundary value. -/
theorem jm_step (P A : Finset Pt) (val : Pt → ℕ) (hAP : A ⊆ P) (vt vs : ℕ)
    (hvt : ∃ a ∈ A, val a = vt) (hvs : ∃ a ∈ A, val a = vs) (hlt : vs < vt)
    (hmax : ∀ a ∈ A, val a ≤ vt) (hgap : ∀ a ∈ A, val a < vt → val a ≤ vs) (n : ℕ) (hn : 1 ≤ n) :
    (markedSet P A val n).card =
      ∑ I ∈ (ideals P).filter (fun I => ∀ a ∈ A, a ∈ I ↔ val a < vt),
        (markedSet I (A.filter (· ∈ I)) val n).card *
          cnt ((P \ I).filter fun p => ¬ ∃ a ∈ A, val a = vt ∧ a ≤ p) (n * (vt - vs)) := by
  have hsupA : A.sup val = vt := by
    apply le_antisymm
    · exact Finset.sup_le hmax
    · obtain ⟨a, ha, hva⟩ := hvt
      rw [← hva]
      exact le_sup ha
  have hnvs : n * vs + 1 ≤ n * vt := by
    have : n * (vs + 1) ≤ n * vt := Nat.mul_le_mul_left n hlt
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  rw [card_eq_sum_card_fiberwise (f := fun x => P.filter (fun p => x p ≤ n * vs))
    (t := (ideals P).filter (fun I => ∀ a ∈ A, a ∈ I ↔ val a < vt))]
  · refine sum_congr rfl fun I hI => ?_
    rw [mem_filter, mem_ideals] at hI
    obtain ⟨hIP, hgood⟩ := hI
    set J := (P \ I).filter fun p => ¬ ∃ a ∈ A, val a = vt ∧ a ≤ p with hJ
    have hsupI : (A.filter (· ∈ I)).sup val = vs := by
      apply le_antisymm
      · refine Finset.sup_le fun a ha => ?_
        rw [mem_filter] at ha
        exact hgap a ha.1 ((hgood a ha.1).1 ha.2)
      · obtain ⟨a, ha, hva⟩ := hvs
        rw [← hva]
        apply le_sup
        rw [mem_filter]
        exact ⟨ha, (hgood a ha).2 (by omega)⟩
    have hJsub : ∀ p ∈ J, p ∈ P ∧ p ∉ I := by
      intro p hp
      rw [hJ, mem_filter, mem_sdiff] at hp
      exact hp.1
    unfold cnt
    rw [← card_product]
    refine card_nbij' (fun x => (fun p => if p ∈ I then x p else 0,
        fun p => if p ∈ J then x p - n * vs - 1 else 0))
      (fun yg p => if p ∈ I then yg.1 p else if p ∈ P then (if p ∈ J then n * vs + 1 + yg.2 p
        else n * vt) else 0) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter, mem_markedSet] at hx
      obtain ⟨⟨h0, hbd, hm, hb⟩, hfib⟩ := hx
      rw [hsupA] at hbd
      have hxI : ∀ p, p ∈ I ↔ p ∈ P ∧ x p ≤ n * vs := by
        intro p
        rw [← hfib, mem_filter]
      rw [mem_coe, mem_product, mem_markedSet, mem_monoSet]
      refine ⟨⟨fun p hp => by simp [hp], fun p hp => ?_, fun p hp q hq hpq => ?_, fun a ha => ?_⟩,
        ⟨fun p hp => by simp [hp], fun p hp => ?_, fun p hp q hq hpq => ?_⟩⟩
      · rw [hsupI]
        simp only [hp, if_true]
        have := ((hxI p).1 hp).2
        omega
      · simp only [hp, hq, if_true]
        exact hm p (hIP.1 hp) q (hIP.1 hq) hpq
      · rw [mem_filter] at ha
        simp only [ha.2, if_true]
        exact hb a ha.1
      · simp only [hp, if_true]
        obtain ⟨hpP, hpI⟩ := hJsub p hp
        have h1 : ¬ x p ≤ n * vs := fun h => hpI ((hxI p).2 ⟨hpP, h⟩)
        have h2 := hbd p hpP
        rw [Nat.mul_sub]
        omega
      · simp only [hp, hq, if_true]
        have := hm p (hJsub p hp).1 q (hJsub q hq).1 hpq
        omega
    · rintro ⟨y, g⟩ hyg
      rw [mem_coe, mem_product, mem_markedSet, mem_monoSet] at hyg
      obtain ⟨⟨y0, ybd, ym, yb⟩, ⟨g0, glt, gm⟩⟩ := hyg
      dsimp only at y0 ybd ym yb g0 glt gm
      rw [hsupI] at ybd
      rw [mem_coe, mem_filter, mem_markedSet]
      have hgbd : ∀ p ∈ J, n * vs + 1 + g p ≤ n * vt := by
        intro p hp
        have := glt p hp
        rw [Nat.mul_sub] at this
        omega
      refine ⟨⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq hpq => ?_, fun a ha => ?_⟩, ?_⟩
      · have : p ∉ I := fun h => hp (hIP.1 h)
        simp [this, hp]
      · rw [hsupA]
        by_cases hpI : p ∈ I
        · simp only [hpI, if_true]
          have := ybd p hpI
          omega
        · simp only [hpI, hp, if_false, if_true]
          split_ifs with hpJ
          · have := hgbd p hpJ
            omega
          · omega
      · by_cases hqI : q ∈ I
        · have hpI : p ∈ I := hIP.2 q hqI p hp hpq
          simp only [hpI, hqI, if_true]
          exact ym p hpI q hqI hpq
        · by_cases hpI : p ∈ I
          · simp only [hpI, hqI, hq, if_true, if_false]
            have := ybd p hpI
            split_ifs with hqJ <;> omega
          · simp only [hpI, hqI, hp, hq, if_true, if_false]
            by_cases hpJ : p ∈ J
            · by_cases hqJ : q ∈ J
              · simp only [hpJ, hqJ, if_true]
                have := gm p hpJ q hqJ hpq
                omega
              · simp only [hpJ, hqJ, if_true, if_false]
                exact hgbd p hpJ
            · have hqJ : q ∉ J := by
                intro hqJ
                rw [hJ, mem_filter] at hqJ
                apply hqJ.2
                have hpJ' : ¬ (p ∈ P \ I ∧ ¬ ∃ a ∈ A, val a = vt ∧ a ≤ p) := by
                  rw [hJ, mem_filter] at hpJ
                  exact hpJ
                have : ∃ a ∈ A, val a = vt ∧ a ≤ p := by
                  by_contra hc
                  exact hpJ' ⟨mem_sdiff.2 ⟨hp, hpI⟩, hc⟩
                obtain ⟨a, ha, hva, hap⟩ := this
                exact ⟨a, ha, hva, le_trans hap hpq⟩
              simp only [hpJ, hqJ, if_false, le_refl]
      · by_cases haI : a ∈ I
        · simp only [haI, if_true]
          exact yb a (mem_filter.2 ⟨ha, haI⟩)
        · have hva : val a = vt := by
            have h1 := hmax a ha
            have h2 : ¬ val a < vt := fun h => haI ((hgood a ha).2 h)
            omega
          have haJ : a ∉ J := by
            intro haJ
            rw [hJ, mem_filter] at haJ
            exact haJ.2 ⟨a, ha, hva, le_rfl⟩
          simp only [haI, hAP ha, haJ, if_false, if_true]
          rw [hva]
      · ext p
        rw [mem_filter]
        constructor
        · rintro ⟨hpP, hle⟩
          by_contra hpI
          simp only [hpI, hpP, if_false, if_true] at hle
          split_ifs at hle with hpJ
          · omega
          · omega
        · intro hpI
          refine ⟨hIP.1 hpI, ?_⟩
          simp only [hpI, if_true]
          have := ybd p hpI
          omega
    · intro x hx
      rw [mem_coe, mem_filter, mem_markedSet] at hx
      obtain ⟨⟨h0, hbd, hm, hb⟩, hfib⟩ := hx
      rw [hsupA] at hbd
      have hxI : ∀ p, p ∈ I ↔ p ∈ P ∧ x p ≤ n * vs := by
        intro p
        rw [← hfib, mem_filter]
      funext p
      simp only
      by_cases hpI : p ∈ I
      · simp [hpI]
      · by_cases hpP : p ∈ P
        · simp only [hpI, hpP, if_false, if_true]
          have h1 : ¬ x p ≤ n * vs := fun h => hpI ((hxI p).2 ⟨hpP, h⟩)
          split_ifs with hpJ
          · omega
          · have : ∃ a ∈ A, val a = vt ∧ a ≤ p := by
              by_contra hc
              exact hpJ (by rw [hJ, mem_filter]; exact ⟨mem_sdiff.2 ⟨hpP, hpI⟩, hc⟩)
            obtain ⟨a, ha, hva, hap⟩ := this
            have h2 := hm a (hAP ha) p hpP hap
            rw [hb a ha, hva] at h2
            have h3 := hbd p hpP
            omega
        · simp [hpI, hpP, h0 p hpP]
    · rintro ⟨y, g⟩ hyg
      rw [mem_coe, mem_product, mem_markedSet, mem_monoSet] at hyg
      obtain ⟨⟨y0, ybd, ym, yb⟩, ⟨g0, glt, gm⟩⟩ := hyg
      dsimp only at y0 ybd ym yb g0 glt gm
      simp only [Prod.mk.injEq]
      constructor
      · funext p
        by_cases hpI : p ∈ I
        · simp [hpI]
        · simp [hpI, y0 p hpI]
      · funext p
        by_cases hpJ : p ∈ J
        · obtain ⟨hpP, hpI⟩ := hJsub p hpJ
          simp only [hpJ, hpI, hpP, if_true, if_false]
          omega
        · simp [hpJ, g0 p hpJ]
  · intro x hx
    rw [mem_coe, mem_markedSet] at hx
    obtain ⟨h0, hbd, hm, hb⟩ := hx
    rw [mem_coe, mem_filter, mem_ideals]
    refine ⟨⟨filter_subset _ _, fun p hp q hq hqp => ?_⟩, fun a ha => ?_⟩
    · rw [mem_filter] at hp ⊢
      exact ⟨hq, le_trans (hm q hq p hp.1 hqp) hp.2⟩
    · rw [mem_filter, hb a ha]
      constructor
      · rintro ⟨-, h⟩
        by_contra hc
        have h1 := hmax a ha
        have h2 : val a = vt := by omega
        rw [h2] at h
        have : n * vt ≤ n * vs := h
        omega
      · intro h
        refine ⟨hAP ha, ?_⟩
        exact Nat.mul_le_mul_left n (hgap a ha h)

theorem J_boxConvex {R AR : Finset Pt} {val : Pt → ℕ} (hAR : AR ⊆ R)
    (hcorner : ∀ p ∈ R, ∀ q ∈ R, p ≤ q →
      (∀ r : Pt, p ≤ r → r ≤ q → r ∈ R) ∨ ∃ e ∈ AR, p ≤ e ∧ e ≤ q)
    {P : Finset Pt} (hP : P ∈ ideals R) {vt : ℕ} (hmax : ∀ a ∈ AR.filter (· ∈ P), val a ≤ vt)
    {I : Finset Pt} (hI : I ∈ ideals P)
    (hgood : ∀ a ∈ AR.filter (· ∈ P), a ∈ I ↔ val a < vt) :
    BoxConvex ((P \ I).filter fun p => ¬ ∃ a ∈ AR.filter (· ∈ P), val a = vt ∧ a ≤ p) := by
  have hP' := mem_ideals.1 hP
  have hI' := mem_ideals.1 hI
  intro p hp q hq r hpr hrq
  rw [mem_filter, mem_sdiff] at hp hq
  have hpR := hP'.1 hp.1.1
  have hqR := hP'.1 hq.1.1
  rcases hcorner p hpR q hqR (le_trans hpr hrq) with hbox | ⟨e, he, hpe, heq⟩
  · have hrR := hbox r hpr hrq
    have hrP : r ∈ P := hP'.2 q hq.1.1 r hrR hrq
    rw [mem_filter, mem_sdiff]
    refine ⟨⟨hrP, fun hrI => hp.1.2 (hI'.2 r hrI p hp.1.1 hpr)⟩, ?_⟩
    rintro ⟨a, ha, hva, har⟩
    exact hq.2 ⟨a, ha, hva, le_trans har hrq⟩
  · exfalso
    have heP : e ∈ P := hP'.2 q hq.1.1 e (hAR he) heq
    have heA : e ∈ AR.filter (· ∈ P) := mem_filter.2 ⟨he, heP⟩
    have heI : e ∉ I := fun heI => hp.1.2 (hI'.2 e heI p hp.1.1 hpe)
    have hve : val e = vt := by
      have h1 := hmax e heA
      have h2 : ¬ val e < vt := fun h => heI ((hgood e heA).2 h)
      omega
    exact hq.2 ⟨e, heA, hve, heq⟩

theorem comp_coeff_nonneg {p : ℚ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (t : ℕ) (k : ℕ) :
    0 ≤ (p.comp (C (t : ℚ) * X)).coeff k := by
  rw [comp_C_mul_X_coeff]
  exact mul_nonneg (hp k) (pow_nonneg (Nat.cast_nonneg t) k)

theorem mul_coeff_nonneg {p q : ℚ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (hq : ∀ k, 0 ≤ q.coeff k) (k : ℕ) :
    0 ≤ (p * q).coeff k := by
  rw [coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem marked_poly_aux (R AR : Finset Pt) (val : Pt → ℕ) (hAR : AR ⊆ R)
    (hlow : ∀ p ∈ R, ∃ a ∈ AR, a ≤ p)
    (hcorner : ∀ p ∈ R, ∀ q ∈ R, p ≤ q →
      (∀ r : Pt, p ≤ r → r ≤ q → r ∈ R) ∨ ∃ e ∈ AR, p ≤ e ∧ e ≤ q) :
    ∀ P ∈ ideals R, ∃ Q : ℚ[X], (∀ i, 0 ≤ Q.coeff i) ∧
      ∀ n : ℕ, 1 ≤ n → Q.eval (n : ℚ) = (markedSet P (AR.filter (· ∈ P)) val n).card := by
  intro P
  induction hcard : P.card using Nat.strong_induction_on generalizing P with
  | _ N ih =>
  intro hP
  have hP' := mem_ideals.1 hP
  set A := AR.filter (· ∈ P) with hA
  have hAP : A ⊆ P := by
    intro a ha
    rw [hA, mem_filter] at ha
    exact ha.2
  have hlowP : ∀ p ∈ P, ∃ a ∈ A, a ≤ p := by
    intro p hp
    obtain ⟨a, ha, hap⟩ := hlow p (hP'.1 hp)
    exact ⟨a, mem_filter.2 ⟨ha, hP'.2 p hp a (hAR ha) hap⟩, hap⟩
  by_cases hV : ∃ v, ∀ a ∈ A, val a = v
  · obtain ⟨v, hv⟩ := hV
    refine ⟨1, fun i => ?_, fun n _ => ?_⟩
    · rw [coeff_one]
      split_ifs <;> norm_num
    · rw [eval_one, markedSet_const P A val v hAP hlowP hv n]
      simp
  · push Not at hV
    have hAne : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with h | h
      · exfalso
        obtain ⟨a, ha, -⟩ := hV 0
        rw [h] at ha
        exact notMem_empty a ha
      · exact h
    set V := A.image val with hVdef
    have hVne : V.Nonempty := hAne.image _
    set vt := V.max' hVne with hvt
    have hvtmem : vt ∈ V := max'_mem _ _
    obtain ⟨at', hat', hvat⟩ := mem_image.1 hvtmem
    obtain ⟨b, hb, hvb⟩ := hV vt
    have hV2 : (V.erase vt).Nonempty := ⟨val b, mem_erase.2 ⟨hvb, mem_image_of_mem _ hb⟩⟩
    set vs := (V.erase vt).max' hV2 with hvs
    have hvsmem : vs ∈ V.erase vt := max'_mem _ _
    obtain ⟨hvsne, hvsV⟩ := mem_erase.1 hvsmem
    obtain ⟨as, has, hvas⟩ := mem_image.1 hvsV
    have hmax : ∀ a ∈ A, val a ≤ vt := fun a ha => le_max' V (val a) (mem_image_of_mem _ ha)
    have hlt : vs < vt := lt_of_le_of_ne (by rw [← hvas]; exact hmax as has) hvsne
    have hgap : ∀ a ∈ A, val a < vt → val a ≤ vs := by
      intro a ha h
      exact le_max' _ _ (mem_erase.2 ⟨ne_of_lt h, mem_image_of_mem _ ha⟩)
    set good := (ideals P).filter (fun I => ∀ a ∈ A, a ∈ I ↔ val a < vt) with hgood
    set Jf : Finset Pt → Finset Pt :=
      fun I => (P \ I).filter fun p => ¬ ∃ a ∈ A, val a = vt ∧ a ≤ p with hJf
    have hIH : ∀ I ∈ good, ∃ Q : ℚ[X], (∀ i, 0 ≤ Q.coeff i) ∧
        ∀ n : ℕ, 1 ≤ n → Q.eval (n : ℚ) = (markedSet I (AR.filter (· ∈ I)) val n).card := by
      intro I hI
      rw [hgood, mem_filter] at hI
      have hIP := mem_ideals.1 hI.1
      have hlt' : I.card < N := by
        rw [← hcard]
        apply card_lt_card
        refine ssubset_of_subset_of_ne hIP.1 ?_
        intro hIeq
        have := (hI.2 at' hat').1 (by rw [hIeq]; exact hAP hat')
        omega
      exact ih I.card hlt' I rfl (ideal_trans hP hI.1)
    choose! Qf hQf using hIH
    have hAeq : ∀ I ∈ good, A.filter (· ∈ I) = AR.filter (· ∈ I) := by
      intro I hI
      rw [hgood, mem_filter] at hI
      have hIP := mem_ideals.1 hI.1
      rw [hA, filter_filter]
      apply filter_congr
      intro a _
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        exact ⟨hIP.1 h, h⟩
    refine ⟨∑ I ∈ good, Qf I * (ordPoly (Jf I)).comp (C ((vt - vs : ℕ) : ℚ) * X), ?_, ?_⟩
    · intro k
      rw [finsetSum_coeff]
      refine sum_nonneg fun I hI => mul_coeff_nonneg (hQf I hI).1 ?_ k
      intro k'
      apply comp_coeff_nonneg _ (vt - vs) k'
      intro k''
      apply boxConvex_coeff_nonneg
      have hI' := hI
      rw [hgood, mem_filter] at hI'
      exact J_boxConvex hAR hcorner hP hmax hI'.1 hI'.2
    · intro n hn
      rw [eval_finsetSum, jm_step P A val hAP vt vs ⟨at', hat', hvat⟩ ⟨as, has, hvas⟩ hlt hmax
        hgap n hn]
      push_cast
      refine sum_congr rfl fun I hI => ?_
      rw [eval_mul, (hQf I hI).2 n hn, eval_comp, hAeq I hI]
      congr 1
      simp only [eval_mul, eval_C, eval_X]
      rw [show ((vt - vs : ℕ) : ℚ) * (n : ℚ) = ((n * (vt - vs) : ℕ) : ℚ) by push_cast; ring,
        ordPoly_eval]

theorem marked_poly (R AR : Finset Pt) (val : Pt → ℕ) (hAR : AR ⊆ R)
    (hlow : ∀ p ∈ R, ∃ a ∈ AR, a ≤ p)
    (hcorner : ∀ p ∈ R, ∀ q ∈ R, p ≤ q →
      (∀ r : Pt, p ≤ r → r ≤ q → r ∈ R) ∨ ∃ e ∈ AR, p ≤ e ∧ e ≤ q) :
    ∃ Q : ℚ[X], (∀ i, 0 ≤ Q.coeff i) ∧
      ∀ n : ℕ, 1 ≤ n → Q.eval (n : ℚ) = (markedSet R AR val n).card := by
  obtain ⟨Q, hQ, hQe⟩ := marked_poly_aux R AR val hAR hlow hcorner R (self_mem_ideals R)
  have : AR.filter (· ∈ R) = AR := filter_true_of_mem fun a ha => hAR ha
  rw [this] at hQe
  exact ⟨Q, hQ, hQe⟩

end OMA317210

end


open Finset Polynomial

noncomputable section

namespace OMA317210

/-! ### the Gelfand-Tsetlin region -/

def gtPt (i j : ℕ) : Pt := ((j : ℤ) - i, -(i : ℤ))

def gtR (r k : ℕ) : Finset Pt := ((range r) ×ˢ (range (k + 1))).image fun ij => gtPt ij.1 ij.2

def gtA (r k : ℕ) : Finset Pt := ((range r) ×ˢ ({0, k} : Finset ℕ)).image fun ij => gtPt ij.1 ij.2

def gtVal (lam mu : List ℕ) (p : Pt) : ℕ :=
  if p.1 = p.2 then mu.getD (-p.2).toNat 0 else lam.getD (-p.2).toNat 0

theorem gtPt_le {i j i' j' : ℕ} :
    gtPt i j ≤ gtPt i' j' ↔ i' ≤ i ∧ (j : ℤ) - i ≤ (j' : ℤ) - i' := by
  unfold gtPt
  rw [Prod.le_def]
  constructor
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    exact ⟨by omega, h1⟩
  · rintro ⟨h1, h2⟩
    simp only
    exact ⟨h2, by omega⟩

theorem mem_gtR {r k : ℕ} {p : Pt} : p ∈ gtR r k ↔ ∃ i j, i < r ∧ j ≤ k ∧ p = gtPt i j := by
  unfold gtR
  rw [mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, h, rfl⟩
    rw [mem_product, mem_range, mem_range] at h
    exact ⟨i, j, h.1, by omega, rfl⟩
  · rintro ⟨i, j, hi, hj, rfl⟩
    exact ⟨(i, j), by rw [mem_product, mem_range, mem_range]; omega, rfl⟩

theorem gtPt_mem {r k i j : ℕ} (hi : i < r) (hj : j ≤ k) : gtPt i j ∈ gtR r k :=
  mem_gtR.2 ⟨i, j, hi, hj, rfl⟩

theorem mem_gtA {r k : ℕ} {p : Pt} :
    p ∈ gtA r k ↔ ∃ i, i < r ∧ (p = gtPt i 0 ∨ p = gtPt i k) := by
  unfold gtA
  rw [mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, h, rfl⟩
    rw [mem_product, mem_range, mem_insert, mem_singleton] at h
    rcases h.2 with h2 | h2
    · have h2' : j = 0 := h2
      exact ⟨i, h.1, Or.inl (by rw [h2'])⟩
    · have h2' : j = k := h2
      exact ⟨i, h.1, Or.inr (by rw [h2'])⟩
  · rintro ⟨i, hi, (rfl | rfl)⟩
    · exact ⟨(i, 0), by rw [mem_product, mem_range, mem_insert, mem_singleton]; simp [hi], rfl⟩
    · exact ⟨(i, k), by rw [mem_product, mem_range, mem_insert, mem_singleton]; simp [hi], rfl⟩

theorem gtA_subset (r k : ℕ) : gtA r k ⊆ gtR r k := by
  intro p hp
  obtain ⟨i, hi, h | h⟩ := mem_gtA.1 hp
  · rw [h]; exact gtPt_mem hi (Nat.zero_le _)
  · rw [h]; exact gtPt_mem hi le_rfl

theorem gt_hlow (r k : ℕ) : ∀ p ∈ gtR r k, ∃ a ∈ gtA r k, a ≤ p := by
  intro p hp
  obtain ⟨i, j, hi, hj, rfl⟩ := mem_gtR.1 hp
  refine ⟨gtPt i 0, mem_gtA.2 ⟨i, hi, Or.inl rfl⟩, ?_⟩
  rw [gtPt_le]
  constructor <;> push_cast <;> omega

theorem gt_hcorner (r k : ℕ) : ∀ p ∈ gtR r k, ∀ q ∈ gtR r k, p ≤ q →
    (∀ s : Pt, p ≤ s → s ≤ q → s ∈ gtR r k) ∨ ∃ e ∈ gtA r k, p ≤ e ∧ e ≤ q := by
  intro p hp q hq hpq
  obtain ⟨i, j, hi, hj, rfl⟩ := mem_gtR.1 hp
  obtain ⟨i', j', hi', hj', rfl⟩ := mem_gtR.1 hq
  rw [gtPt_le] at hpq
  by_cases h1 : (j' : ℤ) - i' + i ≤ k
  · by_cases h2 : 0 ≤ (j : ℤ) - i + i'
    · left
      intro s hps hsq
      rw [Prod.le_def] at hps hsq
      simp only [gtPt] at hps hsq
      rw [mem_gtR]
      refine ⟨(-s.2).toNat, (s.1 - s.2).toNat, by omega, by omega, ?_⟩
      unfold gtPt
      ext
      · simp only
        omega
      · simp only
        omega
    · right
      refine ⟨gtPt i' 0, mem_gtA.2 ⟨i', hi', Or.inl rfl⟩, ?_, ?_⟩
      · rw [gtPt_le]
        constructor <;> push_cast <;> omega
      · rw [gtPt_le]
        constructor <;> push_cast <;> omega
  · right
    refine ⟨gtPt i k, mem_gtA.2 ⟨i, hi, Or.inr rfl⟩, ?_, ?_⟩
    · rw [gtPt_le]
      constructor <;> omega
    · rw [gtPt_le]
      constructor <;> omega

theorem gtVal_zero (lam mu : List ℕ) (i : ℕ) : gtVal lam mu (gtPt i 0) = mu.getD i 0 := by
  unfold gtVal gtPt
  simp

theorem gtVal_top (lam mu : List ℕ) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    gtVal lam mu (gtPt i k) = lam.getD i 0 := by
  unfold gtVal gtPt
  rw [if_neg (by simp only; omega)]
  simp

/-! ### partitions -/

theorem getD_anti {l : List ℕ} (h : l.Pairwise (· ≥ ·)) {i j : ℕ} (hij : i ≤ j) :
    l.getD j 0 ≤ l.getD i 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 h i j (by omega) hj hlt
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem mem_cells {lam mu : List ℕ} {n : ℕ} {c : ℕ × ℕ} :
    c ∈ OMA.S_mo_317210.cells lam mu n ↔
      c.1 < lam.length ∧ n * mu.getD c.1 0 ≤ c.2 ∧ c.2 < n * lam.getD c.1 0 := by
  unfold OMA.S_mo_317210.cells
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, hi, hc⟩
    rw [mem_image] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    rw [mem_Ico] at hj
    exact ⟨mem_range.1 hi, hj.1, hj.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨c.1, mem_range.2 h1, mem_image.2 ⟨c.2, mem_Ico.2 ⟨h2, h3⟩, rfl⟩⟩

theorem mem_cells' {lam mu : List ℕ} {n i c : ℕ} :
    (i, c) ∈ OMA.S_mo_317210.cells lam mu n ↔
      i < lam.length ∧ n * mu.getD i 0 ≤ c ∧ c < n * lam.getD i 0 :=
  mem_cells

theorem downClosed_mem_nat (X : Finset ℕ) (a b : ℕ) (hX : X ⊆ Ico a b)
    (hdown : ∀ d ∈ X, ∀ d', a ≤ d' → d' ≤ d → d' ∈ X) :
    ∀ d, a ≤ d → (d ∈ X ↔ d < a + X.card) := by
  rcases X.eq_empty_or_nonempty with hX0 | hXne
  · intro d hd
    rw [hX0]
    simp only [notMem_empty, card_empty, add_zero, false_iff, not_lt]
    exact hd
  · set x := X.max' hXne with hx
    have hxmem : x ∈ X := max'_mem _ _
    have hxm : a ≤ x := (mem_Ico.1 (hX hxmem)).1
    have hXeq : X = Icc a x := by
      ext d
      rw [mem_Icc]
      constructor
      · intro hd
        exact ⟨(mem_Ico.1 (hX hd)).1, le_max' X d hd⟩
      · rintro ⟨h1, h2⟩
        exact hdown x hxmem d h1 h2
    have hcard : X.card = x + 1 - a := by
      rw [hXeq, Nat.card_Icc]
    intro d hd
    constructor
    · intro hdX
      have := le_max' X d hdX
      rw [← hx] at this
      omega
    · intro hlt
      rw [hXeq, mem_Icc]
      omega

section Bij

variable {lam mu : List ℕ} {k n : ℕ}

abbrev Cell (lam mu : List ℕ) (n : ℕ) := {c // c ∈ OMA.S_mo_317210.cells lam mu n}

def SSYTpred (lam mu : List ℕ) (k n : ℕ) (T : Cell lam mu n → Fin k) : Prop :=
  (∀ a b : Cell lam mu n, a.1.1 = b.1.1 → a.1.2 + 1 = b.1.2 → T a ≤ T b) ∧
    (∀ a b : Cell lam mu n, a.1.1 + 1 = b.1.1 → a.1.2 = b.1.2 → T a < T b)

def Tf (T : Cell lam mu n → Fin k) (i c : ℕ) : ℕ :=
  if h : (i, c) ∈ OMA.S_mo_317210.cells lam mu n then ((T ⟨(i, c), h⟩ : Fin k) : ℕ) else 0

theorem Tf_cell (T : Cell lam mu n → Fin k) (a : Cell lam mu n) : Tf T a.1.1 a.1.2 = (T a : ℕ) := by
  unfold Tf
  rw [dif_pos a.2]

theorem Tf_lt (T : Cell lam mu n → Fin k) {i c : ℕ} (h : (i, c) ∈ OMA.S_mo_317210.cells lam mu n) :
    Tf T i c < k := by
  unfold Tf
  rw [dif_pos h]
  exact (T ⟨(i, c), h⟩).2

theorem Tf_row (T : Cell lam mu n → Fin k) (hT : SSYTpred lam mu k n T) {i c : ℕ}
    (h1 : (i, c) ∈ OMA.S_mo_317210.cells lam mu n) (h2 : (i, c + 1) ∈ OMA.S_mo_317210.cells lam mu n) :
    Tf T i c ≤ Tf T i (c + 1) := by
  have := hT.1 ⟨(i, c), h1⟩ ⟨(i, c + 1), h2⟩ rfl rfl
  unfold Tf
  rw [dif_pos h1, dif_pos h2]
  exact this

theorem Tf_col (T : Cell lam mu n → Fin k) (hT : SSYTpred lam mu k n T) {i c : ℕ}
    (h1 : (i, c) ∈ OMA.S_mo_317210.cells lam mu n) (h2 : (i + 1, c) ∈ OMA.S_mo_317210.cells lam mu n) :
    Tf T i c < Tf T (i + 1) c := by
  have := hT.2 ⟨(i, c), h1⟩ ⟨(i + 1, c), h2⟩ rfl rfl
  unfold Tf
  rw [dif_pos h1, dif_pos h2]
  exact this

theorem Tf_rowMono (T : Cell lam mu n → Fin k) (hT : SSYTpred lam mu k n T) {i c c' : ℕ}
    (h1 : (i, c) ∈ OMA.S_mo_317210.cells lam mu n) (h2 : (i, c') ∈ OMA.S_mo_317210.cells lam mu n)
    (hcc : c ≤ c') : Tf T i c ≤ Tf T i c' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcc
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [mem_cells'] at h1 h2
    have hm : (i, c + d) ∈ OMA.S_mo_317210.cells lam mu n := by
      rw [mem_cells']
      omega
    refine (ih hm (by omega)).trans ?_
    have := Tf_row T hT hm (by rw [mem_cells'] at hm ⊢; omega)
    rw [← Nat.add_assoc]
    exact this

def xij (T : Cell lam mu n → Fin k) (i j : ℕ) : ℕ :=
  n * mu.getD i 0 + ((Ico (n * mu.getD i 0) (n * lam.getD i 0)).filter fun c => Tf T i c < j).card

theorem xij_le (T : Cell lam mu n → Fin k) (hle : ∀ i, mu.getD i 0 ≤ lam.getD i 0) (i j : ℕ) :
    xij T i j ≤ n * lam.getD i 0 := by
  unfold xij
  have h1 := card_filter_le (Ico (n * mu.getD i 0) (n * lam.getD i 0)) (fun c => Tf T i c < j)
  rw [Nat.card_Ico] at h1
  have h2 := Nat.mul_le_mul_left n (hle i)
  omega

theorem xij_ge (T : Cell lam mu n → Fin k) (i j : ℕ) : n * mu.getD i 0 ≤ xij T i j := by
  unfold xij
  omega

theorem xij_zero (T : Cell lam mu n → Fin k) (i : ℕ) : xij T i 0 = n * mu.getD i 0 := by
  unfold xij
  simp

theorem xij_top (T : Cell lam mu n → Fin k) (hle : ∀ i, mu.getD i 0 ≤ lam.getD i 0) {i : ℕ}
    (hi : i < lam.length) : xij T i k = n * lam.getD i 0 := by
  unfold xij
  rw [filter_true_of_mem, Nat.card_Ico]
  · have h2 := Nat.mul_le_mul_left n (hle i)
    omega
  · intro c hc
    rw [mem_Ico] at hc
    exact Tf_lt T (mem_cells'.2 ⟨hi, hc.1, hc.2⟩)

theorem xij_mono_j (T : Cell lam mu n → Fin k) (i : ℕ) {j j' : ℕ} (h : j ≤ j') :
    xij T i j ≤ xij T i j' := by
  unfold xij
  have : (Ico (n * mu.getD i 0) (n * lam.getD i 0)).filter (fun c => Tf T i c < j) ⊆
      (Ico (n * mu.getD i 0) (n * lam.getD i 0)).filter (fun c => Tf T i c < j') := by
    intro c hc
    rw [mem_filter] at hc ⊢
    exact ⟨hc.1, by omega⟩
  have := card_le_card this
  omega

theorem prefixT (T : Cell lam mu n → Fin k) (hT : SSYTpred lam mu k n T) {i c : ℕ}
    (hi : i < lam.length) (hc1 : n * mu.getD i 0 ≤ c) (hc2 : c < n * lam.getD i 0) (j : ℕ) :
    Tf T i c < j ↔ c < xij T i j := by
  have hdown : ∀ d ∈ (Ico (n * mu.getD i 0) (n * lam.getD i 0)).filter (fun c => Tf T i c < j),
      ∀ d', n * mu.getD i 0 ≤ d' → d' ≤ d →
        d' ∈ (Ico (n * mu.getD i 0) (n * lam.getD i 0)).filter (fun c => Tf T i c < j) := by
    intro d hd d' h1 h2
    rw [mem_filter, mem_Ico] at hd ⊢
    refine ⟨⟨h1, by omega⟩, ?_⟩
    have := Tf_rowMono T hT (mem_cells'.2 ⟨hi, h1, by omega⟩) (mem_cells'.2 ⟨hi, hd.1.1, hd.1.2⟩) h2
    omega
  have := downClosed_mem_nat _ _ _ (filter_subset _ _) hdown c hc1
  unfold xij
  rw [← this, mem_filter, mem_Ico]
  constructor
  · intro h
    exact ⟨⟨hc1, hc2⟩, h⟩
  · intro h
    exact h.2

theorem xij_diag (T : Cell lam mu n → Fin k) (hT : SSYTpred lam mu k n T)
    (hlam : lam.Pairwise (· ≥ ·)) (hmu : mu.Pairwise (· ≥ ·)) (hle : ∀ i, mu.getD i 0 ≤ lam.getD i 0)
    {i : ℕ} (hi : i + 1 < lam.length) (j : ℕ) : xij T (i + 1) (j + 1) ≤ xij T i j := by
  by_contra hcon
  rw [not_le] at hcon
  set c := xij T i j with hc
  have hL := getD_anti hlam (show i ≤ i + 1 by omega)
  have hM := getD_anti hmu (show i ≤ i + 1 by omega)
  have hL' := Nat.mul_le_mul_left n hL
  have hM' := Nat.mul_le_mul_left n hM
  have hc1 : n * mu.getD i 0 ≤ c := xij_ge T i j
  have hX := xij_le T hle (i + 1) (j + 1)
  have hcell1 : (i + 1, c) ∈ OMA.S_mo_317210.cells lam mu n := mem_cells'.2 ⟨hi, by omega, by omega⟩
  have hcell0 : (i, c) ∈ OMA.S_mo_317210.cells lam mu n := mem_cells'.2 ⟨by omega, hc1, by omega⟩
  have h1 := (prefixT T hT hi (by omega) (by omega) (j + 1)).2 hcon
  have h2 := Tf_col T hT hcell0 hcell1
  have h3 := (prefixT T hT (by omega) hc1 (by omega) j).1 (by omega)
  omega

theorem xij_mono (T : Cell lam mu n → Fin k) (hT : SSYTpred lam mu k n T)
    (hlam : lam.Pairwise (· ≥ ·)) (hmu : mu.Pairwise (· ≥ ·)) (hle : ∀ i, mu.getD i 0 ≤ lam.getD i 0) :
    ∀ d i j i' j' : ℕ, i = i' + d → i < lam.length → (j : ℤ) - i ≤ (j' : ℤ) - i' →
      xij T i j ≤ xij T i' j' := by
  intro d
  induction d with
  | zero =>
    intro i j i' j' hii hi hjj
    rw [Nat.add_zero] at hii
    subst hii
    exact xij_mono_j T i (by omega)
  | succ d ih =>
    intro i j i' j' hii hi hjj
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      rw [xij_zero]
      have := Nat.mul_le_mul_left n (getD_anti hmu (show i' ≤ i by omega))
      exact this.trans ((xij_zero T i').symm.le.trans (xij_mono_j T i' (Nat.zero_le _)))
    · have h1 := xij_diag T hT hlam hmu hle (i := i - 1) (by omega) (j - 1)
      rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] at h1
      refine h1.trans (ih (i - 1) (j - 1) i' j' (by omega) (by omega) ?_)
      push_cast [show 1 ≤ i by omega, show 1 ≤ j by omega]
      omega

def xOf (T : Cell lam mu n → Fin k) : Pt → ℕ := fun p =>
  if p ∈ gtR lam.length k then xij T (-p.2).toNat (p.1 - p.2).toNat else 0

theorem xOf_gtPt (T : Cell lam mu n → Fin k) {i j : ℕ} (hi : i < lam.length) (hj : j ≤ k) :
    xOf T (gtPt i j) = xij T i j := by
  unfold xOf
  rw [if_pos (gtPt_mem hi hj)]
  unfold gtPt
  simp only [neg_neg, Int.toNat_natCast, sub_neg_eq_add, sub_add_cancel]

def TOf (hk : 1 ≤ k) (x : Pt → ℕ) : Cell lam mu n → Fin k :=
  fun c => ⟨((Ico 1 k).filter fun j => x (gtPt c.1.1 j) ≤ c.1.2).card, by
    have := card_filter_le (Ico 1 k) (fun j => x (gtPt c.1.1 j) ≤ c.1.2)
    rw [Nat.card_Ico] at this
    omega⟩

theorem gtA_sup_ge (hk : 1 ≤ k) {i : ℕ} (hi : i < lam.length) :
    lam.getD i 0 ≤ (gtA lam.length k).sup (gtVal lam mu) := by
  rw [← gtVal_top lam mu hk i]
  exact le_sup (mem_gtA.2 ⟨i, hi, Or.inr rfl⟩)

theorem xOf_mem (hk : 1 ≤ k) (hlam : lam.Pairwise (· ≥ ·)) (hmu : mu.Pairwise (· ≥ ·))
    (hle : ∀ i, mu.getD i 0 ≤ lam.getD i 0) (T : Cell lam mu n → Fin k) (hT : SSYTpred lam mu k n T) :
    xOf T ∈ markedSet (gtR lam.length k) (gtA lam.length k) (gtVal lam mu) n := by
  rw [mem_markedSet]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq hpq => ?_, fun a ha => ?_⟩
  · unfold xOf
    rw [if_neg hp]
  · obtain ⟨i, j, hi, hj, rfl⟩ := mem_gtR.1 hp
    rw [xOf_gtPt T hi hj]
    have h1 := xij_le T hle i j
    have h2 := Nat.mul_le_mul_left n (gtA_sup_ge (mu := mu) hk hi)
    omega
  · obtain ⟨i, j, hi, hj, rfl⟩ := mem_gtR.1 hp
    obtain ⟨i', j', hi', hj', rfl⟩ := mem_gtR.1 hq
    rw [gtPt_le] at hpq
    rw [xOf_gtPt T hi hj, xOf_gtPt T hi' hj']
    exact xij_mono T hT hlam hmu hle (i - i') i j i' j' (by omega) hi hpq.2
  · obtain ⟨i, hi, h | h⟩ := mem_gtA.1 ha
    · rw [h, xOf_gtPt T hi (Nat.zero_le _), xij_zero, gtVal_zero]
    · rw [h, xOf_gtPt T hi le_rfl, xij_top T hle hi, gtVal_top lam mu hk]

/-- facts about a Gelfand-Tsetlin pattern. -/
theorem gt_facts (hk : 1 ≤ k) {x : Pt → ℕ}
    (hx : x ∈ markedSet (gtR lam.length k) (gtA lam.length k) (gtVal lam mu) n) :
    (∀ i, i < lam.length → x (gtPt i 0) = n * mu.getD i 0) ∧
    (∀ i, i < lam.length → x (gtPt i k) = n * lam.getD i 0) ∧
    (∀ i j j', i < lam.length → j ≤ j' → j' ≤ k → x (gtPt i j) ≤ x (gtPt i j')) ∧
    (∀ i j, i + 1 < lam.length → j + 1 ≤ k → x (gtPt (i + 1) (j + 1)) ≤ x (gtPt i j)) := by
  rw [mem_markedSet] at hx
  obtain ⟨h0, hbd, hm, hb⟩ := hx
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j j' hi hjj hj' => ?_, fun i j hi hj => ?_⟩
  · rw [hb _ (mem_gtA.2 ⟨i, hi, Or.inl rfl⟩), gtVal_zero]
  · rw [hb _ (mem_gtA.2 ⟨i, hi, Or.inr rfl⟩), gtVal_top lam mu hk]
  · apply hm _ (gtPt_mem hi (by omega)) _ (gtPt_mem hi hj')
    rw [gtPt_le]
    constructor <;> omega
  · apply hm _ (gtPt_mem hi hj) _ (gtPt_mem (by omega) (by omega))
    rw [gtPt_le]
    constructor <;> push_cast <;> omega

theorem TOf_mem (hk : 1 ≤ k) {x : Pt → ℕ}
    (hx : x ∈ markedSet (gtR lam.length k) (gtA lam.length k) (gtVal lam mu) n) :
    SSYTpred lam mu k n (TOf hk x) := by
  obtain ⟨hb0, hbk, hmj, hdiag⟩ := gt_facts hk hx
  constructor
  · rintro ⟨⟨i, c⟩, hac⟩ ⟨⟨i', c'⟩, hbc⟩ hab hcc
    simp only at hab hcc
    subst hab hcc
    show ((Ico 1 k).filter fun j => x (gtPt i j) ≤ c).card ≤
      ((Ico 1 k).filter fun j => x (gtPt i j) ≤ c + 1).card
    apply card_le_card
    intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, by omega⟩
  · rintro ⟨⟨i, c⟩, hac⟩ ⟨⟨i', c'⟩, hbc⟩ hab hcc
    simp only at hab hcc
    subst hab hcc
    show ((Ico 1 k).filter fun j => x (gtPt i j) ≤ c).card <
      ((Ico 1 k).filter fun j => x (gtPt (i + 1) j) ≤ c).card
    have ha := mem_cells'.1 hac
    have hb := mem_cells'.1 hbc
    have hx1 : x (gtPt (i + 1) 1) ≤ c := by
      have h1 : x (gtPt (i + 1) 1) ≤ x (gtPt i 0) := hdiag i 0 hb.1 (by omega)
      rw [hb0 i ha.1] at h1
      omega
    have hk2 : 1 < k := by
      by_contra hk1
      have hk1' : k = 1 := by omega
      have h3 := hbk (i + 1) hb.1
      rw [hk1'] at h3
      omega
    have hsub : insert 1 (((Ico 1 k).filter fun j => x (gtPt i j) ≤ c).image (· + 1)) ⊆
        (Ico 1 k).filter fun j => x (gtPt (i + 1) j) ≤ c := by
      intro j hj
      rw [mem_insert, mem_image] at hj
      rw [mem_filter, mem_Ico]
      rcases hj with rfl | ⟨j0, hj0, rfl⟩
      · exact ⟨⟨le_rfl, hk2⟩, hx1⟩
      · rw [mem_filter, mem_Ico] at hj0
        have hlt : j0 + 1 < k := by
          by_contra hge
          have hj0k : j0 + 1 = k := by omega
          have h1 : x (gtPt (i + 1) (j0 + 1)) ≤ x (gtPt i j0) := hdiag i j0 hb.1 (by omega)
          rw [hj0k, hbk (i + 1) hb.1] at h1
          omega
        exact ⟨⟨by omega, hlt⟩, (hdiag i j0 hb.1 (by omega)).trans hj0.2⟩
    have hnot : 1 ∉ ((Ico 1 k).filter fun j => x (gtPt i j) ≤ c).image (· + 1) := by
      rw [mem_image]
      rintro ⟨j0, hj0, h⟩
      rw [mem_filter, mem_Ico] at hj0
      omega
    have := card_le_card hsub
    rw [card_insert_of_notMem hnot, card_image_of_injective _ (add_left_injective 1)] at this
    omega

theorem TOf_xOf (hk : 1 ≤ k) (_hle : ∀ i, mu.getD i 0 ≤ lam.getD i 0) (T : Cell lam mu n → Fin k)
    (hT : SSYTpred lam mu k n T) : TOf hk (xOf T) = T := by
  funext a
  obtain ⟨⟨i, c⟩, hac⟩ := a
  apply Fin.ext
  have ha := mem_cells'.1 hac
  have hTf : Tf T i c = (T ⟨(i, c), hac⟩ : ℕ) := by
    unfold Tf
    rw [dif_pos hac]
  show ((Ico 1 k).filter fun j => xOf T (gtPt i j) ≤ c).card = (T ⟨(i, c), hac⟩ : ℕ)
  rw [← hTf]
  have hlt := Tf_lt T hac
  have hset : ((Ico 1 k).filter fun j => xOf T (gtPt i j) ≤ c) = Icc 1 (Tf T i c) := by
    ext j
    rw [mem_filter, mem_Ico, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [xOf_gtPt T ha.1 h2.le] at h3
      refine ⟨h1, ?_⟩
      by_contra hcon
      rw [not_le] at hcon
      have := (prefixT T hT ha.1 ha.2.1 ha.2.2 j).1 hcon
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, by omega⟩, ?_⟩
      rw [xOf_gtPt T ha.1 (by omega)]
      by_contra hcon
      rw [not_le] at hcon
      have := (prefixT T hT ha.1 ha.2.1 ha.2.2 j).2 hcon
      omega
  rw [hset, Nat.card_Icc]
  omega

theorem xOf_TOf (hk : 1 ≤ k) (_hle : ∀ i, mu.getD i 0 ≤ lam.getD i 0) {x : Pt → ℕ}
    (hx : x ∈ markedSet (gtR lam.length k) (gtA lam.length k) (gtVal lam mu) n) :
    xOf (TOf (lam := lam) (mu := mu) (n := n) hk x) = x := by
  obtain ⟨hb0, hbk, hmj, hdiag⟩ := gt_facts hk hx
  have h0 := (mem_markedSet.1 hx).1
  funext p
  by_cases hp : p ∈ gtR lam.length k
  · obtain ⟨i, j, hi, hj, rfl⟩ := mem_gtR.1 hp
    rw [xOf_gtPt _ hi hj]
    have hTf : ∀ c, (i, c) ∈ OMA.S_mo_317210.cells lam mu n →
        Tf (TOf (lam := lam) (mu := mu) (n := n) hk x) i c = ((Ico 1 k).filter fun j' => x (gtPt i j') ≤ c).card := by
      intro c hc
      unfold Tf
      rw [dif_pos hc]
      rfl
    have hlo : n * mu.getD i 0 ≤ x (gtPt i j) := by
      rw [← hb0 i hi]
      exact hmj i 0 j hi (Nat.zero_le _) hj
    have hhi : x (gtPt i j) ≤ n * lam.getD i 0 := by
      rw [← hbk i hi]
      exact hmj i j k hi hj le_rfl
    unfold xij
    have hset : (Ico (n * mu.getD i 0) (n * lam.getD i 0)).filter
        (fun c => Tf (TOf (lam := lam) (mu := mu) (n := n) hk x) i c < j) = Ico (n * mu.getD i 0) (x (gtPt i j)) := by
      ext c
      rw [mem_filter, mem_Ico, mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, ?_⟩
        rw [hTf c (mem_cells'.2 ⟨hi, h1, h2⟩)] at h3
        by_contra hc
        rw [not_lt] at hc
        -- then every j' ≤ j in [1,k) satisfies x(i,j') ≤ c
        have hsub : Ico 1 (j + 1) ⊆ (Ico 1 k).filter fun j' => x (gtPt i j') ≤ c := by
          intro j' hj'
          rw [mem_Ico] at hj'
          rw [mem_filter, mem_Ico]
          rcases Nat.lt_or_ge j k with hjk | hjk
          · exact ⟨⟨hj'.1, by omega⟩, (hmj i j' j hi (by omega) hj).trans hc⟩
          · exfalso
            have : j = k := by omega
            subst this
            rw [hbk i hi] at hc
            omega
        have := card_le_card hsub
        rw [Nat.card_Ico] at this
        omega
      · rintro ⟨h1, h2⟩
        have h2' : c < n * lam.getD i 0 := lt_of_lt_of_le h2 hhi
        refine ⟨⟨h1, h2'⟩, ?_⟩
        rw [hTf c (mem_cells'.2 ⟨hi, h1, h2'⟩)]
        have hsub : (Ico 1 k).filter (fun j' => x (gtPt i j') ≤ c) ⊆ Ico 1 j := by
          intro j' hj'
          rw [mem_filter, mem_Ico] at hj'
          rw [mem_Ico]
          refine ⟨hj'.1.1, ?_⟩
          by_contra hge
          rw [not_lt] at hge
          have := hmj i j j' hi hge hj'.1.2.le
          omega
        have := card_le_card hsub
        rw [Nat.card_Ico] at this
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          rw [hb0 i hi] at h2
          omega
        · omega
    rw [hset, Nat.card_Ico]
    omega
  · unfold xOf
    rw [if_neg hp, h0 p hp]

theorem numSSYT_eq (hk : 1 ≤ k) (hlam : lam.Pairwise (· ≥ ·)) (hmu : mu.Pairwise (· ≥ ·))
    (hle : ∀ i, mu.getD i 0 ≤ lam.getD i 0) :
    OMA.S_mo_317210.numSSYT lam mu k n =
      (markedSet (gtR lam.length k) (gtA lam.length k) (gtVal lam mu) n).card := by
  unfold OMA.S_mo_317210.numSSYT
  refine card_nbij' xOf (TOf hk) ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_coe, mem_filter] at hT
    exact xOf_mem hk hlam hmu hle T hT.2
  · intro x hx
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, TOf_mem hk hx⟩
  · intro T hT
    rw [mem_coe, mem_filter] at hT
    exact TOf_xOf hk hle T hT.2
  · intro x hx
    exact xOf_TOf hk hle hx

end Bij

theorem k_zero_case (lam mu : List ℕ) (hle : ∀ i, mu.getD i 0 ≤ lam.getD i 0) :
    ∃ P : Polynomial ℚ, (∀ i, 0 ≤ P.coeff i) ∧
      ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = (OMA.S_mo_317210.numSSYT lam mu 0 n : ℚ) := by
  by_cases hc : ∀ i, i < lam.length → mu.getD i 0 = lam.getD i 0
  · refine ⟨1, fun i => ?_, fun n hn => ?_⟩
    · rw [coeff_one]
      split_ifs <;> norm_num
    · rw [eval_one]
      have hempty : OMA.S_mo_317210.cells lam mu n = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro c hcell
        rw [mem_cells] at hcell
        have := hc c.1 hcell.1
        rw [this] at hcell
        omega
      unfold OMA.S_mo_317210.numSSYT
      rw [filter_true_of_mem]
      · rw [card_univ, Fintype.card_fun]
        have : Fintype.card {c // c ∈ OMA.S_mo_317210.cells lam mu n} = 0 := by
          rw [Fintype.card_eq_zero_iff]
          constructor
          rintro ⟨c, hc'⟩
          rw [hempty] at hc'
          exact notMem_empty c hc'
        rw [this]
        simp
      · intro T _
        constructor
        · rintro ⟨a, ha⟩
          rw [hempty] at ha
          exact absurd ha (notMem_empty a)
        · rintro ⟨a, ha⟩
          rw [hempty] at ha
          exact absurd ha (notMem_empty a)
  · push Not at hc
    obtain ⟨i, hi, hne⟩ := hc
    refine ⟨0, fun _ => by simp, fun n hn => ?_⟩
    rw [eval_zero]
    have hcell : (i, n * mu.getD i 0) ∈ OMA.S_mo_317210.cells lam mu n := by
      rw [mem_cells']
      have h1 := hle i
      have h2 : mu.getD i 0 < lam.getD i 0 := lt_of_le_of_ne h1 hne
      refine ⟨hi, le_rfl, ?_⟩
      exact Nat.mul_lt_mul_of_pos_left h2 hn
    unfold OMA.S_mo_317210.numSSYT
    have : (univ : Finset ({c // c ∈ OMA.S_mo_317210.cells lam mu n} → Fin 0)) = ∅ := by
      rw [univ_eq_empty_iff]
      constructor
      intro f
      exact (f ⟨_, hcell⟩).elim0
    rw [this]
    simp

end OMA317210

end

theorem OMA.solution : type_of% @OMA.S_mo_317210.main := by
  intro k lam mu hlam hmu _hlen hle
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact OMA317210.k_zero_case lam mu hle
  · obtain ⟨Q, hQ, hQe⟩ := OMA317210.marked_poly (OMA317210.gtR lam.length k)
      (OMA317210.gtA lam.length k) (OMA317210.gtVal lam mu) (OMA317210.gtA_subset _ _)
      (OMA317210.gt_hlow _ _) (OMA317210.gt_hcorner _ _)
    refine ⟨Q, hQ, fun n hn => ?_⟩
    rw [hQe n hn, OMA317210.numSSYT_eq hk hlam hmu hle]

