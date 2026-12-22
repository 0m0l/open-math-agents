import FormalConjectures.ErdosProblems.«1159»
import Mathlib

-- Reduction Erdos1159.erdos_1159.R3 of Erdős Problem 1159
-- Credit: @AdamOl135
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős Problem 1159: small-characteristic Desarguesian planes and approximate-blocking split

This reduction combines explicit algebraic blocking sets on infinite families of Desarguesian
projective planes with the private-transversal repair theorem:
1. Characteristic `2` (Illes-Szonyi-Wettl 1991): for every finite field `K` of characteristic `2`,
   three parabolas `y = c_i x^2` with `c_1 + c_2 + c_3 = 0` plus the point at infinity form a
   `(1, 6)`-blocking set in `PG(2, K)` via the index-2 Artin-Schreier map `y ↦ y^2 + y`.
2. Odd prime characteristic `p` (Boros 1988; Bruen-Fisher 1974, Theorem 12 for `p = 3`): for every
   finite field `K` of odd prime characteristic `p`, the Frobenius pair `y = x^p`, `y = t x^p`
   (with `t` not a `(p - 1)`-th power) plus the point at infinity forms a `(1, p + 1)`-blocking
   set in `PG(2, K)`. In particular, characteristics `2, 3, 5,` and `7` all admit `(1, 8)`-blocking
   sets uniformly across all extension degrees.
3. Private-transversal repair (reused from `proofs/Erdos1159.erdos_1159.R2.H2.lean`, Wanless-Wood
   Theorem 3): repairs any `O(q^(s/(s+1)))` missed lines in any sufficiently large finite projective
   plane with cap `2s + 2`.

The remaining open problem splits into:
* `H1`: approximate bounded blocking in Desarguesian planes `PG(2, K)` of characteristic `>= 11`.
* `H2`: approximate bounded blocking in non-Desarguesian finite projective planes of large order.
-/


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1159.erdos_1159.R2.H2.lean (via LTS Wiki)
open Finset
open scoped Classical

namespace Loop4.Erdos1159

variable {V C R : Type*} [Fintype V] [Fintype C] [DecidableEq V]

private def restrict (s : Finset V) (f : V → Option C) : V → Option C :=
  fun x => if x ∈ s then f x else none

private def Valid (allowed : V → Finset C) (s : Finset V) (f : V → Option C) : Prop :=
  (∀ x ∈ s, ∃ c ∈ allowed x, f x = some c) ∧ ∀ x ∉ s, f x = none

private def Matches (scope : R → Finset V) (pattern : R → V → Option C)
    (f : V → Option C) (r : R) : Prop :=
  ∀ x ∈ scope r, f x = pattern r x

private noncomputable def good (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) : Finset (V → Option C) := by
  classical
  exact univ.filter fun f => Valid allowed s f ∧
    ∀ r, scope r ⊆ s → ¬ Matches scope pattern f r

private theorem mem_good {allowed : V → Finset C} {scope : R → Finset V}
    {pattern : R → V → Option C} {s : Finset V} {f : V → Option C} :
    f ∈ good allowed scope pattern s ↔ Valid allowed s f ∧
      ∀ r, scope r ⊆ s → ¬ Matches scope pattern f r := by
  classical
  simp [good]

private theorem restrict_good {allowed : V → Finset C} {scope : R → Finset V}
    {pattern : R → V → Option C} {s t : Finset V} {f : V → Option C}
    (hsub : s ⊆ t) (hf : f ∈ good allowed scope pattern t) :
    restrict s f ∈ good allowed scope pattern s := by
  obtain ⟨⟨hv, _⟩, hg⟩ := mem_good.mp hf
  refine mem_good.mpr ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simpa only [restrict, if_pos hx] using hv x (hsub hx)
  · intro x hx
    simp [restrict, hx]
  · intro r hr hmatch
    apply hg r (hr.trans hsub)
    intro x hx
    simpa only [restrict, if_pos (hr hx)] using hmatch x hx

private noncomputable def extensions (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) (v : V) : Finset (V → Option C) := by
  classical
  exact univ.filter fun f => Valid allowed s f ∧
    restrict (s.erase v) f ∈ good allowed scope pattern (s.erase v)

private theorem mem_extensions {allowed : V → Finset C} {scope : R → Finset V}
    {pattern : R → V → Option C} {s : Finset V} {v : V} {f : V → Option C} :
    f ∈ extensions allowed scope pattern s v ↔ Valid allowed s f ∧
      restrict (s.erase v) f ∈ good allowed scope pattern (s.erase v) := by
  classical
  simp [extensions]

/-- A bad extension matching a fixed pattern is determined by its values outside that pattern. -/
theorem card_bad_fiber_le (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) (v : V) (r : R) (hv : v ∈ scope r) :
    ((extensions allowed scope pattern s v).filter
      (fun f => Matches scope pattern f r)).card ≤ (good allowed scope pattern (s \ scope r)).card := by
  classical
  apply card_le_card_of_injOn (restrict (s \ scope r))
  · intro f hf
    have hext := (mem_extensions.mp (mem_filter.mp hf).1).2
    have hsub : s \ scope r ⊆ s.erase v := by
      intro x hx
      obtain ⟨hxs, hxr⟩ := mem_sdiff.mp hx
      exact mem_erase.mpr ⟨fun h => hxr (h.symm ▸ hv), hxs⟩
    have hgood := restrict_good hsub hext
    have heq : restrict (s \ scope r) (restrict (s.erase v) f) = restrict (s \ scope r) f := by
      funext x
      by_cases hx : x ∈ s \ scope r
      · simp [restrict, hx, hsub hx]
      · simp [restrict, hx]
    exact heq ▸ hgood
  · intro f hf g hg heq
    obtain ⟨hfext, hfr⟩ := mem_filter.mp hf
    obtain ⟨hgext, hgr⟩ := mem_filter.mp hg
    funext x
    by_cases hxr : x ∈ scope r
    · exact (hfr x hxr).trans (hgr x hxr).symm
    by_cases hxs : x ∈ s
    · simpa only [restrict, if_pos (mem_sdiff.mpr ⟨hxs, hxr⟩)] using congrFun heq x
    · exact ((mem_extensions.mp hfext).1.2 x hxs).trans ((mem_extensions.mp hgext).1.2 x hxs).symm

theorem card_extensions_ge (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) (v : V) (hv : v ∈ s) :
    (good allowed scope pattern (s.erase v)).card * (allowed v).card ≤
      (extensions allowed scope pattern s v).card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn (fun z : (V → Option C) × C => Function.update z.1 v (some z.2))
  · rintro ⟨f, c⟩ hfc
    obtain ⟨hf, hc⟩ := mem_product.mp hfc
    have hfValid : Valid allowed (s.erase v) f := (mem_good.mp hf).1
    refine mem_extensions.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      by_cases hxv : x = v
      · subst x
        exact ⟨c, hc, Function.update_self v (some c) f⟩
      · obtain ⟨a, ha, hfa⟩ := hfValid.1 x (mem_erase.mpr ⟨hxv, hx⟩)
        exact ⟨a, ha, by simpa [Function.update_of_ne hxv] using hfa⟩
    · intro x hx
      have hxv : x ≠ v := ne_of_mem_of_not_mem hv hx |>.symm
      change Function.update f v (some c) x = none
      rw [Function.update_of_ne hxv]
      exact hfValid.2 x fun hm => hx (mem_erase.mp hm).2
    · have heq : restrict (s.erase v) (Function.update f v (some c)) = f := by
        funext x
        by_cases hx : x ∈ s.erase v
        · simp [restrict, hx, Function.update_of_ne (mem_erase.mp hx).1]
        · simpa only [restrict, if_neg hx] using (hfValid.2 x hx).symm
      rw [heq]
      exact hf
  · rintro ⟨f, c⟩ hfc ⟨g, d⟩ hgd heq
    have hf := (mem_good.mp (mem_product.mp hfc).1).1
    have hg := (mem_good.mp (mem_product.mp hgd).1).1
    apply Prod.ext
    · funext x
      by_cases hx : x = v
      · subst x
        exact (hf.2 v (notMem_erase v s)).trans (hg.2 v (notMem_erase v s)).symm
      · simpa [Function.update_of_ne hx] using congrFun heq x
    · simpa using congrFun heq v

private noncomputable def relevant [Fintype R] (scope : R → Finset V) (s : Finset V) (v : V) :
    Finset R := univ.filter fun r => v ∈ scope r ∧ scope r ⊆ s

theorem card_extensions_le [Fintype R] (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (s : Finset V) (v : V) :
    (extensions allowed scope pattern s v).card ≤ (good allowed scope pattern s).card +
      ∑ r ∈ relevant scope s v, (good allowed scope pattern (s \ scope r)).card := by
  classical
  let bad : R → Finset (V → Option C) := fun r =>
    (extensions allowed scope pattern s v).filter (fun f => Matches scope pattern f r)
  have hcover : extensions allowed scope pattern s v ⊆
      good allowed scope pattern s ∪ (relevant scope s v).biUnion bad := by
    intro f hf
    by_cases hg : f ∈ good allowed scope pattern s
    · exact mem_union_left _ hg
    obtain ⟨hvalid, hpre⟩ := mem_extensions.mp hf
    have hn : ¬ ∀ r, scope r ⊆ s → ¬ Matches scope pattern f r :=
      fun hall => hg (mem_good.mpr ⟨hvalid, hall⟩)
    push Not at hn
    obtain ⟨r, hrs, hrmatch⟩ := hn
    have hrv : v ∈ scope r := by
      by_contra hvr
      have hsub : scope r ⊆ s.erase v := fun x hx => mem_erase.mpr
        ⟨fun h => hvr (h ▸ hx), hrs hx⟩
      apply (mem_good.mp hpre).2 r hsub
      intro x hx
      simpa only [restrict, if_pos (hsub hx)] using hrmatch x hx
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨r, by simp [relevant, hrv, hrs], mem_filter.mpr ⟨hf, hrmatch⟩⟩)
  calc
    _ ≤ (good allowed scope pattern s ∪ (relevant scope s v).biUnion bad).card := card_le_card hcover
    _ ≤ (good allowed scope pattern s).card + ((relevant scope s v).biUnion bad).card := card_union_le ..
    _ ≤ (good allowed scope pattern s).card + ∑ r ∈ relevant scope s v, (bad r).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum fun r hr =>
      card_bad_fiber_le allowed scope pattern s v r ((mem_filter.mp hr).2.1)) _

omit [Fintype V] in
private theorem growth_iterate {g : Finset V → ℚ} {β : ℚ} (hβ : 0 ≤ β)
    {s t : Finset V} (hst : s ⊆ t)
    (hstep : ∀ u ⊆ t, ∀ v ∈ u, β * g (u.erase v) ≤ g u) :
    β ^ (t.card - s.card) * g s ≤ g t := by
  revert hst hstep
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro hst hstep
    by_cases heq : s = t
    · simp [heq]
    obtain ⟨v, hv, hvs⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hst, heq⟩)
    have hsub : s ⊆ t.erase v := fun x hx => mem_erase.mpr ⟨fun h => hvs (h ▸ hx), hst hx⟩
    have hprev := ih (t.erase v) (erase_ssubset hv) hsub
      (fun u hu => hstep u (hu.trans (erase_subset _ _)))
    have hc := card_erase_add_one hv
    have hle := card_le_card hsub
    have hpow : t.card - s.card = (t.erase v).card - s.card + 1 := by omega
    calc
      _ = β * (β ^ ((t.erase v).card - s.card) * g s) := by rw [hpow, pow_succ']; ring
      _ ≤ β * g (t.erase v) := mul_le_mul_of_nonneg_left hprev hβ
      _ ≤ g t := hstep t Subset.rfl v hv

private noncomputable def degree [Fintype R] (scope : R → Finset V) (v : V) : ℕ :=
  (univ.filter (fun r => v ∈ scope r)).card

/-- Finite uniform-scope forbidden patterns admit an assignment under the local counting bound. -/
theorem exists_assignment [Fintype R] (allowed : V → Finset C) (scope : R → Finset V)
    (pattern : R → V → Option C) (rank : ℕ) {β : ℚ} (hβ : 0 < β)
    (hscope : ∀ r, (scope r).card = rank + 1)
    (hbudget : ∀ v, β + (degree scope v : ℚ) / β ^ rank ≤ (allowed v).card) :
    ∃ f : V → Option C, Valid allowed univ f ∧ ∀ r, ¬ Matches scope pattern f r := by
  classical
  let g : Finset V → ℚ := fun s => (good allowed scope pattern s).card
  have hnonneg (s : Finset V) : 0 ≤ g s := Nat.cast_nonneg _
  have hgrow (s : Finset V) : ∀ v ∈ s, β * g (s.erase v) ≤ g s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro v hv
      let t := s.erase v
      have hsmall : t ⊂ s := erase_ssubset hv
      have hfiber (r : R) (hr : r ∈ relevant scope s v) :
          g (s \ scope r) ≤ g t / β ^ rank := by
        obtain ⟨hrv, hrs⟩ := (mem_filter.mp hr).2
        have hsub : s \ scope r ⊆ t := fun x hx => mem_erase.mpr
          ⟨fun h => (mem_sdiff.mp hx).2 (h.symm ▸ hrv), (mem_sdiff.mp hx).1⟩
        have hiter := growth_iterate (g := g) hβ.le hsub
          (fun u hu => ih u (Finset.ssubset_of_subset_of_ssubset hu hsmall))
        have htsize : t.card + 1 = s.card := card_erase_add_one hv
        have hssize := card_sdiff_add_card_eq_card hrs
        have hpower : t.card - (s \ scope r).card = rank := by
          rw [hscope] at hssize
          omega
        rw [hpower] at hiter
        exact (le_div_iff₀ (pow_pos hβ _)).2 (by simpa only [mul_comm] using hiter)
      have hdeg : (relevant scope s v).card ≤ degree scope v := card_le_card fun r hr =>
        mem_filter.mpr ⟨mem_univ r, (mem_filter.mp hr).2.1⟩
      have hsum : (∑ r ∈ relevant scope s v, g (s \ scope r)) ≤
          (degree scope v : ℚ) * (g t / β ^ rank) := by
        calc
          _ ≤ ∑ _r ∈ relevant scope s v, g t / β ^ rank := sum_le_sum hfiber
          _ = (relevant scope s v).card * (g t / β ^ rank) := by simp [nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg)
            (div_nonneg (hnonneg t) (pow_nonneg hβ.le _))
      have hlower : g t * (allowed v).card ≤ ((extensions allowed scope pattern s v).card : ℚ) := by
        simp only [g, t]
        exact_mod_cast card_extensions_ge allowed scope pattern s v hv
      have hupper : ((extensions allowed scope pattern s v).card : ℚ) ≤
          g s + ∑ r ∈ relevant scope s v, g (s \ scope r) := by
        simp only [g]
        exact_mod_cast card_extensions_le allowed scope pattern s v
      have hbudget' := mul_le_mul_of_nonneg_right (hbudget v) (hnonneg t)
      have hmul : (degree scope v : ℚ) * (g t / β ^ rank) =
          ((degree scope v : ℚ) / β ^ rank) * g t := by ring
      rw [hmul] at hsum
      rw [add_mul] at hbudget'
      linarith only [hsum, hlower, hupper, hbudget', mul_comm (g t) (allowed v).card]
  have hempty : (fun _ : V => (none : Option C)) ∈ good allowed scope pattern ∅ := by
    refine mem_good.mpr ⟨⟨by simp, by simp⟩, ?_⟩
    intro r hr _
    have hc := card_le_card hr
    rw [hscope] at hc
    simp at hc
  have hbase : 0 < g ∅ := by
    simp only [g]
    exact_mod_cast card_pos.mpr ⟨_, hempty⟩
  have hpos : 0 < g univ := (mul_pos (pow_pos hβ _) hbase).trans_le
    (growth_iterate hβ.le (empty_subset _) (fun u _ => hgrow u))
  have hcard : 0 < (good allowed scope pattern univ).card := by
    simp only [g] at hpos
    exact_mod_cast hpos
  obtain ⟨f, hf⟩ := card_pos.mp hcard
  exact ⟨f, (mem_good.mp hf).1, fun r => (mem_good.mp hf).2 r (subset_univ _)⟩

end Loop4.Erdos1159

namespace Loop4.Erdos1159

theorem transversal_budget {q h A s : ℕ} (hA : 0 < A)
    (hq : 4 ^ (2 * s + 2) * A ^ 2 ≤ q) (hh : h ^ (s + 1) ≤ A * q ^ s) :
    0 < (q : ℚ) / 2 ∧
      (q : ℚ) / 2 + ((q : ℚ) ^ 2 + q + 1) * (h : ℚ) ^ (2 * s + 2) /
        ((q : ℚ) / 2) ^ (2 * s + 2) ≤ (q : ℚ) + 2 - h := by
  let r := 2 * s + 2
  have hr : 2 ≤ r := by omega
  have hr' : 2 * (s + 1) = r := by omega
  have ha : (1 : ℚ) ≤ A := by exact_mod_cast hA
  have hQ : (4 : ℚ) ^ r * (A : ℚ) ^ 2 ≤ (q : ℚ) := by exact_mod_cast hq
  have hH : (h : ℚ) ^ (s + 1) ≤ (A : ℚ) * (q : ℚ) ^ s := by exact_mod_cast hh
  have hA2 : (A : ℚ) ≤ (A : ℚ) ^ 2 := by nlinarith only [ha]
  have hq16 : (16 : ℚ) ≤ q := by
    have hpow : (16 : ℚ) ≤ (4 : ℚ) ^ r := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 4) hr
      norm_num at h ⊢
      exact h
    have hone : (1 : ℚ) ≤ (A : ℚ) ^ 2 := ha.trans hA2
    calc
      _ ≤ (4 : ℚ) ^ r := hpow
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) hone).trans hQ
  have hβ : 0 < (q : ℚ) / 2 := by linarith only [hq16]
  refine ⟨hβ, ?_⟩
  have h16 : (16 : ℚ) ^ (s + 1) = (4 : ℚ) ^ r := by
    calc
      _ = ((4 : ℚ) ^ 2) ^ (s + 1) := by norm_num
      _ = _ := by rw [← pow_mul, hr']
  have hscaled : (16 : ℚ) ^ (s + 1) * A ≤ (q : ℚ) := by
    rw [h16]
    exact (mul_le_mul_of_nonneg_left hA2 (by positivity)).trans hQ
  have hsbound : (16 * (h : ℚ)) ^ (s + 1) ≤ (q : ℚ) ^ (s + 1) := by
    rw [mul_pow, pow_succ' (q : ℚ) s]
    exact (mul_le_mul_of_nonneg_left hH (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hscaled (by positivity))
  have hsmall : 16 * (h : ℚ) ≤ (q : ℚ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.succ_ne_zero s)).mp hsbound
  have hH2 : (h : ℚ) ^ r ≤ (A : ℚ) ^ 2 * (q : ℚ) ^ (2 * s) := by
    have h := pow_le_pow_left₀ (by positivity) hH 2
    rwa [← pow_mul, mul_pow, ← pow_mul, mul_comm (s + 1) 2, hr', mul_comm s 2] at h
  have hprod : (q : ℚ) ^ 2 * (h : ℚ) ^ r ≤ (A : ℚ) ^ 2 * (q : ℚ) ^ r := by
    calc
      _ ≤ (q : ℚ) ^ 2 * ((A : ℚ) ^ 2 * (q : ℚ) ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left hH2 (by positivity)
      _ = _ := by dsimp [r]; rw [pow_add]; ring
  have hrestore : (2 : ℚ) ^ r * ((q : ℚ) / 2) ^ r = (q : ℚ) ^ r := by
    rw [← mul_pow]
    congr 1
    ring
  have hratio : (q : ℚ) ^ 2 * (h : ℚ) ^ r / ((q : ℚ) / 2) ^ r ≤
      (A : ℚ) ^ 2 * (2 : ℚ) ^ r := by
    apply (div_le_iff₀ (pow_pos hβ r)).mpr
    rw [mul_assoc, hrestore]
    exact hprod
  have h2pow : (4 : ℚ) ≤ (2 : ℚ) ^ r := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hr
    norm_num at h ⊢
    exact h
  have h4pow : (4 : ℚ) ^ r = (2 : ℚ) ^ r * (2 : ℚ) ^ r := by rw [← mul_pow]; norm_num
  have hcap : (A : ℚ) ^ 2 * (2 : ℚ) ^ r ≤ (q : ℚ) / 4 := by
    have h := mul_le_mul_of_nonneg_right h2pow (show 0 ≤ (2 : ℚ) ^ r * (A : ℚ) ^ 2 by positivity)
    rw [h4pow] at hQ
    have h' : (4 : ℚ) * ((A : ℚ) ^ 2 * (2 : ℚ) ^ r) ≤ (q : ℚ) := by
      calc
        _ = 4 * ((2 : ℚ) ^ r * (A : ℚ) ^ 2) := by ring
        _ ≤ (2 : ℚ) ^ r * ((2 : ℚ) ^ r * (A : ℚ) ^ 2) := h
        _ ≤ _ := by rwa [← mul_assoc]
    linarith only [h']
  have hgeometry : (q : ℚ) ^ 2 + q + 1 ≤ (5 / 4 : ℚ) * (q : ℚ) ^ 2 := by
    have h : 0 ≤ (q : ℚ) * ((q : ℚ) - 16) := mul_nonneg (by positivity) (sub_nonneg.mpr hq16)
    nlinarith only [h, hq16]
  have hdegree : ((q : ℚ) ^ 2 + q + 1) * (h : ℚ) ^ r / ((q : ℚ) / 2) ^ r ≤
      (5 / 16 : ℚ) * (q : ℚ) := by
    calc
      _ ≤ ((5 / 4 : ℚ) * (q : ℚ) ^ 2) * (h : ℚ) ^ r / ((q : ℚ) / 2) ^ r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgeometry (by positivity)) (by positivity)
      _ = (5 / 4 : ℚ) * ((q : ℚ) ^ 2 * (h : ℚ) ^ r / ((q : ℚ) / 2) ^ r) := by ring
      _ ≤ (5 / 4 : ℚ) * ((q : ℚ) / 4) := mul_le_mul_of_nonneg_left (hratio.trans hcap) (by norm_num)
      _ = _ := by ring
  linarith only [hdegree, hsmall, hq16]

end Loop4.Erdos1159

open Configuration Finset
open scoped Classical

namespace Loop4.Erdos1159

section Incidence

variable {P L : Type*} [Membership P L] [HasPoints P L]

private noncomputable def intersection (l m : L) (h : l ≠ m) : P :=
  Classical.choose (HasPoints.existsUnique_point P L l m h).exists

private theorem intersection_mem (l m : L) (h : l ≠ m) :
    intersection (P := P) l m h ∈ l ∧ intersection (P := P) l m h ∈ m :=
  Classical.choose_spec (HasPoints.existsUnique_point P L l m h).exists

private theorem eq_intersection {p : P} {l m : L} (h : l ≠ m) (hl : p ∈ l) (hm : p ∈ m) :
    p = intersection (P := P) l m h :=
  (HasPoints.existsUnique_point P L l m h).unique ⟨hl, hm⟩ (intersection_mem l m h)

variable [Fintype P]

private noncomputable def blocked (H : Finset L) (l : H) : Finset P :=
  (H.erase l.val).attach.image fun m => intersection (P := P) l.val m.val (mem_erase.mp m.prop).1.symm

private noncomputable def choices (H : Finset L) (l : H) : Finset P :=
  (univ.filter (fun p : P => p ∈ l.val)) \ blocked (P := P) H l

private theorem choices_private {H : Finset L} {l : H} {p : P} (hp : p ∈ choices H l) :
    p ∈ l.val ∧ ∀ m ∈ H, m ≠ l.val → p ∉ m := by
  obtain ⟨hline, hblocked⟩ := mem_sdiff.mp hp
  have hl := (mem_filter.mp hline).2
  refine ⟨hl, fun m hm hml hpm => hblocked ?_⟩
  exact mem_image.mpr ⟨⟨m, mem_erase.mpr ⟨hml, hm⟩⟩, mem_attach _ _, eq_intersection hml.symm hl hpm |>.symm⟩

omit [HasPoints P L] in
private theorem card_on_line (l : L) :
    (univ.filter (fun p : P => p ∈ l)).card = pointCount P l := by
  rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Incidence

section Projective

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

private theorem choices_card_add (H : Finset L) (l : H) :
    ProjectivePlane.order P L + 2 ≤ (choices (P := P) H l).card + H.card := by
  have hb : (blocked (P := P) H l).card ≤ (H.erase l.val).card :=
    card_image_le.trans_eq card_attach
  have hline := card_le_card_sdiff_add_card
    (s := univ.filter (fun p : P => p ∈ l.val)) (t := blocked (P := P) H l)
  rw [card_on_line, ProjectivePlane.pointCount_eq] at hline
  change _ ≤ (choices (P := P) H l).card + (blocked (P := P) H l).card at hline
  have herase := card_erase_add_one l.prop
  omega

end Projective

private abbrev Rule {L : Type*} (H : Finset L) (rank : ℕ) :=
  {s : Finset H // s.card = rank + 1} × {l : L // l ∉ H}

private def scope {L : Type*} {H : Finset L} {rank : ℕ} (r : Rule H rank) : Finset H := r.1.val

private noncomputable def values {P L : Type*} [Membership P L] [HasPoints P L]
    {H : Finset L} {rank : ℕ} (r : Rule H rank) (l : H) : Option P :=
  some (intersection l.val r.2.val (fun h => r.2.prop (h ▸ l.prop)))

private theorem rule_count {L : Type*} [Fintype L] (H : Finset L) (rank : ℕ) (v : H) :
    (univ.filter (fun r : Rule H rank => v ∈ scope r)).card ≤ H.card ^ rank * Fintype.card L := by
  classical
  have hinj : (univ.filter (fun r : Rule H rank => v ∈ scope r)).card ≤
      ((univ.powersetCard rank : Finset (Finset H)) ×ˢ (univ : Finset L)).card := by
    apply card_le_card_of_injOn (fun r : Rule H rank => ((scope r).erase v, r.2.val))
    · intro r hr
      have hv := (mem_filter.mp hr).2
      have hcard := card_erase_add_one hv
      have hscope : (scope r).card = rank + 1 := r.1.prop
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        change ((scope r).erase v).card = rank
        omega⟩, mem_univ _⟩
    · intro r hr t ht hrt
      have hv := (mem_filter.mp hr).2
      have hw := (mem_filter.mp ht).2
      have heq : (scope r).erase v = (scope t).erase v := congrArg Prod.fst hrt
      apply Prod.ext
      · apply Subtype.ext
        change scope r = scope t
        rw [← insert_erase hv, ← insert_erase hw, heq]
      · exact Subtype.ext (congrArg Prod.snd hrt)
  rw [card_product, card_powersetCard, card_univ, Fintype.card_coe, card_univ] at hinj
  exact hinj.trans (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

end Loop4.Erdos1159

open Configuration Finset
open scoped Classical

namespace Loop4.Erdos1159

theorem private_transversal (P L : Type) [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (s A : ℕ) (H : Finset L)
    (hlarge : 4 ^ (2 * s + 2) * A ^ 2 ≤ ProjectivePlane.order P L)
    (hsmall : H.card ^ (s + 1) ≤ A * (ProjectivePlane.order P L) ^ s) :
    ∃ B : Finset P, B.card = H.card ∧ (∀ l ∈ H, (B.filter (· ∈ l)).card = 1) ∧
      ∀ l : L, (B.filter (· ∈ l)).card ≤ 2 * s + 2 := by
  classical
  by_cases hA : A = 0
  · have hzero : H.card = 0 := by
      by_contra hn
      have hpos : 0 < H.card ^ (s + 1) := pow_pos (Nat.pos_of_ne_zero hn) _
      have hzero : H.card ^ (s + 1) ≤ 0 := by simpa [hA] using hsmall
      omega
    subst A
    rw [card_eq_zero.mp hzero]
    exact ⟨∅, by simp⟩
  let q := ProjectivePlane.order P L
  let rank := 2 * s + 2
  have ⟨hβ, hnum⟩ := transversal_budget (Nat.pos_of_ne_zero hA) hlarge hsmall
  have hscope (r : Rule H rank) : (scope r).card = rank + 1 := r.1.prop
  have hbudget (v : H) : (q : ℚ) / 2 + (degree (scope (H := H) (rank := rank)) v : ℚ) /
      ((q : ℚ) / 2) ^ rank ≤ (choices (P := P) H v).card := by
    have hdNat := rule_count H rank v
    rw [ProjectivePlane.card_lines P L] at hdNat
    have hd : (degree (scope (H := H) (rank := rank)) v : ℚ) ≤
        (H.card : ℚ) ^ rank * ((q : ℚ) ^ 2 + q + 1) := by
      simp only [degree, q]
      exact_mod_cast hdNat
    have hmax : (q : ℚ) + 2 - (H.card : ℚ) ≤ (choices (P := P) H v).card := by
      have hv : (q : ℚ) + 2 ≤ (choices (P := P) H v).card + (H.card : ℚ) := by
        dsimp [q]
        exact_mod_cast choices_card_add (P := P) H v
      linarith only [hv]
    rw [mul_comm] at hd
    calc
      _ ≤ (q : ℚ) / 2 + ((q : ℚ) ^ 2 + q + 1) * (H.card : ℚ) ^ rank / ((q : ℚ) / 2) ^ rank :=
        add_le_add (le_refl _) (div_le_div_of_nonneg_right hd (pow_nonneg hβ.le rank))
      _ ≤ _ := hnum.trans hmax
  obtain ⟨f, hf, hbad⟩ := exists_assignment (choices (P := P) H) scope values rank hβ hscope hbudget
  choose select hchoice hselect using fun l : H => hf.1 l (mem_univ l)
  have hp (l : H) := choices_private (hchoice l)
  have hsec {l : H} {m : L} (hm : m ∈ H) (h : select l ∈ m) : l.val = m := by
    by_contra hne
    exact (hp l).2 m hm (fun heq => hne heq.symm) h
  have hinj : Function.Injective select := by
    intro l m heq
    apply Subtype.ext
    apply hsec m.prop
    rw [heq]
    exact (hp m).1
  let B := univ.image select
  have hcount (m : L) : (B.filter (· ∈ m)).card =
      ((univ : Finset H).filter (fun l => select l ∈ m)).card := by
    rw [show B = univ.image select from rfl, filter_image, card_image_of_injective _ hinj]
  have hhit (m : L) (hm : m ∈ H) : (B.filter (· ∈ m)).card = 1 := by
    rw [hcount]
    apply card_eq_one.mpr
    refine ⟨⟨m, hm⟩, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => Subtype.ext (hsec hm h), fun h => h ▸ (hp ⟨m, hm⟩).1⟩
  refine ⟨B, ?_, hhit, ?_⟩
  · rw [show B = univ.image select from rfl, card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
  intro m
  by_cases hm : m ∈ H
  · rw [hhit m hm]
    omega
  · rw [hcount]
    by_contra htoo
    have hmcard : rank + 1 ≤ ((univ : Finset H).filter (fun l => select l ∈ m)).card := by omega
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hmcard
    let r : Rule H rank := (⟨T, hcard⟩, ⟨m, hm⟩)
    apply hbad r
    intro l hl
    have hlT : l ∈ T := hl
    have hlm := (mem_filter.mp (hT hlT)).2
    rw [hselect l]
    exact congrArg some (eq_intersection (l := l.val) (m := m)
      (fun heq => hm (heq ▸ l.prop)) (hp l).1 hlm)

end Loop4.Erdos1159

namespace OMA.Erdos1159R3Algebraic

open Configuration Projectivization Matrix Polynomial Finset
open scoped LinearAlgebra.Projectivization Polynomial Classical

private theorem vec_ne_zero_0 {K : Type*} [Field K] (x y : K) :
    (![(1 : K), x, y] : Fin 3 → K) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

private theorem vec_ne_zero_1 {K : Type*} [Field K] :
    (![(0 : K), 1, 0] : Fin 3 → K) ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1

private theorem vec_ne_zero_2 {K : Type*} [Field K] :
    (![(0 : K), 0, 1] : Fin 3 → K) ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  simp at h2

private theorem dot3 {K : Type*} [Field K] (a b c d e f : K) :
    (![a, b, c] : Fin 3 → K) ⬝ᵥ ![d, e, f] = a * d + b * e + c * f := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem mem_mk_iff {K : Type*} [Field K] {v w : Fin 3 → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk K v hv ∈ mk K w hw ↔ v ⬝ᵥ w = 0 := by
  rw [Configuration.ofField.mem_iff, Projectivization.orthogonal_mk hv hw]

private theorem mk_affine_eq_iff {K : Type*} [Field K] {x y x' y' : K} :
    mk K (![1, x, y] : Fin 3 → K) (vec_ne_zero_0 x y) =
      mk K (![1, x', y'] : Fin 3 → K) (vec_ne_zero_0 x' y') ↔ x = x' ∧ y = y' := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val_two,
      mul_one] at h0 h1 h2
    rw [h0, one_mul] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, by ext i; fin_cases i <;> simp⟩

private theorem mk_010_ne_affine {K : Type*} [Field K] (x y : K) :
    mk K (![0, 1, 0] : Fin 3 → K) vec_ne_zero_1 ≠
      mk K (![1, x, y] : Fin 3 → K) (vec_ne_zero_0 x y) := by
  intro h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, mul_one] at h0 h1
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- The order of the Desarguesian projective plane `PG(2, K)` equals `Fintype.card K`. -/
theorem order_ofField (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = Fintype.card K := by
  let l₀ : ℙ K (Fin 3 → K) := mk K ![0, 0, 1] vec_ne_zero_2
  have hpc := ProjectivePlane.pointCount_eq (P := ℙ K (Fin 3 → K)) l₀
  have heq : Nat.card {v : ℙ K (Fin 3 → K) // v ∈ l₀} = Fintype.card K + 1 := by
    let f : Option K → {v : ℙ K (Fin 3 → K) // v ∈ l₀} := fun o =>
      match o with
      | none => ⟨mk K ![0, 1, 0] vec_ne_zero_1, by
          rw [mem_mk_iff, dot3]; ring⟩
      | some x => ⟨mk K ![1, x, 0] (vec_ne_zero_0 x 0), by
          rw [mem_mk_iff, dot3]; ring⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro o₁ o₂ h
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some x =>
            exfalso
            exact mk_010_ne_affine x 0 (congrArg Subtype.val h)
        | some x₁ =>
          cases o₂ with
          | none =>
            exfalso
            exact mk_010_ne_affine x₁ 0 (congrArg Subtype.val h).symm
          | some x₂ =>
            have hx := (mk_affine_eq_iff.mp (congrArg Subtype.val h)).1
            exact congrArg some hx
      · rintro ⟨v, hv⟩
        induction v using Projectivization.ind with
        | h w hw =>
          have hw2 : w 2 = 0 := by
            rw [mem_mk_iff] at hv
            have hd : w ⬝ᵥ ![0, 0, 1] = w 2 := by
              simp [dotProduct, Fin.sum_univ_three]
            exact hd.symm.trans hv
          by_cases hw0 : w 0 = 0
          · have hw1 : w 1 ≠ 0 := by
              intro h1
              apply hw
              ext i
              fin_cases i <;> simp [hw0, h1, hw2]
            refine ⟨none, Subtype.ext ?_⟩
            rw [Projectivization.mk_eq_mk_iff']
            refine ⟨(w 1)⁻¹, ?_⟩
            ext i
            fin_cases i <;> simp [hw0, hw2, inv_mul_cancel₀ hw1]
          · refine ⟨some (w 1 / w 0), Subtype.ext ?_⟩
            rw [Projectivization.mk_eq_mk_iff']
            refine ⟨(w 0)⁻¹, ?_⟩
            ext i
            fin_cases i
            · simp [inv_mul_cancel₀ hw0]
            · simp [div_eq_mul_inv]; ring
            · simp [hw2]
    have hcard := Nat.card_congr (Equiv.ofBijective f hbij)
    rw [← hcard, Nat.card_eq_fintype_card, Fintype.card_option]
  rw [pointCount] at hpc
  omega

/-- Cardinality of the solution set of `x ^ p - α * x = β` is at most `p` when `2 < p`. -/
private theorem card_frobenius_roots_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p : ℕ} (hp : 2 < p) (α β : K) :
    ({x : K | x ^ p - α * x = β}).ncard ≤ p := by
  let poly : K[X] := X ^ p - C α * X - C β
  have hdeg_tail : (C α * X + C β).natDegree < p := by
    calc (C α * X + C β).natDegree
        ≤ max (C α * X).natDegree (C β).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ max 1 0 := by
          apply max_le_max
          · calc (C α * X).natDegree ≤ (C α).natDegree + X.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 1 := by simp [Polynomial.natDegree_C]
              _ = 1 := by omega
          · simp [Polynomial.natDegree_C]
      _ < p := by omega
  have hpoly_eq : poly = X ^ p - (C α * X + C β) := by dsimp [poly]; ring
  have hdeg : poly.natDegree = p := by
    rw [hpoly_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hdeg_tail),
      Polynomial.natDegree_X_pow]
  have hne : poly ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : {x : K | x ^ p - α * x = β} ⊆ (poly.roots.toFinset : Set K) := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Polynomial.IsRoot.def, poly]
    simp [hx]
  calc ({x : K | x ^ p - α * x = β}).ncard
      ≤ (poly.roots.toFinset : Set K).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = poly.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := Polynomial.card_roots' poly
    _ = p := hdeg

/-- Cardinality of the solution set of `a * x ^ 2 + b * x + c = 0` is at most `2` when `a ≠ 0`. -/
private theorem card_quad_roots_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {a b c : K} (ha : a ≠ 0) :
    ({x : K | a * x ^ 2 + b * x + c = 0}).ncard ≤ 2 := by
  let poly : K[X] := C a * X ^ 2 + C b * X + C c
  have hdeg_ca : (C a * X ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X_pow]
  have hdeg_tail : (C b * X + C c).natDegree < 2 := by
    calc (C b * X + C c).natDegree
        ≤ max (C b * X).natDegree (C c).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ max 1 0 := by
          apply max_le_max
          · calc (C b * X).natDegree ≤ (C b).natDegree + X.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 1 := by simp [Polynomial.natDegree_C]
              _ = 1 := by omega
          · simp [Polynomial.natDegree_C]
      _ < 2 := by decide
  have hpoly_eq : poly = C a * X ^ 2 + (C b * X + C c) := by dsimp [poly]; ring
  have hdeg : poly.natDegree = 2 := by
    rw [hpoly_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg_ca]
  have hne : poly ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : {x : K | a * x ^ 2 + b * x + c = 0} ⊆ (poly.roots.toFinset : Set K) := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Polynomial.IsRoot.def, poly]
    simp [hx]
  calc ({x : K | a * x ^ 2 + b * x + c = 0}).ncard
      ≤ (poly.roots.toFinset : Set K).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = poly.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ poly.roots.card := Multiset.toFinset_card_le _
    _ ≤ poly.natDegree := Polynomial.card_roots' poly
    _ = 2 := hdeg

/-- Boros (1988) and Bruen-Fisher (1974, Theorem 12): for every finite field `K` of odd
prime characteristic `p`, `PG(2, K)` admits a `(1, p + 1)`-blocking set. -/
theorem boros_odd_char_blocking (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hp : 2 < ringChar K) :
    ∃ S : Set (ℙ K (Fin 3 → K)), ∀ l : ℙ K (Fin 3 → K),
      1 ≤ (S ∩ {v | v ∈ l}).ncard ∧ (S ∩ {v | v ∈ l}).ncard ≤ ringChar K + 1 := by
  set p := ringChar K with hp_def
  have hcharp : CharP K p := ringChar.charP K
  have hprime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right (by omega)
  have hfact : Fact p.Prime := ⟨hprime⟩
  have hodd : Odd p := hprime.odd_of_ne_two (by omega)
  have heven : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hneg1 : (-1 : K) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : K) = 0 := by
      have h11 : (1 : K) + 1 = 0 := by
        calc (1 : K) + 1 = (-1) + 1 := congrArg (· + 1) h.symm
          _ = 0 := neg_add_cancel 1
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using h11
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hex_t : ∃ t : K, t ≠ 0 ∧ ∀ x : K, x ≠ 0 → x ^ (p - 1) ≠ t := by
    let φ : Kˣ → Kˣ := fun u => u ^ (p - 1)
    have hnotinj : ¬ Function.Injective φ := by
      intro hinj
      have heq : φ (-1) = φ 1 := by
        dsimp [φ]
        rw [one_pow, Even.neg_one_pow heven]
      have hunit : (-1 : Kˣ) = 1 := hinj heq
      exact hneg1 (congrArg Units.val hunit)
    have hnotsurj : ¬ Function.Surjective φ := fun h =>
      hnotinj ((Finite.injective_iff_surjective (f := φ)).mpr h)
    unfold Function.Surjective at hnotsurj
    push Not at hnotsurj
    obtain ⟨u, hu⟩ := hnotsurj
    refine ⟨u.val, u.ne_zero, fun x hx hpow => ?_⟩
    apply hu (Units.mk0 x hx)
    apply Units.ext
    simpa [φ] using hpow
  obtain ⟨t, ht0, ht_nonpow⟩ := hex_t
  let Pinf : ℙ K (Fin 3 → K) := mk K ![0, 0, 1] vec_ne_zero_2
  let ptA : K → ℙ K (Fin 3 → K) := fun x => mk K ![1, x, x ^ p] (vec_ne_zero_0 x (x ^ p))
  let ptB : K → ℙ K (Fin 3 → K) := fun x => mk K ![1, x, t * x ^ p] (vec_ne_zero_0 x (t * x ^ p))
  let S : Set (ℙ K (Fin 3 → K)) := {Pinf} ∪ Set.range ptA ∪ Set.range ptB
  refine ⟨S, fun l => ?_⟩
  induction l using Projectivization.ind with
  | h w hw =>
    let a := w 0
    let b := w 1
    let c := w 2
    have hw_eq : w = ![a, b, c] := by ext i; fin_cases i <;> rfl
    have hPinf_mem : Pinf ∈ mk K w hw ↔ c = 0 := by
      rw [mem_mk_iff, hw_eq, dot3]
      simp
    have hptA_mem (x : K) : ptA x ∈ mk K w hw ↔ a + b * x + c * x ^ p = 0 := by
      rw [mem_mk_iff, hw_eq, dot3]
      simp [mul_comm]
    have hptB_mem (x : K) : ptB x ∈ mk K w hw ↔ a + b * x + c * (t * x ^ p) = 0 := by
      rw [mem_mk_iff, hw_eq, dot3]
      simp [mul_comm, mul_assoc]
    by_cases hc : c = 0
    · have hPin : Pinf ∈ S ∩ {v | v ∈ mk K w hw} :=
        ⟨Or.inl (Or.inl rfl), hPinf_mem.mpr hc⟩
      have hlo : 1 ≤ (S ∩ {v | v ∈ mk K w hw}).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨Pinf, hPin⟩
      refine ⟨hlo, ?_⟩
      by_cases hb : b = 0
      · have ha : a ≠ 0 := by
          intro ha0
          apply hw
          rw [hw_eq, ha0, hb, hc]
          ext i; fin_cases i <;> rfl
        have hsub : S ∩ {v | v ∈ mk K w hw} ⊆ {Pinf} := by
          rintro v ⟨hvS, hvl⟩
          change v ∈ mk K w hw at hvl
          rcases hvS with (rfl | ⟨x, rfl⟩) | ⟨x, rfl⟩
          · exact rfl
          · exfalso; rw [hptA_mem, hb, hc] at hvl; simp at hvl; exact ha hvl
          · exfalso; rw [hptB_mem, hb, hc] at hvl; simp at hvl; exact ha hvl
        calc (S ∩ {v | v ∈ mk K w hw}).ncard
            ≤ ({Pinf} : Set _).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
          _ ≤ p + 1 := by omega
      · let x₀ : K := -a / b
        have hsub : S ∩ {v | v ∈ mk K w hw} ⊆ {Pinf, ptA x₀, ptB x₀} := by
          rintro v ⟨hvS, hvl⟩
          change v ∈ mk K w hw at hvl
          rcases hvS with (rfl | ⟨x, rfl⟩) | ⟨x, rfl⟩
          · exact Or.inl rfl
          · right; left
            rw [hptA_mem, hc] at hvl
            have hx : x = x₀ := by
              dsimp [x₀]
              have h1 : b * x = -a := by
                have : a + b * x = 0 := by simpa using hvl
                exact eq_neg_of_add_eq_zero_right this
              rw [eq_div_iff hb, mul_comm, h1]
            rw [hx]
          · right; right
            rw [hptB_mem, hc] at hvl
            have hx : x = x₀ := by
              dsimp [x₀]
              have h1 : b * x = -a := by
                have : a + b * x = 0 := by simpa using hvl
                exact eq_neg_of_add_eq_zero_right this
              rw [eq_div_iff hb, mul_comm, h1]
            rw [hx]
            rfl
        calc (S ∩ {v | v ∈ mk K w hw}).ncard
            ≤ ({Pinf, ptA x₀, ptB x₀} : Set _).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ 3 := by
              calc ({Pinf, ptA x₀, ptB x₀} : Set _).ncard
                  ≤ ({Pinf} : Set _).ncard + ({ptA x₀, ptB x₀} : Set _).ncard :=
                    Set.ncard_union_le _ _
                _ ≤ 1 + (({ptA x₀} : Set _).ncard + ({ptB x₀} : Set _).ncard) := by
                    rw [Set.ncard_singleton]
                    exact Nat.add_le_add_left (Set.ncard_union_le _ _) 1
                _ = 3 := by simp
          _ ≤ p + 1 := by omega
    · let α₁ : K := -(b / c)
      let β₁ : K := -(a / c)
      let α₂ : K := -(b / (c * t))
      let β₂ : K := -(a / (c * t))
      let T₁ : Set K := {x : K | x ^ p - α₁ * x = β₁}
      let T₂ : Set K := {x : K | x ^ p - α₂ * x = β₂}
      have hA_iff (x : K) : ptA x ∈ mk K w hw ↔ x ∈ T₁ := by
        rw [hptA_mem]
        simp only [T₁, α₁, β₁, Set.mem_ofPred_eq]
        constructor
        · intro h
          have h1 : c * (x ^ p - -(b / c) * x - -(a / c)) = 0 := by
            have : c * (x ^ p - -(b / c) * x - -(a / c)) = a + b * x + c * x ^ p := by
              field_simp [hc]; ring
            rw [this, h]
          have h2 := (mul_eq_zero.mp h1).resolve_left hc
          exact sub_eq_zero.mp h2
        · intro h
          have h1 : x ^ p - -(b / c) * x - -(a / c) = 0 := sub_eq_zero.mpr h
          have h2 : a + b * x + c * x ^ p = c * (x ^ p - -(b / c) * x - -(a / c)) := by
            field_simp [hc]; ring
          rw [h2, h1, mul_zero]
      have hct : c * t ≠ 0 := mul_ne_zero hc ht0
      have hB_iff (x : K) : ptB x ∈ mk K w hw ↔ x ∈ T₂ := by
        rw [hptB_mem]
        simp only [T₂, α₂, β₂, Set.mem_ofPred_eq]
        constructor
        · intro h
          have h1 : (c * t) * (x ^ p - -(b / (c * t)) * x - -(a / (c * t))) = 0 := by
            have : (c * t) * (x ^ p - -(b / (c * t)) * x - -(a / (c * t))) =
                a + b * x + c * (t * x ^ p) := by
              field_simp [hct]; ring
            rw [this, h]
          have h2 := (mul_eq_zero.mp h1).resolve_left hct
          exact sub_eq_zero.mp h2
        · intro h
          have h1 : x ^ p - -(b / (c * t)) * x - -(a / (c * t)) = 0 := sub_eq_zero.mpr h
          have h2 : a + b * x + c * (t * x ^ p) =
              (c * t) * (x ^ p - -(b / (c * t)) * x - -(a / (c * t))) := by
            field_simp [hct]; ring
          rw [h2, h1, mul_zero]
      have hsub : S ∩ {v | v ∈ mk K w hw} ⊆ ptA '' T₁ ∪ ptB '' T₂ := by
        rintro v ⟨hvS, hvl⟩
        rcases hvS with (rfl | ⟨x, rfl⟩) | ⟨x, rfl⟩
        · exact (hc (hPinf_mem.mp hvl)).elim
        · exact Or.inl ⟨x, (hA_iff x).mp hvl, rfl⟩
        · exact Or.inr ⟨x, (hB_iff x).mp hvl, rfl⟩
      have hbij_card (α β : K) (hno : ∀ x : K, x ≠ 0 → x ^ (p - 1) ≠ α) :
          ({x : K | x ^ p - α * x = β}).ncard = 1 ∧ ({x : K | x ^ p - α * x = β}).Nonempty := by
        let g : K →+ K :=
          { toFun := fun x => x ^ p - α * x
            map_zero' := by simp [zero_pow (by omega : p ≠ 0)]
            map_add' := fun x y => by rw [add_pow_char]; ring }
        have hinj : Function.Injective g := by
          rw [injective_iff_map_eq_zero]
          intro x hx
          by_contra hx0
          have heq : x ^ p = α * x := sub_eq_zero.mp hx
          have hp1 : x ^ p = x ^ (p - 1) * x := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
          rw [hp1] at heq
          exact hno x hx0 (mul_right_cancel₀ hx0 heq)
        have hsurj : Function.Surjective g := (Finite.injective_iff_surjective (f := g)).mp hinj
        obtain ⟨x₀, hx₀⟩ := hsurj β
        have hset : {x : K | x ^ p - α * x = β} = {x₀} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun h => hinj (h.trans hx₀.symm), fun h => h ▸ hx₀⟩
        rw [hset]
        exact ⟨Set.ncard_singleton x₀, ⟨x₀, rfl⟩⟩
      have hnotboth : (∀ x : K, x ≠ 0 → x ^ (p - 1) ≠ α₁) ∨ (∀ x : K, x ≠ 0 → x ^ (p - 1) ≠ α₂) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨x₁, hx₁0, hx₁⟩, ⟨x₂, hx₂0, hx₂⟩⟩ := hboth
        have hα₁ : α₁ ≠ 0 := by rw [← hx₁]; exact pow_ne_zero _ hx₁0
        have hb0 : b ≠ 0 := by
          intro hb'
          apply hα₁
          simp [α₁, hb']
        have hrat : α₁ / α₂ = t := by
          dsimp [α₁, α₂]
          field_simp [hc, ht0, hb0]
        have hpow : (x₁ / x₂) ^ (p - 1) = t := by
          rw [div_pow, hx₁, hx₂, hrat]
        exact ht_nonpow (x₁ / x₂) (div_ne_zero hx₁0 hx₂0) hpow
      rcases hnotboth with h1 | h2
      · obtain ⟨hcard1, ⟨x₀, hx₀⟩⟩ := hbij_card α₁ β₁ h1
        have hmem : ptA x₀ ∈ S ∩ {v | v ∈ mk K w hw} :=
          ⟨Or.inl (Or.inr ⟨x₀, rfl⟩), (hA_iff x₀).mpr hx₀⟩
        refine ⟨(Set.ncard_pos (Set.toFinite _)).mpr ⟨ptA x₀, hmem⟩, ?_⟩
        calc (S ∩ {v | v ∈ mk K w hw}).ncard
            ≤ (ptA '' T₁ ∪ ptB '' T₂).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (ptA '' T₁).ncard + (ptB '' T₂).ncard := Set.ncard_union_le _ _
          _ ≤ T₁.ncard + T₂.ncard := Nat.add_le_add Set.ncard_image_le Set.ncard_image_le
          _ ≤ 1 + p := Nat.add_le_add hcard1.le (card_frobenius_roots_le hp α₂ β₂)
          _ = p + 1 := Nat.add_comm 1 p
      · obtain ⟨hcard2, ⟨x₀, hx₀⟩⟩ := hbij_card α₂ β₂ h2
        have hmem : ptB x₀ ∈ S ∩ {v | v ∈ mk K w hw} :=
          ⟨Or.inr ⟨x₀, rfl⟩, (hB_iff x₀).mpr hx₀⟩
        refine ⟨(Set.ncard_pos (Set.toFinite _)).mpr ⟨ptB x₀, hmem⟩, ?_⟩
        calc (S ∩ {v | v ∈ mk K w hw}).ncard
            ≤ (ptA '' T₁ ∪ ptB '' T₂).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (ptA '' T₁).ncard + (ptB '' T₂).ncard := Set.ncard_union_le _ _
          _ ≤ T₁.ncard + T₂.ncard := Nat.add_le_add Set.ncard_image_le Set.ncard_image_le
          _ ≤ p + 1 := Nat.add_le_add (card_frobenius_roots_le hp α₁ β₁) hcard2.le

/-- Artin-Schreier index-2 sum lemma in characteristic 2: for `ψ(y) = y^2 + y`, if
`w₁ + w₂ + w₃ = 0`, at least one `wᵢ` lies in the range of `ψ`. -/
private theorem char_two_artin_schreier_triple {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] {w₁ w₂ w₃ : K} (hsum : w₁ + w₂ + w₃ = 0) :
    (∃ y : K, y ^ 2 + y = w₁) ∨ (∃ y : K, y ^ 2 + y = w₂) ∨ (∃ y : K, y ^ 2 + y = w₃) := by
  let ψ : K →+ K :=
    { toFun := fun y => y ^ 2 + y
      map_zero' := by simp
      map_add' := fun x y => by
        rw [add_pow_char]
        ring }
  have hker_eq : (ψ.ker : Set K) = {0, 1} := by
    ext y
    change y ^ 2 + y = 0 ↔ y = 0 ∨ y = 1
    have hfac : y ^ 2 + y = y * (y + 1) := by ring
    rw [hfac, mul_eq_zero]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · right
        have h1 : y = -1 := eq_neg_of_add_eq_zero_left h
        rwa [CharTwo.neg_eq] at h1
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · right; exact CharTwo.add_self_eq_zero 1
  have hker_card : Nat.card ψ.ker = 2 := by
    let e : Bool ≃ ψ.ker :=
      { toFun := fun b =>
          if b then ⟨1, by change (1 : K) ^ 2 + 1 = 0; simpa using CharTwo.add_self_eq_zero (1 : K)⟩
          else ⟨0, by change (0 : K) ^ 2 + 0 = 0; simp⟩
        invFun := fun y => decide (y.1 = 1)
        left_inv := fun b => by cases b <;> simp [zero_ne_one]
        right_inv := fun ⟨y, hy⟩ => by
          have hmem : y ∈ ({0, 1} : Set K) := hker_eq ▸ hy
          rcases hmem with rfl | rfl <;> simp [zero_ne_one] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hrange_mul : Nat.card ψ.range * Nat.card ψ.ker = Nat.card K := by
    have heq := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
    rw [← heq]
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker
    exact hlag.symm
  have hquot_mul : Nat.card (K ⧸ ψ.range) * Nat.card ψ.range = Nat.card K :=
    (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.range).symm
  have hrange_pos : 0 < Nat.card ψ.range := Nat.card_pos
  have hquot_card : Nat.card (K ⧸ ψ.range) = 2 := by
    have h : Nat.card (K ⧸ ψ.range) * Nat.card ψ.range = 2 * Nat.card ψ.range := by
      rw [hquot_mul, ← hrange_mul, hker_card, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hrange_pos h
  by_contra hnone
  push Not at hnone
  obtain ⟨h1, h2, h3⟩ := hnone
  let q := QuotientAddGroup.mk' ψ.range
  have hq1 : q w₁ ≠ 0 := by
    intro h0
    have hmem : w₁ ∈ ψ.range := (QuotientAddGroup.eq_zero_iff w₁).mp h0
    obtain ⟨y, hy⟩ := hmem
    exact h1 y hy
  have hq2 : q w₂ ≠ 0 := by
    intro h0
    have hmem : w₂ ∈ ψ.range := (QuotientAddGroup.eq_zero_iff w₂).mp h0
    obtain ⟨y, hy⟩ := hmem
    exact h2 y hy
  have hq12 : q w₁ = q w₂ := by
    by_contra hne
    have hcard3 : 3 ≤ (({0, q w₁, q w₂} : Set (K ⧸ ψ.range))).ncard := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair hne]
      simp [hq1.symm, hq2.symm]
    have hle : ({0, q w₁, q w₂} : Set (K ⧸ ψ.range)).ncard ≤ Nat.card (K ⧸ ψ.range) :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _) |>.trans (by rw [Set.ncard_univ])
    omega
  have hq12_zero : q (w₁ + w₂) = 0 := by
    rw [map_add, ← hq12, ← map_add, CharTwo.add_self_eq_zero, map_zero]
  have hq3 : q w₃ = 0 := by
    have h0 : q (w₁ + w₂ + w₃) = 0 := by rw [hsum, map_zero]
    rw [map_add, hq12_zero, zero_add] at h0
    exact h0
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff w₃).mp hq3
  exact h3 y hy

/-- Illes-Szonyi-Wettl (1991): for every finite field `K` of characteristic `2`, `PG(2, K)`
admits a `(1, 6)`-blocking set. -/
theorem char_two_blocking (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (h2 : ringChar K = 2) :
    ∃ S : Set (ℙ K (Fin 3 → K)), ∀ l : ℙ K (Fin 3 → K),
      1 ≤ (S ∩ {v | v ∈ l}).ncard ∧ (S ∩ {v | v ∈ l}).ncard ≤ 6 := by
  have : CharP K 2 := h2 ▸ ringChar.charP K
  by_cases hsmall : Fintype.card K ≤ 2
  · refine ⟨Set.univ, fun l => ?_⟩
    rw [Set.univ_inter]
    have hpc := ProjectivePlane.pointCount_eq (P := ℙ K (Fin 3 → K)) l
    rw [order_ofField K] at hpc
    have hnc : ({v : ℙ K (Fin 3 → K) | v ∈ l}).ncard = Fintype.card K + 1 := by
      rw [← hpc, pointCount, Set.ncard_def, ← Set.coe_ofPred]
      rfl
    omega
  · have hlt : 2 < Fintype.card K := by omega
    have hex_t : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
      have hcard : ({(0 : K), 1} : Finset K).card < (Finset.univ : Finset K).card := by
        rw [Finset.card_univ, Finset.card_pair zero_ne_one]
        exact hlt
      obtain ⟨t, _, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      exact ⟨t, ht.1, ht.2⟩
    obtain ⟨t, ht0, ht1⟩ := hex_t
    let c₁ : K := 1
    let c₂ : K := t
    let c₃ : K := 1 + t
    have hc₁ : c₁ ≠ 0 := one_ne_zero
    have hc₂ : c₂ ≠ 0 := ht0
    have hc₃ : c₃ ≠ 0 := by
      intro h0
      have h1 : t = -1 := eq_neg_of_add_eq_zero_right h0
      rw [CharTwo.neg_eq] at h1
      exact ht1 h1
    have hc_sum : c₁ + c₂ + c₃ = 0 := by
      dsimp [c₁, c₂, c₃]
      have h1 : (1 : K) + t + (1 + t) = (1 + 1) + (t + t) := by ring
      rw [h1, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
    let Pinf : ℙ K (Fin 3 → K) := mk K ![0, 0, 1] vec_ne_zero_2
    let pt : K → K → ℙ K (Fin 3 → K) := fun u x => mk K ![1, x, u * x ^ 2] (vec_ne_zero_0 x (u * x ^ 2))
    let S : Set (ℙ K (Fin 3 → K)) :=
      {Pinf} ∪ Set.range (pt c₁) ∪ Set.range (pt c₂) ∪ Set.range (pt c₃)
    refine ⟨S, fun l => ?_⟩
    induction l using Projectivization.ind with
    | h w hw =>
      let a := w 0
      let b := w 1
      let c := w 2
      have hw_eq : w = ![a, b, c] := by ext i; fin_cases i <;> rfl
      have hPinf_mem : Pinf ∈ mk K w hw ↔ c = 0 := by
        rw [mem_mk_iff, hw_eq, dot3]; simp
      have hpt_mem (u x : K) : pt u x ∈ mk K w hw ↔ c * u * x ^ 2 + b * x + a = 0 := by
        rw [mem_mk_iff, hw_eq, dot3]
        constructor <;> intro h <;> linear_combination h
      by_cases hc : c = 0
      · have hPin : Pinf ∈ S ∩ {v | v ∈ mk K w hw} :=
          ⟨Or.inl (Or.inl (Or.inl rfl)), hPinf_mem.mpr hc⟩
        refine ⟨(Set.ncard_pos (Set.toFinite _)).mpr ⟨Pinf, hPin⟩, ?_⟩
        by_cases hb : b = 0
        · have ha : a ≠ 0 := by
            intro ha0; apply hw; rw [hw_eq, ha0, hb, hc]; ext i; fin_cases i <;> rfl
          have hsub : S ∩ {v | v ∈ mk K w hw} ⊆ {Pinf} := by
            rintro v ⟨hvS, hvl⟩
            change v ∈ mk K w hw at hvl
            rcases hvS with ((rfl | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
            · exact rfl
            · exfalso; rw [hpt_mem, hb, hc] at hvl; simp at hvl; exact ha hvl
            · exfalso; rw [hpt_mem, hb, hc] at hvl; simp at hvl; exact ha hvl
            · exfalso; rw [hpt_mem, hb, hc] at hvl; simp at hvl; exact ha hvl
          calc (S ∩ {v | v ∈ mk K w hw}).ncard
              ≤ ({Pinf} : Set _).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = 1 := Set.ncard_singleton _
            _ ≤ 6 := by decide
        · let x₀ : K := -a / b
          have hsolve (u x : K) (h : pt u x ∈ mk K w hw) : x = x₀ := by
            rw [hpt_mem, hc] at h
            dsimp [x₀]
            have h1 : b * x = -a := eq_neg_of_add_eq_zero_left (by simpa using h)
            rw [eq_div_iff hb, mul_comm]
            exact h1
          have hsub : S ∩ {v | v ∈ mk K w hw} ⊆ {Pinf, pt c₁ x₀, pt c₂ x₀, pt c₃ x₀} := by
            rintro v ⟨hvS, hvl⟩
            change v ∈ mk K w hw at hvl
            rcases hvS with ((rfl | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (by rw [hsolve c₁ x hvl]))
            · exact Or.inr (Or.inr (Or.inl (by rw [hsolve c₂ x hvl])))
            · exact Or.inr (Or.inr (Or.inr (by rw [hsolve c₃ x hvl]; rfl)))
          calc (S ∩ {v | v ∈ mk K w hw}).ncard
              ≤ ({Pinf, pt c₁ x₀, pt c₂ x₀, pt c₃ x₀} : Set _).ncard :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ 4 := by
                calc ({Pinf, pt c₁ x₀, pt c₂ x₀, pt c₃ x₀} : Set _).ncard
                    ≤ ({Pinf} : Set _).ncard + ({pt c₁ x₀, pt c₂ x₀, pt c₃ x₀} : Set _).ncard :=
                      Set.ncard_union_le _ _
                  _ ≤ 1 + (({pt c₁ x₀} : Set _).ncard + ({pt c₂ x₀, pt c₃ x₀} : Set _).ncard) := by
                      rw [Set.ncard_singleton]
                      exact Nat.add_le_add_left (Set.ncard_union_le _ _) 1
                  _ ≤ 1 + (1 + (({pt c₂ x₀} : Set _).ncard + ({pt c₃ x₀} : Set _).ncard)) := by
                      rw [Set.ncard_singleton]
                      exact Nat.add_le_add_left (Nat.add_le_add_left (Set.ncard_union_le _ _) 1) 1
                  _ = 4 := by simp
            _ ≤ 6 := by decide
      · let T (u : K) : Set K := {x : K | c * u * x ^ 2 + b * x + a = 0}
        have hsub : S ∩ {v | v ∈ mk K w hw} ⊆
            pt c₁ '' T c₁ ∪ pt c₂ '' T c₂ ∪ pt c₃ '' T c₃ := by
          rintro v ⟨hvS, hvl⟩
          rcases hvS with ((rfl | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
          · exact (hc (hPinf_mem.mp hvl)).elim
          · exact Or.inl (Or.inl ⟨x, (hpt_mem c₁ x).mp hvl, rfl⟩)
          · exact Or.inl (Or.inr ⟨x, (hpt_mem c₂ x).mp hvl, rfl⟩)
          · exact Or.inr ⟨x, (hpt_mem c₃ x).mp hvl, rfl⟩
        have hhi : (S ∩ {v | v ∈ mk K w hw}).ncard ≤ 6 := by
          calc (S ∩ {v | v ∈ mk K w hw}).ncard
              ≤ (pt c₁ '' T c₁ ∪ pt c₂ '' T c₂ ∪ pt c₃ '' T c₃).ncard :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ (pt c₁ '' T c₁ ∪ pt c₂ '' T c₂).ncard + (pt c₃ '' T c₃).ncard :=
                Set.ncard_union_le _ _
            _ ≤ ((pt c₁ '' T c₁).ncard + (pt c₂ '' T c₂).ncard) + (pt c₃ '' T c₃).ncard :=
                Nat.add_le_add_right (Set.ncard_union_le _ _) _
            _ ≤ (T c₁).ncard + (T c₂).ncard + (T c₃).ncard := by
                gcongr <;> exact Set.ncard_image_le
            _ ≤ 2 + 2 + 2 := by
                gcongr
                · exact card_quad_roots_le (mul_ne_zero hc hc₁)
                · exact card_quad_roots_le (mul_ne_zero hc hc₂)
                · exact card_quad_roots_le (mul_ne_zero hc hc₃)
            _ = 6 := rfl
        refine ⟨?_, hhi⟩
        by_cases hb : b = 0
        · let sq : K →+ K :=
            { toFun := fun x => x ^ 2
              map_zero' := by simp
              map_add' := fun x y => add_pow_char x y 2 }
          have hsq_inj : Function.Injective sq := by
            rw [injective_iff_map_eq_zero]
            intro x hx
            exact eq_zero_of_pow_eq_zero hx
          have hsq_surj : Function.Surjective sq :=
            (Finite.injective_iff_surjective (f := sq)).mp hsq_inj
          obtain ⟨x, hx⟩ := hsq_surj (a / (c * c₁))
          have hmem : pt c₁ x ∈ S ∩ {v | v ∈ mk K w hw} := by
            refine ⟨Or.inl (Or.inl (Or.inr ⟨x, rfl⟩)), (hpt_mem c₁ x).mpr ?_⟩
            have hx2 : x ^ 2 = a / (c * c₁) := hx
            rw [hb, zero_mul, add_zero, hx2, mul_div_cancel₀ _ (mul_ne_zero hc hc₁)]
            exact CharTwo.add_self_eq_zero a
          exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨pt c₁ x, hmem⟩
        · let k := a * c / b ^ 2
          have hsum_w : k * c₁ + k * c₂ + k * c₃ = 0 := by
            calc k * c₁ + k * c₂ + k * c₃ = k * (c₁ + c₂ + c₃) := by ring
              _ = k * 0 := by rw [hc_sum]
              _ = 0 := mul_zero k
          have hhit_of (u : K) (hu : u ≠ 0) (y : K) (hy : y ^ 2 + y = k * u) :
              pt u (y * b / (c * u)) ∈ mk K w hw := by
            rw [hpt_mem]
            have hcu : c * u ≠ 0 := mul_ne_zero hc hu
            have hcalc : c * u * (y * b / (c * u)) ^ 2 + b * (y * b / (c * u)) + a =
                b ^ 2 / (c * u) * (y ^ 2 + y) + a := by
              field_simp [hcu]
            rw [hcalc, hy]
            have hcalc2 : b ^ 2 / (c * u) * (k * u) + a = a + a := by
              dsimp [k]
              field_simp [hcu, hb]
            rw [hcalc2]
            exact CharTwo.add_self_eq_zero a
          rcases char_two_artin_schreier_triple hsum_w with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩
          · exact (Set.ncard_pos (Set.toFinite _)).mpr
              ⟨pt c₁ (y * b / (c * c₁)), Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)), hhit_of c₁ hc₁ y hy⟩
          · exact (Set.ncard_pos (Set.toFinite _)).mpr
              ⟨pt c₂ (y * b / (c * c₂)), Or.inl (Or.inr ⟨_, rfl⟩), hhit_of c₂ hc₂ y hy⟩
          · exact (Set.ncard_pos (Set.toFinite _)).mpr
              ⟨pt c₃ (y * b / (c * c₃)), Or.inr ⟨_, rfl⟩, hhit_of c₃ hc₃ y hy⟩

/-- Every Desarguesian projective plane `PG(2, K)` of characteristic `2, 3, 5,` or `7` admits a
`(1, 8)`-blocking set. -/
theorem small_char_desarguesian_blocking (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hchar : ringChar K < 11) :
    ∃ S : Set (ℙ K (Fin 3 → K)), ∀ l : ℙ K (Fin 3 → K),
      1 ≤ (S ∩ {v | v ∈ l}).ncard ∧ (S ∩ {v | v ∈ l}).ncard ≤ 8 := by
  have hpos : 0 < ringChar K := by
    by_contra h0
    have hz : ringChar K = 0 := by omega
    have hcp0 : CharP K 0 := hz ▸ ringChar.charP K
    have : CharZero K := CharP.charP_to_charZero K
    exact not_finite K
  have hprime : (ringChar K).Prime :=
    (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right (by omega)
  have hge2 : 2 ≤ ringChar K := hprime.two_le
  by_cases h2 : ringChar K = 2
  · obtain ⟨S, hS⟩ := char_two_blocking K h2
    exact ⟨S, fun l => ⟨(hS l).1, (hS l).2.trans (by decide)⟩⟩
  · have hle7 : ringChar K ≤ 7 := by
      have hne8 : ringChar K ≠ 8 := fun h => by rw [h] at hprime; exact absurd hprime (by decide)
      have hne9 : ringChar K ≠ 9 := fun h => by rw [h] at hprime; exact absurd hprime (by decide)
      have hne10 : ringChar K ≠ 10 := fun h => by rw [h] at hprime; exact absurd hprime (by decide)
      omega
    obtain ⟨S, hS⟩ := boros_odd_char_blocking K (by omega)
    exact ⟨S, fun l => ⟨(hS l).1, (hS l).2.trans (by omega)⟩⟩

/-- Transport a `(1, C)`-blocking set along an incidence isomorphism of projective planes. -/
theorem transport_blocking {P L P' L' : Type*} [Membership P L] [Membership P' L']
    (eP : P ≃ P') (eL : L ≃ L')
    (hinc : ∀ (p : P) (l : L), p ∈ l ↔ eP p ∈ eL l) {C : ℕ}
    {S' : Set P'} (hS' : ∀ l' : L', 1 ≤ (S' ∩ {p' : P' | p' ∈ l'}).ncard ∧
      (S' ∩ {p' : P' | p' ∈ l'}).ncard ≤ C) :
    ∃ S : Set P, ∀ l : L, 1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C := by
  refine ⟨eP ⁻¹' S', fun l => ?_⟩
  have hset : eP '' (eP ⁻¹' S' ∩ {p : P | p ∈ l}) = S' ∩ {p' : P' | p' ∈ eL l} := by
    ext p'
    constructor
    · rintro ⟨p, ⟨hpS, hpl⟩, rfl⟩
      exact ⟨hpS, (hinc p l).mp hpl⟩
    · rintro ⟨hp'S, hp'l⟩
      refine ⟨eP.symm p', ⟨by simpa using hp'S, ?_⟩, eP.apply_symm_apply p'⟩
      exact (hinc (eP.symm p') l).mpr (by simpa using hp'l)
  rw [← Set.ncard_image_of_injective _ eP.injective, hset]
  exact hS' (eL l)

/-- Transport an approximate `(K₀, s, A)`-blocking set (in `Set.ncard` form) along an
incidence isomorphism into a `Finset P` on `(P, L)`. -/
theorem transport_approx_set {P L P' L' : Type*} [Membership P L] [Membership P' L']
    [Fintype P] [Fintype L] [Finite P'] [Finite L']
    (eP : P ≃ P') (eL : L ≃ L')
    (hinc : ∀ (p : P) (l : L), p ∈ l ↔ eP p ∈ eL l)
    {K₀ s A q : ℕ} {X' : Set P'}
    (hupper : ∀ l' : L', (X' ∩ {p' : P' | p' ∈ l'}).ncard ≤ K₀)
    (hmiss : ({l' : L' | (X' ∩ {p' : P' | p' ∈ l'}).ncard = 0}).ncard ^ (s + 1) ≤ A * q ^ s) :
    ∃ X : Finset P,
      (∀ l : L, (X.filter (· ∈ l)).card ≤ K₀) ∧
      (Finset.univ.filter (fun l : L => (X.filter (· ∈ l)).card = 0)).card ^ (s + 1) ≤ A * q ^ s := by
  let X : Finset P := (eP ⁻¹' X').toFinite.toFinset
  have hline_card (l : L) : (X.filter (· ∈ l)).card = (X' ∩ {p' : P' | p' ∈ eL l}).ncard := by
    have hset : eP '' (↑(X.filter (· ∈ l)) : Set P) = X' ∩ {p' : P' | p' ∈ eL l} := by
      ext p'
      constructor
      · rintro ⟨p, hp, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, X, Set.Finite.mem_toFinset,
          Set.mem_preimage] at hp
        exact ⟨hp.1, (hinc p l).mp hp.2⟩
      · rintro ⟨hp'X, hp'l⟩
        refine ⟨eP.symm p', ?_, eP.apply_symm_apply p'⟩
        simp only [Finset.mem_coe, Finset.mem_filter, X, Set.Finite.mem_toFinset,
          Set.mem_preimage, Equiv.apply_symm_apply]
        exact ⟨hp'X, (hinc (eP.symm p') l).mpr (by simpa using hp'l)⟩
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ eP.injective, hset]
  refine ⟨X, fun l => by rw [hline_card l]; exact hupper (eL l), ?_⟩
  have hmiss_set : eL '' (↑(Finset.univ.filter (fun l : L => (X.filter (· ∈ l)).card = 0)) : Set L) =
      {l' : L' | (X' ∩ {p' : P' | p' ∈ l'}).ncard = 0} := by
    ext l'
    constructor
    · rintro ⟨l, hl, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      change (X' ∩ {p' : P' | p' ∈ eL l}).ncard = 0
      rw [← hline_card l]
      exact hl
    · intro hl'
      change (X' ∩ {p' : P' | p' ∈ l'}).ncard = 0 at hl'
      refine ⟨eL.symm l', ?_, eL.apply_symm_apply l'⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hline_card, eL.apply_symm_apply]
      exact hl'
  have hmiss_eq :
      (Finset.univ.filter (fun l : L => (X.filter (· ∈ l)).card = 0)).card =
      ({l' : L' | (X' ∩ {p' : P' | p' ∈ l'}).ncard = 0}).ncard := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ eL.injective, hmiss_set]
  rw [hmiss_eq]
  exact hmiss

/-- Incidence-isomorphic finite projective planes have the same order. -/
theorem order_eq_of_iso {P L P' L' : Type*} [Membership P L] [Membership P' L']
    [Fintype P] [Fintype L] [Finite P'] [Finite L']
    [ProjectivePlane P L] [ProjectivePlane P' L']
    (eP : P ≃ P') (eL : L ≃ L')
    (hinc : ∀ (p : P) (l : L), p ∈ l ↔ eP p ∈ eL l) :
    ProjectivePlane.order P L = ProjectivePlane.order P' L' := by
  obtain ⟨_, _, _, l, _, _, _⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  have h1 := ProjectivePlane.pointCount_eq (P := P) l
  have h2 := ProjectivePlane.pointCount_eq (P := P') (eL l)
  have heq : Nat.card {p : P // p ∈ l} = Nat.card {p' : P' // p' ∈ eL l} := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨eP x.1, (hinc x.1 l).mp x.2⟩
        invFun := fun y => ⟨eP.symm y.1, (hinc (eP.symm y.1) l).mpr (by simpa using y.2)⟩
        left_inv := fun x => Subtype.ext (eP.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (eP.apply_symm_apply y.1) }
  rw [pointCount] at h1 h2
  omega

end OMA.Erdos1159R3Algebraic



namespace OMA.Erdos1159R3Bridge

open Configuration Finset
open scoped Classical

theorem finish_from_approx {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] {K₀ s A C : ℕ} {X : Finset P}
    (hlarge : 4 ^ (2 * s + 2) * A ^ 2 ≤ ProjectivePlane.order P L)
    (hupper : ∀ l : L, (X.filter (· ∈ l)).card ≤ K₀)
    (hmiss : (univ.filter (fun l : L => (X.filter (· ∈ l)).card = 0)).card ^ (s + 1) ≤
      A * (ProjectivePlane.order P L) ^ s)
    (hC : K₀ + (2 * s + 2) ≤ C) :
    ∃ S : Set P, ∀ l : L, 1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C := by
  classical
  obtain ⟨B, _, hit, cap⟩ := Loop4.Erdos1159.private_transversal P L s A
    (univ.filter (fun l : L => (X.filter (fun x => x ∈ l)).card = 0)) hlarge hmiss
  refine ⟨↑(X ∪ B), fun l => ?_⟩
  have id : ((↑(X ∪ B) : Set P) ∩ {p : P | p ∈ l}) =
      (↑((X.filter (fun x => x ∈ l)) ∪ (B.filter (fun x => x ∈ l))) : Set P) := by
    ext p; simp [or_and_right]
  rw [id, Set.ncard_coe_finset]
  refine ⟨?_, ((card_union_le ..).trans (Nat.add_le_add (hupper l) (cap l))).trans hC⟩
  by_cases zero : (X.filter (fun x => x ∈ l)).card = 0
  · have h := hit l (mem_filter.mpr ⟨mem_univ _, zero⟩)
    exact h.ge.trans (card_le_card subset_union_right)
  · exact (Nat.pos_of_ne_zero zero).trans_le (card_le_card subset_union_left)

end OMA.Erdos1159R3Bridge

namespace OMA.R_Erdos1159_erdos_1159_R3

open Configuration Finset
open scoped LinearAlgebra.Projectivization Classical

/-- Approximate bounded blocking in Desarguesian planes `PG(2, K)` of characteristic at least `11`.
Characteristics `2, 3, 5, 7` are proved unconditionally in this file with uniform cap `8`. -/
def H1 : Prop :=
  ∃ K₀ s A N : ℕ,
    ∀ (K : Type) [Field K] [Fintype K],
      11 ≤ ringChar K → N ≤ Fintype.card K →
      ∃ X : Set (ℙ K (Fin 3 → K)),
        (∀ l : ℙ K (Fin 3 → K), (X ∩ {v | v ∈ l}).ncard ≤ K₀) ∧
        ({l : ℙ K (Fin 3 → K) | (X ∩ {v | v ∈ l}).ncard = 0}).ncard ^ (s + 1) ≤
          A * (Fintype.card K) ^ s

/-- Approximate bounded blocking in non-Desarguesian finite projective planes of sufficiently large order. -/
def H2 : Prop :=
  ∃ K₀ s A N : ℕ,
    ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L],
      N ≤ ProjectivePlane.order P L →
      (¬ ∃ (K : Type) (_ : Field K) (_ : Fintype K)
        (eP : P ≃ ℙ K (Fin 3 → K)) (eL : L ≃ ℙ K (Fin 3 → K)),
        ∀ (p : P) (l : L), p ∈ l ↔ eP p ∈ eL l) →
      ∃ X : Finset P,
        (∀ l : L, (X.filter (· ∈ l)).card ≤ K₀) ∧
        (Finset.univ.filter (fun l : L => (X.filter (· ∈ l)).card = 0)).card ^ (s + 1) ≤
          A * (ProjectivePlane.order P L) ^ s

theorem main : H1 → H2 → type_of% @Erdos1159.erdos_1159 := by
  classical
  intro hDes hNonDes
  obtain ⟨K₁, s₁, A₁, N₁, findDes⟩ := hDes
  obtain ⟨K₂, s₂, A₂, N₂, findNonDes⟩ := hNonDes
  let M₁ := max N₁ (4 ^ (2 * s₁ + 2) * A₁ ^ 2)
  let M₂ := max N₂ (4 ^ (2 * s₂ + 2) * A₂ ^ 2)
  let M := max M₁ M₂
  let C := max (max 8 M) (max (K₁ + (2 * s₁ + 2)) (K₂ + (2 * s₂ + 2)))
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro P L _ _ _ _
  let q := ProjectivePlane.order P L
  by_cases hsmall : q < M
  · refine ⟨Set.univ, fun l => ?_⟩
    have hline : ({p : P | p ∈ l} : Set P).ncard = q + 1 :=
      ProjectivePlane.pointCount_eq (P := P) l
    rw [Set.univ_inter, hline]
    have hMC : M ≤ C := (le_max_right 8 M).trans (le_max_left _ _)
    omega
  · have hMq : M ≤ q := Nat.le_of_not_lt hsmall
    by_cases hIso : ∃ (K : Type) (_ : Field K) (_ : Fintype K)
        (eP : P ≃ ℙ K (Fin 3 → K)) (eL : L ≃ ℙ K (Fin 3 → K)),
        ∀ (p : P) (l : L), p ∈ l ↔ eP p ∈ eL l
    · obtain ⟨K, hField, hFin, eP, eL, hinc⟩ := hIso
      let : Field K := hField
      let : Fintype K := hFin
      let : DecidableEq K := Classical.decEq K
      have hqK : q = Fintype.card K :=
        (OMA.Erdos1159R3Algebraic.order_eq_of_iso eP eL hinc).trans
          (OMA.Erdos1159R3Algebraic.order_ofField K)
      by_cases hchar : ringChar K < 11
      · obtain ⟨S', hS'⟩ := OMA.Erdos1159R3Algebraic.small_char_desarguesian_blocking K hchar
        have h8C : 8 ≤ C := (le_max_left 8 M).trans (le_max_left _ _)
        exact OMA.Erdos1159R3Algebraic.transport_blocking eP eL hinc
          (fun l' => ⟨(hS' l').1, (hS' l').2.trans h8C⟩)
      · have hchar11 : 11 ≤ ringChar K := Nat.le_of_not_lt hchar
        have hM1q : M₁ ≤ q := (le_max_left M₁ M₂).trans hMq
        have hN1K : N₁ ≤ Fintype.card K := by
          rw [← hqK]; exact (le_max_left N₁ _).trans hM1q
        obtain ⟨X', hupper', hmiss'⟩ := findDes K hchar11 hN1K
        have hmiss_q :
            ({l' : ℙ K (Fin 3 → K) | (X' ∩ {v | v ∈ l'}).ncard = 0}).ncard ^ (s₁ + 1) ≤
              A₁ * q ^ s₁ := by
          rwa [hqK]
        obtain ⟨X, hupper, hmiss⟩ :=
          OMA.Erdos1159R3Algebraic.transport_approx_set eP eL hinc hupper' hmiss_q
        exact OMA.Erdos1159R3Bridge.finish_from_approx ((le_max_right N₁ _).trans hM1q) hupper hmiss
          ((le_max_left _ _).trans (le_max_right _ _))
    · have hM2q : M₂ ≤ q := (le_max_right M₁ M₂).trans hMq
      obtain ⟨X, hupper, hmiss⟩ := findNonDes P L ((le_max_left N₂ _).trans hM2q) hIso
      exact OMA.Erdos1159R3Bridge.finish_from_approx ((le_max_right N₂ _).trans hM2q) hupper hmiss
        ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1159_erdos_1159_R3
