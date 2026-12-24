import OMAReductions.R_mo_198423_R1
import Mathlib

/-!
# Reduction of the strict minority subcubic binomial inequality: M = 1 proved

We prove the `M = 1` case of `OMA.R_mo_198423_R1.H2` for all `N >= 3` and all
subcubic (in fact arbitrary) bipartite incidence networks. After eliminating
saturated (`b e = N`) and zero (`b e = 0`) entries, the inequality reduces to
Gurvits's weighted permanental lower bound for doubly stochastic marginals
`p e = b e / N` on the active edges `U`.

The active-set bound is proved via multiaffine open-half-plane sector-stable
polynomials in `(x, y)` on `U`:
1. The initial row-column polynomial is sector-stable and satisfies the
   weighted AM-GM capacity lower bound.
2. Contracting one active edge `e` preserves sector stability (via affine
   propagation across half-planes) and preserves the capacity bound (via the
   real Rayleigh inequality and the scalar convex-order join inequality).
3. Inducting over `U` yields the exact weighted matching lower bound `1 <= Z`.

This leaves `H1` (`M = 2`, `4 < N`) and `H2` (`3 <= M`, `2 * M < N`).
-/

namespace OMA.R_mo_198423_R1_H2_R1

open scoped BigOperators

/-- The subcubic network bound for `M = 2` and `4 < N`. -/
def H1 : Prop :=
  ∀ (N : ℕ), 4 < N →
  ∀ (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ),
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z 2 ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose 2 : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose 2 : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (2 - f i e) : ℚ)).prod

/-- The subcubic network bound for `3 ≤ M` and `2 * M < N`. -/
def H2 : Prop :=
  ∀ (M N : ℕ), 3 ≤ M → 2 * M < N →
  ∀ (E Ω : Type) [Fintype Ω] (R S : Multiset (Multiset E))
    (b : E → ℕ) (f : Ω → E → ℕ),
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z M ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup →
    (∀ r ∈ R, ∀ s ∈ S, Set.Subsingleton {e | e ∈ r ∧ e ∈ s}) → margin b N →
    (∀ t ∈ R + S, t.card ≤ 3) → (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose M : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose M : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (M - f i e) : ℚ)).prod

section Comp
open Finset
open scoped Classical
variable {E : Type} [DecidableEq E]

private lemma comp_part (R : Multiset (Multiset E)) {t : Multiset E} (ht : t ∈ R) :
    t.toFinset ⊆ R.sum.toFinset := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ht
  simp only [Multiset.sum_cons, Multiset.toFinset_add]
  exact subset_union_left

private lemma comp_expand {K : Type} [CommSemiring K] (R : Multiset (Multiset E))
    (h : R.sum.Nodup) (u v : E → K) :
    (R.map fun t => ∑ e ∈ t.toFinset, u e * ∏ d ∈ t.toFinset.erase e, v d).prod =
      ∑ s ∈ R.sum.toFinset.powerset,
        if ∀ t ∈ R, (t.toFinset ∩ s).card = 1 then
          (∏ e ∈ s, u e) * ∏ e ∈ R.sum.toFinset \ s, v e else 0 := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons t R ih =>
    rw [Multiset.sum_cons, Multiset.nodup_add] at h
    let A := t.toFinset
    let B := R.sum.toFinset
    have hd : Disjoint A B := by
      exact disjoint_left.mpr fun _ he hf => Multiset.disjoint_left.mp h.2.2
        (Multiset.mem_toFinset.mp he) (Multiset.mem_toFinset.mp hf)
    have hd' : ∀ e ∈ A, e ∉ B := fun _ he => disjoint_left.mp hd he
    have hc (e : E) (he : e ∈ A) (s : Finset E) (hs : s ⊆ B) :
        (A ∩ insert e s = {e}) ∧ ∀ r ∈ R, r.toFinset ∩ insert e s = r.toFinset ∩ s := by
      constructor
      · ext x
        simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨hx,hx'⟩ => hx'.resolve_right (fun hxs => hd' x hx (hs hxs)),
          fun hx => by subst x; exact ⟨he, Or.inl rfl⟩⟩
      · intro r hr
        have hn : e ∉ r.toFinset := fun hx => hd' e he (comp_part R hr hx)
        ext x
        simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hx,hx'⟩ => ⟨hx,hx'.resolve_left (fun H => hn (H ▸ hx))⟩,
          fun ⟨hx,hx'⟩ => ⟨hx,Or.inr hx'⟩⟩
    rw [Multiset.map_cons, Multiset.prod_cons, ih h.2.1, ← sum_filter,
        Multiset.sum_cons, Multiset.toFinset_add, ← sum_filter, sum_mul_sum, ← sum_product']
    refine sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨e,s⟩ hp
      obtain ⟨he,hs⟩ := mem_product.mp hp
      obtain ⟨hb,hr⟩ := mem_filter.mp hs
      have hb' := mem_powerset.mp hb
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_union_left _ he)
        (hb'.trans subset_union_right)), ?_⟩
      intro r hrr
      rcases Multiset.mem_cons.mp hrr with rfl | hrr
      · exact (hc e he s hb').1 ▸ card_singleton _
      · rw [(hc e he s hb').2 r hrr]
        exact hr r hrr
    · rintro ⟨e,s⟩ hs ⟨f,w⟩ hw heq
      obtain ⟨he,hs⟩ := mem_product.mp hs
      obtain ⟨hf,hw⟩ := mem_product.mp hw
      have hs' := mem_powerset.mp (mem_filter.mp hs).1
      have hw' := mem_powerset.mp (mem_filter.mp hw).1
      change insert e s = insert f w at heq
      have ef := (mem_insert.mp (heq ▸ mem_insert_self e s : e ∈ insert f w)).resolve_right
        (fun H => hd' e he (hw' H))
      subst f
      have hwne : e ∉ w := fun H => hd' e he (hw' H)
      have hsne : e ∉ s := fun H => hd' e he (hs' H)
      have sw : s = w := by simpa [hsne, hwne] using congrArg (fun x : Finset E => x.erase e) heq
      rw [sw]
    · intro s hs
      obtain ⟨hs,hr⟩ := mem_filter.mp hs
      obtain ⟨e,he⟩ := card_eq_one.mp (hr t (Multiset.mem_cons_self _ _))
      have he' : e ∈ A ∩ s := by rw [he]; simp
      obtain ⟨ha,hse⟩ := mem_inter.mp he'
      have hb : s.erase e ⊆ B := by
        intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        exact (mem_union.mp (mem_powerset.mp hs hx)).resolve_left fun hxa =>
          hne (mem_singleton.mp (he ▸ mem_inter.mpr ⟨hxa,hx⟩ : x ∈ ({e} : Finset E)))
      refine ⟨(e,s.erase e), mem_product.mpr ⟨ha, mem_filter.mpr ⟨mem_powerset.mpr hb, ?_⟩⟩,
        insert_erase hse⟩
      intro r hrr
      rw [← (hc e ha _ hb).2 r hrr, insert_erase hse]
      exact hr r (Multiset.mem_cons_of_mem hrr)
    · rintro ⟨e,s⟩ hp
      obtain ⟨he,hs⟩ := mem_product.mp hp
      have hs' : s ⊆ B := mem_powerset.mp (mem_filter.mp hs).1
      have hn : e ∉ s := fun H => hd' e he (hs' H)
      have hu : (A ∪ B) \ insert e s = A.erase e ∪ (B \ s) := by
        ext x
        have hx := hd' x
        have hx' : x ∈ s → x ∈ B := fun H => hs' H
        have hd0 : x = e → x ∉ B := fun H => H ▸ hd' e he
        simp only [mem_sdiff, mem_union, mem_insert, mem_erase]
        tauto
      have hd0 : Disjoint (A.erase e) (B \ s) := hd.mono (erase_subset _ _) sdiff_subset
      change u e * (∏ i ∈ A.erase e, v i) * ((∏ i ∈ s, u i) * ∏ i ∈ B \ s, v i) =
        (∏ i ∈ insert e s, u i) * ∏ i ∈ (A ∪ B) \ insert e s, v i
      rw [prod_insert hn, hu, prod_union hd0]
      ac_rfl

private lemma comp_flat_filter (R : Multiset (Multiset E)) (A : E → Prop) [DecidablePred A] :
    ((R.map fun t => t.filter A).filter (· ≠ 0)).sum = R.sum.filter A := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons t R ih =>
    rw [Multiset.map_cons, Multiset.filter_cons, Multiset.sum_add, ih,
      Multiset.sum_cons, Multiset.filter_add]
    by_cases h : t.filter A = 0 <;> simp [h]

omit [DecidableEq E] in
private lemma comp_row_nd (R : Multiset (Multiset E)) (h : R.sum.Nodup)
    {t : Multiset E} (ht : t ∈ R) : t.Nodup := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ht
  rw [Multiset.sum_cons, Multiset.nodup_add] at h
  exact h.1

omit [DecidableEq E] in
private lemma comp_row_of (R : Multiset (Multiset E)) {e : E} (he : e ∈ R.sum) :
    ∃ t ∈ R, e ∈ t := by
  induction R using Multiset.induction_on with
  | empty => simp at he
  | @cons t R ih =>
    rw [Multiset.sum_cons, Multiset.mem_add] at he
    rcases he with he | he
    · exact ⟨t,Multiset.mem_cons_self _ _,he⟩
    obtain ⟨r, hr, h⟩ := ih he
    exact ⟨r,Multiset.mem_cons_of_mem hr,h⟩

omit [DecidableEq E] in
private lemma comp_row_add {N : ℕ} (b : E → ℕ) {t : Multiset E}
    (h : (t.map b).sum = N) {e : E} (he : e ∈ t) :
    b e ≤ N ∧ (b e = N → ∀ i ∈ t, i ≠ e → b i = 0) := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [Multiset.map_cons, Multiset.sum_cons] at h
  refine ⟨by omega, ?_⟩
  intro hN i hi hne
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp hi).resolve_left hne)
  rw [Multiset.map_cons, Multiset.sum_cons] at h
  omega

private lemma comp_plain_sum {t : Multiset E} (h : t.Nodup) (b : E → ℕ) :
    (∑ e ∈ t.toFinset, b e) = (t.map b).sum := by
  change (t.toFinset.val.map b).sum = _
  rw [Multiset.toFinset_val, h.dedup]

private lemma comp_plain_prod {K : Type} [CommMonoid K]
    {t : Multiset E} (h : t.Nodup) (b : E → K) :
    (∏ e ∈ t.toFinset, b e) = (t.map b).prod := by
  change (t.toFinset.val.map b).prod = _
  rw [Multiset.toFinset_val, h.dedup]

private lemma comp_row_active {N : ℕ} (b : E → ℕ) {t : Multiset E}
    (h : (t.map b).sum = N) (hn : t.Nodup) :
    let A := fun e => 0 < b e ∧ b e < N
    t.filter A ≠ 0 → ∑ e ∈ (t.filter A).toFinset, b e = N := by
  intro A hne
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨hxt,hxp,hxl⟩ := Multiset.mem_filter.mp hx
  rw [Multiset.toFinset_filter, sum_filter]
  refine Eq.trans ?_ ((comp_plain_sum hn b).trans h)
  refine sum_congr rfl ?_
  intro e he
  by_cases ha : A e
  · rw [if_pos ha]
  rw [if_neg ha]
  have hle := comp_row_add b h (Multiset.mem_toFinset.mp he)
  have hlt : b e < N := by
    by_contra hbad
    have hbe : b e = N := by omega
    have hxe : x ≠ e := fun hxe => hxl.ne (by rw [hxe, hbe])
    have := hle.2 hbe x hxt hxe
    omega
  exact (Nat.eq_zero_of_not_pos fun hpos => ha ⟨hpos,hlt⟩).symm

private lemma comp_restore {N : ℕ} (hN : 0 < N) (b : E → ℕ) {t : Multiset E}
    (h : (t.map b).sum = N) (hn : t.Nodup) (s : Finset E)
    (hs : ∀ i ∈ s, 0 < b i ∧ b i < N) :
    let A := fun e => 0 < b e ∧ b e < N
    (t.filter A ≠ 0 → ((t.filter A).toFinset ∩ s).card = 1) →
    (t.map fun e => if e ∈ s ∨ b e = N then 1 else 0).sum = (1 : ℕ) := by
  intro A ht
  rw [← comp_plain_sum hn]
  by_cases hsatur : ∃ e ∈ t, b e = N
  · obtain ⟨e,he,hbe⟩ := hsatur
    rw [sum_eq_single_of_mem e (Multiset.mem_toFinset.mpr he)]
    · simp [hbe]
    intro i hi hine
    have hbi := (comp_row_add b h he).2 hbe i (Multiset.mem_toFinset.mp hi) hine
    have his : i ∉ s := fun hi => (hs i hi).1.ne' hbi
    simp [his, hbi, hN.ne]
  have hnos (i : E) (hi : i ∈ t) : b i ≠ N := fun hi' => hsatur ⟨i,hi,hi'⟩
  have hnz : t.filter A ≠ 0 := by
    intro hz
    have hzero : (∑ i ∈ t.toFinset, b i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hit := Multiset.mem_toFinset.mp hi
      have hlt := lt_of_le_of_ne (comp_row_add b h hit).1 (hnos i hit)
      by_contra hbi
      have : i ∈ t.filter A := Multiset.mem_filter.mpr ⟨hit,Nat.pos_of_ne_zero hbi,hlt⟩
      simp [hz] at this
    rw [comp_plain_sum hn, h] at hzero
    omega
  have heq : t.toFinset ∩ s = (t.filter A).toFinset ∩ s := by
    ext i
    simp only [mem_inter,Multiset.mem_toFinset,Multiset.mem_filter]
    exact ⟨fun ⟨hi,hsi⟩ => ⟨⟨hi,hs _ hsi⟩,hsi⟩,fun h => ⟨h.1.1,h.2⟩⟩
  trans ∑ i ∈ t.toFinset, if i ∈ s then (1 : ℕ) else 0
  · exact sum_congr rfl fun i hi => by simp [hnos i (Multiset.mem_toFinset.mp hi)]
  rw [sum_ite_mem, heq, sum_const_nat (fun _ _ => rfl), ht hnz, one_mul]

omit [DecidableEq E] in
private lemma comp_size (R : Multiset (Multiset E)) (z : E → ℕ)
    (h : ∀ t ∈ R, (t.map z).sum = 1) :
    (R.sum.map z).sum = R.card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | @cons t R ih =>
    rw [Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, h t (Multiset.mem_cons_self _ _),
      ih (fun r hr => h r (Multiset.mem_cons_of_mem hr)), Multiset.card_cons, add_comm]


private lemma comp_entry {N a : ℕ} (hN : 0 < N) (ha : a ≤ N) (b : Prop)
    [Decidable b] (hb : b → 0 < a ∧ a < N) :
    let z := if b ∨ a = N then 1 else 0
    (N : ℝ) * (a.choose z : ℝ) / ((N-a).choose (1-z) : ℝ) =
    (N : ℝ)^z * (N : ℝ)^z *
      (if 0 < a ∧ a < N then if b then (a : ℝ)/N else (1-(a : ℝ)/N)⁻¹ else 1) := by
  have hn : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  by_cases hs : b
  · simp [hs, hb hs]
    field_simp
  by_cases hae : a = N
  · simp [hae, hs]
  by_cases h0 : a = 0
  · simp [h0, hs, hN.ne, hn]
  have hlt : a < N := lt_of_le_of_ne ha hae
  have hp := Nat.pos_of_ne_zero h0
  simp only [hs, hae, hp, hlt, and_self, if_true, false_or, if_false, Nat.sub_zero,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, one_mul, mul_one]
  rw [Nat.cast_sub ha, ← div_self hn, div_sub_div_same, inv_div]

private lemma comp_contribution (N : ℕ) (hN : 0 < N) (b : E → ℕ)
    (R S : Multiset (Multiset E)) (hRS : R.sum = S.sum) (hn : R.sum.Nodup)
    (hle : ∀ i ∈ R.sum, b i ≤ N) (s : Finset E)
    (hs : s ⊆ R.sum.toFinset.filter (fun i => 0 < b i ∧ b i < N)) :
    let z := fun e => if e ∈ s ∨ b e = N then 1 else 0
    let U := R.sum.toFinset.filter (fun i => 0 < b i ∧ b i < N)
    (∀ t ∈ R + S, (t.map z).sum = (1 : ℕ)) →
    (∏ i ∈ R.sum.toFinset, (N : ℝ) * ((b i).choose (z i) : ℝ) /
        ((N - b i).choose (1 - z i) : ℝ)) =
    (N : ℝ)^(R.card + S.card) *
      ((∏ e ∈ s, (b e : ℝ)/N) * ∏ e ∈ U \ s, (1 - (b e : ℝ)/N)⁻¹) := by
  intro z U hz
  have hR : (∑ e ∈ R.sum.toFinset, z e) = R.card := by
    rw [comp_plain_sum hn]
    exact comp_size R z (fun t ht => hz t (Multiset.mem_add.mpr (Or.inl ht)))
  have hS : (∑ e ∈ R.sum.toFinset, z e) = S.card := by
    rw [comp_plain_sum hn,hRS]
    exact comp_size S z (fun t ht => hz t (Multiset.mem_add.mpr (Or.inr ht)))
  let w := fun i => if i ∈ s then (b i : ℝ)/N else (1 - (b i : ℝ)/N)⁻¹
  have hW : (∏ i ∈ U, w i) =
      (∏ e ∈ s, (b e : ℝ)/N) * ∏ e ∈ U \ s, (1 - (b e : ℝ)/N)⁻¹ := by
    rw [← prod_sdiff hs, mul_comm]
    congr 1
    · exact prod_congr rfl fun i hi => if_pos hi
    · exact prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
  rw [← hW, pow_add]
  calc
    _ = ∏ i ∈ R.sum.toFinset, (N : ℝ)^z i * (N : ℝ)^z i *
        (if 0 < b i ∧ b i < N then w i else 1) := by
      refine prod_congr rfl fun i hi => comp_entry hN (hle i (Multiset.mem_toFinset.mp hi))
        (i ∈ s) (fun h => (mem_filter.mp (hs h)).2)
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_filter]
      rw [← hR, ← hS]

omit [DecidableEq E] in
private lemma comp_cast {Ω : Type} [Fintype Ω] (N k : ℕ)
    (V : Finset E) (b : E → ℕ) (f : Ω → E → ℕ)
    (h : (N : ℝ)^k ≤ ∑ j, ∏ i ∈ V, (N : ℝ) * ((b i).choose (f j i) : ℝ) /
      ((N - b i).choose (1 - f j i) : ℝ)) :
    (N : ℚ)^k ≤ ∑ j, ∏ i ∈ V, (N : ℚ) * ((b i).choose (f j i) : ℚ) /
      ((N - b i).choose (1 - f j i) : ℚ) := by
  apply (Rat.cast_le (K := ℝ)).mp
  change (Rat.castHom ℝ) _ ≤ (Rat.castHom ℝ) _
  simpa only [map_pow, map_natCast, map_sum, map_prod, map_div₀, map_mul] using h

private lemma comp_m1_from_active
    (hact : ∀ (E : Type) [DecidableEq E] (U : Finset E)
      (R S : Multiset (Multiset E)) (p : E → ℝ),
      R.sum = S.sum → R.sum.Nodup → R.sum.toFinset = U →
      (∀ e ∈ U, 0 < p e ∧ p e < 1) →
      (∀ t ∈ R + S, ∑ e ∈ t.toFinset, p e = 1) →
      1 ≤ ∑ s ∈ U.powerset, if ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 then
        (∏ e ∈ s, p e) * ∏ e ∈ U \ s, (1 - p e)⁻¹ else 0)
    (N : ℕ) (hN : 0 < N) (E Ω : Type) [Fintype Ω]
    (R S : Multiset (Multiset E)) (b : E → ℕ) (f : Ω → E → ℕ) :
    let margin (z : E → ℕ) (m : ℕ) := ∀ t ∈ R + S, (t.map z).sum = m
    let legal (z : E → ℕ) := margin z 1 ∧ ∀ e ∈ R.sum, z e ≤ b e
    R.sum = S.sum → R.sum.Nodup → margin b N →
    (∀ i, legal (f i)) →
    (∀ z, legal z → ∃ i, ∀ e ∈ R.sum, f i e = z e) →
    (N.choose 1 : ℚ) ^ (R.card + S.card) ≤
      ∑ i, (R.sum.map fun e => (N.choose 1 : ℚ) *
        ((b e).choose (f i e) : ℚ) / ((N - b e).choose (1 - f i e) : ℚ)).prod := by
  classical
  intro margin legal hRS hn hNsum _ cover
  let A := fun i => 0 < b i ∧ b i < N
  let V := R.sum.toFinset
  let U := V.filter A
  let cut := fun L : Multiset (Multiset E) =>
    (L.map fun t => t.filter A).filter (· ≠ 0)
  let p := fun i => (b i : ℝ) / N
  let good := fun s : Finset E => ∀ t ∈ cut R + cut S, (t.toFinset ∩ s).card = 1
  let G := U.powerset.filter good
  let z := fun (s : Finset E) (i : E) => if i ∈ s ∨ b i = N then (1 : ℕ) else 0
  have hnS : S.sum.Nodup := hRS ▸ hn
  have hnd : ∀ t ∈ R + S, t.Nodup := by
    intro t ht
    rcases Multiset.mem_add.mp ht with hr | hs
    · exact comp_row_nd R hn hr
    · exact comp_row_nd S hnS hs
  have hle : ∀ e ∈ R.sum, b e ≤ N := by
    intro e he
    obtain ⟨t,ht,het⟩ := comp_row_of R he
    exact (comp_row_add b (hNsum t (Multiset.mem_add.mpr (Or.inl ht))) het).1
  have hcut : cut R + cut S = cut (R + S) := by
    simp only [cut, Multiset.map_add, Multiset.filter_add]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hactSum : ∀ t ∈ cut R + cut S, ∑ e ∈ t.toFinset, p e = 1 := by
    intro t ht
    rw [hcut] at ht
    obtain ⟨ht,hne⟩ := Multiset.mem_filter.mp ht
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ht
    have hh := comp_row_active b (hNsum r hr) (hnd r hr) hne
    simp only [p, A, ← sum_div, ← Nat.cast_sum, hh, div_self hN'.ne']
  have hU : (cut R).sum.toFinset = U := by
    rw [comp_flat_filter R A, Multiset.toFinset_filter]
  have hactRS : (cut R).sum = (cut S).sum := by
    rw [comp_flat_filter R A, comp_flat_filter S A, hRS]
  have hactN : (cut R).sum.Nodup := by
    rw [comp_flat_filter R A]
    exact hn.filter A
  have hp : ∀ e ∈ U, 0 < p e ∧ p e < 1 := by
    intro e he
    obtain ⟨hpos,hlt⟩ := (mem_filter.mp he).2
    exact ⟨div_pos (Nat.cast_pos.mpr hpos) hN', (div_lt_one hN').mpr (Nat.cast_lt.mpr hlt)⟩
  let W := fun s : Finset E => (∏ e ∈ s, p e) * ∏ e ∈ U \ s, (1 - p e)⁻¹
  have hlower : 1 ≤ ∑ s ∈ G, W s := by
    unfold G
    rw [sum_filter]
    exact hact E U (cut R) (cut S) p hactRS hactN hU hp hactSum
  have hsub (s : ↥G) : s.val ⊆ U := mem_powerset.mp (mem_filter.mp s.property).1
  have hin (s : ↥G) (i : E) (hi : i ∈ s.val) : A i := (mem_filter.mp (hsub s hi)).2
  have hz (s : ↥G) : legal (z s.val) := by
    constructor
    · intro t ht
      refine comp_restore hN b (hNsum t ht) (hnd t ht) s.val (hin s) ?_
      intro hne
      apply (mem_filter.mp s.property).2
      rw [hcut]
      exact Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨t, ht, rfl⟩,hne⟩
    · intro i _
      unfold z
      split
      · rename_i h
        rcases h with hi | hi
        · exact (hin s i hi).1
        · exact hi.symm ▸ hN
      · exact Nat.zero_le _
  let j := fun s : ↥G => Classical.choose (cover (z s.val) (hz s))
  have hj (s : ↥G) : ∀ e ∈ R.sum, f (j s) e = z s.val e :=
    Classical.choose_spec (cover (z s.val) (hz s))
  have mem_iff (s : ↥G) {e : E} (he : e ∈ U) : e ∈ s.val ↔ f (j s) e = 1 := by
    obtain ⟨hv,_,hl⟩ := mem_filter.mp he
    rw [hj s e (Multiset.mem_toFinset.mp hv)]
    simp [z, hl.ne]
  have hjinj : Function.Injective j := by
    intro s t hst
    apply Subtype.ext
    ext e
    by_cases he : e ∈ U
    · rw [mem_iff s he,mem_iff t he,hst]
    · exact iff_of_false (fun h => he (hsub s h)) (fun h => he (hsub t h))
  let wt := fun w : E → ℕ => ∏ i ∈ V, (N : ℝ) * ((b i).choose (w i) : ℝ) /
      ((N - b i).choose (1 - w i) : ℝ)
  let K := (N : ℝ)^(R.card + S.card)
  have heq (s : ↥G) : K * W s.val = wt (f (j s)) := by
    have hc := comp_contribution N hN b R S hRS hn hle s.val (hsub s) (hz s).1
    refine hc.symm.trans (prod_congr rfl ?_)
    intro i hi
    rw [hj s i (Multiset.mem_toFinset.mp hi)]
  simp only [Nat.choose_one_right, ← comp_plain_prod hn]
  apply comp_cast
  change K ≤ ∑ i, wt (f i)
  calc
    K ≤ K * ∑ s ∈ G, W s := le_mul_of_one_le_right (by unfold K; positivity) hlower
    _ = ∑ s ∈ G.attach, wt (f (j s)) := by
      rw [← sum_attach G W, mul_sum]
      exact sum_congr rfl fun s _ => heq s
    _ = ∑ i ∈ G.attach.image j, wt (f i) := (sum_image (s := G.attach) (f := fun i => wt (f i)) hjinj.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => by
      exact prod_nonneg fun e _ => by positivity
end Comp

section CompProp
open Finset
open scoped Classical
variable {E : Type} [DecidableEq E]
open Complex

private lemma comp_propagate (U : Finset E) (G : (E → ℂ) → (E → ℂ) → ℂ)
    (h : ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) → G z w = 0 →
      ∀ i ∈ U, ∀ b : ℂ, G (Function.update z i b) w = 0 ∧ G z (Function.update w i b) = 0)
    (hf : Finset E → Finset E → ℂ)
    (hg : ∀ z w, G z w = ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, hf s t * (∏ i ∈ s, z i) * (∏ i ∈ t, w i))
    (h1 : G (fun _ => 1) (fun _ => 1) ≠ 0) :
    ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) → G z w ≠ 0 := by
  intro z w r hz hw hzero
  have eqU (z w x y : E → ℂ) (hx : ∀ i ∈ U, z i = x i) (hy : ∀ i ∈ U, w i = y i) :
      G z w = G x y := by
    rw [hg, hg]
    refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    have eq1 : (∏ i ∈ s, z i) = ∏ i ∈ s, x i :=
      prod_congr rfl fun i hi => hx i (mem_powerset.mp hs hi)
    have eq2 : (∏ i ∈ t, w i) = ∏ i ∈ t, y i :=
      prod_congr rfl fun i hi => hy i (mem_powerset.mp ht hi)
    rw [eq1, eq2]
  let Z := fun a : ℂ => G (fun _ => a) (fun _ => a) = 0
  have advance (x y : E → ℂ) (s a : ℂ) (hx : ∀ i ∈ U, 0 < (s*x i).im)
      (hy : ∀ i ∈ U, 0 < (s*y i).im) (hxy : G x y = 0) (ha : 0 < (s*a).im) :
      Z a := by
    let pos := fun u : E → ℂ => ∀ j ∈ U, 0 < (s*u j).im
    have hu (u : E → ℂ) (hp : pos u) (i : E) : pos (Function.update u i a) := by
      intro j hj
      by_cases hji : j = i
      · simpa [hji] using ha
      · simpa [Function.update_of_ne hji] using hp j hj
    have step (V : Finset E) (hv : V ⊆ U) : ∃ f g : E → ℂ,
        pos f ∧ pos g ∧ G f g = 0 ∧ ∀ j ∈ V, f j = a ∧ g j = a := by
      induction V using Finset.induction_on with
      | empty => exact ⟨x, y, hx, hy, hxy, by simp⟩
      | @insert i V hi ih =>
        obtain ⟨hiU,hvU⟩ := insert_subset_iff.mp hv
        obtain ⟨f,g,hf,hg,hfg,hvg⟩ := ih hvU
        have hfa := (h f g s hf hg hfg i hiU a).1
        have hga := (h _ g s (hu f hf i) hg hfa i hiU a).2
        refine ⟨_,_,hu f hf i,hu g hg i,hga,?_⟩
        intro j hj
        rcases mem_insert.mp hj with hji | hj
        · simp [hji]
        · have hji : j ≠ i := fun H => hi (H ▸ hj)
          simpa [Function.update_of_ne hji] using hvg j hj
    obtain ⟨f,g,_,_,hfg,hfix⟩ := step U (Subset.rfl)
    exact (eqU f g (fun _ => a) (fun _ => a)
      (fun i hi => (hfix i hi).1) (fun i hi => (hfix i hi).2)).symm.trans hfg
  have jump (a b s : ℂ) (ha : Z a) (hsa : 0 < (s*a).im) (hsb : 0 < (s*b).im) :
      Z b :=
    advance (fun _ => a) (fun _ => a) s b (fun _ _ => hsa) (fun _ _ => hsa) ha hsb
  apply h1
  have last : Z I → Z 1 := fun hi =>
    jump I 1 (1+I) hi (by norm_num) (by norm_num)
  rcases lt_trichotomy 0 r.re with hpos | hzre | hneg
  · exact last (advance z w r I hz hw hzero (by simpa using hpos))
  · rcases lt_trichotomy 0 r.im with hp | hzi | hm
    · exact advance z w r 1 hz hw hzero (by simpa using hp)
    · have he : U = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have hr : r = 0 := Complex.ext hzre.symm hzi.symm
        simpa [hr] using hz i hi
      exact (eqU z w _ _ (by simp [he]) (by simp [he])).symm.trans hzero
    · have hm1 := advance z w r (-1) hz hw hzero (by simpa using hm)
      exact last (jump (-1) I (1-I) hm1 (by norm_num) (by norm_num))
  · have hmi := advance z w r (-I) hz hw hzero (by simpa using hneg)
    exact jump (-I) 1 (I-1) hmi (by norm_num) (by norm_num)
end CompProp

section TheoryPart
open Finset
open scoped BigOperators
variable {E : Type} [DecidableEq E]

private lemma theory_initial (R S : Multiset (Multiset E)) (b : E → ℝ)
    (U : Finset E) (hb : ∀ i ∈ U, 0 < b i)
    (hR : ∀ t ∈ R, t.toFinset ⊆ U ∧ t.toFinset.Nonempty)
    (hS : ∀ t ∈ S, t.toFinset ⊆ U ∧ t.toFinset.Nonempty)
    (x y : E → ℂ) (w : ℂ)
    (hx : ∀ i ∈ U, 0 < (w*x i).im) (hy : ∀ i ∈ U, 0 < (w*y i).im) :
    (R.map fun t => ∑ e ∈ t.toFinset, (b e : ℂ) * x e).prod *
      (S.map fun t => ∑ e ∈ t.toFinset, (b e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d).prod ≠ 0 := by
  refine mul_ne_zero (Multiset.prod_ne_zero ?_) (Multiset.prod_ne_zero ?_)
  · intro h0
    rcases Multiset.mem_map.mp h0 with ⟨t, htR, ht0⟩
    obtain ⟨htU, hne⟩ := hR t htR
    have hpos : 0 < (w * ∑ e ∈ t.toFinset, (b e : ℂ) * x e).im := by
      rw [Finset.mul_sum]
      change 0 < Complex.imAddGroupHom _
      rw [map_sum]
      refine Finset.sum_pos (fun e he => ?_) hne
      change 0 < (w * ((b e : ℂ) * x e)).im
      have heU := htU he
      have heq : (w * ((b e : ℂ) * x e)).im = b e * (w * x e).im := by
        rw [show w * ((b e : ℂ) * x e) = (b e : ℂ) * (w * x e) by ring, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [heq]
      exact mul_pos (hb e heU) (hx e heU)
    rw [ht0, mul_zero, Complex.zero_im] at hpos
    exact lt_irrefl 0 hpos
  · intro h0
    rcases Multiset.mem_map.mp h0 with ⟨t, htS, ht0⟩
    obtain ⟨htU, hne⟩ := hS t htS
    have hyne : ∀ e ∈ t.toFinset, y e ≠ 0 := by
      intro e he hye
      have hpos := hy e (htU he)
      rw [hye, mul_zero, Complex.zero_im] at hpos
      exact lt_irrefl 0 hpos
    have hPne : (∏ d ∈ t.toFinset, y d) ≠ 0 := Finset.prod_ne_zero_iff.mpr hyne
    have hfac : ∑ e ∈ t.toFinset, (b e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d =
        (∏ d ∈ t.toFinset, y d) * ∑ e ∈ t.toFinset, (b e : ℂ) * (y e)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e he => ?_)
      have hye := hyne e he
      have hpe : y e * ∏ d ∈ t.toFinset.erase e, y d = ∏ d ∈ t.toFinset, y d :=
        Finset.mul_prod_erase t.toFinset y he
      rw [← hpe]
      field_simp [hye]
    have hsum0 : ∑ e ∈ t.toFinset, (b e : ℂ) * (y e)⁻¹ = 0 := by
      rw [hfac] at ht0
      exact (mul_eq_zero.mp ht0).resolve_left hPne
    have hneg : 0 < (-(w⁻¹ * ∑ e ∈ t.toFinset, (b e : ℂ) * (y e)⁻¹)).im := by
      rw [Complex.neg_im, Finset.mul_sum]
      change 0 < -(Complex.imAddGroupHom _)
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_pos (fun e he => ?_) hne
      change 0 < -(w⁻¹ * ((b e : ℂ) * (y e)⁻¹)).im
      have heU := htU he
      have hwy : 0 < (w * y e).im := hy e heU
      have hwyne : w * y e ≠ 0 := by
        intro hz
        rw [hz, Complex.zero_im] at hwy
        exact lt_irrefl 0 hwy
      have heq : -(w⁻¹ * ((b e : ℂ) * (y e)⁻¹)).im =
          b e * ((w * y e).im / Complex.normSq (w * y e)) := by
        have h1 : w⁻¹ * ((b e : ℂ) * (y e)⁻¹) = (b e : ℂ) * (w * y e)⁻¹ := by
          rw [mul_inv]; ring
        rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.inv_im]
        ring
      rw [heq]
      exact mul_pos (hb e heU) (div_pos hwy (Complex.normSq_pos.mpr hwyne))
    rw [hsum0, mul_zero, neg_zero, Complex.zero_im] at hneg
    exact lt_irrefl 0 hneg

private lemma theory_split_aux {K : Type} [CommRing K] (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → K) (x y : E → K) (a b : K) :
    let P (V : Finset E) (d : Finset E → Finset E → K) (z w : E → K) :=
      ∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)
    P (insert e U) c (Function.update x e a) (Function.update y e b) =
      P U c x y + P U (fun s t => c (insert e s) t) x y * a +
        P U (fun s t => c s (insert e t)) x y * b +
        P U (fun s t => c (insert e s) (insert e t)) x y * a * b := by
  intro P
  have hdisj : Disjoint U.powerset (U.powerset.image (insert e)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
    exact he (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self e t))
  have hinj : Set.InjOn (insert e) (U.powerset : Set (Finset E)) := by
    intro s hs t ht hst
    have hse : e ∉ s := fun h => he (Finset.mem_powerset.mp hs h)
    have hte : e ∉ t := fun h => he (Finset.mem_powerset.mp ht h)
    have her := congrArg (fun u => u.erase e) hst
    simpa [Finset.erase_insert hse, Finset.erase_insert hte] using her
  have hprod_no : ∀ (f : E → K) (val : K) (s : Finset E), s ∈ U.powerset →
      ∏ i ∈ s, Function.update f e val i = ∏ i ∈ s, f i := by
    intro f val s hs
    refine Finset.prod_congr rfl (fun i hi => Function.update_of_ne ?_ _ _)
    intro hie
    exact he (hie ▸ Finset.mem_powerset.mp hs hi)
  have hprod_yes : ∀ (f : E → K) (val : K) (s : Finset E), s ∈ U.powerset →
      ∏ i ∈ insert e s, Function.update f e val i = val * ∏ i ∈ s, f i := by
    intro f val s hs
    have hse : e ∉ s := fun h => he (Finset.mem_powerset.mp hs h)
    rw [Finset.prod_insert hse, Function.update_self, hprod_no f val s hs]
  have hinner : ∀ (s : Finset E) (coeff : Finset E → K) (px : K),
      ∑ t ∈ (insert e U).powerset, coeff t * px * ∏ i ∈ t, Function.update y e b i =
        (∑ t ∈ U.powerset, coeff t * px * ∏ i ∈ t, y i) +
        (∑ t ∈ U.powerset, coeff (insert e t) * px * ∏ i ∈ t, y i) * b := by
    intro s coeff px
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [hprod_no y b t ht]
    · refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [hprod_yes y b t ht]; ring
  have hout : ∀ f : Finset E → K,
      ∑ s ∈ (insert e U).powerset, f s =
        (∑ s ∈ U.powerset, f s) + ∑ s ∈ U.powerset, f (insert e s) := by
    intro f
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
  dsimp only [P]
  rw [hout]
  have hL : ∑ s ∈ U.powerset, ∑ t ∈ (insert e U).powerset,
      c s t * (∏ i ∈ s, Function.update x e a i) * (∏ i ∈ t, Function.update y e b i) =
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * b := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [hprod_no x a s hs, hinner s (c s) (∏ i ∈ s, x i)]
  have hR : ∑ s ∈ U.powerset, ∑ t ∈ (insert e U).powerset,
      c (insert e s) t * (∏ i ∈ insert e s, Function.update x e a i) *
        (∏ i ∈ t, Function.update y e b i) =
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        c (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a * b := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [hprod_yes x a s hs, hinner (insert e s) (c (insert e s)) (a * ∏ i ∈ s, x i),
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl (fun t _ => by ring)
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun t _ => by ring)
  rw [hL, hR]
  ring

private lemma theory_split (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → ℝ) (x y : E → ℝ) (a b : ℝ) :
    let P (V : Finset E) (d : Finset E → Finset E → ℝ) (z w : E → ℝ) :=
      ∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)
    P (insert e U) c (Function.update x e a) (Function.update y e b) =
      P U c x y + P U (fun s t => c (insert e s) t) x y * a +
        P U (fun s t => c s (insert e t)) x y * b +
        P U (fun s t => c (insert e s) (insert e t)) x y * a * b :=
  theory_split_aux U e he c x y a b

private lemma theory_rayleigh (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → ℝ) (x y : E → ℝ)
    (hx : ∀ i ∈ U, 0 < x i) (hy : ∀ i ∈ U, 0 < y i) :
    let P (d : Finset E → Finset E → ℝ) :=
      ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
    (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e U, 0 < (r*z i).im) →
      (∀ i ∈ insert e U, 0 < (r*w i).im) →
      (∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
        (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
    P c * P (fun s t => c (insert e s) (insert e t)) ≤
      P (fun s t => c (insert e s) t) * P (fun s t => c s (insert e t)) := by
  intro P hstab
  by_contra hlt
  push Not at hlt
  set A : ℝ := P c
  set B : ℝ := P (fun s t => c (insert e s) t)
  set C : ℝ := P (fun s t => c s (insert e t))
  set D : ℝ := P (fun s t => c (insert e s) (insert e t))
  have hCD : 0 < C ^ 2 + D ^ 2 := by
    by_contra h0
    have hC0 : C = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
    have hD0 : D = 0 := by nlinarith [sq_nonneg C, sq_nonneg D]
    rw [hC0, hD0, mul_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  let u : ℂ := Complex.I
  let denom : ℂ := (C : ℂ) + (D : ℂ) * Complex.I
  have hdenom_sq : Complex.normSq denom = C ^ 2 + D ^ 2 := by
    simp [denom, Complex.normSq_apply, sq]
  have hdenom_ne : denom ≠ 0 := by
    intro h0
    rw [h0, Complex.normSq_zero] at hdenom_sq
    linarith
  let v : ℂ := -((A : ℂ) + (B : ℂ) * Complex.I) / denom
  have hv_im : v.im = (A * D - B * C) / (C ^ 2 + D ^ 2) := by
    have hv' : v = -((A : ℂ) + (B : ℂ) * Complex.I) * denom⁻¹ := div_eq_mul_inv _ _
    rw [hv']
    simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.inv_re, Complex.inv_im, hdenom_sq]
    have hre : denom.re = C := by simp [denom]
    have him : denom.im = D := by simp [denom]
    rw [hre, him]
    ring
  have hv_im_pos : 0 < v.im := by
    rw [hv_im]
    exact div_pos (by linarith) hCD
  let δ : ℝ := v.im / (|v.re| + 1)
  have hδ_pos : 0 < δ := div_pos hv_im_pos (by positivity)
  let r : ℂ := (1 : ℂ) + (δ : ℂ) * Complex.I
  let z : E → ℂ := Function.update (fun i => (x i : ℂ)) e u
  let w : E → ℂ := Function.update (fun i => (y i : ℂ)) e v
  have hr_re : r.re = 1 := by simp [r]
  have hr_im : r.im = δ := by simp [r]
  have hz : ∀ i ∈ insert e U, 0 < (r * z i).im := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiU
    · simp [z, u, Complex.mul_im, hr_re, hr_im]
    · have hne : i ≠ e := fun h => he (h ▸ hiU)
      simp only [z, Function.update_of_ne hne, Complex.mul_im, hr_re, hr_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
      exact mul_pos hδ_pos (hx i hiU)
  have hw : ∀ i ∈ insert e U, 0 < (r * w i).im := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiU
    · simp only [w, Function.update_self, Complex.mul_im, hr_re, hr_im, one_mul]
      have habs : δ * |v.re| < v.im := by
        dsimp only [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < |v.re| + 1)]
        nlinarith [abs_nonneg v.re]
      have hge : -|v.re| ≤ v.re := neg_abs_le v.re
      nlinarith
    · have hne : i ≠ e := fun h => he (h ▸ hiU)
      simp only [w, Function.update_of_ne hne, Complex.mul_im, hr_re, hr_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
      exact mul_pos hδ_pos (hy i hiU)
  have hne0 := hstab z w r hz hw
  have hcast : ∀ (d : Finset E → Finset E → ℝ),
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        (d s t : ℂ) * (∏ i ∈ s, (x i : ℂ)) * (∏ i ∈ t, (y i : ℂ))) = (P d : ℂ) := by
    intro d
    change _ = Complex.ofRealHom (P d)
    simp only [P, map_sum, map_mul, map_prod]
    rfl
  have hsplit := theory_split_aux (K := ℂ) U e he (fun s t => (c s t : ℂ))
    (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) u v
  dsimp only at hsplit
  change (∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
    (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0 at hne0
  rw [hsplit, hcast c, hcast (fun s t => c (insert e s) t),
    hcast (fun s t => c s (insert e t)), hcast (fun s t => c (insert e s) (insert e t))] at hne0
  have hzero : (A : ℂ) + (B : ℂ) * u + (C : ℂ) * v + (D : ℂ) * u * v = 0 := by
    have h1 : (A : ℂ) + (B : ℂ) * u + (C : ℂ) * v + (D : ℂ) * u * v =
        ((A : ℂ) + (B : ℂ) * Complex.I) + denom * v := by
      dsimp only [u, denom]; ring
    rw [h1]
    dsimp only [v]
    rw [mul_div_cancel₀ _ hdenom_ne]
    ring
  exact hne0 hzero
end TheoryPart

section MatrixTheory
open Complex Finset Topology Filter
variable {E : Type} [DecidableEq E]

private lemma th_limit (a b c d : ℂ)
    (h : ∀ᶠ t : ℂ in 𝓝 0, ∀ s : ℝ, 0 < s →
      a * (s : ℂ)^2 + t * (b + c * s + d * (s : ℂ)^2) ≠ 0) : c = 0 := by
  by_contra hc
  by_cases hb : b = 0
  · let f := fun s : ℝ => c + d * (s : ℂ)
    have hf : ContinuousAt f 0 := by unfold f; fun_prop
    have hn : f 0 ≠ 0 := by simpa [f]
    have ht : Tendsto (fun s : ℝ => -a * (s : ℂ) / f s) (𝓝[>] 0) (𝓝 0) := by
      have hh : ContinuousAt (fun s : ℝ => -a * (s : ℂ) / f s) 0 :=
        ContinuousAt.div (by fun_prop) hf hn
      simpa using hh.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
    obtain ⟨s, hs, hs0, hs1⟩ := ((ht.eventually h).and
      ((eventually_mem_nhdsWithin).and
        (hf.continuousWithinAt.tendsto.eventually (eventually_ne_nhds hn)))).exists
    apply hs s hs0
    rw [hb, show 0 + c * (s : ℂ) + d * (s : ℂ)^2 = f s * s by unfold f; ring,
      ← mul_assoc, div_mul_cancel₀ _ hs1]
    ring
  · let f := fun s : ℝ => b + c * (s : ℂ) + d * (s : ℂ)^2
    have hf : ContinuousAt f 0 := by unfold f; fun_prop
    have hn : f 0 ≠ 0 := by simpa [f]
    have ht : Tendsto (fun s : ℝ => -a * (s : ℂ)^2 / f s) (𝓝[>] 0) (𝓝 0) := by
      have hh : ContinuousAt (fun s : ℝ => -a * (s : ℂ)^2 / f s) 0 :=
        ContinuousAt.div (by fun_prop) hf hn
      simpa using hh.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
    obtain ⟨s, hs, hs0, hs1⟩ := ((ht.eventually h).and
      ((eventually_mem_nhdsWithin).and
        (hf.continuousWithinAt.tendsto.eventually (eventually_ne_nhds hn)))).exists
    apply hs s hs0
    change a * (s : ℂ)^2 + -a * (s : ℂ)^2 / f s * f s = 0
    rw [div_mul_cancel₀ _ hs1]
    ring

private lemma th_pure (a d r : ℂ)
    (h : ∀ᶠ p : ℂ in 𝓝 r, ∀ z : ℂ, 0 < (p*z).im → a + d*z^2 ≠ 0) :
    a = 0 ∨ d = 0 := by
  by_contra! hne
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-a / d) (by decide : 0 < 2)
  have he : a + d*z^2 = 0 := by rw [hz, mul_div_cancel₀ _ hne.2]; ring
  have hn : z ≠ 0 := by
    intro hz0
    exact hne.1 (by simpa [hz0] using he)
  have hzero : ∀ᶠ p : ℂ in 𝓝 r, (p*z).im = 0 := by
    filter_upwards [h] with p hp
    rcases lt_trichotomy 0 (p*z).im with hpos|heq|hneg
    · exact (hp z hpos he).elim
    · exact heq.symm
    · exact (hp (-z) (by rw [mul_neg, neg_im]; exact neg_pos.mpr hneg) (by simpa using he)).elim
  have hr := hzero.self_of_nhds
  have ht : Tendsto (fun s : ℝ => r + s * (I / z)) (𝓝[>] 0) (𝓝 r) := by
    have hh : ContinuousAt (fun s : ℝ => r + s * (I / z)) 0 := by fun_prop
    simpa using hh.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
  obtain ⟨s, hs, hs0⟩ := ((ht.eventually hzero).and eventually_mem_nhdsWithin).exists
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn, add_im, hr, zero_add, mul_I_im, ofReal_re] at hs
  exact (ne_of_gt (show 0 < s from hs0)) hs


private lemma th_transfer (a d b c f r z : ℂ) (hz : 0 < (r*z).im) (h0 : a = 0 ∨ d = 0)
    (h : ∀ᶠ t : ℂ in 𝓝 0, ∀ x : ℂ, 0 < (r*x).im →
      (1-t)*(a+d*x^2) + t*(b+c*x+f*x^2) ≠ 0) : c = 0 := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  apply (mul_eq_zero.mp (show c*z = 0 from ?_)).resolve_right hn
  rcases h0 with ha|hd
  · apply th_limit (d*z^2) b (c*z) ((f-d)*z^2)
    filter_upwards [h] with t ht
    intro s hs
    have hs' : 0 < (r * (z * s)).im := by
      rw [← mul_assoc, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add]
      exact mul_pos hz hs
    convert ht (z*s) hs' using 1
    rw [ha]
    ring
  · apply th_limit a (f*z^2) (c*z) (b-a)
    filter_upwards [h] with t ht
    intro s hs
    have hs' : 0 < (r * (z * (s⁻¹ : ℝ))).im := by
      rw [← mul_assoc, mul_im, ofReal_im, ofReal_re, mul_zero, zero_add]
      exact mul_pos hz (inv_pos.mpr hs)
    have hne := mul_ne_zero (ht _ hs') (pow_ne_zero 2 (ofReal_ne_zero.mpr hs.ne'))
    convert hne using 1
    rw [hd, ofReal_inv]
    have hs0 := ofReal_ne_zero.mpr hs.ne'
    field_simp
    ring


private lemma th_affprod (s : Finset E) (i : E) (b t : ℂ) (z : E → ℂ) :
    (∏ j ∈ s, Function.update z i ((1-t)*z i+t*b) j) =
    (1-t)*(∏ j ∈ s, z j) + t*(∏ j ∈ s, Function.update z i b j) := by
  by_cases hi : i ∈ s
  · rw [prod_update_of_mem hi, prod_update_of_mem hi, ← mul_prod_erase s z hi, sdiff_singleton_eq_erase]
    ring
  · rw [prod_update_of_notMem hi, prod_update_of_notMem hi]
    ring

private lemma th_aff (U : Finset E) (i : E) (b t : ℂ) (z w : E → ℂ)
    (d : Finset E → Finset E → ℂ) :
    let P (x y : E → ℂ) :=
      ∑ s ∈ U.powerset, ∑ q ∈ U.powerset, d s q * (∏ j ∈ s, x j) * (∏ j ∈ q, y j)
    P (Function.update z i ((1-t)*z i+t*b)) w =
      (1-t)*P z w + t*P (Function.update z i b) w ∧
    P z (Function.update w i ((1-t)*w i+t*b)) =
      (1-t)*P z w + t*P z (Function.update w i b) := by
  dsimp only
  constructor <;> simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine sum_congr rfl fun s _ => sum_congr rfl fun q _ => ?_ <;>
    rw [th_affprod] <;> ring

omit [DecidableEq E] in
private lemma th_open (U : Finset E) (z : E → ℂ) (r : ℂ)
    (hz : ∀ i ∈ U, 0 < (r*z i).im) :
    ∀ᶠ p : ℂ in 𝓝 r, ∀ i ∈ U, 0 < (p*z i).im := by
  apply (Finset.eventually_all U).mpr
  intro i hi
  have hc : ContinuousAt (fun p : ℂ => (p*z i).im) r := by fun_prop
  exact hc.eventually (eventually_gt_nhds (hz i hi))

private lemma th_open_aff (U : Finset E) (z : E → ℂ) (r : ℂ)
    (hz : ∀ i ∈ U, 0 < (r*z i).im) (i : E) (b : ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, ∀ j ∈ U, 0 < (r * Function.update z i ((1-t)*z i+t*b) j).im := by
  have hc : ContinuousAt (fun t : ℂ => (r*((1-t)*z i+t*b)).im) 0 := by fun_prop
  by_cases hi : i ∈ U
  · have hh : 0 < (r*((1-(0:ℂ))*z i+0*b)).im := by simpa using hz i hi
    filter_upwards [hc.eventually (eventually_gt_nhds hh)] with t ht j hj
    by_cases hji : j = i
    · rw [hji, Function.update_self]; exact ht
    · rw [Function.update_of_ne hji]; exact hz j hj
  · filter_upwards with t j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact hz j hj


private lemma th_abstract (U : Finset E) (A G D : Finset E → Finset E → ℂ) :
    let P (d : Finset E → Finset E → ℂ) (z w : E → ℂ) :=
      ∑ s ∈ U.powerset, ∑ q ∈ U.powerset, d s q * (∏ j ∈ s, z j) * (∏ j ∈ q, w j)
    (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) → ∀ x : ℂ, 0 < (r*x).im →
      P A z w + P G z w*x + P D z w*x^2 ≠ 0) →
    P G (fun _ => 1) (fun _ => 1) ≠ 0 →
    ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) → P G z w ≠ 0 := by
  intro P h h1
  refine comp_propagate U (P G) ?_ G (fun _ _ => rfl) h1
  intro z w r hz hw hg i hi b
  have hp : P A z w = 0 ∨ P D z w = 0 := by
    apply th_pure _ _ r
    filter_upwards [th_open U z r hz, th_open U w r hw] with p hzp hwp x hx
    simpa only [hg, zero_mul, add_zero] using h z w p hzp hwp x hx
  constructor
  · let y := Function.update z i b
    apply th_transfer (P A z w) (P D z w) (P A y w) _ (P D y w) r (z i) (hz i hi) hp
    filter_upwards [th_open_aff U z r hz i b] with t ht x hx
    have H := h _ w r ht hw x hx
    have ha (d : Finset E → Finset E → ℂ) :
        P d (Function.update z i ((1-t)*z i+t*b)) w = (1-t)*P d z w + t*P d y w :=
      (th_aff U i b t z w d).1
    rw [ha, ha, ha, hg] at H
    convert H using 1
    unfold y
    ring
  · let y := Function.update w i b
    apply th_transfer (P A z w) (P D z w) (P A z y) _ (P D z y) r (w i) (hw i hi) hp
    filter_upwards [th_open_aff U w r hw i b] with t ht x hx
    have H := h z _ r hz ht x hx
    have ha (d : Finset E → Finset E → ℂ) :
        P d z (Function.update w i ((1-t)*w i+t*b)) = (1-t)*P d z w + t*P d z y :=
      (th_aff U i b t z w d).2
    rw [ha, ha, ha, hg] at H
    convert H using 1
    unfold y
    ring


private lemma th_scaled (U : Finset E) (e : E) (r x : ℂ) (z : E → ℂ)
    (hz : ∀ i ∈ U, 0 < (r*z i).im) (hx : 0 < (r*x).im) (u : ℝ) (hu : 0 < u) :
    ∀ i ∈ insert e U, 0 < (r * Function.update z e (x / u) i).im := by
  intro i hi
  by_cases he : i = e
  · rw [he, Function.update_self, ← mul_div_assoc, div_eq_mul_inv, ← ofReal_inv, mul_im,
      ofReal_im, ofReal_re, mul_zero, zero_add]
    exact mul_pos hx (inv_pos.mpr hu)
  · rw [Function.update_of_ne he]
    exact hz i ((mem_insert.mp hi).resolve_left he)

private lemma theory_contract (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → ℝ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    let f := fun s t => c (insert e s) t / u + c s (insert e t) / v
    (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e U, 0 < (r*z i).im) →
      (∀ i ∈ insert e U, 0 < (r*w i).im) →
      (∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
        (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
    0 < (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, f s t) →
    ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r*z i).im) →
      (∀ i ∈ U, 0 < (r*w i).im) →
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        (f s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0 := by
  intro f h h1
  let A := fun s t => (c s t : ℂ)
  let G := fun s t => (f s t : ℂ)
  let D := fun s t => A (insert e s) (insert e t) / u / v
  apply th_abstract U A G D
  · intro z w r hz hw x hx
    have H := h _ _ r (th_scaled U e r x z hz hx u hu) (th_scaled U e r x w hw hx v hv)
    have splitEq := theory_split_aux U e he A z w (x / u) (x / v)
    dsimp only [A] at splitEq
    rw [splitEq] at H
    convert H using 1
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    dsimp only [G, f, D, A]
    push_cast
    simp only [div_eq_mul_inv]
    ring
  · have hh := ofReal_ne_zero.mpr h1.ne'
    simpa [G] using hh

end MatrixTheory

section Ind
open Finset
open scoped BigOperators
variable {E : Type} [DecidableEq E]

omit [DecidableEq E] in
/-- Product-of-powers weighted AM-GM for a single row factor `∑ e ∈ t, p e * x e`. -/
private lemma ind_row_cap (t : Finset E) (p x : E → ℝ)
    (hp : ∀ e ∈ t, 0 ≤ p e) (hsum : ∑ e ∈ t, p e = 1)
    (hx : ∀ e ∈ t, 0 < x e) :
    ∏ e ∈ t, (x e) ^ (p e) ≤ ∑ e ∈ t, p e * x e := by
  exact Real.geom_mean_le_arith_mean_weighted t p x hp hsum (fun e he => (hx e he).le)

/-- Weighted AM-GM for a single column factor `∑ e ∈ t, p e * ∏ d ∈ t.erase e, y d`. -/
private lemma ind_col_cap (t : Finset E) (p y : E → ℝ)
    (hp : ∀ e ∈ t, 0 ≤ p e) (hsum : ∑ e ∈ t, p e = 1)
    (hy : ∀ e ∈ t, 0 < y e) :
    ∏ d ∈ t, (y d) ^ (1 - p d) ≤ ∑ e ∈ t, p e * ∏ d ∈ t.erase e, y d := by
  have h1 : ∏ e ∈ t, (∏ d ∈ t.erase e, y d) ^ (p e) ≤
      ∑ e ∈ t, p e * ∏ d ∈ t.erase e, y d := by
    refine Real.geom_mean_le_arith_mean_weighted t p (fun e => ∏ d ∈ t.erase e, y d) hp hsum ?_
    intro e _
    exact Finset.prod_nonneg (fun d hd => (hy d (Finset.mem_of_mem_erase hd)).le)
  refine le_trans ?_ h1
  have hprod : ∏ e ∈ t, (∏ d ∈ t.erase e, y d) ^ (p e) =
      ∏ d ∈ t, (y d) ^ (1 - p d) := by
    have hstep : ∀ e ∈ t, (∏ d ∈ t.erase e, y d) ^ (p e) =
        ∏ d ∈ t.erase e, (y d) ^ (p e) := fun e _ =>
      (Real.finsetProd_rpow (t.erase e) y (fun d hd => (hy d (Finset.mem_of_mem_erase hd)).le) (p e)).symm
    rw [Finset.prod_congr rfl hstep]
    have hif : ∀ e ∈ t, ∏ d ∈ t.erase e, (y d) ^ (p e) =
        ∏ d ∈ t, (if d = e then (1 : ℝ) else (y d) ^ (p e)) := by
      intro e he
      rw [← Finset.prod_erase_mul t _ he, if_pos rfl, mul_one]
      exact Finset.prod_congr rfl (fun d hd => (if_neg (Finset.ne_of_mem_erase hd)).symm)
    rw [Finset.prod_congr rfl hif, Finset.prod_comm]
    refine Finset.prod_congr rfl (fun d hd => ?_)
    have hif2 : ∏ e ∈ t, (if d = e then (1 : ℝ) else (y d) ^ (p e)) =
        ∏ e ∈ t.erase d, (y d) ^ (p e) := by
      rw [← Finset.prod_erase_mul t _ hd, if_pos rfl, mul_one]
      exact Finset.prod_congr rfl (fun e he => if_neg (Finset.ne_of_mem_erase he).symm)
    rw [hif2, ← Real.rpow_sum_of_pos (hy d hd)]
    congr 1
    have hsub := Finset.add_sum_erase t p hd
    linarith
  exact hprod.ge

/-- Partition product: for nodup `R.sum` with `R.sum.toFinset = U`, the product over `R`
of block products equals the product over `U`. -/
private lemma ind_multiset_prod_toFinset (R : Multiset (Multiset E)) (g : E → ℝ)
    (hnodup : R.sum.Nodup) :
    (R.map fun t => ∏ e ∈ t.toFinset, g e).prod = ∏ e ∈ R.sum.toFinset, g e := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.nodup_add] at hnodup
    rcases hnodup with ⟨ha_nd, hs_nd, hdisj⟩
    rw [Multiset.map_cons, Multiset.prod_cons, ih hs_nd]
    rw [Multiset.sum_cons, Multiset.toFinset_add]
    have hdisj_f : Disjoint a.toFinset s.sum.toFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Multiset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mp he1) (Multiset.mem_toFinset.mp he2)
    rw [Finset.prod_union hdisj_f]

/-- Initial capacity `≥ 1` for the product of row and column polynomials over active `U`. -/
private lemma ind_init_cap (U : Finset E) (R S : Multiset (Multiset E)) (p : E → ℝ)
    (hRS : R.sum = S.sum) (hnd : R.sum.Nodup) (hU : R.sum.toFinset = U)
    (hp : ∀ e ∈ U, 0 < p e ∧ p e < 1)
    (hmargin : ∀ t ∈ R + S, ∑ e ∈ t.toFinset, p e = 1)
    (x y : E → ℝ) (hx : ∀ e ∈ U, 0 < x e) (hy : ∀ e ∈ U, 0 < y e) :
    ∏ e ∈ U, (x e) ^ (p e) * (y e) ^ (1 - p e) ≤
      (R.map fun t => ∑ e ∈ t.toFinset, p e * x e).prod *
        (S.map fun t => ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d).prod := by
  have hsubR : ∀ t ∈ R, t.toFinset ⊆ U := by
    intro t ht e he
    rw [← hU, Multiset.mem_toFinset]
    obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem ht
    rw [Multiset.sum_cons]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp he))
  have hsubS : ∀ t ∈ S, t.toFinset ⊆ U := by
    intro t ht e he
    rw [← hU, hRS, Multiset.mem_toFinset]
    obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem ht
    rw [Multiset.sum_cons]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp he))
  have hR_le : (R.map fun t => ∏ e ∈ t.toFinset, (x e) ^ (p e)).prod ≤
      (R.map fun t => ∑ e ∈ t.toFinset, p e * x e).prod := by
    have hle : ∀ t ∈ R, 0 ≤ ∏ e ∈ t.toFinset, (x e) ^ (p e) ∧
        ∏ e ∈ t.toFinset, (x e) ^ (p e) ≤ ∑ e ∈ t.toFinset, p e * x e := by
      intro t ht
      refine ⟨Finset.prod_nonneg (fun e he => (Real.rpow_pos_of_pos (hx e (hsubR t ht he)) _).le), ?_⟩
      exact ind_row_cap t.toFinset p x (fun e he => (hp e (hsubR t ht he)).1.le)
        (hmargin t (Multiset.mem_add.mpr (Or.inl ht))) (fun e he => hx e (hsubR t ht he))
    clear hsubR hsubS hRS hnd hU hmargin
    induction R using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have ha := hle a (Multiset.mem_cons_self a s)
      have hs := ih (fun t ht => hle t (Multiset.mem_cons_of_mem ht))
      have hs_nn : 0 ≤ (s.map fun t => ∏ e ∈ t.toFinset, (x e) ^ (p e)).prod :=
        Multiset.prod_nonneg (fun r hr => by
          rcases Multiset.mem_map.mp hr with ⟨t, ht, rfl⟩
          exact (hle t (Multiset.mem_cons_of_mem ht)).1)
      exact mul_le_mul ha.2 hs hs_nn (le_trans ha.1 ha.2)
  have hS_le : (S.map fun t => ∏ e ∈ t.toFinset, (y e) ^ (1 - p e)).prod ≤
      (S.map fun t => ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d).prod := by
    have hle : ∀ t ∈ S, 0 ≤ ∏ e ∈ t.toFinset, (y e) ^ (1 - p e) ∧
        ∏ e ∈ t.toFinset, (y e) ^ (1 - p e) ≤
          ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d := by
      intro t ht
      refine ⟨Finset.prod_nonneg (fun e he => (Real.rpow_pos_of_pos (hy e (hsubS t ht he)) _).le), ?_⟩
      exact ind_col_cap t.toFinset p y (fun e he => (hp e (hsubS t ht he)).1.le)
        (hmargin t (Multiset.mem_add.mpr (Or.inr ht))) (fun e he => hy e (hsubS t ht he))
    clear hsubR hsubS hRS hnd hU hR_le hmargin
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have ha := hle a (Multiset.mem_cons_self a s)
      have hs := ih (fun t ht => hle t (Multiset.mem_cons_of_mem ht))
      have hs_nn : 0 ≤ (s.map fun t => ∏ e ∈ t.toFinset, (y e) ^ (1 - p e)).prod :=
        Multiset.prod_nonneg (fun r hr => by
          rcases Multiset.mem_map.mp hr with ⟨t, ht, rfl⟩
          exact (hle t (Multiset.mem_cons_of_mem ht)).1)
      exact mul_le_mul ha.2 hs hs_nn (le_trans ha.1 ha.2)
  rw [ind_multiset_prod_toFinset R _ hnd, hU] at hR_le
  have hndS : S.sum.Nodup := hRS ▸ hnd
  rw [ind_multiset_prod_toFinset S _ hndS, ← hRS, hU] at hS_le
  rw [Finset.prod_mul_distrib]
  have h1_nn : 0 ≤ ∏ e ∈ U, (x e) ^ (p e) :=
    Finset.prod_nonneg (fun e he => (Real.rpow_pos_of_pos (hx e he) _).le)
  have h2_nn : 0 ≤ ∏ e ∈ U, (y e) ^ (1 - p e) :=
    Finset.prod_nonneg (fun e he => (Real.rpow_pos_of_pos (hy e he) _).le)
  exact mul_le_mul hR_le hS_le h2_nn (le_trans h1_nn hR_le)

/-- Scalar unit-join capacity inequality:
if `Φ * a^u * b^v ≤ A + B*a + C*b + D*a*b` for all `a, b > 0`, with `A*D ≤ B*C`,
`A,B,C,D ≥ 0`, `u,v > 0`, `u + v = 1`, then `Φ ≤ B/u + C/v`. -/
private lemma ind_scalar_join {A B C D u v Φ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) (hΦ : 0 ≤ Φ)
    (hray : A * D ≤ B * C)
    (hcap : ∀ a b : ℝ, 0 < a → 0 < b → Φ * a ^ u * b ^ v ≤ A + B * a + C * b + D * a * b) :
    Φ ≤ B / u + C / v := by
  by_cases hB0 : B = 0
  · subst hB0
    simp only [zero_div, zero_add, zero_mul] at hray ⊢
    have hAD : A = 0 ∨ D = 0 := mul_eq_zero.mp (le_antisymm hray (mul_nonneg hA hD))
    rcases hAD with rfl | rfl
    · -- A = 0, B = 0: set a = b = t > 0
      have hle : ∀ t : ℝ, 0 < t → Φ ≤ C + D * t := by
        intro t ht
        have h1 := hcap t t ht ht
        have hpow : t ^ u * t ^ v = t := by
          rw [← Real.rpow_add ht, huv, Real.rpow_one]
        rw [mul_assoc, hpow] at h1
        nlinarith
      have hC_ge : Φ ≤ C := by
        by_contra hlt
        push Not at hlt
        by_cases hD0 : D = 0
        · have := hle 1 one_pos; linarith
        · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
          have := hle ((Φ - C) / (2 * D)) (div_pos (by linarith) (by positivity))
          have hmul : D * ((Φ - C) / (2 * D)) = (Φ - C) / 2 := by field_simp
          linarith
      have hv1 : v ≤ 1 := by linarith
      have : C ≤ C / v := by
        rw [le_div_iff₀ hv]
        nlinarith
      exact le_trans hC_ge this
    · -- D = 0, B = 0: set b = 1 and let a → ∞
      have hΦ0 : Φ = 0 := by
        by_contra hne
        have hΦpos : 0 < Φ := lt_of_le_of_ne hΦ (Ne.symm hne)
        let K := (A + C + 1) / Φ
        have hKpos : 0 < K := by positivity
        let a := max 1 (K ^ (u⁻¹))
        have ha : 0 < a := lt_of_lt_of_le one_pos (le_max_left _ _)
        have h1 := hcap a 1 ha one_pos
        simp only [Real.one_rpow, mul_one, zero_mul, add_zero] at h1
        have hau : K ≤ a ^ u := by
          have hge : K ^ (u⁻¹) ≤ a := le_max_right _ _
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hKpos.le _) hge hu.le
          rwa [← Real.rpow_mul hKpos.le, inv_mul_cancel₀ hu.ne', Real.rpow_one] at hpow
        have : A + C + 1 ≤ Φ * a ^ u := by
          have hmul := mul_le_mul_of_nonneg_left hau hΦpos.le
          have hcancel : Φ * K = A + C + 1 := by dsimp [K]; field_simp
          linarith
        linarith
      rw [hΦ0]
      exact div_nonneg hC hv.le
  · by_cases hC0 : C = 0
    · subst hC0
      simp only [zero_div, add_zero, mul_zero] at hray ⊢
      have hAD : A = 0 ∨ D = 0 := mul_eq_zero.mp (le_antisymm hray (mul_nonneg hA hD))
      rcases hAD with rfl | rfl
      · have hle : ∀ t : ℝ, 0 < t → Φ ≤ B + D * t := by
          intro t ht
          have h1 := hcap t t ht ht
          have hpow : t ^ u * t ^ v = t := by
            rw [← Real.rpow_add ht, huv, Real.rpow_one]
          rw [mul_assoc, hpow] at h1
          nlinarith
        have hB_ge : Φ ≤ B := by
          by_contra hlt
          push Not at hlt
          by_cases hD0 : D = 0
          · have := hle 1 one_pos; linarith
          · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
            have := hle ((Φ - B) / (2 * D)) (div_pos (by linarith) (by positivity))
            have hmul : D * ((Φ - B) / (2 * D)) = (Φ - B) / 2 := by field_simp
            linarith
        have hu1 : u ≤ 1 := by linarith
        have : B ≤ B / u := by
          rw [le_div_iff₀ hu]
          nlinarith
        exact le_trans hB_ge this
      · have hΦ0 : Φ = 0 := by
          by_contra hne
          have hΦpos : 0 < Φ := lt_of_le_of_ne hΦ (Ne.symm hne)
          let K := (A + B + 1) / Φ
          have hKpos : 0 < K := by positivity
          let b := max 1 (K ^ (v⁻¹))
          have hb : 0 < b := lt_of_lt_of_le one_pos (le_max_left _ _)
          have h1 := hcap 1 b one_pos hb
          simp only [Real.one_rpow, mul_one, zero_mul, add_zero] at h1
          have hbv : K ≤ b ^ v := by
            have hge : K ^ (v⁻¹) ≤ b := le_max_right _ _
            have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hKpos.le _) hge hv.le
            rwa [← Real.rpow_mul hKpos.le, inv_mul_cancel₀ hv.ne', Real.rpow_one] at hpow
          have : A + B + 1 ≤ Φ * b ^ v := by
            have hmul := mul_le_mul_of_nonneg_left hbv hΦpos.le
            have hcancel : Φ * K = A + B + 1 := by dsimp [K]; field_simp
            linarith
          linarith
        rw [hΦ0]
        exact div_nonneg hB hu.le
    · -- Main case: B > 0 and C > 0
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      let a0 : ℝ := u ^ 2 / B
      let b0 : ℝ := v ^ 2 / C
      have ha0 : 0 < a0 := div_pos (sq_pos_of_pos hu) hBpos
      have hb0 : 0 < b0 := div_pos (sq_pos_of_pos hv) hCpos
      have hBa0 : B * a0 = u ^ 2 := by dsimp [a0]; field_simp
      have hCb0 : C * b0 = v ^ 2 := by dsimp [b0]; field_simp
      have hscale : ∀ t : ℝ, 0 < t →
          Φ * a0 ^ u * b0 ^ v ≤ A / t + (u ^ 2 + v ^ 2) + t * (D * a0 * b0) := by
        intro t ht
        have h1 := hcap (t * a0) (t * b0) (mul_pos ht ha0) (mul_pos ht hb0)
        rw [Real.mul_rpow ht.le ha0.le, Real.mul_rpow ht.le hb0.le] at h1
        have hpow : t ^ u * t ^ v = t := by
          rw [← Real.rpow_add ht, huv, Real.rpow_one]
        have hlhs : Φ * (t ^ u * a0 ^ u) * (t ^ v * b0 ^ v) = t * (Φ * a0 ^ u * b0 ^ v) := by
          calc Φ * (t ^ u * a0 ^ u) * (t ^ v * b0 ^ v)
              = (t ^ u * t ^ v) * (Φ * a0 ^ u * b0 ^ v) := by ring
            _ = t * (Φ * a0 ^ u * b0 ^ v) := by rw [hpow]
        have hrhs : A + B * (t * a0) + C * (t * b0) + D * (t * a0) * (t * b0) =
            t * (A / t + (u ^ 2 + v ^ 2) + t * (D * a0 * b0)) := by
          have hAt : t * (A / t) = A := mul_div_cancel₀ A ht.ne'
          calc A + B * (t * a0) + C * (t * b0) + D * (t * a0) * (t * b0)
              = A + t * (B * a0) + t * (C * b0) + t * t * (D * a0 * b0) := by ring
            _ = t * (A / t) + t * u ^ 2 + t * v ^ 2 + t * t * (D * a0 * b0) := by
                rw [hAt, hBa0, hCb0]
            _ = t * (A / t + (u ^ 2 + v ^ 2) + t * (D * a0 * b0)) := by ring
        rw [hlhs, hrhs] at h1
        exact le_of_mul_le_mul_left h1 ht
      have hcore : Φ * a0 ^ u * b0 ^ v ≤ 1 := by
        by_cases hA0 : A = 0
        · -- A = 0: let t → 0+
          have hle : ∀ t : ℝ, 0 < t → Φ * a0 ^ u * b0 ^ v ≤ (u ^ 2 + v ^ 2) + t * (D * a0 * b0) := by
            intro t ht
            simpa [hA0] using hscale t ht
          have hle2 : Φ * a0 ^ u * b0 ^ v ≤ u ^ 2 + v ^ 2 := by
            by_contra hgt
            push Not at hgt
            by_cases hD0 : D = 0
            · have := hle 1 one_pos; simp [hD0] at this; linarith
            · have hKpos : 0 < D * a0 * b0 :=
                mul_pos (mul_pos (lt_of_le_of_ne hD (Ne.symm hD0)) ha0) hb0
              have := hle ((Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2)) / (2 * (D * a0 * b0)))
                (div_pos (by linarith) (by positivity))
              have hmul : (Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2)) / (2 * (D * a0 * b0)) *
                  (D * a0 * b0) = (Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2)) / 2 := by field_simp
              linarith
          have huv2 : u ^ 2 + v ^ 2 ≤ 1 := by nlinarith
          exact le_trans hle2 huv2
        · by_cases hD0 : D = 0
          · -- D = 0: let t → ∞
            have hle : ∀ t : ℝ, 0 < t → Φ * a0 ^ u * b0 ^ v ≤ A / t + (u ^ 2 + v ^ 2) := by
              intro t ht
              simpa [hD0] using hscale t ht
            have hle2 : Φ * a0 ^ u * b0 ^ v ≤ u ^ 2 + v ^ 2 := by
              by_contra hgt
              push Not at hgt
              have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
              let t := 2 * A / (Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2))
              have ht : 0 < t := div_pos (by positivity) (by linarith)
              have := hle t ht
              have hdiv : A / t = (Φ * a0 ^ u * b0 ^ v - (u ^ 2 + v ^ 2)) / 2 := by
                dsimp [t]; field_simp
              linarith
            have huv2 : u ^ 2 + v ^ 2 ≤ 1 := by nlinarith
            exact le_trans hle2 huv2
          · -- Both A > 0 and D > 0: optimal t = sqrt(A / (D * a0 * b0))
            have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
            have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
            have hDab : 0 < D * a0 * b0 := mul_pos (mul_pos hDpos ha0) hb0
            let t := Real.sqrt (A / (D * a0 * b0))
            have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hApos hDab)
            have h1 := hscale t ht
            have hsq : A / t + t * (D * a0 * b0) = 2 * Real.sqrt (A * (D * a0 * b0)) := by
              have ht2 : t * t = A / (D * a0 * b0) := Real.mul_self_sqrt (div_pos hApos hDab).le
              have hAD_eq : t * (D * a0 * b0) = Real.sqrt (A * (D * a0 * b0)) := by
                have hpos1 : 0 ≤ t * (D * a0 * b0) := mul_nonneg ht.le hDab.le
                have hsq1 : (t * (D * a0 * b0)) ^ 2 = A * (D * a0 * b0) := by
                  calc (t * (D * a0 * b0)) ^ 2 = (t * t) * (D * a0 * b0) ^ 2 := by ring
                    _ = (A / (D * a0 * b0)) * (D * a0 * b0) ^ 2 := by rw [ht2]
                    _ = A * (D * a0 * b0) := by field_simp
                rw [← Real.sqrt_sq hpos1, hsq1]
              have hAt_eq : A / t = Real.sqrt (A * (D * a0 * b0)) := by
                rw [div_eq_iff ht.ne']
                symm
                calc Real.sqrt (A * (D * a0 * b0)) * t
                    = (t * (D * a0 * b0)) * t := by rw [← hAD_eq]
                  _ = (t * t) * (D * a0 * b0) := by ring
                  _ = (A / (D * a0 * b0)) * (D * a0 * b0) := by rw [ht2]
                  _ = A := div_mul_cancel₀ A hDab.ne'
              linarith
            have hprod_le : A * (D * a0 * b0) ≤ (u * v) ^ 2 := by
              have heq : A * (D * a0 * b0) = (A * D) / (B * C) * (u * v) ^ 2 := by
                dsimp [a0, b0]; field_simp
              rw [heq]
              have hfrac : (A * D) / (B * C) ≤ 1 := (div_le_one (mul_pos hBpos hCpos)).mpr hray
              nlinarith [sq_nonneg (u * v)]
            have hsqrt_le : Real.sqrt (A * (D * a0 * b0)) ≤ u * v := by
              rw [← Real.sqrt_sq (mul_pos hu hv).le]
              exact Real.sqrt_le_sqrt hprod_le
            have huv_sq : u ^ 2 + v ^ 2 + 2 * (u * v) = 1 := by nlinarith
            linarith
      -- Finally Φ ≤ a0^(-u) * b0^(-v) = (B/u^2)^u * (C/v^2)^v ≤ u*(B/u^2) + v*(C/v^2) = B/u + C/v
      have ha0u : 0 < a0 ^ u := Real.rpow_pos_of_pos ha0 u
      have hb0v : 0 < b0 ^ v := Real.rpow_pos_of_pos hb0 v
      have hΦ_le : Φ ≤ (B / u ^ 2) ^ u * (C / v ^ 2) ^ v := by
        have hinv1 : a0 ^ u * (B / u ^ 2) ^ u = 1 := by
          rw [← Real.mul_rpow ha0.le (div_nonneg hBpos.le (sq_nonneg u))]
          have : a0 * (B / u ^ 2) = 1 := by dsimp [a0]; field_simp
          rw [this, Real.one_rpow]
        have hinv2 : b0 ^ v * (C / v ^ 2) ^ v = 1 := by
          rw [← Real.mul_rpow hb0.le (div_nonneg hCpos.le (sq_nonneg v))]
          have : b0 * (C / v ^ 2) = 1 := by dsimp [b0]; field_simp
          rw [this, Real.one_rpow]
        have hmul := mul_le_mul_of_nonneg_right hcore
          (mul_nonneg (Real.rpow_nonneg (div_nonneg hBpos.le (sq_nonneg u)) u)
            (Real.rpow_nonneg (div_nonneg hCpos.le (sq_nonneg v)) v))
        have hsimp : Φ * a0 ^ u * b0 ^ v * ((B / u ^ 2) ^ u * (C / v ^ 2) ^ v) = Φ := by
          calc Φ * a0 ^ u * b0 ^ v * ((B / u ^ 2) ^ u * (C / v ^ 2) ^ v)
              = Φ * (a0 ^ u * (B / u ^ 2) ^ u) * (b0 ^ v * (C / v ^ 2) ^ v) := by ring
            _ = Φ := by rw [hinv1, hinv2]; ring
        linarith
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hu.le hv.le
        (div_nonneg hBpos.le (sq_nonneg u)) (div_nonneg hCpos.le (sq_nonneg v)) huv
      have hrhs_eq : u * (B / u ^ 2) + v * (C / v ^ 2) = B / u + C / v := by
        field_simp
      linarith

/-- One-edge contraction preserves capacity `≥ 1` given Rayleigh `A * D ≤ B * C`. -/
private lemma ind_contract_cap (U : Finset E) (e : E) (he : e ∉ U)
    (c : Finset E → Finset E → ℝ) (p : E → ℝ)
    (hp_e : 0 < p e ∧ p e < 1)
    (hc : ∀ s ∈ (insert e U).powerset, ∀ t ∈ (insert e U).powerset, 0 ≤ c s t)
    (hsplit : ∀ (x y : E → ℝ) (a b : ℝ),
      (∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
        c s t * (∏ i ∈ s, Function.update x e a i) * (∏ i ∈ t, Function.update y e b i)) =
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * b +
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a * b)
    (hray : ∀ (x y : E → ℝ), (∀ i ∈ U, 0 < x i) → (∀ i ∈ U, 0 < y i) →
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) ≤
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)))
    (hcap : ∀ (x y : E → ℝ), (∀ i ∈ insert e U, 0 < x i) → (∀ i ∈ insert e U, 0 < y i) →
      ∏ i ∈ insert e U, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
        ∑ s ∈ (insert e U).powerset, ∑ t ∈ (insert e U).powerset,
          c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) :
    ∀ (x y : E → ℝ), (∀ i ∈ U, 0 < x i) → (∀ i ∈ U, 0 < y i) →
      ∏ i ∈ U, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
        ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
          (c (insert e s) t / p e + c s (insert e t) / (1 - p e)) *
            (∏ i ∈ s, x i) * (∏ i ∈ t, y i) := by
  intro x y hx hy
  let A := ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
  let B := ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
  let C := ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
  let D := ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
  let Φ := ∏ i ∈ U, (x i) ^ (p i) * (y i) ^ (1 - p i)
  have hmem0 : ∀ s ∈ U.powerset, s ∈ (insert e U).powerset := fun s hs =>
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hs).trans (Finset.subset_insert e U))
  have hmem1 : ∀ s ∈ U.powerset, insert e s ∈ (insert e U).powerset := fun s hs =>
    Finset.mem_powerset.mpr (Finset.insert_subset_insert e (Finset.mem_powerset.mp hs))
  have hpx : ∀ s ∈ U.powerset, 0 ≤ ∏ i ∈ s, x i := fun s hs =>
    Finset.prod_nonneg (fun i hi => (hx i (Finset.mem_powerset.mp hs hi)).le)
  have hpy : ∀ t ∈ U.powerset, 0 ≤ ∏ i ∈ t, y i := fun t ht =>
    Finset.prod_nonneg (fun i hi => (hy i (Finset.mem_powerset.mp ht hi)).le)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun s hs => Finset.sum_nonneg (fun t ht =>
    mul_nonneg (mul_nonneg (hc s (hmem0 s hs) t (hmem0 t ht)) (hpx s hs)) (hpy t ht)))
  have hB : 0 ≤ B := Finset.sum_nonneg (fun s hs => Finset.sum_nonneg (fun t ht =>
    mul_nonneg (mul_nonneg (hc _ (hmem1 s hs) t (hmem0 t ht)) (hpx s hs)) (hpy t ht)))
  have hC : 0 ≤ C := Finset.sum_nonneg (fun s hs => Finset.sum_nonneg (fun t ht =>
    mul_nonneg (mul_nonneg (hc s (hmem0 s hs) _ (hmem1 t ht)) (hpx s hs)) (hpy t ht)))
  have hD : 0 ≤ D := Finset.sum_nonneg (fun s hs => Finset.sum_nonneg (fun t ht =>
    mul_nonneg (mul_nonneg (hc _ (hmem1 s hs) _ (hmem1 t ht)) (hpx s hs)) (hpy t ht)))
  have hΦ : 0 ≤ Φ := Finset.prod_nonneg (fun i hi =>
    mul_nonneg (Real.rpow_pos_of_pos (hx i hi) _).le (Real.rpow_pos_of_pos (hy i hi) _).le)
  have hcap_ab : ∀ a b : ℝ, 0 < a → 0 < b → Φ * a ^ (p e) * b ^ (1 - p e) ≤ A + B * a + C * b + D * a * b := by
    intro a b ha hb
    have h1 := hcap (Function.update x e a) (Function.update y e b)
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simpa using ha
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' he)]; exact hx i hi')
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simpa using hb
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' he)]; exact hy i hi')
    rw [hsplit x y a b] at h1
    rw [Finset.prod_insert he, Function.update_self, Function.update_self] at h1
    have hprod_eq : ∏ i ∈ U, (Function.update x e a i) ^ (p i) * (Function.update y e b i) ^ (1 - p i) = Φ := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : i ≠ e := ne_of_mem_of_not_mem hi he
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
    rw [hprod_eq] at h1
    linarith
  have hmain := ind_scalar_join hA hB hC hD hp_e.1 (by linarith [hp_e.2]) (by ring) hΦ (hray x y hx hy) hcap_ab
  have hrhs_eq : ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
      (c (insert e s) t / p e + c s (insert e t) / (1 - p e)) *
        (∏ i ∈ s, x i) * (∏ i ∈ t, y i) = B / p e + C / (1 - p e) := by
    have hstep : ∀ s ∈ U.powerset, ∀ t ∈ U.powerset,
        (c (insert e s) t / p e + c s (insert e t) / (1 - p e)) *
          (∏ i ∈ s, x i) * (∏ i ∈ t, y i) =
        c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / p e +
          c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / (1 - p e) := by
      intro s _ t _; ring
    calc ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
          (c (insert e s) t / p e + c s (insert e t) / (1 - p e)) *
            (∏ i ∈ s, x i) * (∏ i ∈ t, y i)
        = ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
            (c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / p e +
              c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / (1 - p e)) :=
          Finset.sum_congr rfl (fun s hs => Finset.sum_congr rfl (fun t ht => hstep s hs t ht))
      _ = (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
            c (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / p e) +
          (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
            c s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) / (1 - p e)) := by
          simp only [Finset.sum_add_distrib]
      _ = B / p e + C / (1 - p e) := by
          simp only [← Finset.sum_div, B, C]
  rw [hrhs_eq]
  exact hmain

/-- Full Finset contraction formula: iteratively contracting all edges in `U` from `c`
yields `1 ≤ ∑ s ∈ U.powerset, c s (U \ s) * (∏ e ∈ s, (p e)⁻¹) * (∏ e ∈ U \ s, (1 - p e)⁻¹)`. -/
private lemma ind_contract_all (U : Finset E)
    (c : Finset E → Finset E → ℝ) (p : E → ℝ)
    (hp : ∀ e ∈ U, 0 < p e ∧ p e < 1)
    (hc : ∀ s ∈ U.powerset, ∀ t ∈ U.powerset, 0 ≤ c s t)
    (hstab : ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r * z i).im) →
      (∀ i ∈ U, 0 < (r * w i).im) →
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0)
    (hcap : ∀ (x y : E → ℝ), (∀ i ∈ U, 0 < x i) → (∀ i ∈ U, 0 < y i) →
      ∏ i ∈ U, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
        ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
          c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i))
    (htheory_split : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (x y : E → ℝ) (a b : ℝ),
      (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
        d s t * (∏ i ∈ s, Function.update x e a i) * (∏ i ∈ t, Function.update y e b i)) =
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * b +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a * b)
    (htheory_rayleigh : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (x y : E → ℝ),
      (∀ i ∈ V, 0 < x i) → (∀ i ∈ V, 0 < y i) →
      (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e V, 0 < (r * z i).im) →
        (∀ i ∈ insert e V, 0 < (r * w i).im) →
        (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
          (d s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) ≤
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)))
    (htheory_contract : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (u v : ℝ), 0 < u → 0 < v →
      (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e V, 0 < (r * z i).im) →
        (∀ i ∈ insert e V, 0 < (r * w i).im) →
        (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
          (d s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
      0 < (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, (d (insert e s) t / u + d s (insert e t) / v)) →
      ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ V, 0 < (r * z i).im) →
        (∀ i ∈ V, 0 < (r * w i).im) →
        (∑ s ∈ V.powerset, ∑ t ∈ V.powerset,
          ((d (insert e s) t / u + d s (insert e t) / v : ℝ) : ℂ) *
            (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) :
    1 ≤ ∑ s ∈ U.powerset, c s (U \ s) * (∏ e ∈ s, (p e)⁻¹) * (∏ e ∈ U \ s, (1 - p e)⁻¹) := by
  induction U using Finset.induction_on generalizing c with
  | empty =>
    have h1 := hcap (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    simpa using h1
  | @insert e V he ih =>
    have hpe := hp e (Finset.mem_insert_self e V)
    have hpV : ∀ i ∈ V, 0 < p i ∧ p i < 1 := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    let f : Finset E → Finset E → ℝ := fun s t =>
      c (insert e s) t / p e + c s (insert e t) / (1 - p e)
    have hf_nn : ∀ s ∈ V.powerset, ∀ t ∈ V.powerset, 0 ≤ f s t := by
      intro s hs t ht
      have hs0 : s ∈ (insert e V).powerset := Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp hs).trans (Finset.subset_insert e V))
      have ht0 : t ∈ (insert e V).powerset := Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp ht).trans (Finset.subset_insert e V))
      have hs1 : insert e s ∈ (insert e V).powerset := Finset.mem_powerset.mpr
        (Finset.insert_subset_insert e (Finset.mem_powerset.mp hs))
      have ht1 : insert e t ∈ (insert e V).powerset := Finset.mem_powerset.mpr
        (Finset.insert_subset_insert e (Finset.mem_powerset.mp ht))
      exact add_nonneg (div_nonneg (hc _ hs1 _ ht0) hpe.1.le)
        (div_nonneg (hc _ hs0 _ ht1) (by linarith [hpe.2]))
    have hf_cap : ∀ (x y : E → ℝ), (∀ i ∈ V, 0 < x i) → (∀ i ∈ V, 0 < y i) →
        ∏ i ∈ V, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
          ∑ s ∈ V.powerset, ∑ t ∈ V.powerset, f s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) :=
      ind_contract_cap V e he c p hpe hc (htheory_split V e he c)
        (fun x y hx hy => htheory_rayleigh V e he c x y hx hy hstab) hcap
    have hf_pos : 0 < ∑ s ∈ V.powerset, ∑ t ∈ V.powerset, f s t := by
      have h1 := hf_cap (fun _ => 1) (fun _ => 1) (fun _ _ => one_pos) (fun _ _ => one_pos)
      simp only [Real.one_rpow, mul_one, Finset.prod_const_one] at h1
      linarith
    have hf_stab := htheory_contract V e he c (p e) (1 - p e) hpe.1 (by linarith [hpe.2]) hstab hf_pos
    have hih := ih f hpV hf_nn hf_stab hf_cap
    refine le_trans hih ?_
    -- Show ∑ s ∈ V.powerset, f s (V \ s) * ... = ∑ s ∈ (insert e V).powerset, c s (insert e V \ s) * ...
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hsplit_sum :
            ∑ s ∈ V.powerset, f s (V \ s) * (∏ i ∈ s, (p i)⁻¹) * (∏ i ∈ V \ s, (1 - p i)⁻¹) =
            (∑ s ∈ V.powerset, c s (insert e (V \ s)) * (∏ i ∈ s, (p i)⁻¹) *
              ((1 - p e)⁻¹ * ∏ i ∈ V \ s, (1 - p i)⁻¹)) +
            (∑ s ∈ V.powerset, c (insert e s) (V \ s) * ((p e)⁻¹ * ∏ i ∈ s, (p i)⁻¹) *
              (∏ i ∈ V \ s, (1 - p i)⁻¹)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          dsimp [f]; ring
        rw [hsplit_sum]
        apply le_of_eq
        congr 1
        · refine Finset.sum_congr rfl (fun s hs => ?_)
          have hes : e ∉ s := fun h => he (Finset.mem_powerset.mp hs h)
          have hdiff : insert e V \ s = insert e (V \ s) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxV, hxs⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxV, hxs⟩
            · rintro (rfl | ⟨hxV, hxs⟩)
              · exact ⟨Or.inl rfl, hes⟩
              · exact ⟨Or.inr hxV, hxs⟩
          have heV : e ∉ V \ s := fun h => he (Finset.mem_sdiff.mp h).1
          rw [hdiff, Finset.prod_insert heV]
        · refine Finset.sum_congr rfl (fun s hs => ?_)
          have hes : e ∉ s := fun h => he (Finset.mem_powerset.mp hs h)
          have hdiff : insert e V \ insert e s = V \ s := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxV, hne⟩
              · exact absurd (Or.inl rfl) hne
              · exact ⟨hxV, fun h => hne (Or.inr h)⟩
            · rintro ⟨hxV, hxs⟩
              refine ⟨Or.inr hxV, ?_⟩
              rintro (rfl | h)
              · exact he hxV
              · exact hxs h
          rw [hdiff, Finset.prod_insert hes]
      · intro s1 hs1 s2 hs2 heq
        have h1 : e ∉ s1 := fun h => he (Finset.mem_powerset.mp hs1 h)
        have h2 : e ∉ s2 := fun h => he (Finset.mem_powerset.mp hs2 h)
        ext x
        by_cases hx : x = e
        · subst hx; simp [h1, h2]
        · have := Finset.ext_iff.mp heq x
          simpa [Finset.mem_insert, hx] using this
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      rcases Finset.mem_image.mp hs2 with ⟨t, _, rfl⟩
      exact he (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self e t))

/-- Main active-set `M = 1` theorem matching Comp R34's exact interface,
taking Theory's 4 lemmas and Comp's expansion lemma as arguments. -/
private lemma ind_active_m1 (U : Finset E) (R S : Multiset (Multiset E)) (p : E → ℝ)
    (hRS : R.sum = S.sum) (hnd : R.sum.Nodup) (hU : R.sum.toFinset = U)
    (hp : ∀ e ∈ U, 0 < p e ∧ p e < 1)
    (hmargin : ∀ t ∈ R + S, ∑ e ∈ t.toFinset, p e = 1)
    (hcomp_expand_R : ∀ (T : Multiset (Multiset E)) (u v : E → ℝ),
      T.sum.Nodup → T.sum.toFinset = U →
      (T.map fun t => ∑ e ∈ t.toFinset, u e * ∏ d ∈ t.toFinset.erase e, v d).prod =
        ∑ s ∈ U.powerset,
          if ∀ t ∈ T, (t.toFinset ∩ s).card = 1 then
            (∏ e ∈ s, u e) * ∏ e ∈ U \ s, v e
          else 0)
    (hcomp_expand_C : ∀ (T : Multiset (Multiset E)) (u v : E → ℂ),
      T.sum.Nodup → T.sum.toFinset = U →
      (T.map fun t => ∑ e ∈ t.toFinset, u e * ∏ d ∈ t.toFinset.erase e, v d).prod =
        ∑ s ∈ U.powerset,
          if ∀ t ∈ T, (t.toFinset ∩ s).card = 1 then
            (∏ e ∈ s, u e) * ∏ e ∈ U \ s, v e
          else 0)
    (htheory_initial : ∀ (x y : E → ℂ) (w : ℂ),
      (∀ i ∈ U, 0 < (w * x i).im) → (∀ i ∈ U, 0 < (w * y i).im) →
      (R.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * x e).prod *
        (S.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d).prod ≠ 0)
    (htheory_split : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (x y : E → ℝ) (a b : ℝ),
      (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
        d s t * (∏ i ∈ s, Function.update x e a i) * (∏ i ∈ t, Function.update y e b i)) =
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * b +
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) * a * b)
    (htheory_rayleigh : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (x y : E → ℝ),
      (∀ i ∈ V, 0 < x i) → (∀ i ∈ V, 0 < y i) →
      (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e V, 0 < (r * z i).im) →
        (∀ i ∈ insert e V, 0 < (r * w i).im) →
        (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
          (d s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) ≤
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d (insert e s) t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)) *
      (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, d s (insert e t) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i)))
    (htheory_contract : ∀ (V : Finset E) (e : E) (_he : e ∉ V)
      (d : Finset E → Finset E → ℝ) (u v : ℝ), 0 < u → 0 < v →
      (∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ insert e V, 0 < (r * z i).im) →
        (∀ i ∈ insert e V, 0 < (r * w i).im) →
        (∑ s ∈ (insert e V).powerset, ∑ t ∈ (insert e V).powerset,
          (d s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) →
      0 < (∑ s ∈ V.powerset, ∑ t ∈ V.powerset, (d (insert e s) t / u + d s (insert e t) / v)) →
      ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ V, 0 < (r * z i).im) →
        (∀ i ∈ V, 0 < (r * w i).im) →
        (∑ s ∈ V.powerset, ∑ t ∈ V.powerset,
          ((d (insert e s) t / u + d s (insert e t) / v : ℝ) : ℂ) *
            (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0) :
    1 ≤ ∑ s ∈ U.powerset,
      if ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 then
        (∏ e ∈ s, p e) * ∏ e ∈ U \ s, (1 - p e)⁻¹
      else 0 := by
  let c : Finset E → Finset E → ℝ := fun s t =>
    (if ∀ r ∈ R, (r.toFinset ∩ s).card = 1 then ∏ e ∈ s, p e else 0) *
    (if ∀ q ∈ S, (q.toFinset ∩ (U \ t)).card = 1 then ∏ e ∈ U \ t, p e else 0)
  have hndS : S.sum.Nodup := hRS ▸ hnd
  have hUS : S.sum.toFinset = U := by rw [← hRS, hU]
  have hc_nn : ∀ s ∈ U.powerset, ∀ t ∈ U.powerset, 0 ≤ c s t := by
    intro s hs t ht
    refine mul_nonneg ?_ ?_
    · split_ifs
      · exact Finset.prod_nonneg (fun e he => (hp e (Finset.mem_powerset.mp hs he)).1.le)
      · exact le_rfl
    · split_ifs
      · exact Finset.prod_nonneg (fun e he => (hp e (Finset.mem_sdiff.mp he).1).1.le)
      · exact le_rfl
  have hevalR : ∀ (x y : E → ℝ),
      (R.map fun t => ∑ e ∈ t.toFinset, p e * x e).prod *
        (S.map fun t => ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d).prod =
      ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) := by
    intro x y
    have h1 : (R.map fun t => ∑ e ∈ t.toFinset, p e * x e).prod =
        ∑ s ∈ U.powerset,
          (if ∀ t ∈ R, (t.toFinset ∩ s).card = 1 then ∏ e ∈ s, p e else 0) * (∏ e ∈ s, x e) := by
      have hex := hcomp_expand_R R (fun e => p e * x e) (fun _ => 1) hnd hU
      simp only [Finset.prod_const_one, mul_one] at hex
      rw [hex]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      split_ifs
      · rw [Finset.prod_mul_distrib]
      · simp
    have h2 : (S.map fun t => ∑ e ∈ t.toFinset, p e * ∏ d ∈ t.toFinset.erase e, y d).prod =
        ∑ t ∈ U.powerset,
          (if ∀ q ∈ S, (q.toFinset ∩ (U \ t)).card = 1 then ∏ e ∈ U \ t, p e else 0) *
            (∏ e ∈ t, y e) := by
      have hex := hcomp_expand_R S p y hndS hUS
      rw [hex]
      refine Finset.sum_nbij (fun r => U \ r) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro r1 hr1 r2 hr2 heq
        dsimp only at heq
        have h1' := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr1)
        have h2' := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr2)
        rw [← h1', ← h2', heq]
      · intro t ht
        refine ⟨U \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩
      · intro r hr
        rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr)]
        split_ifs <;> simp
    rw [h1, h2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    dsimp [c]; ring
  have hevalC : ∀ (x y : E → ℂ),
      (R.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * x e).prod *
        (S.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d).prod =
      ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, (c s t : ℂ) * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) := by
    intro x y
    have h1 : (R.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * x e).prod =
        ∑ s ∈ U.powerset,
          ((if ∀ t ∈ R, (t.toFinset ∩ s).card = 1 then ∏ e ∈ s, p e else 0 : ℝ) : ℂ) *
            (∏ e ∈ s, x e) := by
      have hex := hcomp_expand_C R (fun e => (p e : ℂ) * x e) (fun _ => 1) hnd hU
      simp only [Finset.prod_const_one, mul_one] at hex
      rw [hex]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      split_ifs
      · rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
      · simp
    have h2 : (S.map fun t => ∑ e ∈ t.toFinset, (p e : ℂ) * ∏ d ∈ t.toFinset.erase e, y d).prod =
        ∑ t ∈ U.powerset,
          ((if ∀ q ∈ S, (q.toFinset ∩ (U \ t)).card = 1 then ∏ e ∈ U \ t, p e else 0 : ℝ) : ℂ) *
            (∏ e ∈ t, y e) := by
      have hex := hcomp_expand_C S (fun e => (p e : ℂ)) y hndS hUS
      rw [hex]
      refine Finset.sum_nbij (fun r => U \ r) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro r1 hr1 r2 hr2 heq
        dsimp only at heq
        have h1' := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr1)
        have h2' := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr2)
        rw [← h1', ← h2', heq]
      · intro t ht
        refine ⟨U \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩
      · intro r hr
        rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hr)]
        split_ifs
        · rw [Complex.ofReal_prod]
        · simp
    rw [h1, h2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    dsimp [c]; push_cast; ring
  have hstab : ∀ (z w : E → ℂ) (r : ℂ), (∀ i ∈ U, 0 < (r * z i).im) →
      (∀ i ∈ U, 0 < (r * w i).im) →
      (∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
        (c s t : ℂ) * (∏ i ∈ s, z i) * (∏ i ∈ t, w i)) ≠ 0 := by
    intro z w r hz hw
    rw [← hevalC z w]
    exact htheory_initial z w r hz hw
  have hcap : ∀ (x y : E → ℝ), (∀ i ∈ U, 0 < x i) → (∀ i ∈ U, 0 < y i) →
      ∏ i ∈ U, (x i) ^ (p i) * (y i) ^ (1 - p i) ≤
        ∑ s ∈ U.powerset, ∑ t ∈ U.powerset, c s t * (∏ i ∈ s, x i) * (∏ i ∈ t, y i) := by
    intro x y hx hy
    rw [← hevalR x y]
    exact ind_init_cap U R S p hRS hnd hU hp hmargin x y hx hy
  have hmain := ind_contract_all U c p hp hc_nn hstab hcap
    htheory_split htheory_rayleigh htheory_contract
  refine le_trans hmain (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hsU : s ⊆ U := Finset.mem_powerset.mp hs
  have hss : U \ (U \ s) = s := Finset.sdiff_sdiff_eq_self hsU
  have hiff : (∀ t ∈ R + S, (t.toFinset ∩ s).card = 1) ↔
      (∀ r ∈ R, (r.toFinset ∩ s).card = 1) ∧ (∀ q ∈ S, (q.toFinset ∩ s).card = 1) := by
    simp only [Multiset.mem_add]
    exact ⟨fun h => ⟨fun r hr => h r (Or.inl hr), fun q hq => h q (Or.inr hq)⟩,
      fun ⟨h1, h2⟩ t ht => ht.elim (h1 t) (h2 t)⟩
  dsimp [c]
  rw [hss]
  by_cases h1 : ∀ r ∈ R, (r.toFinset ∩ s).card = 1
  · by_cases h2 : ∀ q ∈ S, (q.toFinset ∩ s).card = 1
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mpr ⟨h1, h2⟩)]
      have hinv : (∏ e ∈ s, p e) * (∏ e ∈ s, (p e)⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one (fun e he => mul_inv_cancel₀ (hp e (hsU he)).1.ne')
      calc (∏ e ∈ s, p e) * (∏ e ∈ s, p e) * (∏ e ∈ s, (p e)⁻¹) * (∏ e ∈ U \ s, (1 - p e)⁻¹)
          = (∏ e ∈ s, p e) * ((∏ e ∈ s, p e) * (∏ e ∈ s, (p e)⁻¹)) * (∏ e ∈ U \ s, (1 - p e)⁻¹) := by ring
        _ = (∏ e ∈ s, p e) * (∏ e ∈ U \ s, (1 - p e)⁻¹) := by rw [hinv, mul_one]
    · have hnot : ¬ ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 := fun h => h2 (hiff.mp h).2
      rw [if_pos h1, if_neg h2, if_neg hnot]; ring
  · have hnot : ¬ ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 := fun h => h1 (hiff.mp h).1
    rw [if_neg h1, if_neg hnot]; ring
end Ind

section MainGlue

private lemma m1_active_bound (E : Type) [DecidableEq E] (U : Finset E)
    (R S : Multiset (Multiset E)) (p : E → ℝ)
    (hRS : R.sum = S.sum) (hnd : R.sum.Nodup) (hU : R.sum.toFinset = U)
    (hp : ∀ e ∈ U, 0 < p e ∧ p e < 1)
    (hmargin : ∀ t ∈ R + S, ∑ e ∈ t.toFinset, p e = 1) :
    1 ≤ ∑ s ∈ U.powerset, if ∀ t ∈ R + S, (t.toFinset ∩ s).card = 1 then
      (∏ e ∈ s, p e) * ∏ e ∈ U \ s, (1 - p e)⁻¹ else 0 := by
  have hUS : S.sum.toFinset = U := by rw [← hRS, hU]
  have hR : ∀ t ∈ R, t.toFinset ⊆ U ∧ t.toFinset.Nonempty := by
    intro t ht
    refine ⟨hU ▸ comp_part R ht, Finset.nonempty_iff_ne_empty.mpr fun hempty => ?_⟩
    have hm := hmargin t (Multiset.mem_add.mpr (Or.inl ht))
    rw [hempty, Finset.sum_empty] at hm
    norm_num at hm
  have hS : ∀ t ∈ S, t.toFinset ⊆ U ∧ t.toFinset.Nonempty := by
    intro t ht
    refine ⟨hUS ▸ comp_part S ht, Finset.nonempty_iff_ne_empty.mpr fun hempty => ?_⟩
    have hm := hmargin t (Multiset.mem_add.mpr (Or.inr ht))
    rw [hempty, Finset.sum_empty] at hm
    norm_num at hm
  exact ind_active_m1 U R S p hRS hnd hU hp hmargin
    (fun T u v hn hUT => by rw [← hUT]; exact comp_expand T hn u v)
    (fun T u v hn hUT => by rw [← hUT]; exact comp_expand T hn u v)
    (fun x y w hx hy => theory_initial R S p U (fun i hi => (hp i hi).1) hR hS x y w hx hy)
    (fun V e he d x y a b => theory_split V e he d x y a b)
    (fun V e he d x y hx hy hst => theory_rayleigh V e he d x y hx hy hst)
    (fun V e he d u v hu hv hst hpos => theory_contract V e he d u v hu hv hst hpos)

end MainGlue

theorem main : H1 → H2 → OMA.R_mo_198423_R1.H2 := by
  intro h1 h2 M N hM hMN h2MN E Ω _ R S b f margin legal hRS hnd hsimple hcap hsub hf hcover
  by_cases hM1 : M = 1
  · subst hM1
    exact comp_m1_from_active m1_active_bound N (by omega) E Ω R S b f hRS hnd hcap hf hcover
  · by_cases hM2 : M = 2
    · subst hM2
      exact h1 N (by omega) E Ω R S b f hRS hnd hsimple hcap hsub hf hcover
    · exact h2 M N (by omega) h2MN E Ω R S b f hRS hnd hsimple hcap hsub hf hcover

end OMA.R_mo_198423_R1_H2_R1
