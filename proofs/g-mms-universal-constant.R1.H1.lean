import OMAReductions.R_g_mms_universal_constant_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sion

/-! Step H1 of reduction R1 of g-mms-universal-constant: some c > 7/9 is achievable for all large n.
Following Lin, Liu, Tao, Wu, Zhang, (1-eps)-MMS Allocations, arXiv 2611.33052, Sections 2-3 and Appendix A,
specialised to sigma = 1/10 and c = 99/125. -/

section
/-!
H1 of reduction R1 of g-mms-universal-constant: definitions.

`bundle` and `achieves` are copied verbatim from the statement module, so the final bridge is
by unfolding. `NIDO n m w P`: a normalised, identically ordered instance, where `P i` is a
partition of the goods into `n` bundles, each worth exactly `1` to agent `i`.
-/

open Finset

namespace OMA79H1

noncomputable def bundle {n m : ℕ} (v : Fin m → ℝ) (a : Fin m → Fin n) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => a j = i), v j

def achieves {n m : ℕ} (α : ℝ) (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n) : Prop :=
  ∀ (i : Fin n) (b : Fin m → Fin n) (z : ℝ), (∀ j, z ≤ bundle (v i) b j) → α * z ≤ bundle (v i) a i

/-- The target: hypothesis H1 of reduction R1. -/
def H1 : Prop :=
  ∃ c : ℝ, 7/9 < c ∧ ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 0 < n →
    ∀ v : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ v i j) → ∃ a : Fin m → Fin n, achieves c v a

/-- Normalised identically ordered instance with unit partitions `P`. -/
def NIDO (n m : ℕ) (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n) : Prop :=
  (∀ i g, 0 ≤ w i g) ∧ (∀ i, Antitone (w i)) ∧ ∀ i k, bundle (w i) (P i) k = 1

/-- The core statement on normalised ordered instances with at most `400 n` goods. -/
def Core : Prop :=
  ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 0 < n → m ≤ 400 * n → ∀ w P, NIDO n m w P →
    ∃ a : Fin m → Fin n, ∀ i, 4/5 ≤ bundle (w i) a i

end OMA79H1
end

section
/-!
Prefix Hall (Lemma 2.4) and the summation-by-parts value bound (proof of Lemma 3.6).
-/

open Finset

namespace OMA79H1

/-- Lemma 2.4: requests with boundaries are met by distinct available goods before their
boundaries when no prefix is overloaded. -/
theorem prefix_hall {ρ : Type*} {m : ℕ} (Q : Finset ρ) (β : ρ → ℕ) (S : Finset (Fin m))
    (h : ∀ b : ℕ, (Q.filter (fun q => β q ≤ b)).card ≤ (S.filter (fun g => g.val < b)).card) :
    ∃ f : Q → Fin m, Function.Injective f ∧ ∀ q, f q ∈ S ∧ (f q).val < β q := by
  classical
  have := (all_card_le_biUnion_card_iff_exists_injective
    (fun q : Q => S.filter (fun g => g.val < β q))).1 (fun s => by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      obtain ⟨q0, hq0, hmax⟩ := s.exists_max_image (fun q : Q => β q) hs
      calc s.card = (s.map (Function.Embedding.subtype _)).card := (card_map _).symm
        _ ≤ (Q.filter (fun q => β q ≤ β q0)).card := card_le_card fun q hq => by
            obtain ⟨q', hq', rfl⟩ := mem_map.mp hq
            exact mem_filter.mpr ⟨q'.2, hmax q' hq'⟩
        _ ≤ (S.filter (fun g => g.val < β q0)).card := h _
        _ ≤ _ := card_le_card (subset_biUnion_of_mem (fun q : Q => S.filter (fun g => g.val < β q)) hq0))
  obtain ⟨f, hf, hfm⟩ := this
  exact ⟨f, hf, fun q => by have := hfm q; simp only [mem_filter] at this; exact this⟩

/-- Majorisation: weights that are nonincreasing and nonnegative favour sequences with larger
partial sums. -/
theorem abel_nat (m : ℕ) : ∀ (W d : ℕ → ℝ), Antitone W → (∀ k, 0 ≤ W k) →
    (∀ k, k ≤ m → 0 ≤ ∑ j ∈ range k, d j) → 0 ≤ ∑ k ∈ range m, W k * d k := by
  induction m with
  | zero => intros; simp
  | succ m ih =>
    intro W d hW hW0 hd
    have key : ∑ k ∈ range (m + 1), W k * d k =
        ∑ k ∈ range m, max (W k - W m) 0 * d k + W m * ∑ k ∈ range (m + 1), d k := by
      rw [sum_range_succ, mul_sum, sum_range_succ, ← add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [max_eq_left (sub_nonneg.mpr (hW (mem_range.mp hk).le))]; ring
    rw [key]
    refine add_nonneg (ih _ d (fun a b hab => max_le_max (sub_le_sub_right (hW hab) _) le_rfl)
      (fun k => le_max_right _ _) (fun k hk => hd k (by omega))) (mul_nonneg (hW0 m) (hd _ le_rfl))

/-- Goods `Fin m` as a sequence on `ℕ`, zero from `m` on. -/
noncomputable def ext {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℝ := if h : k < m then w ⟨k, h⟩ else 0

theorem ext_anti {m : ℕ} {w : Fin m → ℝ} (hw : Antitone w) (hw0 : ∀ g, 0 ≤ w g) : Antitone (ext w) :=
  fun a b hab => by
    unfold ext
    by_cases hb : b < m
    · rw [dif_pos hb, dif_pos (lt_of_le_of_lt hab hb)]; exact hw (Fin.mk_le_mk.mpr hab)
    · rw [dif_neg hb]; split_ifs; exacts [hw0 _, le_rfl]

theorem ext_nonneg {m : ℕ} {w : Fin m → ℝ} (hw0 : ∀ g, 0 ≤ w g) (k : ℕ) : 0 ≤ ext w k := by
  unfold ext; split_ifs; exacts [hw0 _, le_rfl]

theorem ext_val {m : ℕ} (w : Fin m → ℝ) (g : Fin m) : ext w g.val = w g := by
  simp [ext]

/-- A sum over `Fin m` as a sum over `range m`. -/
theorem sum_range_ext {m : ℕ} (F : ℕ → ℝ) : ∑ k ∈ range m, F k = ∑ g : Fin m, F g.val :=
  (Fin.sum_univ_eq_sum_range F m).symm

/-- Indicator of a set of goods, as a sequence. -/
noncomputable def ind {m : ℕ} (X : Finset (Fin m)) : ℕ → ℝ := ext (fun g => if g ∈ X then 1 else 0)

theorem sum_ind {m : ℕ} (w : Fin m → ℝ) (X : Finset (Fin m)) :
    ∑ g ∈ X, w g = ∑ k ∈ range m, ext w k * ind X k := by
  rw [sum_range_ext]
  simp [ind, ext_val]

theorem sum_ind_count {m : ℕ} (X : Finset (Fin m)) {k : ℕ} (hk : k ≤ m) :
    ∑ j ∈ range k, ind X j = (X.filter (fun g => g.val < k)).card := by
  have e1 : ∑ j ∈ range k, ind X j = ∑ j ∈ range m, if j < k then ind X j else 0 := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_range, mem_filter]
    omega
  rw [e1, sum_range_ext, card_eq_sum_ones, Nat.cast_sum, sum_filter, ← univ_inter X, ← sum_ite_mem]
  simp only [ind, ext_val]
  refine sum_congr rfl fun g _ => ?_
  split_ifs <;> simp_all

/-- Summation by parts: a set that meets every prefix often enough is worth at least the
corresponding weighted sum. -/
theorem abel_fin {m : ℕ} {w : Fin m → ℝ} (hw : Antitone w) (hw0 : ∀ g, 0 ≤ w g)
    (X : Finset (Fin m)) (c : ℕ → ℝ)
    (hc : ∀ k, k ≤ m → ∑ j ∈ range k, c j ≤ (X.filter (fun g => g.val < k)).card) :
    ∑ k ∈ range m, ext w k * c k ≤ ∑ g ∈ X, w g := by
  rw [sum_ind, ← sub_nonneg, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine abel_nat m (ext w) _ (ext_anti hw hw0) (ext_nonneg hw0) fun k hk => ?_
  rw [sum_sub_distrib, sub_nonneg, sum_ind_count X hk]
  exact hc k hk

end OMA79H1
end

section
/-!
Tools for Section 3.4: rounded levels `⌊100 v⌋` (σ² = 1/100), intervals of positions given by
a monotone sequence of starts, request boundaries (the last position of the interval whose
level is at least the level of the request) and their charges.
-/

open Finset

namespace OMA79H1

/-- Rounded level of position `k`. -/
noncomputable def lv {m : ℕ} (w : Fin m → ℝ) (k : ℕ) : ℕ := ⌊100 * ext w k⌋₊

theorem lv_anti {m : ℕ} {w : Fin m → ℝ} (hw : Antitone w) (hw0 : ∀ g, 0 ≤ w g) : Antitone (lv w) :=
  fun _ _ h => Nat.floor_le_floor (by linarith [ext_anti hw hw0 h])

theorem nine_tenths {x y : ℝ} (hx : 1 / 10 < x) (hy : 0 ≤ y) (h : ⌊100 * x⌋₊ ≤ ⌊100 * y⌋₊) :
    9 / 10 * x ≤ y := by
  have h1 := Nat.lt_floor_add_one (100 * x)
  have h2 := Nat.floor_le (by linarith : (0 : ℝ) ≤ 100 * y)
  have h3 : (⌊100 * x⌋₊ : ℝ) ≤ ⌊100 * y⌋₊ := by exact_mod_cast h
  linarith

/-- A level comparison at goods gives nine tenths of a big value. -/
theorem lv_cmp {m : ℕ} {wi wj : Fin m → ℝ} (hi : ∀ g, 0 ≤ wi g) {g e : Fin m} (he : 1 / 10 < wj e)
    (h : lv wj e.val ≤ lv wi g.val) : 9 / 10 * wj e ≤ wi g := by
  unfold lv at h; rw [ext_val, ext_val] at h
  exact nine_tenths he (hi g) h

theorem lv_le {m : ℕ} {w : Fin m → ℝ} (hw1 : ∀ g, w g ≤ 1) (k : ℕ) : lv w k ≤ 100 := by
  unfold lv ext
  split_ifs
  · exact Nat.floor_le_of_le (by have := hw1 ⟨k, by assumption⟩; norm_num; linarith)
  · simp

/-- Drops of `ℓ` at the gaps `g, g + 1` with `a ≤ g < b`. -/
def drops (ℓ : ℕ → ℕ) (a b : ℕ) : ℕ := ((Ico a b).filter (fun g => ℓ (g + 1) < ℓ g)).card

theorem drops_le (ℓ : ℕ → ℕ) (hℓ : Antitone ℓ) (a : ℕ) : ∀ b, a ≤ b → drops ℓ a b + ℓ b ≤ ℓ a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp [drops]
  | succ b hab ih =>
    unfold drops at ih ⊢
    have hmono : ℓ (b + 1) ≤ ℓ b := hℓ (Nat.le_succ b)
    rw [Nat.Ico_succ_right_eq_insert_Ico hab, filter_insert]
    split_ifs with hb
    · rw [card_insert_of_notMem (by simp)]
      omega
    · have hb' : ¬ ℓ (b + 1) < ℓ b := hb
      omega

/-! Intervals `[st t, st (t + 1))`. -/

/-- Interval `t` as a set of goods. -/
def Iv {m : ℕ} (st : ℕ → ℕ) (t : ℕ) : Finset (Fin m) :=
  univ.filter (fun g => st t ≤ g.val ∧ g.val < st (t + 1))

theorem card_ab {m : ℕ} (a b : ℕ) (hb : b ≤ m) :
    (univ.filter (fun g : Fin m => a ≤ g.val ∧ g.val < b)).card = b - a := by
  rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]
  congr 1
  ext k
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact hg
  · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩

theorem card_Iv {m : ℕ} {st : ℕ → ℕ} (t : ℕ) (h : st (t + 1) ≤ m) :
    (Iv st t : Finset (Fin m)).card = st (t + 1) - st t := card_ab _ _ h

/-- Every position below `st q` lies in exactly one interval `t < q`. -/
theorem iv_unique {st : ℕ → ℕ} (hst : Monotone st) (h0 : st 0 = 0) {q x : ℕ} (hx : x < st q) :
    ∃ t, t < q ∧ st t ≤ x ∧ x < st (t + 1) ∧
      ∀ t', st t' ≤ x → x < st (t' + 1) → t' = t := by
  set t := Nat.findGreatest (fun t => st t ≤ x) q
  have hs : st t ≤ x := Nat.findGreatest_spec (P := fun t => st t ≤ x) (Nat.zero_le q)
    (show st 0 ≤ x by omega)
  have hle : t ≤ q := Nat.findGreatest_le q
  have htq : t < q := lt_of_le_of_ne hle (fun h => by rw [h] at hs; omega)
  have hlt : x < st (t + 1) := by
    by_contra h'
    exact Nat.findGreatest_is_greatest (P := fun t => st t ≤ x) (Nat.lt_succ_self t) htq
      (show st (t + 1) ≤ x by omega)
  refine ⟨t, htq, hs, hlt, fun t' h1 h2 => ?_⟩
  rcases lt_trichotomy t' t with h | h | h
  · have h3 : st (t' + 1) ≤ st t := hst (Nat.succ_le_of_lt h)
    omega
  · exact h
  · have h3 : st (t + 1) ≤ st t' := hst (Nat.succ_le_of_lt h)
    omega
/-- Sums over the part of `S` below `st q`, split by intervals. -/
theorem sum_iv {m : ℕ} {st : ℕ → ℕ} (hst : Monotone st) (h0 : st 0 = 0) (q : ℕ) (S : Finset (Fin m))
    (hS : ∀ g ∈ S, g.val < st q) (F : Fin m → ℝ) :
    ∑ t ∈ range q, ∑ g ∈ S.filter (fun g => g ∈ Iv st t), F g = ∑ g ∈ S, F g := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun g hg => ?_
  obtain ⟨t, htq, h1, h2, hu⟩ := iv_unique hst h0 (hS g hg)
  rw [sum_eq_single t]
  · rw [if_pos (by simp [Iv, h1, h2])]
  · intro t' _ ht'
    rw [if_neg]
    intro hm
    simp only [Iv, mem_filter, mem_univ, true_and] at hm
    exact ht' (hu t' hm.1 hm.2)
  · intro h; exact absurd (mem_range.mpr htq) h

theorem card_iv_sum {m : ℕ} {st : ℕ → ℕ} (hst : Monotone st) (h0 : st 0 = 0) (q : ℕ)
    (S : Finset (Fin m)) (hS : ∀ g ∈ S, g.val < st q) :
    ∑ t ∈ range q, ((S.filter (fun g => g ∈ Iv st t)).card : ℝ) = S.card := by
  have := sum_iv hst h0 q S hS (fun _ => 1)
  simpa using this

/-! Boundaries and charges inside an interval `[s, s + L)`. -/

/-- Boundary of a request at position `k`: the length of the longest prefix of the interval
whose levels are all at least the level at `k`. -/
def bnd (ℓ : ℕ → ℕ) (s L k : ℕ) : ℕ := Nat.findGreatest (fun b => ℓ k ≤ ℓ (s + b - 1)) L

variable {ℓ : ℕ → ℕ} {s L k : ℕ}

theorem bnd_ge (hk : s ≤ k) (hkL : k < s + L) : k - s + 1 ≤ bnd ℓ s L k :=
  Nat.le_findGreatest (by omega) (show ℓ k ≤ ℓ (s + (k - s + 1) - 1) by rw [show s + (k - s + 1) - 1 = k by omega])

theorem bnd_le : bnd ℓ s L k ≤ L := Nat.findGreatest_le L

theorem bnd_prefix (hℓ : Antitone ℓ) (hk : s ≤ k) (hkL : k < s + L) {g : ℕ}
    (hg : g < s + bnd ℓ s L k) : ℓ k ≤ ℓ g := by
  have h1 := bnd_ge (ℓ := ℓ) hk hkL
  have hs : ℓ k ≤ ℓ (s + bnd ℓ s L k - 1) :=
    Nat.findGreatest_spec (P := fun b => ℓ k ≤ ℓ (s + b - 1)) (m := k - s + 1) (by omega)
      (show ℓ k ≤ ℓ (s + (k - s + 1) - 1) by rw [show s + (k - s + 1) - 1 = k by omega])
  exact hs.trans (hℓ (by omega))

theorem bnd_drop (hk : s ≤ k) (hkL : k < s + L) (hb : bnd ℓ s L k < L) :
    ℓ (s + bnd ℓ s L k) < ℓ k := by
  have := Nat.findGreatest_is_greatest (P := fun b => ℓ k ≤ ℓ (s + b - 1))
    (Nat.lt_succ_self (bnd ℓ s L k)) (by omega)
  simp only [show s + (bnd ℓ s L k + 1) - 1 = s + bnd ℓ s L k by omega, not_le] at this
  exact this

/-- Charge of a request: `1 / b` for a boundary `b` short of the end of the interval. -/
noncomputable def chg (ℓ : ℕ → ℕ) (s L k : ℕ) : ℝ :=
  if bnd ℓ s L k < L then 1 / (bnd ℓ s L k : ℝ) else 0

theorem chg_nonneg : 0 ≤ chg ℓ s L k := by
  unfold chg; split_ifs <;> positivity

/-- The total charge of an interval is at most the number of interior drops. -/
theorem chg_sum (hℓ : Antitone ℓ) :
    ∑ k ∈ Ico s (s + L), chg ℓ s L k ≤ drops ℓ s (s + L - 1) := by
  classical
  set B := (Ico s (s + L)).image (bnd ℓ s L)
  rw [← sum_fiberwise_of_maps_to (g := bnd ℓ s L) (t := B) (fun k hk => mem_image_of_mem _ hk)]
  have hin : ∀ b ∈ B, ∑ k ∈ (Ico s (s + L)).filter (fun k => bnd ℓ s L k = b), chg ℓ s L k ≤
      if b < L then 1 else 0 := by
    intro b hb
    have hcard : ((Ico s (s + L)).filter (fun k => bnd ℓ s L k = b)).card ≤ b := by
      calc _ ≤ (Ico s (s + b)).card := card_le_card fun k hk => by
              obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
              obtain ⟨h1, h2⟩ := mem_Ico.mp hk1
              have := bnd_ge (ℓ := ℓ) h1 h2
              exact mem_Ico.mpr ⟨h1, by omega⟩
        _ = b := by simp
    rw [sum_congr rfl fun k hk => (show chg ℓ s L k = if b < L then 1 / (b : ℝ) else 0 by
      unfold chg; rw [(mem_filter.mp hk).2])]
    rw [sum_const, nsmul_eq_mul]
    split_ifs with hbL
    · obtain ⟨k0, hk0, rfl⟩ := mem_image.mp hb
      have h1 := bnd_ge (ℓ := ℓ) (mem_Ico.mp hk0).1 (mem_Ico.mp hk0).2
      have hpos : (0 : ℝ) < bnd ℓ s L k0 := by exact_mod_cast (show 0 < bnd ℓ s L k0 by omega)
      rw [mul_one_div, div_le_one hpos]
      exact_mod_cast hcard
    · simp
  refine (sum_le_sum hin).trans ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have : (B.filter (fun b => b < L)).card ≤ drops ℓ s (s + L - 1) := by
    unfold drops
    refine card_le_card_of_injOn (fun b => s + b - 1) (fun b hb => ?_) (fun b1 hb1 b2 hb2 he => ?_)
    · have hbB : b ∈ B := (mem_filter.mp hb).1
      have hbL : b < L := (mem_filter.mp hb).2
      obtain ⟨k0, hk0, rfl⟩ := mem_image.mp hbB
      obtain ⟨h1, h2⟩ := mem_Ico.mp hk0
      have hg := bnd_ge (ℓ := ℓ) h1 h2
      have hd := bnd_drop (ℓ := ℓ) h1 h2 hbL
      have hp := bnd_prefix hℓ h1 h2 (g := s + bnd ℓ s L k0 - 1) (by omega)
      show s + bnd ℓ s L k0 - 1 ∈ (Ico s (s + L - 1)).filter (fun g => ℓ (g + 1) < ℓ g)
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      show ℓ (s + bnd ℓ s L k0 - 1 + 1) < ℓ (s + bnd ℓ s L k0 - 1)
      rw [show s + bnd ℓ s L k0 - 1 + 1 = s + bnd ℓ s L k0 by omega]
      omega
    · obtain ⟨hbB1, -⟩ := mem_filter.mp (mem_coe.mp hb1)
      obtain ⟨hbB2, -⟩ := mem_filter.mp (mem_coe.mp hb2)
      obtain ⟨k1, hk1, rfl⟩ := mem_image.mp hbB1
      obtain ⟨k2, hk2, rfl⟩ := mem_image.mp hbB2
      have := bnd_ge (ℓ := ℓ) (mem_Ico.mp hk1).1 (mem_Ico.mp hk1).2
      have := bnd_ge (ℓ := ℓ) (mem_Ico.mp hk2).1 (mem_Ico.mp hk2).2
      simp only at he
      omega
  exact_mod_cast this

/-- Few requests have a short boundary when the charge is at most one half. -/
theorem few_short {ρ : Type*} (Q : Finset ρ) (bd : ρ → ℕ) (hpos : ∀ q ∈ Q, 1 ≤ bd q)
    (h : ∑ q ∈ Q, (if bd q < L then 1 / (bd q : ℝ) else 0) ≤ 1 / 2) {b : ℕ} (hb : b < L) :
    2 * (Q.filter (fun q => bd q ≤ b)).card ≤ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · have : Q.filter (fun q => bd q ≤ 0) = ∅ :=
      filter_eq_empty_iff.mpr fun q hq h0 => by have := hpos q hq; omega
    rw [this]; simp
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  have h1 : ((Q.filter (fun q => bd q ≤ b)).card : ℝ) * (1 / b) ≤
      ∑ q ∈ Q, (if bd q < L then 1 / (bd q : ℝ) else 0) := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc ∑ _q ∈ Q.filter (fun q => bd q ≤ b), (1 / (b : ℝ))
        ≤ ∑ q ∈ Q.filter (fun q => bd q ≤ b), (if bd q < L then 1 / (bd q : ℝ) else 0) :=
          sum_le_sum fun q hq => by
            obtain ⟨hqQ, hqb⟩ := mem_filter.mp hq
            rw [if_pos (by omega)]
            have : (0 : ℝ) < bd q := by exact_mod_cast hpos q hqQ
            exact one_div_le_one_div_of_le this (by exact_mod_cast hqb)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => by
            split_ifs <;> positivity
  have : ((Q.filter (fun q => bd q ≤ b)).card : ℝ) ≤ b / 2 := by
    have h2 := h1.trans h
    rw [mul_one_div, div_le_iff₀ hbr] at h2
    linarith
  have : (2 * (Q.filter (fun q => bd q ≤ b)).card : ℝ) ≤ b := by linarith
  exact_mod_cast this

end OMA79H1
end

section
/-!
Three combinatorial tools for Section 3.4.3: Lemma 2.4 for several intervals at once
(`multi_hall`), a ranking of a finite set (`rank_exists`), and the greedy choice of bundles
by agents taking turns (`greedy`).
-/

open Finset

namespace OMA79H1

/-- Requests in several disjoint nested families of candidate sets. -/
theorem multi_hall {ρ : Type*} [DecidableEq ρ] {m : ℕ} (Q : Finset ρ) (tq β : ρ → ℕ)
    (C : ℕ → ℕ → Finset (Fin m)) (hmono : ∀ t b b', b ≤ b' → C t b ⊆ C t b')
    (hdisj : ∀ t t' b b', t ≠ t' → Disjoint (C t b) (C t' b'))
    (h : ∀ t b, (Q.filter (fun q => tq q = t ∧ β q ≤ b)).card ≤ (C t b).card) :
    ∃ f : Q → Fin m, Function.Injective f ∧ ∀ q : Q, f q ∈ C (tq q.1) (β q.1) := by
  classical
  refine (all_card_le_biUnion_card_iff_exists_injective (fun q : Q => C (tq q) (β q))).1
    (fun s => ?_)
  set T := s.image (fun q : Q => tq q.1)
  set bm : ℕ → ℕ := fun t => (s.filter (fun q : Q => tq q.1 = t)).sup (fun q => β q.1)
  calc s.card = ∑ t ∈ T, (s.filter (fun q : Q => tq q.1 = t)).card :=
        card_eq_sum_card_fiberwise (fun q hq => mem_image_of_mem _ hq)
    _ ≤ ∑ t ∈ T, (C t (bm t)).card := sum_le_sum fun t _ => by
        calc _ ≤ (Q.filter (fun q => tq q = t ∧ β q ≤ bm t)).card := by
              rw [← card_map (Function.Embedding.subtype _)]
              exact card_le_card fun q hq => by
                obtain ⟨q', hq', rfl⟩ := mem_map.mp hq
                exact mem_filter.mpr ⟨q'.2, (mem_filter.mp hq').2,
                  le_sup (f := fun q : Q => β q.1) hq'⟩
          _ ≤ _ := h t (bm t)
    _ = (T.biUnion (fun t => C t (bm t))).card :=
        (card_biUnion (fun t _ t' _ htt => hdisj t t' _ _ htt)).symm
    _ ≤ (s.biUnion (fun q : Q => C (tq q) (β q))).card := card_le_card (biUnion_subset.mpr
        fun t ht => by
          obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
          obtain ⟨q0, hq0, he⟩ := exists_mem_eq_sup (s.filter (fun q' : Q => tq q'.1 = tq q.1))
            ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩ (fun q => β q.1)
          have hb : bm (tq q.1) = β q0.1 := he
          have ht0 : tq q0.1 = tq q.1 := (mem_filter.mp hq0).2
          rw [hb, ← ht0]
          exact subset_biUnion_of_mem (fun q : Q => C (tq q) (β q)) (mem_filter.mp hq0).1)

/-- A ranking `0, 1, ...` of a finite set. -/
theorem rank_exists {ρ : Type*} (S : Finset ρ) :
    ∃ j : ρ → ℕ, ∀ k, (S.filter (fun q => j q < k)).card = min S.card k := by
  classical
  set e := S.equivFin
  refine ⟨fun q => if h : q ∈ S then (e ⟨q, h⟩).val else 0, fun k => ?_⟩
  rw [← Fin.card_filter_val_lt (n := S.card) (m := k)]
  refine card_bij (fun q hq => e ⟨q, (mem_filter.mp hq).1⟩) (fun q hq => ?_) (fun q1 h1 q2 h2 he => ?_)
    (fun a ha => ?_)
  · have h := (mem_filter.mp hq).2
    simp only [dif_pos (mem_filter.mp hq).1] at h
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  · have := e.injective he
    simpa using this
  · refine ⟨(e.symm a).val, mem_filter.mpr ⟨(e.symm a).2, ?_⟩, by simp⟩
    simp only [dif_pos (e.symm a).2, Subtype.coe_eta, Equiv.apply_symm_apply]
    exact (mem_filter.mp ha).2

/-- Agents taking turns: if every chooser finds a good unused item whenever fewer items than
choosers are used, all choosers get distinct good items. -/
theorem greedy {α β : Type*} [DecidableEq α] [DecidableEq β] [Inhabited β] (good : α → β → Prop)
    (R : Finset β) (C : Finset α)
    (H : ∀ i ∈ C, ∀ T ⊆ R, T.card < C.card → ∃ r ∈ R, r ∉ T ∧ good i r) :
    ∃ g : α → β, (∀ i ∈ C, g i ∈ R ∧ good i (g i)) ∧ Set.InjOn g C := by
  induction C using Finset.induction_on with
  | empty => exact ⟨fun _ => default, by simp, by simp⟩
  | @insert a C ha ih =>
    have hcard : (insert a C).card = C.card + 1 := card_insert_of_notMem ha
    obtain ⟨g, hg, hinj⟩ := ih fun i hi T hT hTc =>
      H i (mem_insert_of_mem hi) T hT (by omega)
    have hTR : C.image g ⊆ R := fun r hr => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      exact (hg i hi).1
    obtain ⟨r, hrR, hrT, hgood⟩ := H a (mem_insert_self a C) (C.image g) hTR
      (card_image_le.trans_lt (by omega))
    have hne : ∀ i ∈ C, i ≠ a := fun i hi h => ha (h ▸ hi)
    refine ⟨Function.update g a r, fun i hi => ?_, fun i hi i' hi' he => ?_⟩
    · rcases mem_insert.mp hi with rfl | hi
      · simp [hrR, hgood]
      · rw [Function.update_of_ne (hne i hi)]
        exact hg i hi
    · have hi2 := mem_insert.mp (mem_coe.mp hi)
      have hi2' := mem_insert.mp (mem_coe.mp hi')
      by_cases h1 : i = a <;> by_cases h2 : i' = a
      · rw [h1, h2]
      · rw [h1, Function.update_self, Function.update_of_ne h2] at he
        exact (hrT (he ▸ mem_image_of_mem g (hi2'.resolve_left h2))).elim
      · rw [h2, Function.update_self, Function.update_of_ne h1] at he
        exact (hrT (he.symm ▸ mem_image_of_mem g (hi2.resolve_left h1))).elim
      · rw [Function.update_of_ne h1, Function.update_of_ne h2] at he
        exact hinj (hi2.resolve_left h1) (hi2'.resolve_left h2) he
end OMA79H1
end

section
/-!
Section 3.4.3, assigning `M1`: requests are pairs (bundle, item); an ordinary request keeps its
boundary, the patch requests of an interval get boundaries `1, 3, 5, ...`. Hall's condition per
interval gives an injective assignment; patch items then dominate a `δ`-share of every prefix,
so by summation by parts they carry a `δ` fraction of the interval's value to any agent.
-/

open Finset

namespace OMA79H1

/-- Index of the interval containing position `x`. -/
def tix (st : ℕ → ℕ) (q x : ℕ) : ℕ := Nat.findGreatest (fun t => st t ≤ x) q

theorem tix_eq {st : ℕ → ℕ} (hst : Monotone st) {q t x : ℕ} (ht : t < q) (h1 : st t ≤ x)
    (h2 : x < st (t + 1)) : tix st q x = t := by
  unfold tix
  have hge : t ≤ Nat.findGreatest (fun t => st t ≤ x) q := Nat.le_findGreatest ht.le h1
  have hsp : st (Nat.findGreatest (fun t => st t ≤ x) q) ≤ x :=
    Nat.findGreatest_spec (P := fun t => st t ≤ x) (m := t) ht.le h1
  by_contra hne
  have h3 : st (t + 1) ≤ st (Nat.findGreatest (fun t => st t ≤ x) q) := hst (by omega)
  omega

theorem tix_mem {m : ℕ} {st : ℕ → ℕ} (hst : Monotone st) (h0 : st 0 = 0) {q : ℕ} {g : Fin m}
    (hg : g.val < st q) : g ∈ (Iv st (tix st q g.val) : Finset (Fin m)) ∧ tix st q g.val < q := by
  obtain ⟨t, htq, h1, h2, -⟩ := iv_unique hst h0 hg
  rw [tix_eq hst htq h1 h2]
  exact ⟨mem_filter.mpr ⟨mem_univ _, h1, h2⟩, htq⟩

theorem iv_lt {m : ℕ} {st : ℕ → ℕ} (hst : Monotone st) {q t : ℕ} {g : Fin m}
    (hg : g ∈ (Iv st t : Finset (Fin m))) (hq : g.val < st q) : t < q := by
  have := (mem_filter.mp hg).2
  by_contra h
  have := hst (not_lt.mp h)
  omega

section

variable {χ : Type*} [DecidableEq χ] {m : ℕ}

theorem sum_req (X : Finset χ) (items : χ → Finset (Fin m)) (O : χ → Prop) [DecidablePred O]
    (p : Fin m → Prop) [DecidablePred p] (F : χ × Fin m → ℝ) :
    ∑ r ∈ (X ×ˢ univ).filter (fun r => r.2 ∈ items r.1 ∧ p r.2 ∧ O r.1), F r =
      ∑ x ∈ X.filter O, ∑ g ∈ (items x).filter p, F (x, g) := by
  rw [sum_filter, sum_product, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hO : O x
  · simp only [hO, and_true, if_true]
    rw [← sum_filter]
    congr 1
    ext g
    simp
  · simp [hO]

theorem card_req (X : Finset χ) (items : χ → Finset (Fin m)) (O : χ → Prop) [DecidablePred O]
    (p : Fin m → Prop) [DecidablePred p] :
    ((X ×ˢ univ).filter (fun r => r.2 ∈ items r.1 ∧ p r.2 ∧ O r.1)).card =
      ∑ x ∈ X.filter O, ((items x).filter p).card := by
  have := sum_req X items O p (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

/-- Assigning the `M1` requests (Section 3.4.3). -/
theorem assign_m1 {q : ℕ} {st : ℕ → ℕ} (hst : Monotone st) (h0 : st 0 = 0) (hm : 0 < m)
    (hqm : st q ≤ m) (X : Finset χ) (items : χ → Finset (Fin m))
    (hit : ∀ x ∈ X, ∀ g ∈ items x, g.val < st q) (O : χ → Prop) [DecidablePred O]
    (bd : χ → Fin m → ℕ)
    (hcount : ∀ t < q, ∑ x ∈ X, ((items x).filter (fun g => g ∈ Iv st t)).card = st (t + 1) - st t)
    (hpos : ∀ x ∈ X, O x → ∀ g ∈ items x, 1 ≤ bd x g)
    (hshort : ∀ t < q, ∑ x ∈ X.filter O, ∑ g ∈ (items x).filter (fun g => g ∈ Iv st t),
      (if bd x g < st (t + 1) - st t then 1 / (bd x g : ℝ) else 0) ≤ 1 / 2) :
    ∃ f : χ → Fin m → Fin m,
      (∀ x ∈ X, ∀ y ∈ X, ∀ g ∈ items x, ∀ g' ∈ items y, f x g = f y g' → x = y ∧ g = g') ∧
      (∀ x ∈ X, ∀ g ∈ items x, ∀ t, g ∈ (Iv st t : Finset (Fin m)) → f x g ∈ (Iv st t : Finset (Fin m)) ∧
        (O x → (f x g).val < st t + bd x g) ∧
        (¬ O x → (f x g).val < st t + 2 * ∑ y ∈ X.filter (fun y => ¬ O y),
          ((items y).filter (fun g => g ∈ Iv st t)).card)) ∧
      (∀ t < q, ∀ (W : Fin m → ℝ) (δ : ℝ), Antitone W → (∀ g, 0 ≤ W g) → 0 ≤ δ → δ ≤ 1 / 2 →
        δ * ((st (t + 1) - st t : ℕ) : ℝ) ≤ ∑ y ∈ X.filter (fun y => ¬ O y),
          (((items y).filter (fun g => g ∈ Iv st t)).card : ℝ) →
        δ * ∑ g ∈ (Iv st t : Finset (Fin m)), W g ≤ ∑ x ∈ X.filter (fun y => ¬ O y),
          ∑ g ∈ (items x).filter (fun g => g ∈ Iv st t), W (f x g)) := by
  classical
  set Q := (X ×ˢ univ).filter (fun r : χ × Fin m => r.2 ∈ items r.1) with hQ
  have hmemQ : ∀ r, r ∈ Q ↔ r.1 ∈ X ∧ r.2 ∈ items r.1 := fun r => by
    rw [hQ, mem_filter, mem_product]; simp
  set tq : χ × Fin m → ℕ := fun r => tix st q r.2.val with htq
  have hQt : ∀ r ∈ Q, r.2 ∈ (Iv st (tq r) : Finset (Fin m)) ∧ tq r < q := fun r hr =>
    tix_mem hst h0 (hit _ ((hmemQ r).mp hr).1 _ ((hmemQ r).mp hr).2)
  have htq_eq : ∀ r ∈ Q, ∀ t, r.2 ∈ (Iv st t : Finset (Fin m)) → tq r = t := fun r hr t hg => by
    have hq := hit _ ((hmemQ r).mp hr).1 _ ((hmemQ r).mp hr).2
    have := (mem_filter.mp hg).2
    exact tix_eq hst (iv_lt hst hg hq) this.1 this.2
  -- the request sets of an interval
  have hfilt : ∀ (t : ℕ) (O' : χ → Prop) [DecidablePred O'],
      Q.filter (fun r => tq r = t ∧ O' r.1) =
        (X ×ˢ univ).filter (fun r => r.2 ∈ items r.1 ∧ r.2 ∈ (Iv st t : Finset (Fin m)) ∧ O' r.1) :=
    fun t O' _ => by
      ext r
      constructor
      · intro hr
        obtain ⟨hrQ, hrt, hrO⟩ := mem_filter.mp hr
        have := (hQt r hrQ).1
        rw [hrt] at this
        exact mem_filter.mpr ⟨(mem_filter.mp hrQ).1, ((hmemQ r).mp hrQ).2, this, hrO⟩
      · intro hr
        obtain ⟨hrX, hri, hrI, hrO⟩ := mem_filter.mp hr
        have hrQ : r ∈ Q := mem_filter.mpr ⟨hrX, hri⟩
        exact mem_filter.mpr ⟨hrQ, htq_eq r hrQ t hrI, hrO⟩
  set S : ℕ → Finset (χ × Fin m) := fun t => Q.filter (fun r => tq r = t ∧ ¬ O r.1) with hS
  have hSc : ∀ t, (S t).card = ∑ y ∈ X.filter (fun y => ¬ O y),
      ((items y).filter (fun g => g ∈ Iv st t)).card := fun t => by
    rw [hS]; dsimp only; rw [hfilt t (fun x => ¬ O x)]
    exact card_req X items (fun x => ¬ O x) (fun g => g ∈ (Iv st t : Finset (Fin m)))
  choose rk hrk using fun t => rank_exists (S t)
  have hrkS : ∀ t, ∀ r ∈ S t, rk t r < (S t).card := fun t r hr => by
    have e := hrk t (S t).card
    rw [min_self] at e
    have : (S t).filter (fun r => rk t r < (S t).card) = S t :=
      eq_of_subset_of_card_le (filter_subset _ _) e.ge
    rw [← this] at hr
    exact (mem_filter.mp hr).2
  set β : χ × Fin m → ℕ := fun r => if O r.1 then bd r.1 r.2 else 2 * rk (tq r) r + 1 with hβ
  set C : ℕ → ℕ → Finset (Fin m) := fun t b => if t < q then
    univ.filter (fun g : Fin m => st t ≤ g.val ∧ g.val < st (t + 1) ∧ g.val < st t + b) else ∅
    with hC
  have hCmono : ∀ t b b', b ≤ b' → C t b ⊆ C t b' := fun t b b' hb g hg => by
    simp only [hC] at hg ⊢
    split_ifs at hg ⊢ with ht
    · simp only [mem_filter, mem_univ, true_and] at hg ⊢; omega
    · exact hg
  have hCdisj : ∀ t t' b b', t ≠ t' → Disjoint (C t b) (C t' b') := fun t t' b b' htt => by
    simp only [hC]
    split_ifs
    · rw [disjoint_left]
      intro g hg hg'
      simp only [mem_filter, mem_univ, true_and] at hg hg'
      rcases lt_or_gt_of_ne htt with hl | hl
      · have : st (t + 1) ≤ st t' := hst hl; omega
      · have : st (t' + 1) ≤ st t := hst hl; omega
    all_goals simp
  have hCcard : ∀ t < q, ∀ b, (C t b).card = min b (st (t + 1) - st t) := fun t ht b => by
    simp only [hC, if_pos ht]
    have hle : st (t + 1) ≤ m := (hst (by omega : t + 1 ≤ q)).trans hqm
    have e : univ.filter (fun g : Fin m => st t ≤ g.val ∧ g.val < st (t + 1) ∧ g.val < st t + b) =
        univ.filter (fun g : Fin m => st t ≤ g.val ∧ g.val < min (st (t + 1)) (st t + b)) := by
      ext g; simp only [mem_filter, mem_univ, true_and, lt_min_iff]
    rw [e, card_ab _ _ ((min_le_left _ _).trans hle)]
    omega
  have hall : ∀ t b, (Q.filter (fun r => tq r = t ∧ β r ≤ b)).card ≤ (C t b).card := by
    intro t b
    by_cases ht : t < q
    · rw [hCcard t ht]
      have hL : (Q.filter (fun r => tq r = t ∧ True)).card = st (t + 1) - st t := by
        rw [hfilt t (fun _ => True), card_req X items (fun _ => True)
          (fun g => g ∈ (Iv st t : Finset (Fin m))), ← hcount t ht]
        congr 1
        exact filter_true_of_mem fun _ _ => trivial
      have hsub1 : Q.filter (fun r => tq r = t ∧ β r ≤ b) ⊆ Q.filter (fun r => tq r = t ∧ True) :=
        fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.1, trivial⟩
      have c1 := card_le_card hsub1
      rcases le_or_gt (st (t + 1) - st t) b with hb | hb
      · rw [min_eq_right hb]; omega
      rw [min_eq_left hb.le]
      set A := (Q.filter (fun r => tq r = t ∧ O r.1)).filter (fun r : χ × Fin m => bd r.1 r.2 ≤ b)
        with hA
      set Bs := (S t).filter (fun r => rk t r < (b + 1) / 2) with hBs
      have hsub2 : Q.filter (fun r => tq r = t ∧ β r ≤ b) ⊆ A ∪ Bs := fun r hr => by
        obtain ⟨hrQ, hrt, hrb⟩ := mem_filter.mp hr
        by_cases hO : O r.1
        · refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hrQ, hrt, hO⟩, ?_⟩)
          have : β r = bd r.1 r.2 := by simp only [hβ, if_pos hO]
          omega
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hrQ, hrt, hO⟩, ?_⟩)
          have : β r = 2 * rk t r + 1 := by simp only [hβ, if_neg hO, hrt]
          omega
      have cB : Bs.card ≤ (b + 1) / 2 := by
        rw [hBs, hrk t]; exact min_le_right _ _
      have cA : 2 * A.card ≤ b := by
        have hpos' : ∀ r ∈ Q.filter (fun r => tq r = t ∧ O r.1), 1 ≤ bd r.1 r.2 := fun r hr => by
          obtain ⟨hrQ, _, hO⟩ := mem_filter.mp hr
          exact hpos _ ((hmemQ r).mp hrQ).1 hO _ ((hmemQ r).mp hrQ).2
        refine few_short (L := st (t + 1) - st t) _ (fun r : χ × Fin m => bd r.1 r.2) hpos' ?_ hb
        rw [hfilt t O, sum_req X items O (fun g => g ∈ (Iv st t : Finset (Fin m)))
          (fun r => if bd r.1 r.2 < st (t + 1) - st t then 1 / (bd r.1 r.2 : ℝ) else 0)]
        exact hshort t ht
      have := (card_le_card hsub2).trans (card_union_le A Bs)
      omega
    · have : Q.filter (fun r => tq r = t ∧ β r ≤ b) = ∅ := filter_eq_empty_iff.mpr fun r hr hc =>
        ht (hc.1 ▸ (hQt r hr).2)
      rw [this, card_empty]; exact Nat.zero_le _
  obtain ⟨f0, hf0inj, hf0C⟩ := multi_hall Q tq β C hCmono hCdisj hall
  set f : χ → Fin m → Fin m := fun x g => if hxg : (x, g) ∈ Q then f0 ⟨(x, g), hxg⟩ else ⟨0, hm⟩
    with hf
  have hfQ : ∀ x g (hxg : (x, g) ∈ Q), f x g = f0 ⟨(x, g), hxg⟩ := fun x g hxg => by
    simp only [hf, dif_pos hxg]
  have hfC : ∀ x g (hxg : (x, g) ∈ Q), tq (x, g) < q ∧ st (tq (x, g)) ≤ (f x g).val ∧
      (f x g).val < st (tq (x, g) + 1) ∧ (f x g).val < st (tq (x, g)) + β (x, g) := fun x g hxg => by
    have h1 := hf0C ⟨(x, g), hxg⟩
    have h2 := (hQt (x, g) hxg).2
    rw [← hfQ x g hxg] at h1
    simp only [hC, if_pos h2, mem_filter, mem_univ, true_and] at h1
    exact ⟨h2, h1⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy g hg g' hg' he
    have hxg : (x, g) ∈ Q := (hmemQ _).mpr ⟨hx, hg⟩
    have hyg : (y, g') ∈ Q := (hmemQ _).mpr ⟨hy, hg'⟩
    rw [hfQ x g hxg, hfQ y g' hyg] at he
    have := congrArg Subtype.val (hf0inj he)
    simp only [Prod.mk.injEq] at this
    exact this
  · intro x hx g hg t hgt
    have hxg : (x, g) ∈ Q := (hmemQ _).mpr ⟨hx, hg⟩
    have ht := htq_eq _ hxg t hgt
    obtain ⟨_, h1, h2, h3⟩ := hfC x g hxg
    rw [ht] at h1 h2 h3
    refine ⟨mem_filter.mpr ⟨mem_univ _, h1, h2⟩, fun hO => ?_, fun hO => ?_⟩
    · have : β (x, g) = bd x g := by simp only [hβ, if_pos hO]
      omega
    · have hb : β (x, g) = 2 * rk t (x, g) + 1 := by simp only [hβ, if_neg hO, ht]
      have hS' : (x, g) ∈ S t := mem_filter.mpr ⟨hxg, ht, hO⟩
      have := hrkS t _ hS'
      rw [hSc] at this
      omega
  · intro t ht W δ hW hW0 hδ0 hδ hp
    set Xt := (S t).image (fun r => f r.1 r.2) with hXt
    have hinj : Set.InjOn (fun r : χ × Fin m => f r.1 r.2) (S t) := fun r hr r' hr' he => by
      have hrQ := (mem_filter.mp (mem_coe.mp hr)).1
      have hrQ' := (mem_filter.mp (mem_coe.mp hr')).1
      have e1 : f r.1 r.2 = f0 ⟨r, hrQ⟩ := hfQ r.1 r.2 hrQ
      have e2 : f r'.1 r'.2 = f0 ⟨r', hrQ'⟩ := hfQ r'.1 r'.2 hrQ'
      have he' : f0 ⟨r, hrQ⟩ = f0 ⟨r', hrQ'⟩ := by rw [← e1, ← e2]; exact he
      exact congrArg Subtype.val (hf0inj he')
    have hrhs : ∑ g ∈ Xt, W g = ∑ x ∈ X.filter (fun y => ¬ O y),
        ∑ g ∈ (items x).filter (fun g => g ∈ Iv st t), W (f x g) := by
      rw [hXt, sum_image hinj, hS]
      dsimp only
      rw [hfilt t (fun x => ¬ O x), sum_req X items (fun x => ¬ O x)
        (fun g => g ∈ (Iv st t : Finset (Fin m))) (fun r => W (f r.1 r.2))]
    rw [← hrhs]
    set c : ℕ → ℝ := fun k => if st t ≤ k ∧ k < st (t + 1) then δ else 0 with hc
    have hlhs : ∑ k ∈ range m, ext W k * c k = δ * ∑ g ∈ (Iv st t : Finset (Fin m)), W g := by
      rw [sum_range_ext, Iv, sum_filter, mul_sum]
      refine sum_congr rfl fun g _ => ?_
      rw [ext_val]
      simp only [hc]
      split_ifs <;> ring
    rw [← hlhs]
    refine abel_fin hW hW0 Xt c fun k hk => ?_
    have hsumc : ∑ j ∈ range k, c j = δ * ((min k (st (t + 1)) - st t : ℕ) : ℝ) := by
      rw [hc, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      have : (range k).filter (fun j => st t ≤ j ∧ j < st (t + 1)) = Ico (st t) (min k (st (t + 1))) := by
        ext j; simp only [mem_filter, mem_range, mem_Ico, lt_min_iff]; omega
      rw [this, Nat.card_Ico]
    rw [hsumc]
    set k' := (k - st t + 1) / 2 with hk'
    have hcnt : min (S t).card k' ≤ (Xt.filter (fun g => g.val < k)).card := by
      rw [← hrk t k']
      refine card_le_card_of_injOn (fun r => f r.1 r.2) (fun r hr => ?_)
        (hinj.mono (fun r hr => (mem_filter.mp (mem_coe.mp hr)).1))
      obtain ⟨hrS, hrk'⟩ := mem_filter.mp (mem_coe.mp hr)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_image_of_mem _ hrS, ?_⟩)
      obtain ⟨hrQ, hrt, hO⟩ := mem_filter.mp hrS
      have hrQ' : (r.1, r.2) ∈ Q := hrQ
      obtain ⟨_, h1, _, h3⟩ := hfC r.1 r.2 hrQ'
      have hb : β (r.1, r.2) = 2 * rk t r + 1 := by
        simp only [hβ, if_neg hO]; rw [show tq (r.1, r.2) = t from hrt]
      have hrt' : tq (r.1, r.2) = t := hrt
      rw [hrt', hb] at h3
      rw [hrt'] at h1
      show (f r.1 r.2).val < k
      have : 2 * k' ≤ k - st t + 1 := by omega
      omega
    have hcnt' : (min (S t).card k' : ℝ) ≤ (Xt.filter (fun g => g.val < k)).card := by
      exact_mod_cast hcnt
    refine le_trans ?_ hcnt'
    have hδa : δ * ((min k (st (t + 1)) - st t : ℕ) : ℝ) ≤ δ * ((st (t + 1) - st t : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hδ0
      exact_mod_cast (by omega : min k (st (t + 1)) - st t ≤ st (t + 1) - st t)
    have hpS : δ * ((st (t + 1) - st t : ℕ) : ℝ) ≤ (S t).card := by
      rw [hSc]; push_cast; exact hp
    refine le_min (hδa.trans hpS) ?_
    have h2 : ((min k (st (t + 1)) - st t : ℕ) : ℝ) ≤ 2 * k' := by
      exact_mod_cast (by omega : min k (st (t + 1)) - st t ≤ 2 * k')
    have h3 : (0 : ℝ) ≤ ((min k (st (t + 1)) - st t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

end

/-- Pairwise disjoint bundles extend to an allocation. -/
theorem alloc_of_disjoint {n m : ℕ} (hn : 0 < n) (S : Fin n → Finset (Fin m))
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) : ∃ a : Fin m → Fin n, ∀ i, ∀ g ∈ S i, a g = i := by
  classical
  refine ⟨fun g => if hg : ∃ i, g ∈ S i then hg.choose else ⟨0, hn⟩, fun i g hg => ?_⟩
  have hex : ∃ i, g ∈ S i := ⟨i, hg⟩
  simp only [dif_pos hex]
  by_contra hne
  exact disjoint_left.mp (hS _ _ hne) hex.choose_spec hg

end OMA79H1
end

section
/-!
The one asymptotic fact: any fixed multiple of a fixed power of `log2 n + 1` is at most `n`
for `n` large. The constants are never evaluated.
-/

namespace OMA79H1

theorem eventually_polylog (C k : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → C * (Nat.log 2 n + 1) ^ k ≤ n := by
  have hO := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (r := 2) one_lt_two
  have hc : (0 : ℝ) < 1 / (2 * (C + 1)) := by positivity
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hO.bound hc)
  refine ⟨2 ^ T, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := T); omega
  have hTt : T ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two hn
  have h1 := hT (Nat.log 2 n + 1) (by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
  have hn2 : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have h2 : (C : ℝ) * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ k) ≤
      C * (1 / (2 * (C + 1)) * 2 ^ (Nat.log 2 n + 1)) := mul_le_mul_of_nonneg_left h1 hC
  have h3 : (C : ℝ) * (1 / (2 * (C + 1)) * 2 ^ (Nat.log 2 n + 1)) =
      C / (C + 1) * 2 ^ Nat.log 2 n := by
    rw [pow_succ]; field_simp
  have h4 : (C : ℝ) / (C + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h5 : (0 : ℝ) ≤ 2 ^ Nat.log 2 n := by positivity
  have : (C : ℝ) * (((Nat.log 2 n + 1 : ℕ) : ℝ) ^ k) ≤ n := by nlinarith
  exact_mod_cast this

end OMA79H1
end

section
/-!
Reductions (Lemma 2.3 and Lemma 3.2 of Lin, Liu, Tao, Wu, Zhang, arXiv 2611.33052v2).

`normsort`: rescale each bundle of a partition to value 1 and sort each agent separately; an
allocation of the sorted instance is turned back by Hall's theorem (favourite remaining good).
The proof follows `OMA79.normalise_core` (same workspace), adapted to goods indexed by `Fin m`.
`agg`: merge goods along a map; `bundle_agg` says allocations lift without change in value.
-/

open Finset

namespace OMA79H1

theorem bundle_nonneg {n m : ℕ} {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g) (a : Fin m → Fin n) (i : Fin n) :
    0 ≤ bundle v a i :=
  sum_nonneg fun g _ => hv g

/-- Rescale and sort: a normalised ordered instance whose allocations transfer back. -/
theorem normsort {n m : ℕ} (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (P : Fin n → Fin m → Fin n) (t : Fin n → ℝ) (ht : ∀ i, 0 < t i)
    (h1 : ∀ i k, t i ≤ bundle (u i) (P i) k) :
    ∃ w Q, NIDO n m w Q ∧ ∀ A : Fin m → Fin n, ∃ a : Fin m → Fin n,
      ∀ i, t i * bundle (w i) A i ≤ bundle (u i) a i := by
  classical
  set w0 : Fin n → Fin m → ℝ := fun i g => u i g / bundle (u i) (P i) (P i g)
  have hβ : ∀ i g, 0 < bundle (u i) (P i) (P i g) := fun i g => (ht i).trans_le (h1 i _)
  have hw0 : ∀ i g, 0 ≤ w0 i g := fun i g => div_nonneg (hu i g) (hβ i g).le
  have huw : ∀ i g, t i * w0 i g ≤ u i g := fun i g => by
    calc t i * w0 i g ≤ bundle (u i) (P i) (P i g) * w0 i g :=
          mul_le_mul_of_nonneg_right (h1 i _) (hw0 i g)
      _ = u i g := by have := (hβ i g).ne'; simp only [w0]; field_simp
  have hcls : ∀ i k, ∑ g ∈ univ.filter (fun g => P i g = k), w0 i g = 1 := fun i k => by
    rw [sum_congr rfl (g := fun g => u i g / bundle (u i) (P i) k)
      fun g hg => by simp only [w0, (mem_filter.mp hg).2], ← sum_div]
    exact div_self ((ht i).trans_le (h1 i k)).ne'
  set σ : Fin n → Equiv.Perm (Fin m) := fun i => Tuple.sort (fun g => -w0 i g)
  have hσ : ∀ i, Antitone (fun g => w0 i (σ i g)) := fun i a b hab =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun g => -w0 i g) hab)
  refine ⟨fun i r => w0 i (σ i r), fun i r => P i (σ i r), ⟨fun i r => hw0 _ _, hσ, fun i k => ?_⟩, ?_⟩
  · unfold bundle
    rw [sum_filter, Equiv.sum_comp (σ i) (fun g => if P i g = k then w0 i g else 0), ← sum_filter]
    exact hcls i k
  · intro A
    obtain ⟨f, hfi, hf⟩ : ∃ f : Fin m → Fin m, Function.Injective f ∧
        ∀ r : Fin m, f r ∈ univ.filter (fun g => w0 (A r) (σ (A r) r) ≤ w0 (A r) g) := by
      apply (all_card_le_biUnion_card_iff_exists_injective _).1
      intro s
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      calc s.card ≤ (Iic (s.max' hs)).card := card_le_card fun q hq => mem_Iic.mpr (le_max' s q hq)
        _ = ((Iic (s.max' hs)).image (σ (A (s.max' hs)))).card :=
          (card_image_of_injective _ (σ _).injective).symm
        _ ≤ (univ.filter (fun g => w0 (A (s.max' hs)) (σ (A (s.max' hs)) (s.max' hs)) ≤
              w0 (A (s.max' hs)) g)).card := card_le_card fun g hg => by
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hg
          exact mem_filter.mpr ⟨mem_univ _, hσ _ (mem_Iic.mp hq)⟩
        _ ≤ _ := card_le_card (subset_biUnion_of_mem
          (fun r : Fin m => univ.filter fun g => w0 (A r) (σ (A r) r) ≤ w0 (A r) g) (max'_mem s hs))
    set e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
    refine ⟨fun g => A (e.symm g), fun i => ?_⟩
    have e1 : bundle (u i) (fun g => A (e.symm g)) i = ∑ r : Fin m, if A r = i then u i (f r) else 0 := by
      unfold bundle
      rw [sum_filter, ← Equiv.sum_comp e]
      simp [e]
    rw [e1]
    unfold bundle
    rw [sum_filter, mul_sum]
    refine sum_le_sum fun r _ => ?_
    by_cases hr : A r = i
    · have := (mem_filter.mp (hf r)).2
      rw [hr] at this
      simp only [hr, if_true]
      exact (mul_le_mul_of_nonneg_left this (ht i).le).trans (huw i _)
    · simp [hr]

/-- Merging goods along `φ`: the value of a merged good is the sum over its preimage. -/
noncomputable def agg {m m' : ℕ} (v : Fin m → ℝ) (φ : Fin m → Fin m') (k : Fin m') : ℝ :=
  ∑ g ∈ univ.filter (fun g => φ g = k), v g

theorem bundle_agg {n m m' : ℕ} (v : Fin m → ℝ) (φ : Fin m → Fin m') (A : Fin m' → Fin n)
    (i : Fin n) : bundle (agg v φ) A i = bundle v (fun g => A (φ g)) i := by
  classical
  unfold bundle agg
  rw [← sum_biUnion]
  · congr 1
    ext g
    simp
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro g _ h1 h2
    exact hxy (h1.symm.trans h2)

end OMA79H1
end

section
/-!
Compression (Lemma A.1, simplified). Goods from position `h = 100 n` on are dealt cyclically
into `h` columns; each column is worth at most `n / h` to every agent (each of its goods is at
most each of the `h` goods just before it). Columns are given one by one to a currently poorest
bundle; every bundle that received a column is then within `1/100` of the poorest, so all
bundles are worth at least `99/100`.
-/

open Finset

namespace OMA79H1

theorem sum_bundle {n m : ℕ} (v : Fin m → ℝ) (a : Fin m → Fin n) :
    ∑ j, bundle v a j = ∑ g, v g := by
  unfold bundle
  exact sum_fiberwise univ a v

/-- Greedy column assignment: every receiving bundle is within `ε` of every bundle. -/
theorem assign_cols {n : ℕ} (hn : 0 < n) {ι : Type*} [DecidableEq ι] (s : Fin n → ℝ) (c : ι → ℝ)
    (hc : ∀ k, 0 ≤ c k) (ε : ℝ) (K : Finset ι) (hK : ∀ k ∈ K, c k ≤ ε) :
    ∃ τ : ι → Fin n, ∀ j, (∃ k ∈ K, τ k = j) → ∀ j', s j + ∑ k ∈ K, (if τ k = j then c k else 0) ≤
      s j' + ∑ k ∈ K, (if τ k = j' then c k else 0) + ε := by
  induction K using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hn⟩, fun j ⟨k, hk, _⟩ => absurd hk (notMem_empty k)⟩
  | insert k0 K hk0 ih =>
    obtain ⟨τ, hτ⟩ := ih fun k hk => hK k (mem_insert_of_mem hk)
    set b : Fin n → ℝ := fun j => s j + ∑ k ∈ K, (if τ k = j then c k else 0)
    obtain ⟨a, -, ha⟩ := (univ : Finset (Fin n)).exists_min_image b ⟨⟨0, hn⟩, mem_univ _⟩
    refine ⟨Function.update τ k0 a, fun j hj j' => ?_⟩
    have e : ∀ j, s j + ∑ k ∈ insert k0 K, (if Function.update τ k0 a k = j then c k else 0) =
        b j + (if a = j then c k0 else 0) := fun j => by
      rw [sum_insert hk0, Function.update_self]
      have : ∀ k ∈ K, (if Function.update τ k0 a k = j then c k else 0) =
          (if τ k = j then c k else 0) := fun k hk => by
        rw [Function.update_of_ne (by rintro rfl; exact hk0 hk)]
      rw [sum_congr rfl this]
      simp only [b]; ring
    rw [e, e]
    have hge : b j' ≤ b j' + (if a = j' then c k0 else 0) := by
      split_ifs <;> linarith [hc k0]
    obtain ⟨k, hk, hkj⟩ := hj
    by_cases hja : a = j
    · subst hja
      rw [if_pos rfl]
      linarith [ha j' (mem_univ _), hK k0 (mem_insert_self _ _)]
    · rw [if_neg hja]
      rcases mem_insert.mp hk with rfl | hkK
      · exact absurd (by rw [Function.update_self] at hkj; exact hkj) hja
      · have hne : k ≠ k0 := by rintro rfl; exact hk0 hkK
        rw [Function.update_of_ne hne] at hkj
        linarith [hτ j ⟨k, hkK, hkj⟩ j']

/-- If the bundles total `n`, the base parts are at most `1` and every receiving bundle is
within `ε` of every bundle, then every bundle is worth at least `1 - ε`. -/
theorem all_ge {n : ℕ} (b : Fin n → ℝ) (R : Fin n → Prop) {ε : ℝ} (hε : 0 ≤ ε) (hs : ∀ j, ¬ R j → b j ≤ 1)
    (hR : ∀ j, R j → ∀ j', b j ≤ b j' + ε) (htot : ∑ j, b j = n) : ∀ j, 1 - ε ≤ b j := by
  intro j0
  by_contra hlt
  push Not at hlt
  have : ∑ j, b j < ∑ _j : Fin n, (1 : ℝ) := by
    refine sum_lt_sum (fun j _ => ?_) ⟨j0, mem_univ _, by
      by_cases h : R j0
      · linarith [hR j0 h j0]
      · linarith [hs j0 h]⟩
    by_cases h : R j
    · linarith [hR j h j0]
    · exact hs j h
  simp at this
  linarith

/-- Each column is worth at most `1/h` of the total. -/
theorem col_bound {m : ℕ} {w : Fin m → ℝ} (hw : Antitone w) (hw0 : ∀ g, 0 ≤ w g) (h k : ℕ) :
    (h : ℝ) * ∑ g ∈ univ.filter (fun g : Fin m => h ≤ g.val ∧ (g.val - h) % h = k), w g ≤
      ∑ g, w g := by
  classical
  set col := univ.filter (fun g : Fin m => h ≤ g.val ∧ (g.val - h) % h = k)
  have hlt : ∀ p ∈ col ×ˢ range h, p.1.val - h + p.2 < m := fun p hp => by
    simp only [col, mem_product, mem_filter, mem_range] at hp; omega
  set F : Fin m × ℕ → Fin m := fun p => if hp : p.1.val - h + p.2 < m then ⟨_, hp⟩ else p.1
  have hF : ∀ p ∈ col ×ˢ range h, (F p).val = p.1.val - h + p.2 := fun p hp => by
    simp only [F, dif_pos (hlt p hp)]
  calc (h : ℝ) * ∑ g ∈ col, w g = ∑ g ∈ col, ∑ _t ∈ range h, w g := by
        rw [mul_sum]; simp
    _ ≤ ∑ g ∈ col, ∑ t ∈ range h, w (F (g, t)) := sum_le_sum fun g hg => sum_le_sum fun t ht => by
        apply hw
        have e := hF (g, t) (mem_product.mpr ⟨hg, ht⟩)
        simp only at e
        rw [Fin.le_def, e]
        simp only [col, mem_filter, mem_range] at hg ht; omega
    _ = ∑ p ∈ col ×ˢ range h, w (F p) := (sum_product col (range h) (fun p => w (F p))).symm
    _ = ∑ g ∈ (col ×ˢ range h).image F, w g := by
        rw [sum_image]
        intro p hp q hq hpq
        have e := congrArg Fin.val hpq
        rw [hF p hp, hF q hq] at e
        simp only [mem_coe, col, mem_product, mem_filter, mem_univ, true_and, mem_range] at hp hq
        have e1 := Nat.div_add_mod (p.1.val - h) h
        have e2 := Nat.div_add_mod (q.1.val - h) h
        have h1 : p.1.val = q.1.val := by
          have hd : (p.1.val - h) / h = (q.1.val - h) / h := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hl | hl
            · have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hl)
              rw [Nat.mul_succ] at this
              omega
            · have := Nat.mul_le_mul_left h (Nat.succ_le_of_lt hl)
              rw [Nat.mul_succ] at this
              omega
          rw [hd] at e1
          omega
        exact Prod.ext (Fin.ext h1) (by omega)
    _ ≤ ∑ g, w g := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => hw0 g

/-- Compression: merge the goods of a normalised ordered instance into at most `400 n` goods so
that every agent still has a partition with all bundles worth at least 99/100. -/
theorem compress {n m : ℕ} (hn : 0 < n) {w : Fin n → Fin m → ℝ} {P : Fin n → Fin m → Fin n}
    (h : NIDO n m w P) : ∃ m', m' ≤ 400 * n ∧ ∃ (φ : Fin m → Fin m') (Q : Fin n → Fin m' → Fin n),
      ∀ i k, 99/100 ≤ bundle (agg (w i) φ) (Q i) k := by
  classical
  obtain ⟨hw0, hwa, hP⟩ := h
  have htot : ∀ i, ∑ g, w i g = n := fun i => by
    rw [← sum_bundle (w i) (P i)]; simp [hP i]
  by_cases hmH : m ≤ 2 * (100 * n)
  · refine ⟨m, by omega, id, P, fun i k => ?_⟩
    have : agg (w i) id = w i := funext fun k => by simp [agg, filter_eq']
    rw [this, hP i k]; norm_num
  set H := 100 * n with hHdef
  have hH : 0 < H := by omega
  set col : Fin m → ℕ := fun g => if g.val < H then g.val else H + (g.val - H) % H
  have hcol : ∀ g, col g < 2 * H := fun g => by
    simp only [col]; split_ifs
    · omega
    · have := Nat.mod_lt (g.val - H) hH; omega
  set φ : Fin m → Fin (2 * H) := fun g => ⟨col g, hcol g⟩
  refine ⟨2 * H, by omega, φ, ?_⟩
  have key : ∀ i, ∃ Q : Fin (2 * H) → Fin n, ∀ k, 99/100 ≤ bundle (agg (w i) φ) Q k := by
    intro i
    set s : Fin n → ℝ := fun j => ∑ g ∈ univ.filter (fun g : Fin m => g.val < H ∧ P i g = j), w i g
    set c : ℕ → ℝ := fun k => ∑ g ∈ univ.filter (fun g : Fin m => H ≤ g.val ∧ (g.val - H) % H = k),
      w i g
    have hc0 : ∀ k, 0 ≤ c k := fun k => sum_nonneg fun g _ => hw0 i g
    have hcε : ∀ k ∈ range H, c k ≤ 1/100 := fun k _ => by
      have hb := col_bound (hwa i) (hw0 i) H k
      rw [htot i] at hb
      have hH' : (0 : ℝ) < H := by exact_mod_cast hH
      rw [show (H : ℝ) = 100 * n by simp [hHdef]] at hb hH'
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hb' : 100 * (n : ℝ) * c k ≤ n := hb
      nlinarith
    obtain ⟨τ, hτ⟩ := assign_cols hn s c hc0 (1/100) (range H) hcε
    have hlt : ∀ k : Fin (2 * H), k.val < H → k.val < m := fun k hk => by omega
    refine ⟨fun k => if hk : k.val < H then P i ⟨k.val, hlt k hk⟩ else τ (k.val - H), ?_⟩
    set Q : Fin (2 * H) → Fin n := fun k => if hk : k.val < H then P i ⟨k.val, hlt k hk⟩ else τ (k.val - H)
    have hb : ∀ j, bundle (agg (w i) φ) Q j = s j + ∑ k ∈ range H, (if τ k = j then c k else 0) := by
      intro j
      rw [bundle_agg]
      unfold bundle
      rw [← sum_filter_add_sum_filter_not _ (fun g : Fin m => g.val < H)]
      congr 1
      · rw [filter_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext g
        simp only [mem_filter, mem_univ, true_and, Q, φ, col]
        constructor
        · rintro ⟨h1, h2⟩
          simp only [h2, if_true] at h1; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; refine ⟨?_, h2⟩
          simp only [h2, if_true]; exact h1
      · have hQg : ∀ g : Fin m, ¬ g.val < H → Q (φ g) = τ ((g.val - H) % H) := fun g hg => by
          have : ¬ (H + (g.val - H) % H < H) := by omega
          simp only [Q, φ, col, hg, if_false, dif_neg this]
          congr 1; omega
        symm
        calc ∑ k ∈ range H, (if τ k = j then c k else 0)
            = ∑ k ∈ range H, ∑ g ∈ (univ.filter (fun g : Fin m => H ≤ g.val)).filter
                (fun g => (g.val - H) % H = k), (if τ ((g.val - H) % H) = j then w i g else 0) := by
              refine sum_congr rfl fun k _ => ?_
              rw [filter_filter]
              split_ifs with hk
              · refine sum_congr rfl fun g hg => ?_
                rw [(mem_filter.mp hg).2.2, if_pos hk]
              · exact (sum_eq_zero fun g hg => by rw [(mem_filter.mp hg).2.2, if_neg hk]).symm
          _ = ∑ g ∈ univ.filter (fun g : Fin m => H ≤ g.val),
                (if τ ((g.val - H) % H) = j then w i g else 0) :=
              sum_fiberwise_of_maps_to (fun g _ => mem_range.mpr (Nat.mod_lt _ hH)) _
          _ = _ := by
              rw [← sum_filter, filter_filter, filter_filter]
              refine sum_congr ?_ fun _ _ => rfl
              ext g
              simp only [mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨by rw [hQg g (by omega)]; exact h2, by omega⟩
              · rintro ⟨h1, h2⟩; exact ⟨by omega, by rw [← hQg g h2]; exact h1⟩
    refine fun k => ?_
    have hall := all_ge (fun j => bundle (agg (w i) φ) Q j) (fun j => ∃ k ∈ range H, τ k = j)
      (by norm_num : (0 : ℝ) ≤ 1/100) (fun j hj => by
        rw [hb j, sum_eq_zero fun k hk => if_neg fun e => hj ⟨k, hk, e⟩, add_zero]
        refine le_trans (sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun g _ _ => hw0 i g)
          (hP i j).le
        simp only [mem_filter] at hg ⊢; exact ⟨hg.1, hg.2.2⟩)
      (fun j hj j' => by rw [hb j, hb j']; exact hτ j hj j')
      (by
        rw [sum_bundle]
        unfold agg
        rw [sum_fiberwise univ φ (w i), htot i]) k
    linarith
  choose Q hQ using key
  exact ⟨Q, hQ⟩

end OMA79H1
end

section
/-!
H1 from the core theorem: exact maximin partitions, normalisation and sorting, compression,
renormalisation and sorting again. The constant is (99/100) (4/5) = 99/125 > 7/9.
-/

open Finset

namespace OMA79H1

theorem h1_of_core (hc : Core) : H1 := by
  classical
  obtain ⟨N0, hN0⟩ := hc
  refine ⟨99/125, by norm_num, N0, fun n m hNn hn v hv => ?_⟩
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have : Nonempty (Fin m → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  have hopt : ∀ u : Fin m → ℝ, ∃ P : Fin m → Fin n, ∀ P',
      univ.inf' hne (bundle u P') ≤ univ.inf' hne (bundle u P) := fun u => Finite.exists_max _
  choose P hP using hopt
  set mu : (Fin m → ℝ) → ℝ := fun u => univ.inf' hne (bundle u (P u))
  have F2 : ∀ u (b : Fin m → Fin n) z, (∀ j, z ≤ bundle u b j) → z ≤ mu u := fun u b z hz =>
    (le_inf' hne _ fun j _ => hz j).trans (hP u b)
  by_cases hpos : ∃ j, 0 < mu (v j)
  · obtain ⟨j0, hj0⟩ := hpos
    set u : Fin n → Fin m → ℝ := fun i => if 0 < mu (v i) then v i else v j0
    have hu : ∀ i, 0 < mu (u i) ∧ ∀ g, 0 ≤ u i g := fun i => by
      by_cases h : 0 < mu (v i)
      · rw [show u i = v i from if_pos h]; exact ⟨h, hv i⟩
      · rw [show u i = v j0 from if_neg h]; exact ⟨hj0, hv j0⟩
    obtain ⟨w1, Q1, h1, T1⟩ := normsort u (fun i g => (hu i).2 g) (fun i => P (u i))
      (fun i => mu (u i)) (fun i => (hu i).1) (fun i k => inf'_le _ (mem_univ k))
    obtain ⟨m', hm', φ, Q2, hQ2⟩ := compress hn h1
    obtain ⟨w3, Q3, h3, T3⟩ := normsort (fun i => agg (w1 i) φ)
      (fun i k => sum_nonneg fun g _ => h1.1 i g) Q2 (fun _ => 99/100) (fun _ => by norm_num) hQ2
    obtain ⟨A3, hA3⟩ := hN0 n m' hNn hn hm' w3 Q3 h3
    obtain ⟨A2, hA2⟩ := T3 A3
    obtain ⟨a, ha⟩ := T1 (fun g => A2 (φ g))
    refine ⟨a, fun i b z hz => ?_⟩
    have e2 := hA2 i
    rw [bundle_agg] at e2
    have e1 := ha i
    have e3 := hA3 i
    have hb0 : 0 ≤ bundle (v i) a i := bundle_nonneg (hv i) a i
    by_cases h : 0 < mu (v i)
    · have hui : u i = v i := if_pos h
      have hz' : z ≤ mu (u i) := by rw [hui]; exact F2 _ b z hz
      have hm1 : 0 < mu (u i) := (hu i).1
      have e1' : mu (u i) * bundle (w1 i) (fun g => A2 (φ g)) i ≤ bundle (v i) a i := by
        rw [← hui]; exact e1
      have hw0 : 0 ≤ bundle (w1 i) (fun g => A2 (φ g)) i := bundle_nonneg (h1.1 i) _ i
      nlinarith [mul_le_mul_of_nonneg_left e3 (by norm_num : (0 : ℝ) ≤ 99/100),
        mul_le_mul_of_nonneg_left e2 hm1.le]
    · nlinarith [(F2 _ b z hz).trans (not_lt.mp h)]
  · push Not at hpos
    exact ⟨fun _ => ⟨0, hn⟩, fun i b z hz => by
      nlinarith [(F2 _ b z hz).trans (hpos i), bundle_nonneg (hv i) (fun _ => ⟨0, hn⟩) i]⟩

end OMA79H1
end

section
/-!
Candidate bundles (Definition 3.3, simplified) and prefix loads.

For agent `i` with unit partition `P i`, the candidates are
- the bundles of `P i`;
- reduced bundles: a bundle minus one piece of its small goods (value at most 1/10), where the
  piece collects the small goods whose running small value within the bundle lies in
  `[t/10, (t+1)/10)`, for `t < 11`; a piece is worth less than 2/10;
- all position intervals worth at least 9/10.
Every candidate is worth at least 4/5 to its agent (`cand_value`).
-/

open Finset

namespace OMA79H1

variable {n m : ℕ}

/-- Bundle `k` of partition `P i`. -/
def mmsB (P : Fin n → Fin m → Fin n) (i k : Fin n) : Finset (Fin m) := univ.filter (fun g => P i g = k)

/-- Running value of the small goods of bundle `k` before `g`. -/
noncomputable def fstart (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n) (i k : Fin n)
    (g : Fin m) : ℝ :=
  ∑ g' ∈ univ.filter (fun g' => P i g' = k ∧ w i g' ≤ 1/10 ∧ g' < g), w i g'

/-- Piece `t` of the small goods of bundle `k`. -/
noncomputable def piece (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n) (i k : Fin n)
    (t : ℕ) : Finset (Fin m) :=
  univ.filter (fun g => P i g = k ∧ w i g ≤ 1/10 ∧ (t : ℝ) / 10 ≤ fstart w P i k g ∧
    fstart w P i k g < ((t : ℝ) + 1) / 10)

/-- The position interval from `g1` to `g2`. -/
def ival (g1 g2 : Fin m) : Finset (Fin m) := univ.filter (fun g => g1 ≤ g ∧ g ≤ g2)

/-- Candidate bundles of agent `i`. -/
noncomputable def cand (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n) (i : Fin n) :
    Finset (Finset (Fin m)) :=
  univ.image (mmsB P i) ∪
    (univ ×ˢ range 11).image (fun q : Fin n × ℕ => mmsB P i q.1 \ piece w P i q.1 q.2) ∪
    ((univ : Finset (Fin m × Fin m)).filter (fun q => 9/10 ≤ ∑ g ∈ ival q.1 q.2, w i g)).image
      (fun q => ival q.1 q.2)

/-- Prefix load of a fractional selection: demand on the first `j` goods. -/
noncomputable def load (C : Fin n → Finset (Finset (Fin m))) (x : Fin n × Finset (Fin m) → ℝ)
    (j : ℕ) : ℝ :=
  ∑ i, ∑ S ∈ C i, x (i, S) * ((S.filter (fun g => g.val < j)).card : ℝ)

/-- The rounding loss budget `R` (Lemma 3.5, crude form). -/
def Rn (n : ℕ) : ℕ := 16 * (Nat.log 2 (2 ^ 27 * n ^ 4) + 2) ^ 2

end OMA79H1
end

section
/-!
Section 3.4.1: intervals and consensus agents. From a start `s`, the current segment runs to the
last end `e` with fewer than `n/2` interior marks; every active candidate reports its level at
`s` and the length of its initial constant run (capped at `min K (e - s)`); a largest group of
equal reports survives, and the interval closes at the end of the shared run, or at `e` when
the run is full. At most `301` intervals arise (potential: twice the remaining marks over `n`,
plus the remaining drops of a survivor), and a `1 / (101 (K + 1))` fraction survives each step.
-/

open Finset

namespace OMA79H1

theorem drops_split (ℓ : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    drops ℓ a c = drops ℓ a b + drops ℓ b c := by
  unfold drops
  rw [card_filter, card_filter, card_filter, sum_Ico_consecutive _ hab hbc]

theorem drops_mono (ℓ : ℕ → ℕ) {a b b' : ℕ} (h : b ≤ b') : drops ℓ a b ≤ drops ℓ a b' :=
  card_le_card (filter_subset_filter _ (Ico_subset_Ico_right h))

theorem drops_empty (ℓ : ℕ → ℕ) {a b : ℕ} (h : b ≤ a) : drops ℓ a b = 0 := by
  unfold drops; rw [Ico_eq_empty_of_le h]; rfl

theorem drops_one (ℓ : ℕ → ℕ) {g : ℕ} (h : ℓ (g + 1) < ℓ g) : drops ℓ g (g + 1) = 1 := by
  unfold drops; rw [Nat.Ico_succ_singleton, filter_singleton, if_pos h, card_singleton]

/-- Length of the initial constant run of `ℓ` from `s`, capped at `B`. -/
def runl (ℓ : ℕ → ℕ) (s B : ℕ) : ℕ := Nat.findGreatest (fun j => ℓ (s + j - 1) = ℓ s) B

section run

variable {ℓ : ℕ → ℕ} {s B : ℕ}

theorem run_ge (hB : 1 ≤ B) : 1 ≤ runl ℓ s B :=
  Nat.le_findGreatest hB (show ℓ (s + 1 - 1) = ℓ s by rw [Nat.add_sub_cancel])

theorem run_le : runl ℓ s B ≤ B := Nat.findGreatest_le B

theorem run_eq (hℓ : Antitone ℓ) (hB : 1 ≤ B) {k : ℕ} (h1 : s ≤ k) (h2 : k < s + runl ℓ s B) :
    ℓ k = ℓ s := by
  have hsp : ℓ (s + runl ℓ s B - 1) = ℓ s :=
    Nat.findGreatest_spec (P := fun j => ℓ (s + j - 1) = ℓ s) hB
      (show ℓ (s + 1 - 1) = ℓ s by rw [Nat.add_sub_cancel])
  have a1 : ℓ k ≤ ℓ s := hℓ h1
  have a2 : ℓ (s + runl ℓ s B - 1) ≤ ℓ k := hℓ (by omega)
  omega

theorem run_drop (hℓ : Antitone ℓ) (h : runl ℓ s B < B) : ℓ (s + runl ℓ s B) < ℓ s := by
  have := Nat.findGreatest_is_greatest (P := fun j => ℓ (s + j - 1) = ℓ s)
    (Nat.lt_succ_self (runl ℓ s B)) h
  have hne : ℓ (s + runl ℓ s B) ≠ ℓ s := by
    rw [show s + (runl ℓ s B + 1) - 1 = s + runl ℓ s B by omega] at this
    exact this
  have : ℓ (s + runl ℓ s B) ≤ ℓ s := hℓ (by omega)
  omega

end run

variable {n : ℕ}

/-- Interior marks of `[s, e)`, over all agents. -/
def marks (ℓ : Fin n → ℕ → ℕ) (s e : ℕ) : ℕ := ∑ i, drops (ℓ i) s (e - 1)

theorem marks_split (ℓ : Fin n → ℕ → ℕ) {s e hh : ℕ} (h1 : s ≤ e) (h2 : e + 1 ≤ hh) :
    marks ℓ s hh = marks ℓ s (e + 1) + marks ℓ e hh := by
  unfold marks
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel]; exact drops_split _ h1 (by omega)

theorem drops_start (ℓ : ℕ → ℕ) {a a' b : ℕ} (h1 : a ≤ a') (h2 : a' ≤ b) :
    drops ℓ a' b ≤ drops ℓ a b := by
  rw [drops_split ℓ h1 h2]; omega

theorem marks_mono (ℓ : Fin n → ℕ → ℕ) {s e e' : ℕ} (h : e ≤ e') : marks ℓ s e ≤ marks ℓ s e' :=
  sum_le_sum fun i _ => drops_mono _ (by omega)

theorem cons_from (ℓ : Fin n → ℕ → ℕ) (hanti : ∀ i, Antitone (ℓ i)) (hle : ∀ i k, ℓ i k ≤ 100)
    (hn : 0 < n) (K : ℕ) (hK : 1 ≤ K) (hh : ℕ) :
    ∀ d s, hh - s = d → s ≤ hh → ∀ A : Finset (Fin n), A.Nonempty →
    ∃ (r : ℕ) (st F : ℕ → ℕ) (N' : Finset (Fin n)), N' ⊆ A ∧ N'.Nonempty ∧
      A.card ≤ N'.card * (101 * (K + 1)) ^ r ∧ Monotone st ∧ st 0 = s ∧
      (∀ t, r ≤ t → st t = hh) ∧ (∀ t, 2 * marks ℓ (st t) (st (t + 1)) < n) ∧
      (∀ t, ∀ i ∈ N', ∀ k, st t ≤ k → k < st (t + 1) → k < st t + K → ℓ i k = F t) ∧
      (s = hh → r = 0) ∧
      ∀ i ∈ N', r * n ≤ n + 2 * marks ℓ s hh + n * drops (ℓ i) s (hh - 1) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s hd hs A hA
  rcases eq_or_lt_of_le hs with rfl | hlt
  · refine ⟨0, fun _ => s, fun _ => 0, A, Subset.refl _, hA, by simp, monotone_const, rfl,
      fun _ _ => rfl, fun t => ?_, fun t i _ k h1 h2 _ => (lt_irrefl s (lt_of_le_of_lt h1 h2)).elim, fun _ => rfl,
      fun i _ => by simp⟩
    rw [show marks ℓ s s = 0 from sum_eq_zero fun i _ => drops_empty _ (by omega)]
    omega
  -- the segment end
  have hm1 : marks ℓ s (s + 1) = 0 := sum_eq_zero fun i _ => drops_empty _ (by omega)
  set e := Nat.findGreatest (fun e => 2 * marks ℓ s e < n) hh with he
  have hse : s + 1 ≤ e := Nat.le_findGreatest (by omega) (show 2 * marks ℓ s (s + 1) < n by omega)
  have heh : e ≤ hh := Nat.findGreatest_le hh
  have hem : 2 * marks ℓ s e < n :=
    Nat.findGreatest_spec (P := fun e => 2 * marks ℓ s e < n) (m := s + 1) (by omega)
      (show 2 * marks ℓ s (s + 1) < n by omega)
  have hemax : e < hh → n ≤ 2 * marks ℓ s (e + 1) := fun h =>
    not_lt.mp (Nat.findGreatest_is_greatest (P := fun e => 2 * marks ℓ s e < n)
      (Nat.lt_succ_self e) h)
  -- reports and the largest group
  set B := min K (e - s) with hB
  have hB1 : 1 ≤ B := by omega
  set R := 101 * (K + 1) with hR
  let f : Fin n → ℕ := fun i => ℓ i s * (K + 1) + runl (ℓ i) s B
  have hmaps : Set.MapsTo f (A : Set (Fin n)) ((range R : Finset ℕ) : Set ℕ) := fun i _ => by
    rw [mem_coe, mem_range]
    have h1 := Nat.mul_le_mul_right (K + 1) (hle i s)
    have h2 := run_le (ℓ := ℓ i) (s := s) (B := B)
    show ℓ i s * (K + 1) + runl (ℓ i) s B < R
    omega
  obtain ⟨y, hy, hymax⟩ := exists_max_image (range R)
    (fun y => (A.filter (fun i => f i = y)).card) ⟨0, by rw [mem_range]; omega⟩
  set G := A.filter (fun i => f i = y) with hGd
  have hAG : A.card ≤ G.card * R := by
    rw [card_eq_sum_card_fiberwise hmaps]
    calc _ ≤ ∑ _y' ∈ range R, G.card := sum_le_sum fun y' hy' => hymax y' hy'
      _ = G.card * R := by rw [sum_const, card_range, smul_eq_mul, mul_comm]
  have hGne : G.Nonempty := by
    rcases G.eq_empty_or_nonempty with h | h
    · rw [h, card_empty, zero_mul] at hAG; exact absurd hAG (by have := hA.card_pos; omega)
    · exact h
  obtain ⟨i0, hi0⟩ := hGne
  have hGA : G ⊆ A := filter_subset _ _
  have hGf : ∀ i ∈ G, f i = f i0 := fun i hi =>
    ((mem_filter.mp hi).2 : f i = y).trans ((mem_filter.mp hi0).2 : f i0 = y).symm
  have hcode : ∀ i ∈ G, ℓ i s = ℓ i0 s ∧ runl (ℓ i) s B = runl (ℓ i0) s B := fun i hi => by
    have h := hGf i hi
    have hb : runl (ℓ i) s B < K + 1 := by have := run_le (ℓ := ℓ i) (s := s) (B := B); omega
    have hb' : runl (ℓ i0) s B < K + 1 := by have := run_le (ℓ := ℓ i0) (s := s) (B := B); omega
    have e1 : f i % (K + 1) = runl (ℓ i) s B := by
      show (ℓ i s * (K + 1) + runl (ℓ i) s B) % (K + 1) = _
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    have e2 : f i0 % (K + 1) = runl (ℓ i0) s B := by
      show (ℓ i0 s * (K + 1) + runl (ℓ i0) s B) % (K + 1) = _
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
    have hr : runl (ℓ i) s B = runl (ℓ i0) s B := by rw [← e1, ← e2, h]
    refine ⟨Nat.eq_of_mul_eq_mul_right (Nat.succ_pos K) ?_, hr⟩
    have : ℓ i s * (K + 1) + runl (ℓ i) s B = ℓ i0 s * (K + 1) + runl (ℓ i0) s B := h
    rw [hr] at this
    exact Nat.add_right_cancel this
  have hGrun : ∀ i ∈ G, runl (ℓ i) s B = runl (ℓ i0) s B := fun i hi => (hcode i hi).2
  have hGlev : ∀ i ∈ G, ℓ i s = ℓ i0 s := fun i hi => (hcode i hi).1
  set len := runl (ℓ i0) s B with hlen
  have hlen1 : 1 ≤ len := run_ge hB1
  have hlenB : len ≤ B := run_le
  have hcommon : ∀ i ∈ G, ∀ k, s ≤ k → k < s + len → ℓ i k = ℓ i0 s := fun i hi k h1 h2 => by
    rw [run_eq (hanti i) hB1 h1 (by rw [hGrun i hi]; exact h2)]; exact hGlev i hi
  -- the next start
  have key : ∃ s', s < s' ∧ s' ≤ e ∧
      (∀ i ∈ G, ∀ k, s ≤ k → k < s' → k < s + K → ℓ i k = ℓ i0 s) ∧
      (s' < hh → ∀ i ∈ G, n + 2 * marks ℓ s' hh + n * drops (ℓ i) s' (hh - 1) ≤
        2 * marks ℓ s hh + n * drops (ℓ i) s (hh - 1)) := by
    by_cases hcase : len < B
    · refine ⟨s + len, by omega, by omega, fun i hi k h1 h2 _ => hcommon i hi k h1 h2,
        fun hs' i hi => ?_⟩
      have hri : runl (ℓ i) s B = len := hGrun i hi
      have hdrop : ℓ i (s + len) < ℓ i s := by
        have := run_drop (hanti i) (show runl (ℓ i) s B < B by omega)
        rwa [hri] at this
      have heq : ℓ i (s + len - 1) = ℓ i s :=
        run_eq (hanti i) hB1 (by omega) (by rw [hri]; omega)
      have h1 : drops (ℓ i) (s + len - 1) (s + len) = 1 := by
        have := drops_one (ℓ i) (g := s + len - 1)
          (by rw [show s + len - 1 + 1 = s + len by omega]; omega)
        rwa [show s + len - 1 + 1 = s + len by omega] at this
      have h2 := drops_split (ℓ i) (show s ≤ s + len - 1 by omega) (show s + len - 1 ≤ hh - 1 by omega)
      have h3 := drops_split (ℓ i) (show s + len - 1 ≤ s + len by omega)
        (show s + len ≤ hh - 1 by omega)
      have hM : marks ℓ (s + len) hh ≤ marks ℓ s hh :=
        sum_le_sum fun j _ => drops_start _ (by omega) (by omega)
      have := Nat.mul_le_mul_left n
        (show drops (ℓ i) (s + len) (hh - 1) + 1 ≤ drops (ℓ i) s (hh - 1) by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · refine ⟨e, by omega, le_rfl, fun i hi k h1 h2 h3 => hcommon i hi k h1 (by omega),
        fun he' i _ => ?_⟩
      have hsplit := marks_split ℓ (show s ≤ e by omega) (show e + 1 ≤ hh by omega)
      have h1 := hemax he'
      have h2 : drops (ℓ i) e (hh - 1) ≤ drops (ℓ i) s (hh - 1) := drops_start _ (by omega) (by omega)
      have := Nat.mul_le_mul_left n h2
      omega
  obtain ⟨s', hss', hs'e, hcons0, hpot0⟩ := key
  obtain ⟨r', st', F', N'', hN''G, hN''ne, hcard, hmono, hst0, hstr, hmk, hcons, hzero, hpot⟩ :=
    ih (hh - s') (by omega) s' rfl (by omega) G ⟨i0, hi0⟩
  refine ⟨r' + 1, fun t => Nat.rec s (fun t' _ => st' t') t,
    fun t => Nat.rec (ℓ i0 s) (fun t' _ => F' t') t, N'', hN''G.trans hGA, hN''ne, ?_, ?_, rfl,
    ?_, ?_, ?_, fun h => absurd h (by omega), ?_⟩
  · calc A.card ≤ G.card * R := hAG
      _ ≤ N''.card * R ^ r' * R := Nat.mul_le_mul_right R hcard
      _ = N''.card * R ^ (r' + 1) := by rw [pow_succ, mul_assoc]
  · intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => exact le_rfl
      | succ b' =>
        show s ≤ st' b'
        have := hmono (Nat.zero_le b')
        rw [hst0] at this
        omega
    | succ a' =>
      cases b with
      | zero => exact absurd hab (by omega)
      | succ b' => exact hmono (show a' ≤ b' by omega)
  · intro t ht
    cases t with
    | zero => omega
    | succ t' => exact hstr t' (by omega)
  · intro t
    cases t with
    | zero =>
      show 2 * marks ℓ s (st' 0) < n
      rw [hst0]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (marks_mono ℓ hs'e)) hem
    | succ t' => exact hmk t'
  · intro t i hi k h1 h2 h3
    cases t with
    | zero =>
      change s ≤ k at h1
      change k < st' 0 at h2
      change k < s + K at h3
      rw [hst0] at h2
      exact hcons0 i (hN''G hi) k h1 h2 h3
    | succ t' => exact hcons t' i hi k h1 h2 h3
  · intro i hi
    have h1 := hpot i hi
    by_cases hs'h : s' < hh
    · have h2 := hpot0 hs'h i (hN''G hi)
      rw [Nat.succ_mul]
      omega
    · rw [hzero (by omega)]
      omega

theorem consensus (ℓ : Fin n → ℕ → ℕ) (hanti : ∀ i, Antitone (ℓ i)) (hle : ∀ i k, ℓ i k ≤ 100)
    (hn : 0 < n) (K : ℕ) (hK : 1 ≤ K) (hh : ℕ) (A : Finset (Fin n)) (hA : A.Nonempty) :
    ∃ (st F : ℕ → ℕ) (N' : Finset (Fin n)), N' ⊆ A ∧
      A.card ≤ N'.card * (101 * (K + 1)) ^ 301 ∧ Monotone st ∧ st 0 = 0 ∧
      (∀ t, 301 ≤ t → st t = hh) ∧ (∀ t, 2 * marks ℓ (st t) (st (t + 1)) < n) ∧
      (∀ t, ∀ i ∈ N', ∀ k, st t ≤ k → k < st (t + 1) → k < st t + K → ℓ i k = F t) := by
  obtain ⟨r, st, F, N', hN'A, ⟨i0, hi0⟩, hcard, hmono, hst0, hstr, hmk, hcons, -, hpot⟩ :=
    cons_from ℓ hanti hle hn K hK hh hh 0 (by simp) (Nat.zero_le _) A hA
  have hM : marks ℓ 0 hh ≤ 100 * n := by
    unfold marks
    calc _ ≤ ∑ _i : Fin n, 100 := sum_le_sum fun i _ => by
            have := drops_le (ℓ i) (hanti i) 0 (hh - 1) (Nat.zero_le _)
            have := hle i 0
            omega
      _ = 100 * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hd : drops (ℓ i0) 0 (hh - 1) ≤ 100 := by
    have := drops_le (ℓ i0) (hanti i0) 0 (hh - 1) (Nat.zero_le _)
    have := hle i0 0
    omega
  have hr : r ≤ 301 := by
    have h1 := hpot i0 hi0
    have h2 := Nat.mul_le_mul_left n hd
    have h3 : r * n ≤ 301 * n := by omega
    exact Nat.le_of_mul_le_mul_right h3 hn
  exact ⟨st, F, N', hN'A, hcard.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hr)),
    hmono, hst0, fun t ht => hstr t (by omega), hmk, hcons⟩

end OMA79H1
end

section
/-!
LP dichotomy for the configuration LP (Section 3.1 and the start of Section 3.3), from the
minimax theorem in Mathlib (`Sion.exists_isSaddlePointOn`) applied to the bilinear form
`f x y = ∑ j, y j * load x (j + 1)` on fractional selections `x` and prefix weights `y`
with `∑ j, (j + 1) y j = n`. The prices are `p g = ∑ j ≥ g, y j`.
-/

open Finset

namespace OMA79H1

/-- The dichotomy. Either a fractional selection with all prefix loads at most `l0 j`,
or nonincreasing nonnegative prices of total `n` whose candidate minima sum above `l0 n`. -/
theorem dichotomy {n m : ℕ} (hn : 0 < n) (C : Fin n → Finset (Finset (Fin m)))
    (hC : ∀ i, (C i).Nonempty) (l0 : ℝ) :
    (∃ x : Fin n × Finset (Fin m) → ℝ, (∀ q, 0 ≤ x q) ∧ (∀ i, ∑ S ∈ C i, x (i, S) = 1) ∧
      ∀ j, j ≤ m → load C x j ≤ l0 * j) ∨
    (∃ p : Fin m → ℝ, Antitone p ∧ (∀ g, 0 ≤ p g) ∧ ∑ g, p g = n ∧ ∃ ζ : Fin n → ℝ,
      (∀ i S, S ∈ C i → ζ i ≤ ∑ g ∈ S, p g) ∧ l0 * n < ∑ i, ζ i) := by
  classical
  choose S0 hS0 using hC
  set x0 : Fin n × Finset (Fin m) → ℝ := fun q => if q.2 = S0 q.1 then 1 else 0
  have hx0 : ∀ q, 0 ≤ x0 q ∧ x0 q ≤ 1 := fun q => by simp only [x0]; split_ifs <;> norm_num
  have hx0s : ∀ i, ∑ S ∈ C i, x0 (i, S) = 1 := fun i => by simp [x0, sum_ite_eq', hS0 i]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · left
    refine ⟨x0, fun q => (hx0 q).1, hx0s, fun j hj => ?_⟩
    have : j = 0 := by omega
    subst this
    simp [load]
  set X : Set (Fin n × Finset (Fin m) → ℝ) :=
    {x | (∀ q, 0 ≤ x q ∧ x q ≤ 1) ∧ ∀ i, ∑ S ∈ C i, x (i, S) = 1}
  set Y : Set (Fin m → ℝ) := {y | (∀ j, 0 ≤ y j ∧ y j ≤ n) ∧ ∑ j : Fin m, ((j.val : ℝ) + 1) * y j = n}
  set cc : Finset (Fin m) → Fin m → ℝ := fun S j => ((S.filter (fun g => g ≤ j)).card : ℝ)
  set f : (Fin n × Finset (Fin m) → ℝ) → (Fin m → ℝ) → ℝ :=
    fun x y => ∑ i, ∑ S ∈ C i, ∑ j, x (i, S) * y j * cc S j
  have ne_X : X.Nonempty := ⟨x0, hx0, hx0s⟩
  have ne_Y : Y.Nonempty := by
    refine ⟨fun j => if j = ⟨0, hm⟩ then (n : ℝ) else 0, fun j => ?_, ?_⟩
    · dsimp only; split_ifs <;> constructor <;> norm_num
    · simp [mul_ite, sum_ite_eq']
  have cX : Convex ℝ X := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun q => ⟨?_, ?_⟩, fun i => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hx.1 q).1, (hy.1 q).1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hx.1 q).2, (hy.1 q).2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2 i,
        hy.2 i]
      linarith
  have cY : Convex ℝ Y := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hx.1 j).1, (hy.1 j).1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hx.1 j).2, (hy.1 j).2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
      have e1 : ∑ j : Fin m, ((j.val : ℝ) + 1) * (a * x j) = a * ∑ j : Fin m, ((j.val : ℝ) + 1) * x j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      have e2 : ∑ j : Fin m, ((j.val : ℝ) + 1) * (b * y j) = b * ∑ j : Fin m, ((j.val : ℝ) + 1) * y j := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [e1, e2, hx.2, hy.2]
      linear_combination (n : ℝ) * hab
  have kX : IsCompact X := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ))
      (b := 1)) ?_ fun x hx => Set.mem_univ_pi.mpr fun q => ⟨(hx.1 q).1, (hx.1 q).2⟩
    simp only [X, Set.setOf_and, Set.setOf_forall]
    exact IsClosed.inter (isClosed_iInter fun q => IsClosed.inter
      (isClosed_le continuous_const (continuous_apply q))
      (isClosed_le (continuous_apply q) continuous_const))
      (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)
  have kY : IsCompact Y := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ))
      (b := (n : ℝ))) ?_ fun y hy => Set.mem_univ_pi.mpr fun j => ⟨(hy.1 j).1, (hy.1 j).2⟩
    simp only [Y, Set.setOf_and, Set.setOf_forall]
    exact IsClosed.inter (isClosed_iInter fun q => IsClosed.inter
      (isClosed_le continuous_const (continuous_apply q))
      (isClosed_le (continuous_apply q) continuous_const))
      (isClosed_eq (by fun_prop) continuous_const)
  have linx : ∀ y x x' (a b : ℝ), f (a • x + b • x') y = a * f x y + b * f x' y := fun y x x' a b => by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun S _ => sum_congr rfl fun j _ => by ring
  have liny : ∀ x y y' (a b : ℝ), f x (a • y + b • y') = a * f x y + b * f x y' := fun x y y' a b => by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun S _ => sum_congr rfl fun j _ => by ring
  have hfy : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X := fun y _ =>
    (Continuous.lowerSemicontinuous (by fun_prop)).lowerSemicontinuousOn _
  have hfx : ∀ x ∈ X, UpperSemicontinuousOn (fun y => f x y) Y := fun x _ =>
    (Continuous.upperSemicontinuous (by fun_prop)).upperSemicontinuousOn _
  have hfy' : ∀ y ∈ Y, QuasiconvexOn ℝ X fun x => f x y := fun y _ =>
    ConvexOn.quasiconvexOn ⟨cX, fun x _ x' _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; exact linx y x x' a b)⟩
  have hfx' : ∀ x ∈ X, QuasiconcaveOn ℝ Y fun y => f x y := fun x _ =>
    ConcaveOn.quasiconcaveOn ⟨cY, fun y _ y' _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; exact (liny x y y' a b).symm)⟩
  obtain ⟨xs, hxs, ys, hys, hsad⟩ :=
    Sion.exists_isSaddlePointOn ne_X cX kX hfy hfy' cY ne_Y kY hfx hfx'
  have hload : ∀ x (j : Fin m), load C x (j.val + 1) = ∑ i, ∑ S ∈ C i, x (i, S) * cc S j := by
    intro x j
    unfold load
    refine sum_congr rfl fun i _ => sum_congr rfl fun S _ => ?_
    simp only [cc]
    congr 3
    ext g
    rw [mem_filter, mem_filter, Fin.le_def, Nat.lt_succ_iff]
  have hf : ∀ x y, f x y = ∑ j, y j * load C x (j.val + 1) := by
    intro x y
    simp only [hload, f, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun S _ => sum_congr rfl fun j _ => by ring
  by_cases hA : ∀ j, j ≤ m → load C xs j ≤ l0 * j
  · exact Or.inl ⟨xs, fun q => (hxs.1 q).1, hxs.2, hA⟩
  right
  push Not at hA
  obtain ⟨j, hjm, hj⟩ := hA
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp [load] at hj
    · exact h
  set k0 : Fin m := ⟨j - 1, by omega⟩
  set yt : Fin m → ℝ := fun k => if k = k0 then (n : ℝ) / j else 0
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
  have hyt : yt ∈ Y := by
    refine ⟨fun k => ?_, ?_⟩
    · simp only [yt]; split_ifs
      · refine ⟨by positivity, div_le_self (by positivity) ?_⟩
        exact_mod_cast hj0
      · norm_num
    · simp only [yt, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, k0]
      have : ((j - 1 : ℕ) : ℝ) + 1 = j := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [this]; field_simp
  have hlow : l0 * n < f xs yt := by
    rw [hf]
    simp only [yt, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, k0]
    have : j - 1 + 1 = j := by omega
    rw [this]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_mul_eq_mul_div, lt_div_iff₀ hjr]
    nlinarith
  set p : Fin m → ℝ := fun g => ∑ j ∈ univ.filter (fun j => g ≤ j), ys j
  have hps : ∀ S : Finset (Fin m), ∑ j, ys j * cc S j = ∑ g ∈ S, p g := by
    intro S
    simp only [cc, p, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun k _ => by split_ifs <;> simp
  set ζ : Fin n → ℝ := fun i => (C i).inf' ⟨S0 i, hS0 i⟩ (fun S => ∑ g ∈ S, p g)
  refine ⟨p, fun a b hab => ?_, fun g => sum_nonneg fun k _ => (hys.1 k).1, ?_, ζ,
    fun i S hS => inf'_le _ hS, ?_⟩
  · exact sum_le_sum_of_subset_of_nonneg (fun k hk => by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact le_trans hab hk)
      fun k _ _ => (hys.1 k).1
  · calc ∑ g, p g = ∑ k, ∑ g ∈ univ.filter (fun g : Fin m => g ≤ k), ys k := by
          simp only [p, sum_filter]; exact sum_comm
      _ = ∑ k : Fin m, ((k.val : ℝ) + 1) * ys k := sum_congr rfl fun k _ => by
          rw [sum_const, nsmul_eq_mul,
            show univ.filter (fun g : Fin m => g ≤ k) = Iic k by ext; simp, Fin.card_Iic]
          push_cast; ring
      _ = n := hys.2
  · choose Smin hSmin hSeq using fun i => exists_mem_eq_inf' ⟨S0 i, hS0 i⟩ (fun S => ∑ g ∈ S, p g)
    set xm : Fin n × Finset (Fin m) → ℝ := fun q => if q.2 = Smin q.1 then 1 else 0
    have hxm : xm ∈ X := ⟨fun q => by simp only [xm]; split_ifs <;> norm_num,
      fun i => by simp [xm, sum_ite_eq', hSmin i]⟩
    have hle := hsad xm hxm yt hyt
    have : f xm ys = ∑ i, ζ i := by
      simp only [f, ζ, hSeq]
      refine sum_congr rfl fun i _ => ?_
      rw [← hps]
      simp only [xm, ite_mul, one_mul, zero_mul]
      rw [sum_comm]
      simp [sum_ite_eq', hSmin i]
    linarith

end OMA79H1
end

section
/-!
Support reduction, the replacement for basic solutions (Lemmas 3.5 and 3.11).

Variables in `[0, 1]` on a finite set `T`, grouped by agents (`own`), every agent sum equal
to `1`, and finitely many linear rows `A r`. Moving along a kernel direction of the rows and
the agent sums, with the sign that does not lower `obj`, until an entry reaches `0` or `1`,
gives a point with the same rows and agent sums, no smaller objective, unchanged integral
entries and at most `2 (number of rows)` fractional entries. An agent with a fractional entry
has at least two, which is what makes the count work.
-/

open Finset

namespace OMA79H1

/-- Fractional entries of `x` on `T`. -/
noncomputable def frac {α : Type*} (T : Finset α) (x : α → ℝ) : Finset α :=
  T.filter (fun q => 0 < x q ∧ x q < 1)

/-- The conclusion of `sparsify`, relative to the starting point `x`. -/
def SparseOut {α β ρ : Type*} [DecidableEq β] (T : Finset α) (own : α → β)
    (A : ρ → α → ℝ) (obj : α → ℝ) (x y : α → ℝ) : Prop :=
  (∀ q ∈ T, 0 ≤ y q ∧ y q ≤ 1) ∧ (∀ q, q ∉ frac T x → y q = x q) ∧
    (∀ r, ∑ q ∈ T, A r q * y q = ∑ q ∈ T, A r q * x q) ∧
    (∀ b, ∑ q ∈ T.filter (fun q => own q = b), y q = ∑ q ∈ T.filter (fun q => own q = b), x q) ∧
    ∑ q ∈ T, obj q * x q ≤ ∑ q ∈ T, obj q * y q

/-- One move: if there are more than `2 (rows)` fractional entries, strictly fewer remain. -/
theorem sparsify_step {α β ρ : Type*} [DecidableEq α] [DecidableEq β] [Fintype ρ]
    (T : Finset α) (own : α → β) (A : ρ → α → ℝ) (obj : α → ℝ) (x : α → ℝ)
    (h1 : ∀ q ∈ T, 0 ≤ x q ∧ x q ≤ 1)
    (h2 : ∀ q ∈ T, ∑ q' ∈ T.filter (fun q' => own q' = own q), x q' = 1)
    (hbig : 2 * Fintype.card ρ < (frac T x).card) :
    ∃ y, SparseOut T own A obj x y ∧ frac T y ⊂ frac T x := by
  classical
  set F := frac T x with hFdef
  have hFT : F ⊆ T := filter_subset _ _
  have hFx : ∀ q ∈ F, 0 < x q ∧ x q < 1 := fun q hq => (mem_filter.mp hq).2
  have hpair : ∀ q ∈ F, 2 ≤ (F.filter (fun q' => own q' = own q)).card := by
    intro q hq
    by_contra hlt
    push Not at hlt
    have hsing : F.filter (fun q' => own q' = own q) = {q} :=
      eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hq, rfl⟩, fun q' hq' =>
        card_le_one.mp (by omega) q' hq' q (mem_filter.mpr ⟨hq, rfl⟩)⟩
    set G := T.filter (fun q' => own q' = own q)
    have hqG : q ∈ G := mem_filter.mpr ⟨hFT hq, rfl⟩
    have hint : ∀ q' ∈ G.erase q, x q' = 0 ∨ x q' = 1 := fun q' hq' => by
      obtain ⟨hne, hq'G⟩ := mem_erase.mp hq'
      have hnF : q' ∉ F := fun hF => hne (by
        have : q' ∈ F.filter (fun q'' => own q'' = own q) :=
          mem_filter.mpr ⟨hF, (mem_filter.mp hq'G).2⟩
        rw [hsing] at this; exact mem_singleton.mp this)
      have h01 := h1 q' (mem_filter.mp hq'G).1
      have hnf : ¬ (0 < x q' ∧ x q' < 1) := fun h => hnF (mem_filter.mpr ⟨(mem_filter.mp hq'G).1, h⟩)
      rcases h01.1.lt_or_eq with h | h
      · right; by_contra hne1; exact hnf ⟨h, lt_of_le_of_ne h01.2 hne1⟩
      · left; exact h.symm
    have hk : ∑ q' ∈ G.erase q, x q' = (((G.erase q).filter (fun q' => x q' = 1)).card : ℝ) := by
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_congr rfl fun q' hq' => ?_
      rcases hint q' hq' with h | h <;> simp [h]
    have hs := h2 q (hFT hq)
    rw [← add_sum_erase _ _ hqG, hk] at hs
    have hx := hFx q hq
    rcases Nat.eq_zero_or_pos ((G.erase q).filter (fun q' => x q' = 1)).card with h0 | h0
    · rw [h0] at hs; simp at hs; linarith
    · have : (1 : ℝ) ≤ ((G.erase q).filter (fun q' => x q' = 1)).card := by exact_mod_cast h0
      linarith
  set B := F.image own
  have hB : 2 * B.card ≤ F.card := by
    calc 2 * B.card = ∑ _b ∈ B, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ B, (F.filter (fun q => own q = b)).card := sum_le_sum fun b hb => by
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hb; exact hpair q hq
      _ = F.card := (card_eq_sum_card_image own F).symm
  set v : F → (ρ ⊕ B → ℝ) := fun q => Sum.elim (fun r => A r q.1) (fun b => if own q.1 = b.1 then 1 else 0)
  have hdim : Module.finrank ℝ (ρ ⊕ B → ℝ) < Fintype.card F := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    omega
  obtain ⟨g, hg, q0, hq0⟩ := Fintype.not_linearIndependent_iff.mp
    (fun hli : LinearIndependent ℝ v => absurd hli.fintype_card_le_finrank (not_le.mpr hdim))
  set d0 : α → ℝ := fun q => if h : q ∈ F then g ⟨q, h⟩ else 0
  have hd0F : ∀ q, q ∉ F → d0 q = 0 := fun q hq => dif_neg hq
  have hsumF : ∀ φ : α → ℝ, ∑ q ∈ T, φ q * d0 q = ∑ q : F, g q * φ q.1 := fun φ => by
    rw [← sum_subset hFT fun q _ hq => by rw [hd0F q hq, mul_zero], ← sum_attach F]
    refine sum_congr rfl fun q _ => ?_
    simp only [d0, dif_pos q.2]; ring
  have hrow : ∀ r, ∑ q ∈ T, A r q * d0 q = 0 := fun r => by
    rw [hsumF]
    have := congrFun hg (Sum.inl r)
    simpa [v, Finset.sum_apply] using this
  have hag : ∀ b ∈ B, ∑ q ∈ T.filter (fun q => own q = b), d0 q = 0 := fun b hb => by
    have e : ∑ q ∈ T.filter (fun q => own q = b), d0 q =
        ∑ q ∈ T, (if own q = b then 1 else 0) * d0 q := by
      rw [sum_filter]; exact sum_congr rfl fun q _ => by split_ifs <;> simp
    rw [e, hsumF]
    have := congrFun hg (Sum.inr ⟨b, hb⟩)
    simpa [v, Finset.sum_apply] using this
  set s : ℝ := if 0 ≤ ∑ q ∈ T, obj q * d0 q then 1 else -1
  set d : α → ℝ := fun q => s * d0 q
  have hs : s ≠ 0 := by simp only [s]; split_ifs <;> norm_num
  have hdF : ∀ q, q ∉ F → d q = 0 := fun q hq => by simp [d, hd0F q hq]
  have hlin : ∀ (φ : α → ℝ) (U : Finset α), ∑ q ∈ U, φ q * d q = s * ∑ q ∈ U, φ q * d0 q :=
    fun φ U => by rw [mul_sum]; exact sum_congr rfl fun q _ => by simp only [d]; ring
  have hobj : 0 ≤ ∑ q ∈ T, obj q * d q := by
    rw [hlin]; simp only [s]
    split_ifs with h
    · simpa using h
    · nlinarith
  have hrowd : ∀ r, ∑ q ∈ T, A r q * d q = 0 := fun r => by rw [hlin, hrow, mul_zero]
  have hagd : ∀ b ∈ B, ∑ q ∈ T.filter (fun q => own q = b), d q = 0 := fun b hb => by
    simp only [d]; rw [← mul_sum, hag b hb, mul_zero]
  have hq0d : d q0.1 ≠ 0 := by simp only [d, d0, dif_pos q0.2]; exact mul_ne_zero hs hq0
  set D := F.filter (fun q => d q ≠ 0)
  have hD : D.Nonempty := ⟨q0.1, mem_filter.mpr ⟨q0.2, hq0d⟩⟩
  set ratio : α → ℝ := fun q => if 0 < d q then (1 - x q) / d q else x q / (-d q)
  set t := D.inf' hD ratio
  have hrpos : ∀ q ∈ D, 0 < ratio q := fun q hq => by
    obtain ⟨hqF, hdq⟩ := mem_filter.mp hq
    have := hFx q hqF
    simp only [ratio]; split_ifs with h
    · exact div_pos (by linarith) h
    · exact div_pos this.1 (by push Not at h; exact neg_pos.mpr (lt_of_le_of_ne h hdq))
  have ht : 0 < t := (lt_inf'_iff hD).mpr hrpos
  have htle : ∀ q ∈ D, t ≤ ratio q := fun q hq => inf'_le _ hq
  obtain ⟨q1, hq1D, hq1⟩ := exists_mem_eq_inf' hD ratio
  set y : α → ℝ := fun q => x q + t * d q
  have hyF : ∀ q, q ∉ F → y q = x q := fun q hq => by simp [y, hdF q hq]
  have hy01 : ∀ q ∈ T, 0 ≤ y q ∧ y q ≤ 1 := fun q hqT => by
    by_cases hqF : q ∈ F
    · have hx := hFx q hqF
      by_cases hdq : d q = 0
      · simp only [y, hdq, mul_zero, add_zero]; exact ⟨hx.1.le, hx.2.le⟩
      · have hle := htle q (mem_filter.mpr ⟨hqF, hdq⟩)
        simp only [ratio] at hle
        simp only [y]
        split_ifs at hle with hpos
        · rw [le_div_iff₀ hpos] at hle
          constructor <;> nlinarith
        · have hneg : 0 < -d q := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hdq)
          rw [le_div_iff₀ hneg] at hle
          constructor <;> nlinarith
    · rw [hyF q hqF]; exact h1 q hqT
  have hfrac : frac T y ⊂ frac T x := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq => ?_, fun he => ?_⟩
    · by_contra hqF
      have := (mem_filter.mp hq).2
      rw [hyF q hqF] at this
      exact hqF (mem_filter.mpr ⟨(mem_filter.mp hq).1, this⟩)
    · have hq1F : q1 ∈ F := (mem_filter.mp hq1D).1
      have hdq1 : d q1 ≠ 0 := (mem_filter.mp hq1D).2
      rw [hFdef, ← he] at hq1F
      have hy1 := (mem_filter.mp hq1F).2
      have heq : t = ratio q1 := hq1
      simp only [ratio] at heq
      simp only [y] at hy1
      split_ifs at heq with hpos
      · rw [heq, div_mul_cancel₀ _ hdq1] at hy1; linarith [hy1.2]
      · have hneg : -d q1 ≠ 0 := neg_ne_zero.mpr hdq1
        rw [heq] at hy1
        have : x q1 / -d q1 * d q1 = -x q1 := by field_simp
        rw [this] at hy1; linarith [hy1.1]
  have hadd : ∀ (φ : α → ℝ) (U : Finset α), ∑ q ∈ U, φ q * y q =
      ∑ q ∈ U, φ q * x q + t * ∑ q ∈ U, φ q * d q := fun φ U => by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun q _ => by simp only [y]; ring
  refine ⟨y, ⟨hy01, hyF, fun r => by rw [hadd, hrowd, mul_zero, add_zero], fun b => ?_, ?_⟩, hfrac⟩
  · have e := hadd (fun _ => 1) (T.filter (fun q => own q = b))
    simp only [one_mul] at e
    rw [e]
    by_cases hb : b ∈ B
    · rw [hagd b hb, mul_zero, add_zero]
    · rw [sum_eq_zero (fun q hq => hdF q fun hqF => hb (mem_image.mpr ⟨q, hqF,
        (mem_filter.mp hq).2⟩)), mul_zero, add_zero]
  · rw [hadd]; nlinarith

/-- Support reduction: at most `2 (rows)` fractional entries. -/
theorem sparsify {α β ρ : Type*} [DecidableEq α] [DecidableEq β] [Fintype ρ]
    (T : Finset α) (own : α → β) (A : ρ → α → ℝ) (obj : α → ℝ) (x : α → ℝ)
    (h1 : ∀ q ∈ T, 0 ≤ x q ∧ x q ≤ 1)
    (h2 : ∀ q ∈ T, ∑ q' ∈ T.filter (fun q' => own q' = own q), x q' = 1) :
    ∃ y, SparseOut T own A obj x y ∧ (frac T y).card ≤ 2 * Fintype.card ρ := by
  induction hN : (frac T x).card using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_cases hb : 2 * Fintype.card ρ < N
    · obtain ⟨y, hy, hss⟩ := sparsify_step T own A obj x h1 h2 (hN ▸ hb)
      obtain ⟨z, hz, hzc⟩ := ih _ (hN ▸ card_lt_card hss) y hy.1
        (fun q hq => by rw [hy.2.2.2.1]; exact h2 q hq) rfl
      refine ⟨z, ⟨hz.1, fun q hq => ?_, fun r => (hz.2.2.1 r).trans (hy.2.2.1 r),
        fun b => (hz.2.2.2.1 b).trans (hy.2.2.2.1 b), hy.2.2.2.2.trans hz.2.2.2.2⟩, hzc⟩
      exact (hz.2.1 q fun h => hq (hss.subset h)).trans (hy.2.1 q hq)
    · exact ⟨x, ⟨h1, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, le_rfl⟩, by omega⟩

end OMA79H1
end

section
/-!
Iterative checkpoint rounding (Section 3.2, Lemmas 3.4 and 3.5, crude constants).

Variables are indexed by pairs `(i, S)` of an agent and a set of goods; the pair `(i, ∅)`
is agent `i`'s slack (being unserved). Each round shaves every fractional non-slack entry by
`ω` into the slack, then applies `sparsify` with one row per checkpoint level. Prefix loads
never increase; the slack grows by at most `ω` times the number of fractional entries.
-/

open Finset

namespace OMA79H1

variable {n m : ℕ}

/-- Prefix count of a set of goods. -/
def cnt (S : Finset (Fin m)) (j : ℕ) : ℕ := (S.filter (fun g => g.val < j)).card

/-- Prefix load. -/
noncomputable def Lw (y : Fin n × Finset (Fin m) → ℝ) (j : ℕ) : ℝ := ∑ q, (cnt q.2 j : ℝ) * y q

/-- Entries in `[0, 1]`, every agent sum `1`. -/
def Valid (y : Fin n × Finset (Fin m) → ℝ) : Prop :=
  (∀ q, 0 ≤ y q ∧ y q ≤ 1) ∧ ∀ i, ∑ S, y (i, S) = 1

/-- Total slack weight. -/
noncomputable def nullw (y : Fin n × Finset (Fin m) → ℝ) : ℝ := ∑ i, y (i, ∅)

/-- The amount shaved off an entry. -/
noncomputable def dec (ω : ℝ) (x : Fin n × Finset (Fin m) → ℝ) (q : Fin n × Finset (Fin m)) : ℝ :=
  if q.2 = ∅ ∨ 1 ≤ x q then 0 else min (x q) ω

/-- Shaving, with the shaved mass moved to the slack entry. -/
noncomputable def shave (ω : ℝ) (x : Fin n × Finset (Fin m) → ℝ) (q : Fin n × Finset (Fin m)) : ℝ :=
  x q - dec ω x q + if q.2 = ∅ then ∑ S, dec ω x (q.1, S) else 0

/-- Prefix count of the fractional entries. -/
noncomputable def Acnt (y : Fin n × Finset (Fin m) → ℝ) (j : ℕ) : ℕ := ∑ q ∈ frac univ y, cnt q.2 j

theorem sum_fst {β : Type*} [Fintype β] (φ : Fin n × β → ℝ) (i : Fin n) :
    ∑ q ∈ univ.filter (fun q : Fin n × β => q.1 = i), φ q = ∑ S, φ (i, S) := by
  rw [sum_filter, Fintype.sum_prod_type,
    sum_eq_single i (fun b _ hb => sum_eq_zero fun S _ => if_neg hb) (by simp)]
  simp

theorem cnt_empty (j : ℕ) : cnt (∅ : Finset (Fin m)) j = 0 := by simp [cnt]

theorem cnt_mono (S : Finset (Fin m)) {p j : ℕ} (h : p ≤ j) : cnt S p ≤ cnt S j :=
  card_le_card fun g hg => by
    simp only [mem_filter] at hg ⊢; exact ⟨hg.1, lt_of_lt_of_le hg.2 h⟩

theorem cnt_le (S : Finset (Fin m)) (j : ℕ) : cnt S j ≤ m :=
  (card_le_univ _).trans (by simp)

section shave

variable {ω : ℝ} {x : Fin n × Finset (Fin m) → ℝ}

theorem dec_bounds (hω : 0 ≤ ω) (hx : Valid x) (q : Fin n × Finset (Fin m)) :
    0 ≤ dec ω x q ∧ dec ω x q ≤ x q ∧ dec ω x q ≤ ω := by
  unfold dec; split_ifs
  · exact ⟨le_rfl, (hx.1 q).1, hω⟩
  · exact ⟨le_min (hx.1 q).1 hω, min_le_left _ _, min_le_right _ _⟩

theorem dec_frac (hω : 0 ≤ ω) (hx : Valid x) (q : Fin n × Finset (Fin m)) (h : dec ω x q ≠ 0) :
    q ∈ frac univ x := by
  unfold dec at h
  split_ifs at h with h1
  · exact absurd rfl h
  · refine mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hx.1 q).1 fun h0 => h ?_,
      lt_of_not_ge fun h' => h1 (Or.inr h')⟩
    rw [← h0]; exact min_eq_left hω

theorem shave_ne {q : Fin n × Finset (Fin m)} (h2 : q.2 ≠ ∅) : shave ω x q = x q - dec ω x q := by
  simp [shave, h2]

theorem shave_frac (hω : 0 ≤ ω) (hx : Valid x) {q : Fin n × Finset (Fin m)} (h2 : q.2 ≠ ∅)
    (hq : q ∈ frac univ (shave ω x)) : dec ω x q = ω ∧ q ∈ frac univ x := by
  have h := (mem_filter.mp hq).2
  rw [shave_ne h2] at h
  have hb := dec_bounds hω hx q
  have hx1 : x q < 1 := by
    by_contra h1; push Not at h1
    have : dec ω x q = 0 := by unfold dec; rw [if_pos (Or.inr h1)]
    linarith [h.2]
  refine ⟨?_, mem_filter.mpr ⟨mem_univ _, by linarith [h.1], hx1⟩⟩
  unfold dec at h ⊢
  rw [if_neg (fun h' => h'.elim h2 fun h'' => absurd h'' (not_le.mpr hx1))] at h ⊢
  rcases le_total (x q) ω with h3 | h3
  · rw [min_eq_left h3] at h; linarith [h.1]
  · exact min_eq_right h3

theorem valid_shave (hω : 0 ≤ ω) (hx : Valid x) : Valid (shave ω x) := by
  have h0 : ∀ q, 0 ≤ shave ω x q := fun q => by
    by_cases h2 : q.2 = ∅
    · have : dec ω x q = 0 := by unfold dec; rw [if_pos (Or.inl h2)]
      simp only [shave, this, if_pos h2]
      linarith [(hx.1 q).1, sum_nonneg fun S (_ : S ∈ univ) => (dec_bounds hω hx (q.1, S)).1]
    · rw [shave_ne h2]; linarith [(dec_bounds hω hx q).2.1]
  have hs : ∀ i, ∑ S, shave ω x (i, S) = 1 := fun i => by
    simp only [shave, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    rw [hx.2 i]; ring
  refine ⟨fun q => ⟨h0 q, ?_⟩, hs⟩
  by_cases h2 : q.2 = ∅
  · have := single_le_sum (f := fun S => shave ω x (q.1, S)) (fun S _ => h0 _) (mem_univ q.2)
    rw [hs q.1] at this; exact this
  · rw [shave_ne h2]; linarith [(dec_bounds hω hx q).1, (hx.1 q).2]

theorem nullw_shave (hω : 0 ≤ ω) (hx : Valid x) :
    nullw (shave ω x) ≤ nullw x + ω * (frac univ x).card := by
  have he : ∀ i, dec ω x (i, ∅) = 0 := fun i => by unfold dec; rw [if_pos (Or.inl rfl)]
  have : nullw (shave ω x) = nullw x + ∑ q, dec ω x q := by
    simp only [nullw, shave, he, if_true, sub_zero, sum_add_distrib, Fintype.sum_prod_type]
  rw [this, ← sum_subset (subset_univ (frac univ x)) fun q _ hq => by
    by_contra h; exact hq (dec_frac hω hx q h)]
  have := sum_le_card_nsmul (frac univ x) (dec ω x) ω fun q _ => (dec_bounds hω hx q).2.2
  rw [nsmul_eq_mul] at this
  linarith

theorem Lw_shave (hω : 0 ≤ ω) (hx : Valid x) (j : ℕ) :
    Lw (shave ω x) j + ω * Acnt (shave ω x) j ≤ Lw x j := by
  have hp : ∀ q, (cnt q.2 j : ℝ) * shave ω x q = cnt q.2 j * x q - cnt q.2 j * dec ω x q := by
    intro q
    by_cases h2 : q.2 = ∅
    · rw [h2, cnt_empty]; ring
    · rw [shave_ne h2]; ring
  have hA : ω * (Acnt (shave ω x) j : ℝ) = ∑ q ∈ frac univ (shave ω x), (cnt q.2 j : ℝ) * dec ω x q := by
    simp only [Acnt, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    by_cases h2 : q.2 = ∅
    · rw [h2, cnt_empty]; ring
    · rw [(shave_frac hω hx h2 hq).1]; ring
  have hle : ∑ q ∈ frac univ (shave ω x), (cnt q.2 j : ℝ) * dec ω x q ≤ ∑ q, (cnt q.2 j : ℝ) * dec ω x q :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (dec_bounds hω hx q).1
  simp only [Lw, hp, sum_sub_distrib] at *
  linarith

theorem Acnt_le (hω : 0 ≤ ω) (hx : Valid x) (j : ℕ) :
    Acnt (shave ω x) j ≤ m * (frac univ x).card := by
  unfold Acnt
  rw [← sum_filter_of_ne (p := fun q : Fin n × Finset (Fin m) => q.2 ≠ ∅) fun q _ h h2 => by
    rw [h2, cnt_empty] at h; exact h rfl]
  calc _ ≤ ∑ q ∈ frac univ x, cnt q.2 j := sum_le_sum_of_subset fun q hq => by
          obtain ⟨hq, h2⟩ := mem_filter.mp hq; exact (shave_frac hω hx h2 hq).2
    _ ≤ (frac univ x).card • m := sum_le_card_nsmul _ _ _ fun q _ => cnt_le q.2 j
    _ = m * (frac univ x).card := by rw [smul_eq_mul, mul_comm]

end shave

theorem obj_eq (u : Fin n × Finset (Fin m) → ℝ) :
    ∑ q : Fin n × Finset (Fin m), (if q.2 = ∅ then (-1 : ℝ) else 0) * u q = -nullw u := by
  rw [Fintype.sum_prod_type, nullw, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]

/-- One round. -/
theorem round1 (x : Fin n × Finset (Fin m) → ℝ) (hx : Valid x) {ω : ℝ} (hω0 : 0 ≤ ω) (K : ℕ)
    (P : Fin K → ℕ) (hP : ∀ j ≤ m, 0 < Acnt (shave ω x) j → ∃ k, P k ≤ j ∧
      (1 - ω) * (Acnt (shave ω x) j : ℝ) ≤ Acnt (shave ω x) (P k)) :
    ∃ y, Valid y ∧ (∀ j ≤ m, Lw y j ≤ Lw x j) ∧ nullw y ≤ nullw x + ω * (frac univ x).card ∧
      (∀ q, q.2 ≠ ∅ → x q = 0 → y q = 0) ∧ (frac univ y).card ≤ 2 * K := by
  classical
  set z := shave ω x with hz
  have hzv : Valid z := valid_shave hω0 hx
  obtain ⟨y, ⟨hy01, hyout, hyrow, hyag, hyobj⟩, hyc⟩ := sparsify (univ : Finset (Fin n × Finset (Fin m)))
    Prod.fst (fun k q => (cnt q.2 (P k) : ℝ)) (fun q => if q.2 = ∅ then -1 else 0) z
    (fun q _ => hzv.1 q) (fun q _ => by rw [sum_fst]; exact hzv.2 q.1)
  rw [Fintype.card_fin] at hyc
  refine ⟨y, ⟨fun q => hy01 q (mem_univ q), fun i => ?_⟩, fun j hj => ?_, ?_, fun q hq2 hq0 => ?_, hyc⟩
  · have := hyag i; rw [sum_fst, sum_fst] at this; rw [this]; exact hzv.2 i
  · have hdiff : ∀ j, Lw y j - Lw z j = ∑ q ∈ frac univ z, (cnt q.2 j : ℝ) * (y q - z q) := fun j => by
      rw [Lw, Lw, ← sum_sub_distrib,
        ← sum_subset (subset_univ (frac univ z)) (fun q _ hq => by rw [hyout q hq]; ring)]
      exact sum_congr rfl fun q _ => by ring
    have hsh := Lw_shave hω0 hx j
    rw [← hz] at hsh
    have hAc : 0 ≤ (Acnt z j : ℝ) := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos (Acnt z j) with h0 | h0
    · have hc : ∀ q ∈ frac univ z, cnt q.2 j = 0 := fun q hq => (sum_eq_zero_iff.mp h0) q hq
      have := hdiff j
      rw [sum_eq_zero fun q hq => by rw [hc q hq]; simp] at this
      nlinarith
    · obtain ⟨k, hkj, hk⟩ := hP j hj h0
      have hLk : Lw y (P k) = Lw z (P k) := hyrow k
      have hd0 : ∑ q ∈ frac univ z, (cnt q.2 (P k) : ℝ) * (y q - z q) = 0 := by
        rw [← hdiff, hLk, sub_self]
      have hle : ∑ q ∈ frac univ z, (cnt q.2 j : ℝ) * (y q - z q) ≤
          ∑ q ∈ frac univ z, ((cnt q.2 j : ℝ) - cnt q.2 (P k)) := by
        rw [← sub_zero (∑ q ∈ frac univ z, (cnt q.2 j : ℝ) * (y q - z q)), ← hd0, ← sum_sub_distrib]
        refine sum_le_sum fun q _ => ?_
        have h1 : (cnt q.2 (P k) : ℝ) ≤ cnt q.2 j := by exact_mod_cast cnt_mono q.2 hkj
        have h2 : y q - z q ≤ 1 := by linarith [(hy01 q (mem_univ q)).2, (hzv.1 q).1]
        have h3 : 0 ≤ y q - z q ∨ y q - z q < 0 := le_or_gt _ _
        rcases h3 with h3 | h3 <;> nlinarith
      have hA' : ∑ q ∈ frac univ z, ((cnt q.2 j : ℝ) - cnt q.2 (P k)) =
          (Acnt z j : ℝ) - Acnt z (P k) := by simp [Acnt, sum_sub_distrib]
      linarith [hdiff j]
  · have := obj_eq (m := m) y
    have := obj_eq (m := m) z
    have := nullw_shave hω0 hx
    rw [← hz] at this
    linarith
  · have hzq : z q = 0 := by
      rw [hz, shave_ne hq2, hq0]
      unfold dec; rw [hq0]; split_ifs
      · simp
      · simp [min_eq_left hω0]
    rw [hyout q (fun h => by
      have := (mem_filter.mp h).2; rw [hzq] at this; exact lt_irrefl _ this.1)]
    exact hzq

/-- Checkpoint levels. -/
theorem levels (A : ℕ → ℕ) {ω : ℝ} (hω1 : ω ≤ 1) (M K : ℕ) (hM : ∀ j, A j ≤ M)
    (hK : (1 - ω) ^ K * (M : ℝ) < 1) :
    ∃ P : Fin K → ℕ, ∀ j, 0 < A j → ∃ k, P k ≤ j ∧ (1 - ω) * (A j : ℝ) ≤ A (P k) := by
  classical
  refine ⟨fun k => if h : ∃ j, 1 ≤ (1 - ω) ^ (k : ℕ) * (A j : ℝ) then Nat.find h else 0,
    fun j hj => ?_⟩
  have hω' : 0 ≤ 1 - ω := by linarith
  set k := Nat.findGreatest (fun k => 1 ≤ (1 - ω) ^ k * (A j : ℝ)) K
  have hk : 1 ≤ (1 - ω) ^ k * (A j : ℝ) :=
    Nat.findGreatest_spec (P := fun k => 1 ≤ (1 - ω) ^ k * (A j : ℝ)) (Nat.zero_le K)
      (show 1 ≤ (1 - ω) ^ 0 * (A j : ℝ) by rw [pow_zero, one_mul]; exact_mod_cast hj)
  have hkK : k < K := by
    rcases (Nat.findGreatest_le (P := fun k => 1 ≤ (1 - ω) ^ k * (A j : ℝ)) K).lt_or_eq with h | h
    · exact h
    · exfalso
      have hkK' : k = K := h
      rw [hkK'] at hk
      have : (1 - ω) ^ K * (A j : ℝ) ≤ (1 - ω) ^ K * M :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hM j) (pow_nonneg hω' _)
      linarith
  have hk1 : ¬ 1 ≤ (1 - ω) ^ (k + 1) * (A j : ℝ) :=
    Nat.findGreatest_is_greatest (P := fun k => 1 ≤ (1 - ω) ^ k * (A j : ℝ)) (Nat.lt_succ_self k) hkK
  have hex : ∃ j', 1 ≤ (1 - ω) ^ k * (A j' : ℝ) := ⟨j, hk⟩
  refine ⟨⟨k, hkK⟩, ?_, ?_⟩
  · simp only [dif_pos hex]; exact Nat.find_min' hex hk
  · simp only [dif_pos hex]
    have hs := Nat.find_spec hex
    push Not at hk1
    rw [pow_succ, mul_assoc] at hk1
    have := lt_of_lt_of_le hk1 hs
    exact (lt_of_mul_lt_mul_left this (pow_nonneg hω' _)).le

/-- Iterated rounding, `s` halvings (by four) of the fractional support. -/
theorem round_iter (τ F0 : ℕ) (hτ1 : 1 ≤ τ) (hτ : m * F0 < 2 ^ τ) : ∀ s : ℕ,
    ∀ x : Fin n × Finset (Fin m) → ℝ, Valid x → (frac univ x).card ≤ F0 →
      (frac univ x).card < 4 ^ s → ∃ y, Valid y ∧ frac univ y = ∅ ∧ (∀ j ≤ m, Lw y j ≤ Lw x j) ∧
        (∀ q, q.2 ≠ ∅ → x q = 0 → y q = 0) ∧ nullw y ≤ nullw x + 16 * τ * (s + 1) := by
  intro s
  induction s with
  | zero =>
    intro x hx _ h1
    refine ⟨x, hx, card_eq_zero.mp (by simpa using h1), fun _ _ => le_rfl, fun _ _ h => h, ?_⟩
    have : (0 : ℝ) ≤ 16 * τ := by positivity
    push_cast; linarith
  | succ s ih =>
    intro x hx hF hs
    by_cases hsmall : (frac univ x).card < 16 * τ
    · obtain ⟨y, hy, hyL, hyn, hys, hyc⟩ := round1 x hx (ω := 1) zero_le_one 0 Fin.elim0
        (fun j _ hj => by
          exfalso
          refine (Nat.pos_iff_ne_zero.mp hj) (sum_eq_zero fun q hq => ?_)
          by_cases h2 : q.2 = ∅
          · rw [h2, cnt_empty]
          · obtain ⟨hd, hqx⟩ := shave_frac zero_le_one hx h2 hq
            have h := (mem_filter.mp hq).2
            rw [shave_ne h2, hd] at h
            linarith [(hx.1 q).2, h.1])
      refine ⟨y, hy, card_eq_zero.mp (by omega), hyL, hys, ?_⟩
      have h1 : ((frac univ x).card : ℝ) ≤ 16 * τ := by exact_mod_cast hsmall.le
      have h2 : (16 * τ : ℝ) ≤ 16 * τ * ((s + 1 : ℕ) + 1) := by
        have : (0 : ℝ) ≤ 16 * τ := by positivity
        nlinarith
      push_cast at h2 ⊢
      linarith
    · push Not at hsmall
      set f := (frac univ x).card with hf
      set r := f / (8 * τ)
      have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      set ω : ℝ := 1 / r with hωdef
      have hω0 : 0 ≤ ω := by positivity
      have hω1 : ω ≤ 1 := by rw [hωdef, div_le_one hrpos]; exact_mod_cast (by omega : 1 ≤ r)
      have hb : (1 - ω) ^ r ≤ 1 / 2 := by
        have h1 : 1 + (r : ℝ) * ω ≤ (1 + ω) ^ r := one_add_mul_le_pow (by linarith) r
        have h2 : (r : ℝ) * ω = 1 := by rw [hωdef]; field_simp
        have h3 : ((1 - ω) * (1 + ω)) ^ r ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
        rw [mul_pow] at h3
        have h4 : 0 ≤ (1 - ω) ^ r := pow_nonneg (by linarith) _
        nlinarith
      have hK : (1 - ω) ^ (r * τ) * ((m * f : ℕ) : ℝ) < 1 := by
        have h5 : ((1 : ℝ) / 2) ^ τ * 2 ^ τ = 1 := by rw [← mul_pow]; norm_num
        have hM : ((m * f : ℕ) : ℝ) < 2 ^ τ := by
          exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left m hF) hτ
        have h6 : (1 - ω) ^ (r * τ) ≤ (1 / 2) ^ τ := by
          rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hb τ
        have h7 : (0 : ℝ) < (1 / 2) ^ τ := by positivity
        calc (1 - ω) ^ (r * τ) * ((m * f : ℕ) : ℝ) ≤ (1 / 2) ^ τ * ((m * f : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg _)
          _ < (1 / 2) ^ τ * 2 ^ τ := mul_lt_mul_of_pos_left hM h7
          _ = 1 := h5
      obtain ⟨P, hP⟩ := levels (Acnt (shave ω x)) hω1 (m * f) (r * τ) (Acnt_le hω0 hx) hK
      obtain ⟨y, hy, hyL, hyn, hys, hyc⟩ := round1 x hx hω0 (r * τ) P (fun j _ hj => hP j hj)
      have h8 : r * (8 * τ) ≤ f := Nat.div_mul_le_self f (8 * τ)
      have h4 : f < 4 ^ s * 4 := by rw [← pow_succ]; exact hs
      obtain ⟨z, hz, hzi, hzL, hzs, hzn⟩ := ih y hy (by nlinarith) (by nlinarith)
      refine ⟨z, hz, hzi, fun j hj => (hzL j hj).trans (hyL j hj),
        fun q h2 h0 => hzs q h2 (hys q h2 h0), ?_⟩
      have h9 : f < 8 * τ * (r + 1) := Nat.lt_mul_div_succ f (by omega)
      have h10 : (f : ℝ) ≤ 16 * τ * r := by exact_mod_cast (by nlinarith : f ≤ 16 * τ * r)
      have h11 : ω * f ≤ 16 * τ := by
        rw [hωdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ hrpos]; linarith
      push_cast at hzn ⊢
      linarith

/-- Rounding a fractional selection: all but `Rn n` agents get one of their sets, and every
prefix count is at most the fractional prefix load. -/
theorem round_sel (hn : 0 < n) (hm : m ≤ 400 * n) (C : Fin n → Finset (Finset (Fin m)))
    (hC : ∀ i, ∅ ∉ C i) (x : Fin n × Finset (Fin m) → ℝ) (hx0 : ∀ q, 0 ≤ x q)
    (hx1 : ∀ i, ∑ S ∈ C i, x (i, S) = 1) :
    ∃ D : Finset (Fin n), (D.card : ℝ) ≤ Rn n ∧ ∃ Sel : Fin n → Finset (Fin m),
      (∀ i ∉ D, Sel i ∈ C i) ∧ ∀ j ≤ m, ∑ i ∈ Dᶜ, (cnt (Sel i) j : ℝ) ≤ load C x j := by
  classical
  set x0 : Fin n × Finset (Fin m) → ℝ := fun q => if q.2 ∈ C q.1 then x q else 0 with hx0def
  have hv0 : Valid x0 := by
    refine ⟨fun q => ?_, fun i => ?_⟩
    · simp only [x0]; split_ifs with h
      · exact ⟨hx0 q, hx1 q.1 ▸ single_le_sum (f := fun S => x (q.1, S)) (fun S _ => hx0 _) h⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · simp only [x0]; rw [sum_ite_mem, univ_inter, hx1 i]
  have hn0 : nullw x0 = 0 := sum_eq_zero fun i _ => by simp [x0, hC i]
  have hL0 : ∀ j, Lw x0 j = load C x j := fun j => by
    rw [Lw, Fintype.sum_prod_type]; unfold load
    refine sum_congr rfl fun i _ => ?_
    simp only [x0, mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter]
    exact sum_congr rfl fun S _ => mul_comm _ _
  -- the first round keeps every prefix load (all positions are checkpoints)
  obtain ⟨y1, hy1, hy1L, hy1n, hy1s, hy1c⟩ := round1 x0 hv0 (ω := 0) le_rfl (m + 1)
    (fun k => k.val) (fun j hj _ => ⟨⟨j, by omega⟩, le_rfl, by simp⟩)
  set L := Nat.log 2 (2 ^ 27 * n ^ 4)
  set τ := Nat.log 2 (m * (2 * (m + 1))) + 1
  set s := Nat.log 2 (2 * (m + 1)) + 1
  have hτ : m * (2 * (m + 1)) < 2 ^ τ := Nat.lt_pow_succ_log_self (by norm_num) _
  have hs : 2 * (m + 1) < 2 ^ s := Nat.lt_pow_succ_log_self (by norm_num) _
  have hs4 : 2 ^ s ≤ 4 ^ s := Nat.pow_le_pow_left (by norm_num) s
  obtain ⟨y, hy, hyi, hyL, hys, hyn⟩ := round_iter τ (2 * (m + 1)) (by omega) hτ s y1 hy1
    (by omega) (by omega)
  have hbig1 : m * (2 * (m + 1)) ≤ 2 ^ 27 * n ^ 4 := by
    have h1 : m * (2 * (m + 1)) ≤ 400 * n * (2 * (400 * n + 1)) := Nat.mul_le_mul hm (by omega)
    have h2 : n ≤ n ^ 2 := by nlinarith
    have h3 : n ^ 2 ≤ n ^ 4 := by nlinarith
    nlinarith
  have hbig2 : 2 * (m + 1) ≤ 2 ^ 27 * n ^ 4 := by
    have h2 : n ≤ n ^ 4 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 4 := Nat.pow_le_pow_right hn (by norm_num)
    omega
  have hτL : τ ≤ L + 1 := by have := Nat.log_mono_right (b := 2) hbig1; omega
  have hsL : s ≤ L + 1 := by have := Nat.log_mono_right (b := 2) hbig2; omega
  have hR : 16 * τ * (s + 1) ≤ Rn n := by
    unfold Rn
    have := Nat.mul_le_mul hτL (Nat.add_le_add_right hsL 1)
    nlinarith
  have hyn' : nullw y ≤ Rn n := by
    have : ((16 * τ * (s + 1) : ℕ) : ℝ) ≤ Rn n := by exact_mod_cast hR
    push_cast at this
    rw [hn0, zero_mul, add_zero] at hy1n
    linarith
  -- read off the selection
  have h01 : ∀ q, y q = 0 ∨ y q = 1 := fun q => by
    by_contra h; push Not at h
    have hq : q ∈ frac univ y := mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_ne (hy.1 q).1 (Ne.symm h.1), lt_of_le_of_ne (hy.1 q).2 h.2⟩
    rw [hyi] at hq; exact Finset.notMem_empty q hq
  have hex : ∀ i, ∃ S, y (i, S) = 1 := fun i => by
    by_contra h; push Not at h
    have : ∑ S, y (i, S) = 0 := sum_eq_zero fun S _ => (h01 (i, S)).resolve_right (h S)
    rw [hy.2 i] at this; exact one_ne_zero this
  choose Sel hSel using hex
  refine ⟨univ.filter (fun i => Sel i = ∅), ?_, Sel, fun i hi => ?_, fun j hj => ?_⟩
  · have : ((univ.filter (fun i => Sel i = ∅)).card : ℝ) ≤ nullw y := by
      rw [card_eq_sum_ones, Nat.cast_sum, nullw]
      refine (sum_le_sum fun i hi => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hy.1 _).1)
      have h := hSel i; rw [(mem_filter.mp hi).2] at h; rw [h, Nat.cast_one]
    linarith
  · have hne : Sel i ≠ ∅ := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    by_contra hS
    have := hys (i, Sel i) hne (hy1s (i, Sel i) hne (show (if (i, Sel i).2 ∈ C (i, Sel i).1 then x (i, Sel i) else 0) = 0 from if_neg hS))
    rw [hSel] at this; exact one_ne_zero this
  · rw [← hL0]
    refine le_trans ?_ ((hyL j hj).trans (hy1L j hj))
    rw [Lw, Fintype.sum_prod_type]
    calc ∑ i ∈ (univ.filter (fun i => Sel i = ∅))ᶜ, (cnt (Sel i) j : ℝ)
        = ∑ i ∈ (univ.filter (fun i => Sel i = ∅))ᶜ, (cnt (Sel i) j : ℝ) * y (i, Sel i) :=
          sum_congr rfl fun i _ => by rw [hSel, mul_one]
      _ ≤ ∑ i, (cnt (Sel i) j : ℝ) * y (i, Sel i) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (hy.1 _).1
      _ ≤ ∑ i, ∑ S, (cnt S j : ℝ) * y (i, S) := sum_le_sum fun i _ =>
          single_le_sum (f := fun S => (cnt S j : ℝ) * y (i, S))
            (fun S _ => mul_nonneg (Nat.cast_nonneg _) (hy.1 _).1) (mem_univ (Sel i))

end OMA79H1
end

section
/-!
Large slack (Section 3.2: Algorithm 3.1, Lemma 3.6). Round the fractional selection
(`round_sel`); every selected agent requests the goods of its set at their own positions,
every unserved agent requests one good before each multiple of `d = ⌈n/2⌉`; `prefix_hall`
meets all requests, and summation by parts (`abel_fin`) gives the values.
-/

open Finset

namespace OMA79H1

variable {n m : ℕ}

/-- A piece of small goods is worth at most `1/5`. -/
theorem piece_small {w : Fin n → Fin m → ℝ} {P : Fin n → Fin m → Fin n} (h : NIDO n m w P)
    (i k : Fin n) (t : ℕ) : ∑ g ∈ piece w P i k t, w i g ≤ 1 / 5 := by
  classical
  rcases (piece w P i k t).eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty]; norm_num
  set pc := piece w P i k t with hpc
  have h1 := (mem_filter.mp (pc.max'_mem hne)).2
  have h0 := (mem_filter.mp (pc.min'_mem hne)).2
  have key : fstart w P i k (pc.min' hne) + ∑ g ∈ pc.erase (pc.max' hne), w i g ≤
      fstart w P i k (pc.max' hne) := by
    unfold fstart
    rw [← sum_union]
    · refine sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun g _ _ => h.1 i g
      rcases mem_union.mp hg with hg | hg
      · obtain ⟨-, a, b, c⟩ := mem_filter.mp hg
        exact mem_filter.mpr ⟨mem_univ _, a, b, lt_of_lt_of_le c (pc.min'_le _ (pc.max'_mem hne))⟩
      · obtain ⟨hne', hg'⟩ := mem_erase.mp hg
        obtain ⟨-, a, b, -⟩ := mem_filter.mp hg'
        exact mem_filter.mpr ⟨mem_univ _, a, b, lt_of_le_of_ne (pc.le_max' _ hg') hne'⟩
    · rw [disjoint_left]
      intro g hg hg'
      exact absurd (pc.min'_le _ (mem_erase.mp hg').2) (not_le.mpr (mem_filter.mp hg).2.2.2)
  rw [← add_sum_erase _ _ (pc.max'_mem hne)]
  linarith [h1.2.1, h1.2.2.2, h0.2.2.1]

/-- Every candidate is worth at least `4/5`. -/
theorem cand_value {w : Fin n → Fin m → ℝ} {P : Fin n → Fin m → Fin n} (h : NIDO n m w P)
    (i : Fin n) {S : Finset (Fin m)} (hS : S ∈ cand w P i) : 4 / 5 ≤ ∑ g ∈ S, w i g := by
  classical
  unfold cand at hS
  rcases mem_union.mp hS with hS | hS
  · rcases mem_union.mp hS with hS | hS
    · obtain ⟨k, -, rfl⟩ := mem_image.mp hS
      have := h.2.2 i k; unfold bundle at this; unfold mmsB; linarith
    · obtain ⟨⟨k, t⟩, -, rfl⟩ := mem_image.mp hS
      have hsub : piece w P i k t ⊆ mmsB P i k := fun g hg =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2.1⟩
      rw [sum_sdiff_eq_sub hsub]
      have := h.2.2 i k; unfold bundle at this
      have := piece_small h i k t
      unfold mmsB; linarith
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp hS
    linarith [(mem_filter.mp hq).2]

/-- Value of an unserved agent: one good before each multiple of `d`. -/
theorem dropped_value {wi : Fin m → ℝ} (hw : Antitone wi) (hw0 : ∀ g, 0 ≤ wi g)
    (hw1 : ∀ g, wi g ≤ 1) (htot : ∑ g, wi g = n) (X : Finset (Fin m)) {d : ℕ} (hd : 1 ≤ d)
    (h2d : 2 * d ≤ n + 1) (hX : ∀ k ≤ m, k / d ≤ (X.filter (fun g => g.val < k)).card) :
    1 ≤ ∑ g ∈ X, wi g := by
  set c : ℕ → ℝ := fun j => if d - 1 ≤ j then 1 / d else 0 with hc
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hab := abel_fin hw hw0 X c (fun k hk => by
    have hcs : ∑ j ∈ range k, c j = ((range k).filter (fun j => d - 1 ≤ j)).card * (1 / d) := by
      rw [hc, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have h1 : ((range k).filter (fun j => d - 1 ≤ j)).card ≤ d * (k / d) := by
      have hs : (range k).filter (fun j => d - 1 ≤ j) ⊆ Ico (d - 1) k := fun j hj => by
        simp only [mem_filter, mem_range] at hj; exact mem_Ico.mpr ⟨hj.2, hj.1⟩
      have := card_le_card hs
      rw [Nat.card_Ico] at this
      have h2 := Nat.lt_mul_div_succ k hd
      rw [mul_add, mul_one] at h2
      omega
    rw [hcs]
    have h3 : (((range k).filter (fun j => d - 1 ≤ j)).card : ℝ) ≤ d * ((k / d : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h4 : ((k / d : ℕ) : ℝ) ≤ (X.filter (fun g => g.val < k)).card := by exact_mod_cast hX k hk
    rw [mul_one_div, div_le_iff₀ hdr]; nlinarith)
  have e : ∀ k, ext wi k * c k = (1 / d) * ext wi k - (if k < d - 1 then (1 / d) * ext wi k else 0) := by
    intro k; rw [hc]; dsimp only; split_ifs <;> first | omega | ring
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, ← mul_sum, ← sum_filter] at hab
  have htot' : ∑ k ∈ range m, ext wi k = n := by
    rw [sum_range_ext]; simp only [ext_val]; exact htot
  have hle1 : ∀ k, ext wi k ≤ 1 := fun k => by unfold ext; split_ifs; exacts [hw1 _, zero_le_one]
  have hsmall : ∑ k ∈ (range m).filter (fun k => k < d - 1), (1 / d) * ext wi k ≤ (1 / d) * (d - 1) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ k ∈ (range m).filter (fun k => k < d - 1), ext wi k
        ≤ ∑ k ∈ (range m).filter (fun k => k < d - 1), (1 : ℝ) := sum_le_sum fun k _ => hle1 k
      _ = ((range m).filter (fun k => k < d - 1)).card := by simp
      _ ≤ ((range (d - 1)).card : ℝ) := by
          exact_mod_cast card_le_card (fun k hk => mem_range.mpr (mem_filter.mp hk).2)
      _ = d - 1 := by rw [card_range, Nat.cast_sub hd]; simp
  rw [htot'] at hab
  have h2d' : (2 * d : ℝ) ≤ n + 1 := by exact_mod_cast h2d
  have : (1 : ℝ) ≤ 1 / d * n - 1 / d * (d - 1) := by
    rw [← mul_sub, one_div, le_inv_mul_iff₀ hdr]; linarith
  linarith

theorem large_slack {n m : ℕ} (hn : 0 < n) (hm : m ≤ 400 * n) {w : Fin n → Fin m → ℝ}
    {P : Fin n → Fin m → Fin n} (h : NIDO n m w P) (x : Fin n × Finset (Fin m) → ℝ)
    (hx0 : ∀ q, 0 ≤ x q) (hx1 : ∀ i, ∑ S ∈ cand w P i, x (i, S) = 1)
    (hl : ∀ j, j ≤ m → load (cand w P) x j ≤ (1 - 2 * (Rn n : ℝ) / n) * j) :
    ∃ a : Fin m → Fin n, ∀ i, 4/5 ≤ bundle (w i) a i := by
  classical
  have hC : ∀ i, ∅ ∉ cand w P i := fun i he => by
    have := cand_value h i he; rw [sum_empty] at this; norm_num at this
  obtain ⟨D, hD, Sel, hSel, hload⟩ := round_sel hn hm (cand w P) hC x hx0 hx1
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; have := h.2.2 ⟨0, hn⟩ ⟨0, hn⟩; simp [bundle] at this
    · exact h0
  set d := (n + 1) / 2 with hddef
  have hd : 1 ≤ d := by omega
  have h2d : 2 * d ≤ n + 1 := by omega
  have hnd : n ≤ 2 * d := by omega
  set Rq : Fin n → Finset ℕ := fun i =>
    if i ∈ D then (Ioc 0 m).filter (fun p => d ∣ p) else (Sel i).image (fun g => g.val + 1) with hRq
  set Q := (univ : Finset (Fin n)).sigma Rq with hQ
  have hRm : ∀ q ∈ Q, q.2 ≤ m := fun q hq => by
    have hq2 := (mem_sigma.mp hq).2
    simp only [Rq] at hq2
    split_ifs at hq2
    · exact (mem_Ioc.mp (mem_filter.mp hq2).1).2
    · obtain ⟨g, -, hg⟩ := mem_image.mp hq2; rw [← hg]; exact g.2
  have hcntD : ∀ i ∈ D, ∀ b ≤ m, ((Rq i).filter (fun p => p ≤ b)).card = b / d := by
    intro i hi b hb
    simp only [Rq, if_pos hi]
    rw [← Nat.Ioc_filter_dvd_card_eq_div b d]
    congr 1
    ext p; simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h4⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  have hcntS : ∀ i, i ∉ D → ∀ b, ((Rq i).filter (fun p => p ≤ b)).card = cnt (Sel i) b := by
    intro i hi b
    simp only [Rq, if_neg hi]
    rw [filter_image, card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]
    rfl
  obtain ⟨f, hfi, hf⟩ := prefix_hall Q (fun q => q.2) univ (fun b => by
    set b' := min b m
    have e1 : Q.filter (fun q => q.2 ≤ b) = Q.filter (fun q => q.2 ≤ b') :=
      filter_congr fun q hq => by have := hRm q hq; constructor <;> intro <;> omega
    rw [e1, Fin.card_filter_val_lt, min_comm]
    have hb' : b' ≤ m := min_le_right _ _
    have e4 : (Q.filter (fun q => q.2 ≤ b')).card = ∑ i, ((Rq i).filter (fun p => p ≤ b')).card := by
      rw [card_filter, sum_sigma]; exact sum_congr rfl fun i _ => (card_filter _ _).symm
    rw [e4, ← sum_add_sum_compl D, sum_congr rfl fun i hi => hcntD i hi b' hb',
      sum_congr rfl fun i hi => hcntS i (mem_compl.mp hi) b', sum_const, smul_eq_mul]
    have hq : n * (b' / d) ≤ 2 * b' :=
      calc n * (b' / d) ≤ 2 * d * (b' / d) := Nat.mul_le_mul_right _ hnd
        _ = 2 * (d * (b' / d)) := by ring
        _ ≤ 2 * b' := Nat.mul_le_mul_left 2 (Nat.mul_div_le b' d)
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hq' : (n : ℝ) * ((b' / d : ℕ) : ℝ) ≤ 2 * b' := by exact_mod_cast hq
    have hu : (0 : ℝ) ≤ ((b' / d : ℕ) : ℝ) := Nat.cast_nonneg _
    have hR0 : (0 : ℝ) ≤ Rn n := Nat.cast_nonneg _
    have key : (D.card : ℝ) * ((b' / d : ℕ) : ℝ) ≤ 2 * Rn n * b' / n := by
      rw [le_div_iff₀ hnr]; nlinarith
    have hl' := (hload b' hb').trans (hl b' hb')
    have e5 : (1 - 2 * (Rn n : ℝ) / n) * b' = b' - 2 * Rn n * b' / n := by ring
    have : ((D.card * (b' / d) + ∑ i ∈ Dᶜ, cnt (Sel i) b' : ℕ) : ℝ) ≤ b' := by
      push_cast; linarith
    exact_mod_cast this)
  set F : (Σ _ : Fin n, ℕ) → Fin m := fun q => if hq : q ∈ Q then f ⟨q, hq⟩ else ⟨0, hm0⟩ with hF
  have hFQ : ∀ q (hq : q ∈ Q), F q = f ⟨q, hq⟩ := fun q hq => dif_pos hq
  have hFinj : Set.InjOn F Q := fun q hq q' hq' he => by
    rw [hFQ q hq, hFQ q' hq'] at he; exact congrArg Subtype.val (hfi he)
  have hFlt : ∀ q ∈ Q, (F q).val < q.2 := fun q hq => by rw [hFQ q hq]; exact (hf _).2
  set a : Fin m → Fin n := fun g =>
    if hg : ∃ q ∈ Q, F q = g then (Classical.choose hg).1 else ⟨0, hn⟩ with ha_def
  have ha : ∀ q ∈ Q, a (F q) = q.1 := fun q hq => by
    have hg : ∃ q' ∈ Q, F q' = F q := ⟨q, hq, rfl⟩
    simp only [a, dif_pos hg]
    have := Classical.choose_spec hg
    rw [hFinj (mem_coe.mpr this.1) (mem_coe.mpr hq) this.2]
  refine ⟨a, fun i => ?_⟩
  have hX : ∀ k, ((Rq i).filter (fun p => p ≤ k)).card ≤
      ((univ.filter (fun g => a g = i)).filter (fun g => g.val < k)).card := fun k => by
    refine card_le_card_of_injOn (fun p => F ⟨i, p⟩) (fun p hp => ?_) (fun p hp p' hp' he => ?_)
    · obtain ⟨hpR, hpk⟩ := mem_filter.mp (mem_coe.mp hp)
      have hq : (⟨i, p⟩ : Σ _ : Fin n, ℕ) ∈ Q := mem_sigma.mpr ⟨mem_univ _, hpR⟩
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha _ hq⟩,
        lt_of_lt_of_le (hFlt _ hq) hpk⟩)
    · have := hFinj (mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hp)).1⟩))
        (mem_coe.mpr (mem_sigma.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp hp')).1⟩)) he
      exact congrArg Sigma.snd this
  have hw1 : ∀ g, w i g ≤ 1 := fun g => by
    have := single_le_sum (f := w i) (fun g _ => h.1 i g)
      (mem_filter.mpr ⟨mem_univ g, rfl⟩ : g ∈ univ.filter (fun g' => P i g' = P i g))
    have h1 := h.2.2 i (P i g); unfold bundle at h1; linarith
  by_cases hiD : i ∈ D
  · have htot : ∑ g, w i g = n := by
      rw [← sum_fiberwise univ (P i) (w i)]
      have := fun k => h.2.2 i k
      unfold bundle at this
      simp [this]
    have := dropped_value (h.2.1 i) (h.1 i) hw1 htot (univ.filter (fun g => a g = i)) hd h2d
      (fun k hk => by rw [← hcntD i hiD k hk]; exact hX k)
    unfold bundle; linarith
  · have hab := abel_fin (h.2.1 i) (h.1 i) (univ.filter (fun g => a g = i)) (ind (Sel i)) (fun k hk => by
      rw [sum_ind_count _ hk]
      have := hX k
      rw [hcntS i hiD k] at this
      unfold cnt at this
      exact_mod_cast this)
    rw [← sum_ind] at hab
    have := cand_value h i (hSel i hiD)
    unfold bundle; linarith

end OMA79H1
end

section
/-!
Small slack, the price structure (Section 3.3, Lemma 3.7 with sigma = 1/10).

`sm w i`: the goods small to `i` (worth at most 1/10); `bc w i`: the number of big goods,
which form a prefix. `price_small`: the small goods of `i` cost at most `11 n (1 - ζ i)`.
`tail_bound`: an agent with `ζ j >= 1/2` values every suffix at most `4 p + 1`.
`disagreement`: the sum defining `n^2 V` is at most `n^2 (1 + 46 Δ)`.
-/

open Finset

namespace OMA79H1

variable {n m : ℕ}

/-- Goods small to agent `i`. -/
noncomputable def sm (w : Fin n → Fin m → ℝ) (i : Fin n) : Finset (Fin m) :=
  univ.filter (fun g => w i g ≤ 1 / 10)

/-- Number of goods big to agent `i`. -/
noncomputable def bc (w : Fin n → Fin m → ℝ) (i : Fin n) : ℕ :=
  (univ.filter (fun g => 1 / 10 < w i g)).card

/-- Goods of the suffix starting at position `a`. -/
def tl (m a : ℕ) : Finset (Fin m) := univ.filter (fun g => a ≤ g.val)

section

variable {w : Fin n → Fin m → ℝ} {P : Fin n → Fin m → Fin n}

theorem good_le_one (h : NIDO n m w P) (i : Fin n) (g : Fin m) : w i g ≤ 1 := by
  have := single_le_sum (f := w i) (fun g _ => h.1 i g)
    (mem_filter.mpr ⟨mem_univ g, rfl⟩ : g ∈ univ.filter (fun g' => P i g' = P i g))
  have h1 := h.2.2 i (P i g); unfold bundle at h1; linarith

theorem total_eq (h : NIDO n m w P) (i : Fin n) (f : Fin m → ℝ) :
    ∑ k, ∑ g ∈ mmsB P i k, f g = ∑ g, f g := sum_fiberwise univ (P i) f

theorem total_w (h : NIDO n m w P) (i : Fin n) : ∑ g, w i g = n := by
  rw [← total_eq h i]
  have := fun k => h.2.2 i k
  unfold bundle at this
  simp [mmsB, this]

theorem big_iff (h : NIDO n m w P) (i : Fin n) (g : Fin m) : 1 / 10 < w i g ↔ g.val < bc w i := by
  constructor
  · intro hg
    have hs : Iic g ⊆ univ.filter (fun g' => 1 / 10 < w i g') := fun g' hg' =>
      mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le hg (h.2.1 i (mem_Iic.mp hg'))⟩
    have := card_le_card hs
    rw [Fin.card_Iic] at this
    unfold bc; omega
  · intro hg
    by_contra hng
    push Not at hng
    have hs : univ.filter (fun g' => 1 / 10 < w i g') ⊆ Iio g := fun g' hg' => by
      refine mem_Iio.mpr (lt_of_not_ge fun hle => ?_)
      have := (mem_filter.mp hg').2
      linarith [h.2.1 i hle]
    have := card_le_card hs
    rw [Fin.card_Iio] at this
    unfold bc at hg; omega

theorem sm_eq (h : NIDO n m w P) (i : Fin n) : sm w i = tl m (bc w i) := by
  ext g
  simp only [sm, tl, mem_filter, mem_univ, true_and]
  rw [← not_lt, big_iff h i g, not_lt]

theorem zeta_le_one (h : NIDO n m w P) {p : Fin m → ℝ} (hps : ∑ g, p g = n) {ζ : Fin n → ℝ}
    (hζ : ∀ i S, S ∈ cand w P i → ζ i ≤ ∑ g ∈ S, p g) (hn : 0 < n) (i : Fin n) : ζ i ≤ 1 := by
  have hmem : ∀ k, mmsB P i k ∈ cand w P i := fun k => by
    unfold cand; exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
  have := sum_le_sum fun k (_ : k ∈ univ) => hζ i _ (hmem k)
  rw [total_eq h i, hps, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- Lemma 3.7, first part. -/
theorem price_small (h : NIDO n m w P) {p : Fin m → ℝ} (hp0 : ∀ g, 0 ≤ p g)
    (hps : ∑ g, p g = n) {ζ : Fin n → ℝ} (hζ : ∀ i S, S ∈ cand w P i → ζ i ≤ ∑ g ∈ S, p g)
    (i : Fin n) : ∑ g ∈ sm w i, p g ≤ 11 * n * (1 - ζ i) := by
  classical
  have hB : ∀ k, ∑ g ∈ (sm w i).filter (fun g => P i g = k), p g ≤
      11 * (∑ g ∈ mmsB P i k, p g - ζ i) := by
    intro k
    set X := (sm w i).filter (fun g => P i g = k)
    set τ : Fin m → ℕ := fun g => ⌊10 * fstart w P i k g⌋₊
    have hf0 : ∀ g, 0 ≤ fstart w P i k g := fun g => sum_nonneg fun g' _ => h.1 i g'
    have hf1 : ∀ g, fstart w P i k g ≤ 1 := fun g => by
      have := h.2.2 i k; unfold bundle at this
      rw [← this]
      exact sum_le_sum_of_subset_of_nonneg (fun g' hg' => mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hg').2.1⟩) fun g' _ _ => h.1 i g'
    have hmaps : ∀ g ∈ X, τ g ∈ range 11 := fun g _ => mem_range.mpr
      ((Nat.floor_lt (by linarith [hf0 g])).mpr (by norm_num; linarith [hf1 g]))
    rw [← sum_fiberwise_of_maps_to hmaps]
    calc ∑ t ∈ range 11, ∑ g ∈ X.filter (fun g => τ g = t), p g
        ≤ ∑ t ∈ range 11, ∑ g ∈ piece w P i k t, p g := sum_le_sum fun t _ =>
          sum_le_sum_of_subset_of_nonneg (fun g hg => by
            obtain ⟨hgX, hgt⟩ := mem_filter.mp hg
            obtain ⟨hgs, hgk⟩ := mem_filter.mp hgX
            have h1 := Nat.floor_le (by linarith [hf0 g] : 0 ≤ 10 * fstart w P i k g)
            have h2 := Nat.lt_floor_add_one (10 * fstart w P i k g)
            simp only [τ] at hgt
            rw [hgt] at h1 h2
            exact mem_filter.mpr ⟨mem_univ _, hgk, (mem_filter.mp hgs).2, by linarith, by linarith⟩)
            fun g _ _ => hp0 g
      _ ≤ ∑ t ∈ range 11, (∑ g ∈ mmsB P i k, p g - ζ i) := sum_le_sum fun t ht => by
          have hsub : piece w P i k t ⊆ mmsB P i k := fun g hg =>
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2.1⟩
          have hc : mmsB P i k \ piece w P i k t ∈ cand w P i := by
            unfold cand
            exact mem_union_left _ (mem_union_right _ (mem_image.mpr
              ⟨(k, t), mem_product.mpr ⟨mem_univ _, ht⟩, rfl⟩))
          have := hζ i _ hc
          rw [sum_sdiff_eq_sub hsub] at this
          linarith
      _ = 11 * (∑ g ∈ mmsB P i k, p g - ζ i) := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  rw [← sum_fiberwise (sm w i) (P i) p]
  calc ∑ k, ∑ g ∈ (sm w i).filter (fun g => P i g = k), p g
      ≤ ∑ k, 11 * (∑ g ∈ mmsB P i k, p g - ζ i) := sum_le_sum fun k _ => hB k
    _ = 11 * n * (1 - ζ i) := by
        rw [← mul_sum, sum_sub_distrib, total_eq h i, hps, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- An agent with `ζ j >= 1/2` values every suffix at most `4 p + 1` (greedy blocks). -/
theorem tail_bound (h : NIDO n m w P) {p : Fin m → ℝ} (hp0 : ∀ g, 0 ≤ p g) {ζ : Fin n → ℝ}
    (hζ : ∀ i S, S ∈ cand w P i → ζ i ≤ ∑ g ∈ S, p g) (j : Fin n) (hj : 1 / 2 ≤ ζ j) (a : ℕ) :
    ∑ g ∈ tl m a, w j g ≤ 4 * ∑ g ∈ tl m a, p g + 1 := by
  classical
  suffices H : ∀ k a, m - a = k → ∑ g ∈ tl m a, w j g ≤ 4 * ∑ g ∈ tl m a, p g + 1 from H _ a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a hk
  have hp : 0 ≤ ∑ g ∈ tl m a, p g := sum_nonneg fun g _ => hp0 g
  set B : ℕ → Finset (Fin m) := fun c => univ.filter (fun g : Fin m => a ≤ g.val ∧ g.val < c)
  by_cases hex : ∃ c, c ≤ m ∧ 9 / 10 ≤ ∑ g ∈ B c, w j g
  · set c := Nat.find hex
    obtain ⟨hcm, hc⟩ := Nat.find_spec hex
    have hca : a < c := by
      by_contra hle; push Not at hle
      have : B c = ∅ := filter_eq_empty_iff.mpr fun g _ hg => by omega
      rw [this, sum_empty] at hc; norm_num at hc
    have hmin : ¬ 9 / 10 ≤ ∑ g ∈ B (c - 1), w j g := fun h' =>
      Nat.find_min hex (by omega : c - 1 < c) ⟨by omega, h'⟩
    have hIv : ival (⟨a, by omega⟩ : Fin m) ⟨c - 1, by omega⟩ = B c := by
      ext g; simp only [ival, B, mem_filter, mem_univ, true_and, Fin.le_def]; omega
    have hBc : B c ∈ cand w P j := by
      unfold cand
      refine mem_union_right _ (mem_image.mpr ⟨(⟨a, by omega⟩, ⟨c - 1, by omega⟩),
        mem_filter.mpr ⟨mem_univ _, ?_⟩, hIv⟩)
      rw [hIv]; exact hc
    have hpB : 1 / 2 ≤ ∑ g ∈ B c, p g := le_trans hj (hζ j _ hBc)
    have hlast : (⟨c - 1, by omega⟩ : Fin m) ∈ B c := mem_filter.mpr ⟨mem_univ _, by
      simp only; omega⟩
    have herase : (B c).erase ⟨c - 1, by omega⟩ = B (c - 1) := by
      ext g; simp only [B, mem_erase, mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff]; omega
    have hvB : ∑ g ∈ B c, w j g ≤ 2 := by
      rw [← add_sum_erase _ _ hlast, herase]
      linarith [good_le_one h j ⟨c - 1, by omega⟩]
    have ihc := ih (m - c) (by omega) c rfl
    have hsplit : ∀ f : Fin m → ℝ, ∑ g ∈ tl m a, f g = ∑ g ∈ B c, f g + ∑ g ∈ tl m c, f g := by
      intro f
      rw [← sum_filter_add_sum_filter_not (tl m a) (fun g : Fin m => g.val < c)]
      congr 1
      · congr 1; ext g; simp only [tl, B, mem_filter, mem_univ, true_and]
      · congr 1; ext g; simp only [tl, mem_filter, mem_univ, true_and]; omega
    rw [hsplit, hsplit]
    linarith
  · push Not at hex
    have h1 := hex m le_rfl
    have : B m = tl m a := by
      ext g; simp only [B, tl, mem_filter, mem_univ, true_and]; constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, g.2⟩
    rw [this] at h1
    linarith

/-- Lemma 3.7: `∑_i ∑_j v_j (Q_i) <= n^2 (1 + 46 Δ)`. -/
theorem disagreement (h : NIDO n m w P) (hn : 0 < n) {p : Fin m → ℝ} (hp0 : ∀ g, 0 ≤ p g)
    (hps : ∑ g, p g = n) {ζ : Fin n → ℝ} (hζ : ∀ i S, S ∈ cand w P i → ζ i ≤ ∑ g ∈ S, p g) :
    ∑ i, ∑ j, ∑ g ∈ sm w i, w j g ≤ (n : ℝ) ^ 2 * (1 + 46 * ∑ i, (1 - ζ i)) := by
  classical
  have hζ1 := zeta_le_one h hps hζ hn
  set Δ := ∑ i, (1 - ζ i)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbad : ((univ.filter (fun j => ζ j < 1 / 2)).card : ℝ) ≤ 2 * Δ := by
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
    calc ∑ j ∈ univ.filter (fun j => ζ j < 1 / 2), ((1 : ℕ) : ℝ)
        ≤ ∑ j ∈ univ.filter (fun j => ζ j < 1 / 2), 2 * (1 - ζ j) :=
          sum_le_sum fun j hj => by have := (mem_filter.mp hj).2; push_cast; linarith
      _ ≤ ∑ j, 2 * (1 - ζ j) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun j _ _ => by linarith [hζ1 j]
  have hv : ∀ i j, ∑ g ∈ sm w i, w j g ≤
      (4 * ∑ g ∈ sm w i, p g + 1) + n * (if ζ j < 1 / 2 then 1 else 0) := by
    intro i j
    have hp : 0 ≤ ∑ g ∈ sm w i, p g := sum_nonneg fun g _ => hp0 g
    split_ifs with hj
    · have : ∑ g ∈ sm w i, w j g ≤ n := by
        rw [← total_w h j]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => h.1 j g
      linarith
    · push Not at hj
      rw [sm_eq h i]
      linarith [tail_bound h hp0 hζ j hj (bc w i)]
  calc ∑ i, ∑ j, ∑ g ∈ sm w i, w j g
      ≤ ∑ i, ∑ j, ((4 * ∑ g ∈ sm w i, p g + 1) + n * (if ζ j < 1 / 2 then 1 else 0)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hv i j
    _ = ∑ i, (n * (4 * ∑ g ∈ sm w i, p g + 1) + n * (univ.filter (fun j => ζ j < 1 / 2)).card) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
          sum_boole]
    _ ≤ ∑ i, (n * (4 * (11 * n * (1 - ζ i)) + 1) + n * (2 * Δ)) := sum_le_sum fun i _ => by
        have := price_small h hp0 hps hζ i
        nlinarith
    _ = (n : ℝ) ^ 2 * (1 + 46 * Δ) := by
        have e : ∀ i, (n : ℝ) * (4 * (11 * n * (1 - ζ i)) + 1) + n * (2 * Δ) =
            44 * n ^ 2 * (1 - ζ i) + n + 2 * n * Δ := fun i => by ring
        rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        ring

end

end OMA79H1
end

section
/-!
Corollary 3.8 and the bound used in Step 1 of Lemma 3.11 (sigma = 1/10): from the
disagreement bound `∑_i ∑_j v_j(Q_i) <= n^2 V0`, a split position `hh` with at least
`n / (2 (1 + 160 V0))` agents having exactly `hh` big goods, and
`∑_i (v_i(M2) + max(hh - b_i, 0)/10) <= 4 n V0`.
-/

open Finset

namespace OMA79H1

variable {n m : ℕ} {w : Fin n → Fin m → ℝ} {P : Fin n → Fin m → Fin n}

theorem bc_le (i : Fin n) : bc w i ≤ m := (card_le_univ _).trans (by simp)

theorem tl_split (a c : ℕ) (f : Fin m → ℝ) : ∑ g ∈ tl m a, f g =
    ∑ g ∈ univ.filter (fun g : Fin m => a ≤ g.val ∧ g.val < c), f g + ∑ g ∈ tl m (max a c), f g := by
  rw [← sum_filter_add_sum_filter_not (tl m a) (fun g : Fin m => g.val < c)]
  congr 1
  · congr 1; ext g; simp only [tl, mem_filter, mem_univ, true_and]
  · congr 1; ext g; simp only [tl, mem_filter, mem_univ, true_and]; omega

theorem big_block (h : NIDO n m w P) (j : Fin n) {a c : ℕ} (hac : a ≤ c) (hc : c ≤ bc w j) :
    ((c : ℝ) - a) / 10 ≤ ∑ g ∈ univ.filter (fun g : Fin m => a ≤ g.val ∧ g.val < c), w j g := by
  have hcm : c ≤ m := hc.trans (bc_le j)
  have hcard : (univ.filter (fun g : Fin m => a ≤ g.val ∧ g.val < c)).card = c - a := by
    have e : univ.filter (fun g : Fin m => a ≤ g.val ∧ g.val < c) =
        univ.filter (fun g : Fin m => g.val < c) \ univ.filter (fun g : Fin m => g.val < a) := by
      ext g; simp only [mem_sdiff, mem_filter, mem_univ, true_and]; omega
    rw [e, card_sdiff_of_subset (fun g hg => by
      simp only [mem_filter, mem_univ, true_and] at hg ⊢; omega),
      Fin.card_filter_val_lt, Fin.card_filter_val_lt]
    omega
  calc ((c : ℝ) - a) / 10 = ∑ g ∈ univ.filter (fun g : Fin m => a ≤ g.val ∧ g.val < c), (1 / 10 : ℝ) := by
        rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hac]; ring
    _ ≤ _ := sum_le_sum fun g hg =>
        ((big_iff h j g).mpr (by have := (mem_filter.mp hg).2; omega)).le

theorem quartiles (h : NIDO n m w P) (hn : 0 < n) {V0 : ℝ}
    (hV : ∑ i, ∑ j, ∑ g ∈ sm w i, w j g ≤ (n : ℝ) ^ 2 * V0) :
    ∃ hh : ℕ, hh ≤ m ∧
      ∑ i, (∑ g ∈ tl m hh, w i g + max ((hh : ℝ) - bc w i) 0 / 10) ≤ 4 * n * V0 ∧
      (n : ℝ) ≤ 2 * (1 + 160 * V0) * (univ.filter (fun i => bc w i = hh)).card := by
  classical
  have hv0 : ∀ i j, 0 ≤ ∑ g ∈ sm w i, w j g := fun i j => sum_nonneg fun g _ => h.1 j g
  set cl : ℕ → ℕ := fun t => (univ.filter (fun i => bc w i ≤ t)).card with hcl
  have hclm : cl m = n := by
    simp only [cl]; rw [filter_true_of_mem fun i _ => bc_le i, card_univ, Fintype.card_fin]
  have hex1 : ∃ t, n ≤ 4 * cl t := ⟨m, by omega⟩
  have hex3 : ∃ t, 3 * n ≤ 4 * cl t := ⟨m, by omega⟩
  set lo := Nat.find hex1
  set hi := Nat.find hex3
  have hlo : n ≤ 4 * cl lo := Nat.find_spec hex1
  have hhi : 3 * n ≤ 4 * cl hi := Nat.find_spec hex3
  have hlohi : lo ≤ hi := Nat.find_min' hex1 (by omega)
  have hhim : hi ≤ m := Nat.find_min' hex3 (by omega)
  have hbelow : ∀ t, (univ.filter (fun i => bc w i < t)).card = if t = 0 then 0 else cl (t - 1) := by
    intro t
    split_ifs with ht
    · subst ht; simp
    · simp only [cl]; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; omega
  have hlt3 : 4 * (univ.filter (fun i => bc w i < hi)).card < 3 * n := by
    rw [hbelow]; split_ifs with ht
    · omega
    · have := Nat.find_min hex3 (by omega : hi - 1 < hi); omega
  have hlt1 : 4 * (univ.filter (fun i => bc w i < lo)).card < n := by
    rw [hbelow]; split_ifs with ht
    · omega
    · have := Nat.find_min hex1 (by omega : lo - 1 < lo); omega
  have hsplit : ∀ t, (univ.filter (fun i => bc w i < t)).card + (univ.filter (fun i => t ≤ bc w i)).card = n := by
    intro t
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => bc w i < t)
    simpa only [card_univ, Fintype.card_fin, not_lt] using this
  have hU : n < 4 * (univ.filter (fun j => hi ≤ bc w j)).card := by have := hsplit hi; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- spread of the central range
  have hspread : ((hi : ℝ) - lo) ≤ 160 * V0 := by
    set L := univ.filter (fun i => bc w i ≤ lo)
    set U := univ.filter (fun j => hi ≤ bc w j)
    have hpair : ∀ i ∈ L, ∀ j ∈ U, ((hi : ℝ) - lo) / 10 ≤ ∑ g ∈ sm w i, w j g := by
      intro i hi' j hj
      have hbi := (mem_filter.mp hi').2
      have hbj := (mem_filter.mp hj).2
      refine (big_block h j hlohi hbj).trans ?_
      rw [sm_eq h i]
      exact sum_le_sum_of_subset_of_nonneg (fun g hg => by
        simp only [tl, mem_filter, mem_univ, true_and] at hg ⊢; omega) fun g _ _ => h.1 j g
    have h1 : (L.card : ℝ) * U.card * (((hi : ℝ) - lo) / 10) ≤ n ^ 2 * V0 := by
      refine le_trans ?_ hV
      calc (L.card : ℝ) * U.card * (((hi : ℝ) - lo) / 10)
          = ∑ i ∈ L, ∑ j ∈ U, (((hi : ℝ) - lo) / 10) := by simp [sum_const]; ring
        _ ≤ ∑ i ∈ L, ∑ j ∈ U, ∑ g ∈ sm w i, w j g :=
            sum_le_sum fun i hi' => sum_le_sum fun j hj => hpair i hi' j hj
        _ ≤ ∑ i ∈ L, ∑ j, ∑ g ∈ sm w i, w j g := sum_le_sum fun i _ =>
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hv0 i j
        _ ≤ ∑ i, ∑ j, ∑ g ∈ sm w i, w j g := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun i _ _ => sum_nonneg fun j _ => hv0 i j
    have hLc : (n : ℝ) ≤ 4 * L.card := by exact_mod_cast hlo
    have hUc : (n : ℝ) ≤ 4 * U.card := by exact_mod_cast hU.le
    have hd : (0 : ℝ) ≤ (hi : ℝ) - lo := by
      have : (lo : ℝ) ≤ hi := by exact_mod_cast hlohi
      linarith
    have h2 : (n : ℝ) * n * ((hi : ℝ) - lo) ≤ 16 * (L.card * U.card * ((hi : ℝ) - lo)) := by
      have := mul_le_mul hLc hUc hn'.le (by positivity)
      nlinarith
    have h3 : (n : ℝ) ^ 2 * ((hi : ℝ) - lo) ≤ (n : ℝ) ^ 2 * (160 * V0) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  -- pigeonhole on the central range
  set s := univ.filter (fun i => lo ≤ bc w i ∧ bc w i ≤ hi)
  have hs : n < 2 * s.card := by
    have e : (univ.filter (fun i => bc w i < lo)).card + s.card = cl hi := by
      have := card_filter_add_card_filter_not
        (s := univ.filter (fun i => bc w i ≤ hi)) (fun i => bc w i < lo)
      simp only [filter_filter] at this
      rw [show cl hi = (univ.filter (fun i => bc w i ≤ hi)).card from rfl, ← this]
      congr 2
      · ext i; simp only [mem_filter, mem_univ, true_and]; omega
      · ext i; simp only [s, mem_filter, mem_univ, true_and]; omega
    omega
  have hmaps : (s : Set (Fin n)).MapsTo (bc w) (Icc lo hi) := fun i hi' => by
    have := (mem_filter.mp (mem_coe.mp hi')).2
    exact mem_coe.mpr (mem_Icc.mpr this)
  obtain ⟨y, hy, hmax⟩ := exists_max_image (Icc lo hi)
    (fun y => (s.filter (fun i => bc w i = y)).card) ⟨lo, mem_Icc.mpr ⟨le_rfl, hlohi⟩⟩
  have hsy : s.card ≤ (Icc lo hi).card * (s.filter (fun i => bc w i = y)).card := by
    rw [card_eq_sum_card_fiberwise hmaps]
    have := sum_le_card_nsmul (Icc lo hi) (fun y => (s.filter (fun i => bc w i = y)).card) _ hmax
    rwa [smul_eq_mul] at this
  rw [Nat.card_Icc] at hsy
  obtain ⟨hly, hyh⟩ := mem_Icc.mp hy
  have hcnt : (s.filter (fun i => bc w i = y)).card ≤ (univ.filter (fun i => bc w i = y)).card :=
    card_le_card fun i hi' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi').2⟩
  refine ⟨y, hyh.trans hhim, ?_, ?_⟩
  · -- the Step 1 bound
    set A := ∑ j, ∑ g ∈ tl m y, w j g
    set B := ∑ i, max ((y : ℝ) - bc w i) 0 / 10
    have hA : 0 ≤ A := sum_nonneg fun j _ => sum_nonneg fun g _ => h.1 j g
    have hB : 0 ≤ B := sum_nonneg fun i _ => by positivity
    have hpt : ∀ i j, (if bc w i ≤ y then ∑ g ∈ tl m y, w j g else 0) +
        (if y ≤ bc w j then max ((y : ℝ) - bc w i) 0 / 10 else 0) ≤ ∑ g ∈ sm w i, w j g := by
      intro i j
      rw [sm_eq h i, tl_split (bc w i) y]
      have hnn : 0 ≤ ∑ g ∈ univ.filter (fun g : Fin m => bc w i ≤ g.val ∧ g.val < y), w j g :=
        sum_nonneg fun g _ => h.1 j g
      have hnn2 : 0 ≤ ∑ g ∈ tl m (max (bc w i) y), w j g := sum_nonneg fun g _ => h.1 j g
      by_cases hbi : bc w i ≤ y
      · rw [if_pos hbi, max_eq_right hbi]
        have hm : max ((y : ℝ) - bc w i) 0 = (y : ℝ) - bc w i := max_eq_left (by
          have : ((bc w i : ℕ) : ℝ) ≤ y := by exact_mod_cast hbi
          linarith)
        rw [hm]
        split_ifs with hyb
        · linarith [big_block h j hbi hyb]
        · linarith
      · push Not at hbi
        rw [if_neg (by omega)]
        have hm : max ((y : ℝ) - bc w i) 0 = 0 := max_eq_right (by
          have : (y : ℝ) < bc w i := by exact_mod_cast hbi
          linarith)
        rw [hm]; simp only [zero_div, ite_self]; linarith
    have hsum : ((univ.filter (fun i => bc w i ≤ y)).card : ℝ) * A +
        ((univ.filter (fun j => y ≤ bc w j)).card : ℝ) * B ≤ n ^ 2 * V0 := by
      refine le_trans ?_ hV
      calc ((univ.filter (fun i => bc w i ≤ y)).card : ℝ) * A +
            ((univ.filter (fun j => y ≤ bc w j)).card : ℝ) * B
          = ∑ i, ∑ j, ((if bc w i ≤ y then ∑ g ∈ tl m y, w j g else 0) +
              (if y ≤ bc w j then max ((y : ℝ) - bc w i) 0 / 10 else 0)) := by
            have e1 : ∑ i, ∑ j, (if bc w i ≤ y then ∑ g ∈ tl m y, w j g else (0 : ℝ)) =
                ((univ.filter (fun i => bc w i ≤ y)).card : ℝ) * A := by
              rw [sum_congr rfl fun i _ => (by split_ifs <;> simp [A] :
                ∑ j, (if bc w i ≤ y then ∑ g ∈ tl m y, w j g else (0 : ℝ)) = if bc w i ≤ y then A else 0),
                ← sum_filter, sum_const, nsmul_eq_mul]
            have e2 : ∑ i, ∑ j, (if y ≤ bc w j then max ((y : ℝ) - bc w i) 0 / 10 else (0 : ℝ)) =
                ((univ.filter (fun j => y ≤ bc w j)).card : ℝ) * B := by
              rw [sum_comm, sum_congr rfl fun j _ => (by split_ifs <;> simp [B] :
                ∑ i, (if y ≤ bc w j then max ((y : ℝ) - bc w i) 0 / 10 else (0 : ℝ)) =
                  if y ≤ bc w j then B else 0), ← sum_filter, sum_const, nsmul_eq_mul]
            rw [← e1, ← e2]; simp only [sum_add_distrib]
        _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
    have hc1 : (n : ℝ) ≤ 4 * (univ.filter (fun i => bc w i ≤ y)).card := by
      have : cl lo ≤ (univ.filter (fun i => bc w i ≤ y)).card :=
        card_le_card fun i hi' => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hi').2; omega⟩
      exact_mod_cast (hlo.trans (by omega))
    have hc2 : (n : ℝ) ≤ 4 * (univ.filter (fun j => y ≤ bc w j)).card := by
      have : (univ.filter (fun j => hi ≤ bc w j)).card ≤ (univ.filter (fun j => y ≤ bc w j)).card :=
        card_le_card fun i hi' => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hi').2; omega⟩
      exact_mod_cast (hU.le.trans (by omega))
    have : (n : ℝ) * (A + B) ≤ 4 * (n ^ 2 * V0) := by nlinarith
    rw [sum_add_distrib]
    have h5 : (n : ℝ) * (A + B) ≤ (n : ℝ) * (4 * n * V0) := by nlinarith
    exact le_of_mul_le_mul_left h5 hn'
  · have h1 : ((hi + 1 - lo : ℕ) : ℝ) ≤ 1 + 160 * V0 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have h2 : (n : ℝ) ≤ 2 * (((hi + 1 - lo : ℕ) : ℝ) * (s.filter (fun i => bc w i = y)).card) := by
      exact_mod_cast (by nlinarith : n ≤ 2 * ((hi + 1 - lo) * (s.filter (fun i => bc w i = y)).card))
    have h3 : ((s.filter (fun i => bc w i = y)).card : ℝ) ≤ (univ.filter (fun i => bc w i = y)).card := by
      exact_mod_cast hcnt
    have h4 : (0 : ℝ) ≤ (s.filter (fun i => bc w i = y)).card := Nat.cast_nonneg _
    nlinarith

end OMA79H1
end

section
/-!
Section 3.4.2, Definition 3.10 and Step 1 of Lemma 3.11 at the level of one agent: eligible
parts (all `M1` items big, `M2` value at most `1/10`), at most nine big items per part, and the
objective bound `∑_{eligible} (1 + |S|) ≥ n + hh - 11 (hh - b_i) - 100 v_i(M2)`.
-/

open Finset

namespace OMA79H1

variable {n m : ℕ} {w : Fin n → Fin m → ℝ} {P : Fin n → Fin m → Fin n}

/-- Items of part `k` of agent `i` in `M1 = [0, hh)`. -/
def itmS (P : Fin n → Fin m → Fin n) (hh : ℕ) (i k : Fin n) : Finset (Fin m) :=
  (mmsB P i k).filter (fun g => g.val < hh)

/-- Value of part `k` of agent `i` in `M2`. -/
noncomputable def m2v (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n) (hh : ℕ) (i k : Fin n) : ℝ :=
  ∑ g ∈ (mmsB P i k).filter (fun g => hh ≤ g.val), w i g

/-- Eligible parts of agent `i`. -/
noncomputable def elig (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n) (hh : ℕ) (i : Fin n) :
    Finset (Fin n) :=
  univ.filter (fun k => (∀ g ∈ itmS P hh i k, 1 / 10 < w i g) ∧ m2v w P hh i k ≤ 1 / 10)

theorem part_sum (h : NIDO n m w P) (i k : Fin n) : ∑ g ∈ mmsB P i k, w i g = 1 := by
  have := h.2.2 i k; unfold bundle at this; exact this

theorem big_le9 (h : NIDO n m w P) (i k : Fin n) :
    ((mmsB P i k).filter (fun g => 1 / 10 < w i g)).card ≤ 9 := by
  set S := (mmsB P i k).filter (fun g => 1 / 10 < w i g)
  have h1 : ∑ g ∈ S, w i g ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ => h.1 i g).trans
      (part_sum h i k).le
  by_contra hc
  have hne : S.Nonempty := card_pos.mp (by omega)
  have h2 : ∑ _g ∈ S, (1 / 10 : ℝ) < ∑ g ∈ S, w i g :=
    sum_lt_sum_of_nonempty hne fun g hg => (mem_filter.mp hg).2
  rw [sum_const, nsmul_eq_mul] at h2
  have : (10 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 10 ≤ S.card)
  linarith

theorem elig_big {hh : ℕ} {i k : Fin n} (hk : k ∈ elig w P hh i) {g : Fin m} (hg : g ∈ itmS P hh i k) :
    1 / 10 < w i g := (mem_filter.mp hk).2.1 g hg

theorem elig_card (h : NIDO n m w P) {hh : ℕ} {i k : Fin n} (hk : k ∈ elig w P hh i) :
    (itmS P hh i k).card ≤ 9 :=
  (card_le_card fun g hg => mem_filter.mpr ⟨(mem_filter.mp hg).1, elig_big hk hg⟩).trans
    (big_le9 h i k)

theorem base_big (h : NIDO n m w P) {hh : ℕ} {i : Fin n} (hi : bc w i = hh) {g : Fin m}
    (hg : g.val < hh) : 1 / 10 < w i g := (big_iff h i g).mpr (hi ▸ hg)

theorem base_card (h : NIDO n m w P) {hh : ℕ} {i : Fin n} (hi : bc w i = hh) (k : Fin n) :
    (itmS P hh i k).card ≤ 9 :=
  (card_le_card fun g hg => mem_filter.mpr ⟨(mem_filter.mp hg).1,
    base_big h hi (mem_filter.mp hg).2⟩).trans (big_le9 h i k)

theorem itm_add_m2 (h : NIDO n m w P) (hh : ℕ) (i k : Fin n) :
    ∑ g ∈ itmS P hh i k, w i g + m2v w P hh i k = 1 := by
  have := sum_filter_add_sum_filter_not (mmsB P i k) (fun g => g.val < hh) (w i)
  simp only [not_lt] at this
  rw [part_sum h i k] at this
  exact this

theorem elig_val (h : NIDO n m w P) {hh : ℕ} {i k : Fin n} (hk : k ∈ elig w P hh i) :
    9 / 10 ≤ ∑ g ∈ itmS P hh i k, w i g := by
  have := itm_add_m2 h hh i k
  have := (mem_filter.mp hk).2.2
  linarith

theorem m2v_nonneg (h : NIDO n m w P) (hh : ℕ) (i k : Fin n) : 0 ≤ m2v w P hh i k :=
  sum_nonneg fun g _ => h.1 i g

theorem sum_m2v (hh : ℕ) (i : Fin n) : ∑ k, m2v w P hh i k = ∑ g ∈ tl m hh, w i g := by
  rw [tl, sum_filter, ← sum_fiberwise univ (P i)]
  refine sum_congr rfl fun k _ => ?_
  rw [m2v, mmsB, filter_filter, sum_filter, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  by_cases h1 : P i g = k <;> by_cases h2 : hh ≤ g.val <;> simp [h1, h2]

theorem sum_itm_card (hh : ℕ) (hhm : hh ≤ m) (i : Fin n) : ∑ k, (itmS P hh i k).card = hh := by
  have e := card_eq_sum_card_fiberwise (s := univ.filter (fun g : Fin m => g.val < hh)) (t := univ)
    (f := P i) (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [Fin.card_filter_val_lt, min_eq_right hhm] at e
  refine Eq.trans (sum_congr rfl fun k _ => ?_) e.symm
  congr 1
  ext g
  simp only [itmS, mmsB, mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩

/-- Step 1 of Lemma 3.11 for one agent. -/
theorem step1 (h : NIDO n m w P) {hh : ℕ} (hhm : hh ≤ m) (i : Fin n) :
    (n : ℝ) + hh - (11 * ((hh - bc w i : ℕ) : ℝ) + 100 * ∑ g ∈ tl m hh, w i g) ≤
      ∑ k ∈ elig w P hh i, (1 + ((itmS P hh i k).card : ℝ)) := by
  classical
  set S1 : Finset (Fin m) := univ.filter (fun g => bc w i ≤ g.val ∧ g.val < hh) with hS1
  have hS1c : S1.card = hh - bc w i := card_ab _ _ hhm
  have htot : ∑ k, (1 + ((itmS P hh i k).card : ℝ)) = n + hh := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have := sum_itm_card (P := P) hh hhm i
    have : (∑ k, ((itmS P hh i k).card : ℝ)) = hh := by exact_mod_cast this
    rw [this]
  -- each part: `M1` items are big items or small items of `S1`
  have hsplit : ∀ k, ((itmS P hh i k).card : ℝ) ≤ 9 + ((mmsB P i k).filter (fun g => g ∈ S1)).card := by
    intro k
    have : (itmS P hh i k).card ≤ ((mmsB P i k).filter (fun g => 1 / 10 < w i g) ∪
        (mmsB P i k).filter (fun g => g ∈ S1)).card := card_le_card fun g hg => by
      obtain ⟨hgk, hgh⟩ := mem_filter.mp hg
      by_cases hb : 1 / 10 < w i g
      · exact mem_union_left _ (mem_filter.mpr ⟨hgk, hb⟩)
      · refine mem_union_right _ (mem_filter.mpr ⟨hgk, ?_⟩)
        rw [hS1, mem_filter]
        exact ⟨mem_univ _, by rw [big_iff h i g] at hb; omega, hgh⟩
    have h2 := (this.trans (card_union_le _ _))
    have h3 := big_le9 h i k
    have : (itmS P hh i k).card ≤ 9 + ((mmsB P i k).filter (fun g => g ∈ S1)).card := by omega
    exact_mod_cast this
  have hS1sum : ∑ k, (((mmsB P i k).filter (fun g => g ∈ S1)).card : ℝ) = S1.card := by
    have e := card_eq_sum_card_fiberwise (s := S1) (t := univ) (f := P i)
      (fun _ _ => mem_coe.mpr (mem_univ _))
    have e' : ∑ k, ((mmsB P i k).filter (fun g => g ∈ S1)).card = S1.card := by
      rw [e]
      refine sum_congr rfl fun k _ => ?_
      congr 1
      ext g
      simp only [mmsB, mem_filter, mem_univ, true_and]
      exact and_comm
    exact_mod_cast e'
  -- the ineligible parts
  set K1 := univ.filter (fun k => ¬ ∀ g ∈ itmS P hh i k, 1 / 10 < w i g)
  set K2 := univ.filter (fun k => 1 / 10 < m2v w P hh i k)
  have hK1 : (K1.card : ℝ) ≤ S1.card := by
    have : K1.card ≤ ∑ k ∈ K1, ((mmsB P i k).filter (fun g => g ∈ S1)).card := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun k hk => ?_
      have hk' := (mem_filter.mp hk).2
      push Not at hk'
      obtain ⟨g, hg, hgs⟩ := hk'
      refine card_pos.mpr ⟨g, mem_filter.mpr ⟨(mem_filter.mp hg).1, ?_⟩⟩
      rw [hS1, mem_filter]
      have := (mem_filter.mp hg).2
      rw [← not_lt, big_iff h i g] at hgs
      exact ⟨mem_univ _, by omega, this⟩
    have h2 : ∑ k ∈ K1, ((mmsB P i k).filter (fun g => g ∈ S1)).card ≤
        ∑ k, ((mmsB P i k).filter (fun g => g ∈ S1)).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    have h3 : K1.card ≤ S1.card := by
      have e : ∑ k, ((mmsB P i k).filter (fun g => g ∈ S1)).card = S1.card := by exact_mod_cast hS1sum
      omega
    exact_mod_cast h3
  have hK2 : (K2.card : ℝ) ≤ 10 * ∑ g ∈ tl m hh, w i g := by
    have h1 : ∑ _k ∈ K2, (1 / 10 : ℝ) ≤ ∑ k ∈ K2, m2v w P hh i k :=
      sum_le_sum fun k hk => (mem_filter.mp hk).2.le
    have h2 : ∑ k ∈ K2, m2v w P hh i k ≤ ∑ k, m2v w P hh i k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => m2v_nonneg h hh i k
    rw [sum_const, nsmul_eq_mul, sum_m2v] at *
    linarith
  have hsub : univ \ elig w P hh i ⊆ K1 ∪ K2 := fun k hk => by
    have hk' : ¬ ((∀ g ∈ itmS P hh i k, 1 / 10 < w i g) ∧ m2v w P hh i k ≤ 1 / 10) := by
      intro hc; exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _, hc⟩)
    by_cases h1 : ∀ g ∈ itmS P hh i k, 1 / 10 < w i g
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge fun h2 => hk' ⟨h1, h2⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
  have hnel : (((univ \ elig w P hh i)).card : ℝ) ≤ S1.card + 10 * ∑ g ∈ tl m hh, w i g := by
    have := (card_le_card hsub).trans (card_union_le K1 K2)
    have : (((univ \ elig w P hh i)).card : ℝ) ≤ K1.card + K2.card := by exact_mod_cast this
    linarith
  have hloss : ∑ k ∈ univ \ elig w P hh i, (1 + ((itmS P hh i k).card : ℝ)) ≤
      11 * S1.card + 100 * ∑ g ∈ tl m hh, w i g := by
    calc _ ≤ ∑ k ∈ univ \ elig w P hh i, (10 + (((mmsB P i k).filter (fun g => g ∈ S1)).card : ℝ)) :=
          sum_le_sum fun k _ => by linarith [hsplit k]
      _ = 10 * ((univ \ elig w P hh i).card : ℝ) +
          ∑ k ∈ univ \ elig w P hh i, (((mmsB P i k).filter (fun g => g ∈ S1)).card : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
      _ ≤ 10 * ((univ \ elig w P hh i).card : ℝ) + S1.card := by
          have := sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ elig w P hh i))
            (f := fun k => (((mmsB P i k).filter (fun g => g ∈ S1)).card : ℝ))
            (fun _ _ _ => Nat.cast_nonneg _)
          rw [hS1sum] at this
          linarith
      _ ≤ _ := by linarith
  have hsd := sum_sdiff (subset_univ (elig w P hh i)) (f := fun k => 1 + ((itmS P hh i k).card : ℝ))
  rw [htot] at hsd
  rw [← hS1c]
  linarith

end OMA79H1
end

section
/-!
Lemma 3.11, Steps 1-2 in abstract form: the packing LP started at the uniform point (weight
`1/n` on every eligible part, the rest on the slack `none`), `sparsify` with `3 r` rows
(interval totals, ordinary interval totals, ordinary charges) and the objective
`∑ (1 + |S|) x`, then dropping every agent with a fractional entry (at most `6 r` of them).
-/

open Finset

namespace OMA79H1

section pack

variable {n r κ : ℕ} (elig : Fin n → Finset (Fin n))

/-- The uniform starting point of the packing LP. -/
noncomputable def unif (q : Fin n × Option (Fin n)) : ℝ :=
  q.2.elim (1 - ((elig q.1).card : ℝ) / n) (fun k => if k ∈ elig q.1 then 1 / n else 0)

theorem sum_opt (F : Fin n × Option (Fin n) → ℝ) :
    ∑ q, F q = ∑ i, (F (i, none) + ∑ k, F (i, some k)) := by
  rw [Fintype.sum_prod_type]; exact sum_congr rfl fun i _ => Fintype.sum_option _

/-- A part-indexed coefficient, zero on the slack. -/
noncomputable def lift (g : Fin n → Fin n → ℝ) (q : Fin n × Option (Fin n)) : ℝ := q.2.elim 0 (g q.1)

theorem unif_sum (g : Fin n → Fin n → ℝ) :
    ∑ q, lift g q * unif elig q = (1 / n) * ∑ i, ∑ k ∈ elig i, g i k := by
  rw [sum_opt, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [lift, Option.elim, zero_mul, zero_add, unif, mul_ite, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem unif_valid (hn : 0 < n) : (∀ q, 0 ≤ unif elig q ∧ unif elig q ≤ 1) ∧
    ∀ i, ∑ q ∈ univ.filter (fun q : Fin n × Option (Fin n) => q.1 = i), unif elig q = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : ∀ i, ((elig i).card : ℝ) ≤ n := fun i => by
    exact_mod_cast (card_le_univ (elig i)).trans (by simp)
  refine ⟨fun q => ?_, fun i => ?_⟩
  · rcases q with ⟨i, _ | k⟩
    · simp only [unif, Option.elim]
      have : ((elig i).card : ℝ) / n ≤ 1 := (div_le_one hn').mpr (hle i)
      have : 0 ≤ ((elig i).card : ℝ) / n := by positivity
      constructor <;> linarith
    · simp only [unif, Option.elim]
      split_ifs
      · exact ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hn)⟩
      · exact ⟨le_rfl, zero_le_one⟩
  · rw [sum_fst, Fintype.sum_option]
    simp only [unif, Option.elim]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    field_simp
    ring

theorem pack_round (hn : 0 < n) (c : Fin n → Fin n → Fin r → ℕ) (β : Fin n → Fin n → Fin r → ℝ)
    (ord : Finset (Fin n)) (L : Fin r → ℕ) (γ D : ℝ) (hc : ∀ i k I, c i k I ≤ κ)
    (hβ : ∀ i k I, 0 ≤ β i k I)
    (h1 : ∀ I, ∑ i, ∑ k ∈ elig i, (c i k I : ℝ) ≤ n * L I)
    (h2 : ∀ I, ∑ i ∈ ord, ∑ k ∈ elig i, (c i k I : ℝ) ≤ (n - γ) * L I)
    (h3 : ∀ I, ∑ i ∈ ord, ∑ k ∈ elig i, β i k I ≤ n / 2)
    (hobj : n * (n + ∑ I, (L I : ℝ)) - n * D ≤ ∑ i, ∑ k ∈ elig i, (1 + ∑ I, (c i k I : ℝ))) :
    ∃ (sel : Finset (Fin n)) (bk : Fin n → Fin n), (∀ i ∈ sel, bk i ∈ elig i) ∧
      (∀ I, ∑ i ∈ sel, (c i (bk i) I : ℝ) ≤ L I) ∧
      (∀ I, ∑ i ∈ sel ∩ ord, (c i (bk i) I : ℝ) ≤ (1 - γ / n) * L I) ∧
      (∀ I, ∑ i ∈ sel ∩ ord, β i (bk i) I ≤ 1 / 2) ∧
      (n : ℝ) + ∑ I, (L I : ℝ) - D - 6 * r * (1 + r * κ) ≤
        ∑ i ∈ sel, (1 + ∑ I, (c i (bk i) I : ℝ)) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set A : Fin r ⊕ Fin r ⊕ Fin r → Fin n × Option (Fin n) → ℝ :=
    Sum.elim (fun I => lift (fun i k => c i k I))
      (Sum.elim (fun I => lift (fun i k => if i ∈ ord then (c i k I : ℝ) else 0))
        (fun I => lift (fun i k => if i ∈ ord then β i k I else 0))) with hA
  set ob := lift (fun i k => 1 + ∑ I, (c i k I : ℝ)) with hob
  have hv := unif_valid elig hn
  obtain ⟨y, ⟨hy01, hyout, hyrow, hyag, hyobj⟩, hyc⟩ := sparsify univ Prod.fst A ob (unif elig)
    (fun q _ => hv.1 q) (fun q _ => hv.2 q.1)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at hyc
  have hy0 : ∀ q, 0 ≤ y q := fun q => (hy01 q (mem_univ q)).1
  have hys : ∀ i, ∑ o, y (i, o) = 1 := fun i => by
    have := hyag i; rw [sum_fst, sum_fst] at this; rw [this, ← sum_fst]; exact hv.2 i
  set F := (frac univ y).image Prod.fst
  have hF : F.card ≤ 6 * r := card_image_le.trans (by omega)
  have hint : ∀ i, i ∉ F → ∀ o, y (i, o) = 0 ∨ y (i, o) = 1 := by
    intro i hi o
    by_contra h; push Not at h
    exact hi (mem_image.mpr ⟨(i, o), mem_filter.mpr ⟨mem_univ _,
      lt_of_le_of_ne (hy0 _) (Ne.symm h.1), lt_of_le_of_ne (hy01 _ (mem_univ _)).2 h.2⟩, rfl⟩)
  have hother : ∀ i o0, y (i, o0) = 1 → ∀ o, o ≠ o0 → y (i, o) = 0 := by
    intro i o0 h o ho
    have := sum_le_sum_of_subset_of_nonneg (subset_univ {o0, o}) (f := fun o => y (i, o))
      (fun o _ _ => hy0 (i, o))
    rw [sum_pair (Ne.symm ho), hys i, h] at this
    linarith [hy0 (i, o)]
  set sel := univ.filter (fun i => i ∉ F ∧ ∃ k, y (i, some k) = 1)
  set bk : Fin n → Fin n := fun i => if h : ∃ k, y (i, some k) = 1 then h.choose else ⟨0, hn⟩
  have hbk : ∀ i ∈ sel, y (i, some (bk i)) = 1 := fun i hi => by
    have h := (mem_filter.mp hi).2.2; simp only [bk, dif_pos h]; exact h.choose_spec
  have hlow : ∀ g : Fin n → Fin n → ℝ, (∀ i k, 0 ≤ g i k) → ∀ S ⊆ sel,
      ∑ i ∈ S, g i (bk i) ≤ ∑ q, lift g q * y q := by
    intro g hg S hS
    rw [sum_opt]
    calc ∑ i ∈ S, g i (bk i) = ∑ i ∈ S, lift g (i, some (bk i)) * y (i, some (bk i)) :=
          sum_congr rfl fun i hi => by simp only [lift, Option.elim, hbk i (hS hi), mul_one]
      _ ≤ ∑ i, lift g (i, some (bk i)) * y (i, some (bk i)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => mul_nonneg (hg _ _) (hy0 _)
      _ ≤ ∑ i, (lift g (i, none) * y (i, none) + ∑ k, lift g (i, some k) * y (i, some k)) :=
          sum_le_sum fun i _ => by
            have := single_le_sum (f := fun k => lift g (i, some k) * y (i, some k))
              (fun k _ => mul_nonneg (hg _ _) (hy0 _)) (mem_univ (bk i))
            have h0 : lift g (i, none) * y (i, none) = 0 := by simp [lift]
            linarith
  have hord : ∀ f : Fin n → Fin n → ℝ, ∑ i, ∑ k ∈ elig i, (if i ∈ ord then f i k else 0) =
      ∑ i ∈ ord, ∑ k ∈ elig i, f i k := fun f => by
    rw [sum_congr rfl fun i _ => (by split_ifs <;> simp :
      ∑ k ∈ elig i, (if i ∈ ord then f i k else 0) = if i ∈ ord then ∑ k ∈ elig i, f i k else 0),
      ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hinter : ∀ f : Fin n → Fin n → ℝ, ∑ i ∈ sel ∩ ord, f i (bk i) =
      ∑ i ∈ sel ∩ ord, (fun i k => if i ∈ ord then f i k else 0) i (bk i) :=
    fun f => sum_congr rfl fun i hi => by simp [(mem_inter.mp hi).2]
  refine ⟨sel, bk, fun i hi => ?_, fun I => ?_, fun I => ?_, fun I => ?_, ?_⟩
  · by_contra hk
    have hz : unif elig (i, some (bk i)) = 0 := by simp [unif, hk]
    have := hyout (i, some (bk i)) (fun h => by
      have := (mem_filter.mp h).2; rw [hz] at this; exact lt_irrefl _ this.1)
    rw [hbk i hi, hz] at this; exact one_ne_zero this
  · have hr : ∑ q, lift (fun i k => (c i k I : ℝ)) q * y q =
        ∑ q, lift (fun i k => (c i k I : ℝ)) q * unif elig q := hyrow (Sum.inl I)
    rw [unif_sum] at hr
    calc ∑ i ∈ sel, (c i (bk i) I : ℝ) ≤ ∑ q, lift (fun i k => (c i k I : ℝ)) q * y q :=
          hlow (fun i k => (c i k I : ℝ)) (fun _ _ => Nat.cast_nonneg _) sel le_rfl
      _ = (1 / n) * ∑ i, ∑ k ∈ elig i, (c i k I : ℝ) := hr
      _ ≤ (1 / n) * (n * L I) := mul_le_mul_of_nonneg_left (h1 I) (by positivity)
      _ = L I := by field_simp
  · have hr : ∑ q, lift (fun i k => if i ∈ ord then (c i k I : ℝ) else 0) q * y q =
        ∑ q, lift (fun i k => if i ∈ ord then (c i k I : ℝ) else 0) q * unif elig q :=
      hyrow (Sum.inr (Sum.inl I))
    rw [unif_sum, hord] at hr
    rw [hinter (fun i k => (c i k I : ℝ))]
    calc _ ≤ ∑ q, lift (fun i k => if i ∈ ord then (c i k I : ℝ) else 0) q * y q :=
          hlow _ (fun i k => by split_ifs; exacts [Nat.cast_nonneg _, le_rfl]) _ inter_subset_left
      _ = (1 / n) * ∑ i ∈ ord, ∑ k ∈ elig i, (c i k I : ℝ) := hr
      _ ≤ (1 / n) * ((n - γ) * L I) := mul_le_mul_of_nonneg_left (h2 I) (by positivity)
      _ = (1 - γ / n) * L I := by field_simp
  · have hr : ∑ q, lift (fun i k => if i ∈ ord then β i k I else 0) q * y q =
        ∑ q, lift (fun i k => if i ∈ ord then β i k I else 0) q * unif elig q :=
      hyrow (Sum.inr (Sum.inr I))
    rw [unif_sum, hord] at hr
    rw [hinter (fun i k => β i k I)]
    calc _ ≤ ∑ q, lift (fun i k => if i ∈ ord then β i k I else 0) q * y q :=
          hlow _ (fun i k => by split_ifs; exacts [hβ _ _ _, le_rfl]) _ inter_subset_left
      _ = (1 / n) * ∑ i ∈ ord, ∑ k ∈ elig i, β i k I := hr
      _ ≤ (1 / n) * (n / 2) := mul_le_mul_of_nonneg_left (h3 I) (by positivity)
      _ = 1 / 2 := by field_simp
  · have hobk : ∀ i k, ob (i, some k) ≤ 1 + r * κ := fun i k => by
      show 1 + ∑ I, (c i k I : ℝ) ≤ 1 + r * κ
      have := sum_le_card_nsmul univ (fun I => (c i k I : ℝ)) κ
        (fun I _ => by exact_mod_cast hc i k I)
      rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hag : ∀ i, ∑ k, ob (i, some k) * y (i, some k) ≤
        (if i ∈ sel then 1 + ∑ I, (c i (bk i) I : ℝ) else 0) + (if i ∈ F then (1 + r * κ : ℝ) else 0) := by
      intro i
      by_cases hsel : i ∈ sel
      · have hF' : i ∉ F := (mem_filter.mp hsel).2.1
        rw [if_pos hsel, if_neg hF', add_zero,
          sum_eq_single (bk i) (fun k _ hk => by
            rw [hother i _ (hbk i hsel) (some k) (by simpa using hk)]; ring) (by simp),
          hbk i hsel, mul_one]
        exact le_rfl
      · rw [if_neg hsel, zero_add]
        by_cases hF' : i ∈ F
        · rw [if_pos hF']
          have hsum : ∑ k, y (i, some k) ≤ 1 := by
            have := hys i; rw [Fintype.sum_option] at this; linarith [hy0 (i, none)]
          calc ∑ k, ob (i, some k) * y (i, some k) ≤ ∑ k, (1 + r * κ) * y (i, some k) :=
                sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hobk i k) (hy0 _)
            _ = (1 + r * κ) * ∑ k, y (i, some k) := by rw [mul_sum]
            _ ≤ (1 + r * κ) * 1 := mul_le_mul_of_nonneg_left hsum (by positivity)
            _ = 1 + r * κ := mul_one _
        · rw [if_neg hF']
          have : ∀ k, y (i, some k) = 0 := fun k => (hint i hF' (some k)).resolve_right
            (fun h1 => hsel (mem_filter.mpr ⟨mem_univ _, hF', k, h1⟩))
          simp [this]
    have hup : ∑ q, ob q * y q ≤ ∑ i ∈ sel, (1 + ∑ I, (c i (bk i) I : ℝ)) + F.card * (1 + r * κ) := by
      rw [sum_opt]
      calc ∑ i, (ob (i, none) * y (i, none) + ∑ k, ob (i, some k) * y (i, some k))
          ≤ ∑ i, ((if i ∈ sel then 1 + ∑ I, (c i (bk i) I : ℝ) else 0) +
              (if i ∈ F then (1 + r * κ : ℝ) else 0)) := sum_le_sum fun i _ => by
            have h0 : ob (i, none) * y (i, none) = 0 := by simp [ob, lift]
            linarith [hag i]
        _ = _ := by
            rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const,
              nsmul_eq_mul]
    have hlo : ∑ q, ob q * unif elig q = (1 / n) * ∑ i, ∑ k ∈ elig i, (1 + ∑ I, (c i k I : ℝ)) :=
      unif_sum elig (fun i k => 1 + ∑ I, (c i k I : ℝ))
    have hlo' : (n : ℝ) + ∑ I, (L I : ℝ) - D ≤ ∑ q, ob q * unif elig q := by
      rw [hlo]
      calc (n : ℝ) + ∑ I, (L I : ℝ) - D = (1 / n) * (n * (n + ∑ I, (L I : ℝ)) - n * D) := by
            rw [← mul_sub, ← mul_assoc, one_div_mul_cancel hn'.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hobj (by positivity)
    have hFr : (F.card : ℝ) * (1 + r * κ) ≤ 6 * r * (1 + r * κ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (by positivity)
    linarith [hyobj]

end pack

end OMA79H1
end

section
/-!
Zero-sum blocks (replacement for the Steinitz step of Lemma 3.11). Vectors take finitely many
types; by Dickson's lemma the minimal nonzero zero-sum count vectors are finitely many, so
every zero-sum family splits off a zero-sum block of bounded size through any given element.
Hence any `U` inside a zero-sum family `s` extends to a zero-sum `W ⊆ s` with `card W <= B * card U`.
-/

open Finset

namespace OMA79H1

variable {ι τ G : Type*} [DecidableEq ι] [Fintype τ] [DecidableEq τ] [AddCommGroup G]

/-- A count vector below the type counts of `X` is the type count of a subset. -/
theorem realise (X : Finset ι) (f : ι → τ) (c : τ → ℕ)
    (hc : ∀ t, c t ≤ (X.filter (fun x => f x = t)).card) :
    ∃ Y ⊆ X, ∀ t, (Y.filter (fun x => f x = t)).card = c t := by
  choose Z hZ hZc using fun t => exists_subset_card_eq (hc t)
  refine ⟨univ.biUnion Z, fun x hx => ?_, fun t => ?_⟩
  · obtain ⟨t, -, hx⟩ := mem_biUnion.mp hx; exact (mem_filter.mp (hZ t hx)).1
  · rw [← hZc t]; congr 1; ext x; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨t', hx⟩, hft⟩
      have := (mem_filter.mp (hZ t' hx)).2
      rw [← hft, this]; exact hx
    · intro hx; exact ⟨⟨t, hx⟩, (mem_filter.mp (hZ t hx)).2⟩

theorem sum_types (vec : τ → G) (f : ι → τ) (X : Finset ι) :
    ∑ x ∈ X, vec (f x) = ∑ t, (X.filter (fun x => f x = t)).card • vec t := by
  rw [← sum_fiberwise X f]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const]

theorem zero_sum_blocks (vec : τ → G) : ∃ B : ℕ, ∀ {ι : Type} [DecidableEq ι] (f : ι → τ) (s U : Finset ι), U ⊆ s →
    ∑ x ∈ s, vec (f x) = 0 →
    ∃ W, U ⊆ W ∧ W ⊆ s ∧ ∑ x ∈ W, vec (f x) = 0 ∧ W.card ≤ B * U.card := by
  classical
  set S : Set (τ → ℕ) := {c | c ≠ 0 ∧ ∑ t, c t • vec t = 0}
  set M : Set (τ → ℕ) := {c | c ∈ S ∧ ∀ c' ∈ S, c' ≤ c → c' = c}
  have hM : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain
    (fun a ha b hb hab hle => hab (hb.2 a ha.1 hle))
  set B := hM.toFinset.sup (fun c => ∑ t, c t)
  have hMB : ∀ c ∈ M, ∑ t, c t ≤ B := fun c hc =>
    le_sup (f := fun c : τ → ℕ => ∑ t, c t) (hM.mem_toFinset.mpr hc)
  have hmin : ∀ c ∈ S, ∃ c' ∈ M, c' ≤ c := by
    intro c hc
    have hex : ∃ k, ∃ c' ∈ S, c' ≤ c ∧ ∑ t, c' t = k := ⟨_, c, hc, le_rfl, rfl⟩
    obtain ⟨c', hc'S, hc'c, hk⟩ := Nat.find_spec hex
    refine ⟨c', ⟨hc'S, fun c'' hc'' hle => ?_⟩, hc'c⟩
    have h1 : ∑ t, c'' t ≤ ∑ t, c' t := sum_le_sum fun t _ => hle t
    have h2 : Nat.find hex ≤ ∑ t, c'' t := Nat.find_min' hex ⟨c'', hc'', hle.trans hc'c, rfl⟩
    have heq : ∑ t, c'' t = ∑ t, c' t := by omega
    funext t; exact (sum_eq_sum_iff_of_le (fun t _ => hle t)).mp heq t (mem_univ t)
  refine ⟨B, fun {ι} _ f => ?_⟩
  have hblock : ∀ k (X : Finset ι), X.card = k → ∑ x ∈ X, vec (f x) = 0 → ∀ x ∈ X,
      ∃ Y ⊆ X, x ∈ Y ∧ ∑ y ∈ Y, vec (f y) = 0 ∧ Y.card ≤ B := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro X hk hX x hx
    have hcS : (fun t => (X.filter (fun y => f y = t)).card) ∈ S := by
      refine ⟨fun h0 => ?_, by rw [← sum_types]; exact hX⟩
      have := congrFun h0 (f x)
      simp only [Pi.zero_apply, card_eq_zero] at this
      exact (filter_eq_empty_iff.mp this) hx rfl
    obtain ⟨c, hcM, hcc⟩ := hmin _ hcS
    obtain ⟨Y0, hY0X, hY0c⟩ := realise X f c hcc
    have hY0sum : ∑ y ∈ Y0, vec (f y) = 0 := by
      rw [sum_types]; simp only [hY0c]; exact hcM.1.2
    have hY0card : Y0.card = ∑ t, c t := by
      rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
      exact sum_congr rfl fun t _ => hY0c t
    by_cases hxY : x ∈ Y0
    · exact ⟨Y0, hY0X, hxY, hY0sum, by rw [hY0card]; exact hMB c hcM⟩
    · have hne : Y0.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        have h0 : ∑ t, c t = 0 := by rw [← hY0card, h, card_empty]
        exact hcM.1.1 (funext fun t => (sum_eq_zero_iff.mp h0) t (mem_univ t))
      have hX' : ∑ y ∈ X \ Y0, vec (f y) = 0 := by
        have := sum_sdiff hY0X (f := fun y => vec (f y))
        rw [hX, hY0sum, add_zero] at this; exact this
      have hcard : (X \ Y0).card < k := by
        rw [← hk]; exact card_lt_card (sdiff_ssubset hY0X hne)
      obtain ⟨Y, hYX, hxY', hYs, hYc⟩ := ih _ hcard (X \ Y0) rfl hX' x (mem_sdiff.mpr ⟨hx, hxY⟩)
      exact ⟨Y, hYX.trans sdiff_subset, hxY', hYs, hYc⟩
  suffices H : ∀ k (U s : Finset ι), U.card = k → U ⊆ s → ∑ x ∈ s, vec (f x) = 0 →
      ∃ W, U ⊆ W ∧ W ⊆ s ∧ ∑ x ∈ W, vec (f x) = 0 ∧ W.card ≤ B * U.card from
    fun s U hU hs => H _ U s rfl hU hs
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro U s hk hUs hs
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, empty_subset _, empty_subset _, sum_empty, by simp⟩
  obtain ⟨Y, hYs, hxY, hYsum, hYc⟩ := hblock _ s rfl hs x (hUs hx)
  have hs' : ∑ y ∈ s \ Y, vec (f y) = 0 := by
    have := sum_sdiff hYs (f := fun y => vec (f y))
    rw [hs, hYsum, add_zero] at this; exact this
  have hlt : (U \ Y).card < k := by
    rw [← hk]
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => ?_⟩)
    have := hx; rw [← h] at this; exact (mem_sdiff.mp this).2 hxY
  obtain ⟨W', hUW', hW's, hW'sum, hW'c⟩ :=
    ih _ hlt (U \ Y) (s \ Y) rfl (sdiff_subset_sdiff hUs le_rfl) hs'
  have hdisj : Disjoint Y W' := disjoint_left.mpr fun y hy hy' => (mem_sdiff.mp (hW's hy')).2 hy
  refine ⟨Y ∪ W', fun y hy => ?_, union_subset hYs (hW's.trans sdiff_subset), ?_, ?_⟩
  · by_cases hyY : y ∈ Y
    · exact mem_union_left _ hyY
    · exact mem_union_right _ (hUW' (mem_sdiff.mpr ⟨hy, hyY⟩))
  · rw [sum_union hdisj, hYsum, hW'sum, add_zero]
  · calc (Y ∪ W').card ≤ Y.card + W'.card := card_union_le _ _
      _ ≤ B + B * (U \ Y).card := Nat.add_le_add hYc hW'c
      _ = B * ((U \ Y).card + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ B * U.card := Nat.mul_le_mul_left B (by omega)

end OMA79H1
end

section
/-!
Lemma 3.11, Step 3 (matching interval counts), in abstract form. Selected count vectors `a i`
(`i ∈ sel`) sum to at most the baseline count vectors `b j` (all `j`). Keep all but a bounded
multiple of the total gap of the selected ones, and a set `J` of baseline vectors, with equal
sums. The bound `B` depends only on the dimension `d` and the entry bound `κ`. (A constant
coordinate 1 in `a` and `b` turns equal sums into equal numbers of bundles.)
-/

open Finset

namespace OMA79H1

variable {d : ℕ}

/-- Truncated entries, so that count vectors take finitely many values. -/
def fo (κ : ℕ) (c : Fin d → ℕ) : Fin d → Fin (κ + 2) :=
  fun t => ⟨min (c t) (κ + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Signed vector of a typed count vector. -/
def sv (κ : ℕ) (p : Bool × (Fin d → Fin (κ + 2))) : Fin d → ℤ :=
  fun t => if p.1 then ((p.2 t : ℕ) : ℤ) else -((p.2 t : ℕ) : ℤ)

theorem sv_fo (κ : ℕ) (s : Bool) (c : Fin d → ℕ) (hc : ∀ t, c t ≤ κ + 1) (t : Fin d) :
    sv κ (s, fo κ c) t = if s then (c t : ℤ) else -(c t : ℤ) := by
  simp [sv, fo, min_eq_left (hc t)]

theorem sum_units (δ : Fin d → ℕ) (t : Fin d) :
    ∑ p : (Σ t, Fin (δ t)), (if t = p.1 then (1 : ℤ) else 0) = δ t := by
  rw [Fintype.sum_sigma]; simp
  rw [sum_eq_single t (fun x _ hx => by rw [if_neg (Ne.symm hx)]; simp) (by simp)]
  simp

theorem exchange (d κ : ℕ) : ∃ B : ℕ, ∀ (n : ℕ) (sel : Finset (Fin n)) (a b : Fin n → Fin d → ℕ),
    (∀ i t, a i t ≤ κ) → (∀ j t, b j t ≤ κ) → (∀ t, ∑ i ∈ sel, a i t ≤ ∑ j, b j t) →
    ∃ sel' ⊆ sel, ∃ J : Finset (Fin n), (∀ t, ∑ i ∈ sel', a i t = ∑ j ∈ J, b j t) ∧
      (sel \ sel').card ≤ B * ∑ t, (∑ j, b j t - ∑ i ∈ sel, a i t) := by
  classical
  obtain ⟨B, hB⟩ := zero_sum_blocks (sv (d := d) κ)
  refine ⟨B, fun n sel a b ha hb hab => ?_⟩
  let δ : Fin d → ℕ := fun t => ∑ j, b j t - ∑ i ∈ sel, a i t
  let f : Fin n ⊕ Fin n ⊕ (Σ t : Fin d, Fin (δ t)) → Bool × (Fin d → Fin (κ + 2)) :=
    Sum.elim (fun i => (true, fo κ (a i)))
      (Sum.elim (fun j => (false, fo κ (b j))) (fun p => (true, fo κ (fun t => if t = p.1 then 1 else 0))))
  have e1 : ∀ i t, sv κ (f (Sum.inl i)) t = a i t := fun i t =>
    sv_fo κ true (a i) (fun t => (ha i t).trans (Nat.le_succ _)) t
  have e2 : ∀ j t, sv κ (f (Sum.inr (Sum.inl j))) t = -(b j t : ℤ) := fun j t =>
    sv_fo κ false (b j) (fun t => (hb j t).trans (Nat.le_succ _)) t
  have e3 : ∀ p t, sv κ (f (Sum.inr (Sum.inr p))) t = if t = p.1 then 1 else 0 := fun p t => by
    rw [show f (Sum.inr (Sum.inr p)) = (true, fo κ (fun t => if t = p.1 then 1 else 0)) from rfl,
      sv_fo κ true _ (fun t => by split_ifs <;> omega) t]
    by_cases h : t = p.1 <;> simp [h]
  set s : Finset (Fin n ⊕ Fin n ⊕ (Σ t : Fin d, Fin (δ t))) := sel.disjSum (univ.disjSum univ)
  set U : Finset (Fin n ⊕ Fin n ⊕ (Σ t : Fin d, Fin (δ t))) := (∅ : Finset (Fin n)).disjSum
    ((∅ : Finset (Fin n)).disjSum univ)
  have hU : U ⊆ s := disjSum_mono (empty_subset _) (disjSum_mono (empty_subset _) (Subset.refl _))
  have hs0 : ∑ x ∈ s, sv κ (f x) = 0 := by
    funext t
    rw [Finset.sum_apply, sum_disjSum, sum_disjSum, Pi.zero_apply]
    simp only [e1, e2, e3, sum_neg_distrib]
    rw [sum_units δ t, show δ t = ∑ j, b j t - ∑ i ∈ sel, a i t from rfl, Nat.cast_sub (hab t)]
    push_cast; ring
  obtain ⟨W, hUW, hWs, hW0, hWc⟩ := hB f s U hU hs0
  have hunit : ∀ p, Sum.inr (Sum.inr p) ∈ W := fun p =>
    hUW (inr_mem_disjSum.mpr (inr_mem_disjSum.mpr (mem_univ p)))
  have hrest : ∑ x ∈ s.filter (fun x => x ∉ W), sv κ (f x) = 0 := by
    have := sum_filter_add_sum_filter_not s (fun x => x ∈ W) (fun x => sv κ (f x))
    rw [filter_mem_eq_inter, inter_eq_right.mpr hWs, hW0, hs0, zero_add] at this
    exact this
  refine ⟨sel.filter (fun i => Sum.inl i ∉ W), filter_subset _ _,
    univ.filter (fun j => Sum.inr (Sum.inl j) ∉ W), fun t => ?_, ?_⟩
  · rw [sum_filter, sum_disjSum, sum_disjSum, sum_eq_zero (s := (univ : Finset (Σ t : Fin d, Fin (δ t))))
      (fun p _ => if_neg (not_not.mpr (hunit p))), add_zero, ← sum_filter, ← sum_filter] at hrest
    have h := congrFun hrest t
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply, Pi.zero_apply] at h
    simp only [e1, e2, sum_neg_distrib] at h
    have h' : ((∑ i ∈ sel.filter (fun i => Sum.inl i ∉ W), a i t : ℕ) : ℤ) =
        ((∑ j ∈ univ.filter (fun j => Sum.inr (Sum.inl j) ∉ W), b j t : ℕ) : ℤ) := by
      convert add_neg_eq_zero.mp h using 1 <;> simp
    exact_mod_cast h'
  · have hsd : sel \ sel.filter (fun i => Sum.inl i ∉ W) = sel.filter (fun i => Sum.inl i ∈ W) := by
      ext i; simp only [mem_sdiff, mem_filter, not_and, not_not]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
    have hUc : U.card = ∑ t, δ t := by
      simp only [U, card_disjSum, card_empty, zero_add, card_univ, Fintype.card_sigma,
        Fintype.card_fin]
    rw [hsd]
    calc (sel.filter (fun i => Sum.inl i ∈ W)).card ≤ W.card :=
          card_le_card_of_injOn Sum.inl (fun i hi => (mem_filter.mp hi).2)
            Sum.inl_injective.injOn
      _ ≤ B * U.card := hWc
      _ = B * ∑ t, (∑ j, b j t - ∑ i ∈ sel, a i t) := by rw [hUc]

end OMA79H1
end

section
/-!
Lemma 3.11 on the instance: the packing LP over eligible parts with one row per interval for
all agents, one for ordinary agents and one for ordinary charges (`pack_round`), then matching
interval counts with the baseline parts of a reference agent (`exchange`). The outcome: `sel'`
agents with eligible parts `bk i` and a set `J` of baseline parts with the same counts in every
interval, ordinary demand at most `(1 - γ/n) |I|`, ordinary charge at most `1/2`, and
`90 s ≤ γ` for the number `s = n - |sel'|` of baseline parts kept.
-/

open Finset

namespace OMA79H1

variable {n m : ℕ} {w : Fin n → Fin m → ℝ} {P : Fin n → Fin m → Fin n}

theorem sum_Iv_val {st : ℕ → ℕ} (t : ℕ) (h : st (t + 1) ≤ m) (F : ℕ → ℝ) :
    ∑ g ∈ (Iv st t : Finset (Fin m)), F g.val = ∑ x ∈ Ico (st t) (st (t + 1)), F x := by
  have e : Ico (st t) (st (t + 1)) = (Iv st t : Finset (Fin m)).map Fin.valEmbedding := by
    ext k
    simp only [mem_map, Iv, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact hg
  rw [e, sum_map]
  rfl

theorem nat_sub_max (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
    simp

theorem select_stage (h : NIDO n m w P) (hn : 0 < n) {hh : ℕ} (hhm : hh ≤ m) {V0 : ℝ}
    (hsum : ∑ i, (∑ g ∈ tl m hh, w i g + max ((hh : ℝ) - bc w i) 0 / 10) ≤ 4 * n * V0)
    {q : ℕ} {st : ℕ → ℕ} (hst : Monotone st) (hst0 : st 0 = 0) (hst1 : ∀ t, q ≤ t → st t = hh)
    (hmk : ∀ t, 2 * marks (fun i => lv (w i)) (st t) (st (t + 1)) < n)
    {Nc : Finset (Fin n)} {γ : ℕ} (hNc : Nc.card = γ) {istar : Fin n} (hstar : bc w istar = hh)
    {B : ℕ} (hB : ∀ (n : ℕ) (sel : Finset (Fin n)) (a b : Fin n → Fin (q + 1) → ℕ),
      (∀ i t, a i t ≤ 9) → (∀ j t, b j t ≤ 9) → (∀ t, ∑ i ∈ sel, a i t ≤ ∑ j, b j t) →
      ∃ sel' ⊆ sel, ∃ J : Finset (Fin n), (∀ t, ∑ i ∈ sel', a i t = ∑ j ∈ J, b j t) ∧
        (sel \ sel').card ≤ B * ∑ t, (∑ j, b j t - ∑ i ∈ sel, a i t))
    (hγ : 90 * (B + 1) * (440 * V0 + 6 * q * (1 + q * 9)) ≤ γ) :
    ∃ (sel' J : Finset (Fin n)) (bk : Fin n → Fin n), (∀ i ∈ sel', bk i ∈ elig w P hh i) ∧
      sel'.card = J.card ∧
      (∀ t < q, ∑ i ∈ sel', ((itmS P hh i (bk i)).filter (fun g => g ∈ Iv st t)).card =
        ∑ j ∈ J, ((itmS P hh istar j).filter (fun g => g ∈ Iv st t)).card) ∧
      (∀ t < q, (∑ i ∈ sel' \ Nc, ((itmS P hh i (bk i)).filter (fun g => g ∈ Iv st t)).card : ℝ)
        ≤ (1 - γ / n) * ((st (t + 1) - st t : ℕ) : ℝ)) ∧
      (∀ t < q, ∑ i ∈ sel' \ Nc, ∑ g ∈ (itmS P hh i (bk i)).filter (fun g => g ∈ Iv st t),
        chg (lv (w i)) (st t) (st (t + 1) - st t) g.val ≤ 1 / 2) ∧
      90 * (n - sel'.card) ≤ γ := by
  classical
  have hstle : ∀ t, st t ≤ hh := fun t =>
    (hst (le_max_left t q)).trans (hst1 _ (le_max_right _ _)).le
  have hstm : ∀ t, st t ≤ m := fun t => (hstle t).trans hhm
  set ord := univ \ Nc with hord
  have hγn : γ ≤ n := hNc ▸ (card_le_univ Nc).trans (by simp)
  have hordc : ord.card = n - γ := by
    rw [hord, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hNc]
  set ivc : Fin n → Fin n → ℕ → ℕ := fun i k t =>
    ((itmS P hh i k).filter (fun g => g ∈ Iv st t)).card with hivc
  have hfilt : ∀ i k t, (itmS P hh i k).filter (fun g => g ∈ Iv st t) =
      (Iv st t).filter (fun g => P i g = k) := fun i k t => by
    ext g
    simp only [itmS, mmsB, Iv, mem_filter, mem_univ, true_and]
    have := hstle (t + 1)
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
    · rintro ⟨h3, h1⟩; exact ⟨⟨h1, by omega⟩, h3⟩
  have hpart : ∀ i t, ∑ k, ivc i k t = st (t + 1) - st t := fun i t => by
    rw [← card_Iv t (hstm _), card_eq_sum_card_fiberwise (s := Iv st t) (t := univ) (f := P i)
      (fun _ _ => mem_coe.mpr (mem_univ _))]
    exact sum_congr rfl fun k _ => by rw [hivc]; dsimp only; rw [hfilt]
  have hanti : ∀ i, Antitone (lv (w i)) := fun i => lv_anti (h.2.1 i) (h.1 i)
  have hchg : ∀ i t, ∑ k, ∑ g ∈ (itmS P hh i k).filter (fun g => g ∈ Iv st t),
      chg (lv (w i)) (st t) (st (t + 1) - st t) g.val ≤ drops (lv (w i)) (st t) (st (t + 1) - 1) := by
    intro i t
    simp_rw [hfilt]
    rw [sum_fiberwise]
    refine (sum_Iv_val t (hstm _) (fun x => chg (lv (w i)) (st t) (st (t + 1) - st t) x)).trans_le ?_
    have hmono : st t ≤ st (t + 1) := hst (Nat.le_succ t)
    have h2 := chg_sum (s := st t) (L := st (t + 1) - st t) (hanti i)
    rw [show st t + (st (t + 1) - st t) = st (t + 1) by omega] at h2
    exact h2
  -- the packing LP data
  set L : Fin q → ℕ := fun I => st (I.val + 1) - st I.val with hL
  set c : Fin n → Fin n → Fin q → ℕ := fun i k I =>
    if k ∈ elig w P hh i then ivc i k I.val else 0 with hc
  have hcS : ∀ i k, k ∈ elig w P hh i → ∀ I, c i k I = ivc i k I.val := fun i k hk I => by
    simp only [hc]; rw [if_pos hk]
  set β : Fin n → Fin n → Fin q → ℝ := fun i k I =>
    ∑ g ∈ (itmS P hh i k).filter (fun g => g ∈ Iv st I.val),
      chg (lv (w i)) (st I.val) (st (I.val + 1) - st I.val) g.val with hβd
  have hcle : ∀ i k I, c i k I ≤ 9 := fun i k I => by
    by_cases hk : k ∈ elig w P hh i
    · rw [hcS i k hk]
      exact (card_le_card (filter_subset _ _)).trans (elig_card h hk)
    · simp only [hc]; rw [if_neg hk]; omega
  have hcrow : ∀ i I, ∑ k ∈ elig w P hh i, (c i k I : ℝ) ≤ L I := fun i I => by
    rw [sum_congr rfl fun k hk => by rw [hcS i k hk I]]
    have : ∑ k ∈ elig w P hh i, ivc i k I.val ≤ ∑ k, ivc i k I.val :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    rw [hpart] at this
    exact_mod_cast this
  have h1 : ∀ I, ∑ i, ∑ k ∈ elig w P hh i, (c i k I : ℝ) ≤ n * L I := fun I => by
    calc _ ≤ ∑ _i : Fin n, (L I : ℝ) := sum_le_sum fun i _ => hcrow i I
      _ = n * L I := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∀ I, ∑ i ∈ ord, ∑ k ∈ elig w P hh i, (c i k I : ℝ) ≤ (n - γ) * L I := fun I => by
    calc _ ≤ ∑ _i ∈ ord, (L I : ℝ) := sum_le_sum fun i _ => hcrow i I
      _ = (n - γ) * L I := by
        rw [sum_const, nsmul_eq_mul, hordc, Nat.cast_sub hγn]
  have hβ0 : ∀ i k I, 0 ≤ β i k I := fun i k I => sum_nonneg fun _ _ => chg_nonneg
  have h3 : ∀ I, ∑ i ∈ ord, ∑ k ∈ elig w P hh i, β i k I ≤ n / 2 := fun I => by
    have hi : ∀ i, ∑ k ∈ elig w P hh i, β i k I ≤ drops (lv (w i)) (st I.val) (st (I.val + 1) - 1) :=
      fun i => (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hβ0 i k I).trans
        (hchg i I.val)
    have hm := hmk I.val
    have : (∑ i ∈ ord, (drops (lv (w i)) (st I.val) (st (I.val + 1) - 1) : ℝ)) ≤
        marks (fun i => lv (w i)) (st I.val) (st (I.val + 1)) := by
      unfold marks
      push_cast
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have hm' : (2 * marks (fun i => lv (w i)) (st I.val) (st (I.val + 1)) : ℝ) ≤ n := by
      exact_mod_cast hm.le
    calc _ ≤ ∑ i ∈ ord, (drops (lv (w i)) (st I.val) (st (I.val + 1) - 1) : ℝ) :=
          sum_le_sum fun i _ => hi i
      _ ≤ n / 2 := by linarith
  -- Step 1: the objective
  have hM1 : ∀ g : Fin m, g.val < hh → g.val < st q := fun g hg => by
    rw [hst1 q le_rfl]; exact hg
  have hLsum : ∑ I, (L I : ℝ) = hh := by
    have e := card_iv_sum hst hst0 q (univ.filter (fun g : Fin m => g.val < hh))
      (fun g hg => hM1 g (mem_filter.mp hg).2)
    rw [Fin.card_filter_val_lt, min_eq_right hhm, sum_range] at e
    rw [← e]
    refine sum_congr rfl fun I _ => ?_
    have e2 : (univ.filter (fun g : Fin m => g.val < hh)).filter (fun g => g ∈ Iv st I.val) =
        Iv st I.val := by
      ext g
      simp only [Iv, mem_filter, mem_univ, true_and]
      have := hstle (I.val + 1)
      constructor
      · intro hg; exact hg.2
      · intro hg; exact ⟨by omega, hg⟩
    rw [e2, card_Iv _ (hstm _)]
  have hcsum : ∀ i, ∀ k ∈ elig w P hh i, ∑ I, (c i k I : ℝ) = (itmS P hh i k).card := by
    intro i k hk
    rw [← card_iv_sum hst hst0 q (itmS P hh i k) (fun g hg => hM1 g (mem_filter.mp hg).2),
      sum_range]
    exact sum_congr rfl fun I _ => by rw [hcS i k hk I]
  have hobj : n * (n + ∑ I, (L I : ℝ)) - n * (440 * V0) ≤
      ∑ i, ∑ k ∈ elig w P hh i, (1 + ∑ I, (c i k I : ℝ)) := by
    rw [hLsum]
    have e : ∀ i, ∑ k ∈ elig w P hh i, (1 + ∑ I, (c i k I : ℝ)) =
        ∑ k ∈ elig w P hh i, (1 + ((itmS P hh i k).card : ℝ)) :=
      fun i => sum_congr rfl fun k hk => by rw [hcsum i k hk]
    simp_rw [e]
    have hv : ∀ i, 11 * ((hh - bc w i : ℕ) : ℝ) + 100 * ∑ g ∈ tl m hh, w i g ≤
        110 * (∑ g ∈ tl m hh, w i g + max ((hh : ℝ) - bc w i) 0 / 10) := fun i => by
      rw [nat_sub_max]
      have : 0 ≤ ∑ g ∈ tl m hh, w i g := sum_nonneg fun g _ => h.1 i g
      linarith
    calc (n : ℝ) * (n + hh) - n * (440 * V0) ≤
          ∑ i : Fin n, ((n : ℝ) + hh -
            (11 * ((hh - bc w i : ℕ) : ℝ) + 100 * ∑ g ∈ tl m hh, w i g)) := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          have := sum_le_sum fun i (_ : i ∈ univ) => hv i
          rw [← mul_sum] at this
          linarith
      _ ≤ _ := sum_le_sum fun i _ => step1 h hhm i
  obtain ⟨sel, bk, hbk, hrow, hrowo, hchgo, hobj'⟩ :=
    pack_round (κ := 9) (elig w P hh) hn c β ord L (γ : ℝ) (440 * V0) hcle hβ0 h1 h2 h3 hobj
  -- matching interval counts with the baseline parts
  set a : Fin n → Fin (q + 1) → ℕ := fun i τ =>
    if τ.val = 0 then 1 else if bk i ∈ elig w P hh i then ivc i (bk i) (τ.val - 1) else 0 with ha
  set b : Fin n → Fin (q + 1) → ℕ := fun j τ =>
    if τ.val = 0 then 1 else ivc istar j (τ.val - 1) with hb
  have ha0 : ∀ i (τ : Fin (q + 1)), τ.val = 0 → a i τ = 1 := fun i τ h0 => by
    simp only [ha]; exact if_pos h0
  have hb0 : ∀ j (τ : Fin (q + 1)), τ.val = 0 → b j τ = 1 := fun j τ h0 => by
    simp only [hb]; exact if_pos h0
  have haS : ∀ i ∈ sel, ∀ τ : Fin (q + 1), τ.val ≠ 0 → a i τ = ivc i (bk i) (τ.val - 1) :=
    fun i hi τ h0 => by simp only [ha]; rw [if_neg h0, if_pos (hbk i hi)]
  have hbS : ∀ j (τ : Fin (q + 1)), τ.val ≠ 0 → b j τ = ivc istar j (τ.val - 1) :=
    fun j τ h0 => by simp only [hb]; rw [if_neg h0]
  have hz : ((0 : Fin (q + 1)) : ℕ) = 0 := by simp
  have hale : ∀ i τ, a i τ ≤ 9 := fun i τ => by
    by_cases h0 : τ.val = 0
    · rw [ha0 i τ h0]; omega
    · by_cases hk : bk i ∈ elig w P hh i
      · simp only [ha]; rw [if_neg h0, if_pos hk]
        exact (card_le_card (filter_subset _ _)).trans (elig_card h hk)
      · simp only [ha]; rw [if_neg h0, if_neg hk]; omega
  have hble : ∀ j τ, b j τ ≤ 9 := fun j τ => by
    by_cases h0 : τ.val = 0
    · rw [hb0 j τ h0]; omega
    · rw [hbS j τ h0]
      exact (card_le_card (filter_subset _ _)).trans (base_card h hstar j)
  have hselc : sel.card ≤ n := (card_le_univ sel).trans (by simp)
  have hrowN : ∀ I : Fin q, ∑ i ∈ sel, ivc i (bk i) I.val ≤ L I := fun I => by
    have := hrow I
    rw [sum_congr rfl fun i hi => by rw [hcS i (bk i) (hbk i hi) I]] at this
    exact_mod_cast this
  have hsuma : ∀ S ⊆ sel, ∀ τ : Fin (q + 1), τ.val ≠ 0 →
      ∑ i ∈ S, a i τ = ∑ i ∈ S, ivc i (bk i) (τ.val - 1) := fun S hS τ h0 =>
    sum_congr rfl fun i hi => haS i (hS hi) τ h0
  have hsumb : ∀ (S : Finset (Fin n)) (τ : Fin (q + 1)), τ.val ≠ 0 →
      ∑ j ∈ S, b j τ = ∑ j ∈ S, ivc istar j (τ.val - 1) := fun S τ h0 =>
    sum_congr rfl fun j _ => hbS j τ h0
  have hsum1 : ∀ (S : Finset (Fin n)) (τ : Fin (q + 1)), τ.val = 0 →
      ∑ i ∈ S, a i τ = S.card ∧ ∑ j ∈ S, b j τ = S.card := fun S τ h0 => by
    rw [sum_congr rfl fun i _ => ha0 i τ h0, sum_congr rfl fun j _ => hb0 j τ h0]
    simp
  have hab : ∀ τ, ∑ i ∈ sel, a i τ ≤ ∑ j, b j τ := fun τ => by
    by_cases h0 : τ.val = 0
    · rw [(hsum1 sel τ h0).1, (hsum1 univ τ h0).2, card_univ, Fintype.card_fin]
      exact hselc
    · rw [hsuma sel subset_rfl τ h0, hsumb univ τ h0, hpart]
      have := hrowN ⟨τ.val - 1, by have := τ.2; omega⟩
      have e : τ.val - 1 + 1 = τ.val := by omega
      simp only [hL, e] at this
      rw [e]
      exact this
  obtain ⟨sel', hsub, J, heq, hcardB⟩ := hB n sel a b hale hble hab
  have hbk' : ∀ i ∈ sel', bk i ∈ elig w P hh i := fun i hi => hbk i (hsub hi)
  have hss : sel' \ Nc ⊆ sel ∩ ord := fun i hi =>
    mem_inter.mpr ⟨hsub (mem_sdiff.mp hi).1, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩⟩
  refine ⟨sel', J, bk, hbk', ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have := heq 0
    rw [(hsum1 sel' 0 hz).1, (hsum1 J 0 hz).2] at this
    exact this
  · have := heq ⟨t + 1, by omega⟩
    rw [hsuma sel' hsub _ (by simp), hsumb J _ (by simp)] at this
    simpa using this
  · have := hrowo ⟨t, ht⟩
    rw [sum_congr rfl fun i hi => by rw [hcS i (bk i) (hbk i (mem_inter.mp hi).1) ⟨t, ht⟩]] at this
    calc _ ≤ ∑ i ∈ sel ∩ ord, (ivc i (bk i) t : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hss fun _ _ _ => Nat.cast_nonneg _
      _ ≤ _ := this
  · exact (sum_le_sum_of_subset_of_nonneg hss fun i _ _ => hβ0 i (bk i) ⟨t, ht⟩).trans
      (hchgo ⟨t, ht⟩)
  · -- the gap
    set gap := ∑ τ, (∑ j, b j τ - ∑ i ∈ sel, a i τ) with hgap
    have e1 : gap = (n - sel.card) + ∑ I : Fin q, (L I - ∑ i ∈ sel, ivc i (bk i) I.val) := by
      rw [hgap, Fin.sum_univ_succ, (hsum1 sel 0 hz).1, (hsum1 univ 0 hz).2, card_univ,
        Fintype.card_fin]
      congr 1
      refine sum_congr rfl fun I _ => ?_
      have h0 : (I.succ : Fin (q + 1)).val ≠ 0 := by simp
      rw [hsuma sel subset_rfl _ h0, hsumb univ _ h0, hpart]
      simp only [Fin.val_succ, Nat.add_sub_cancel]
      rfl
    have hgapR : (gap : ℝ) ≤ 440 * V0 + 6 * q * (1 + q * 9) := by
      have e2 : (gap : ℝ) = n - sel.card +
          ∑ I : Fin q, ((L I : ℝ) - ∑ i ∈ sel, (ivc i (bk i) I.val : ℝ)) := by
        rw [e1, Nat.cast_add, Nat.cast_sub hselc, Nat.cast_sum]
        refine congrArg _ (sum_congr rfl fun I _ => ?_)
        rw [Nat.cast_sub (hrowN I), Nat.cast_sum]
      have e3 : ∑ i ∈ sel, (1 + ∑ I, (c i (bk i) I : ℝ)) =
          sel.card + ∑ I : Fin q, ∑ i ∈ sel, (ivc i (bk i) I.val : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
        refine congrArg _ (sum_congr rfl fun I _ => sum_congr rfl fun i hi => ?_)
        rw [hcS i (bk i) (hbk i hi) I]
      rw [e2, sum_sub_distrib]
      rw [e3] at hobj'
      push_cast at hobj'
      linarith
    have hsc : sel'.card ≤ n := (card_le_card hsub).trans hselc
    have hs : n - sel'.card ≤ gap + B * gap := by
      have := card_le_card hsub
      have : (sel \ sel').card = sel.card - sel'.card := card_sdiff_of_subset hsub
      have hg0 : n - sel.card ≤ gap := by
        rw [e1]; omega
      omega
    have hs' : (n : ℝ) - sel'.card ≤ (B + 1) * gap := by
      have : ((n - sel'.card : ℕ) : ℝ) ≤ gap + B * gap := by exact_mod_cast hs
      rw [Nat.cast_sub hsc] at this
      linarith
    have hB0 : (0 : ℝ) ≤ B + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hgapR hB0
    have h90 : ((90 * (n - sel'.card) : ℕ) : ℝ) ≤ γ := by
      rw [Nat.cast_mul, Nat.cast_sub hsc]
      push_cast
      linarith
    exact_mod_cast h90

end OMA79H1
end

section
/-!
Section 3.4.3, attaching items of `M2 = tl m hh` to the patches: shares `z r ≥ 0` with
`∑ z ≤ 1` give disjoint `Z r ⊆ M2` such that every antitone nonnegative valuation has
`v(Z r) ≥ z r * v(M2) - v(first item of M2)`. Patch `r` makes the requests `1 ≤ k ≤ z r * L`
(`L = |M2|`) with boundary `hh + ⌈k / z r⌉`, and Lemma 2.4 (`prefix_hall`) serves them.
-/

open Finset

namespace OMA79H1

variable {m : ℕ}

theorem shares {p : ℕ} (hh : ℕ) (hhm : hh ≤ m) (z : Fin p → ℝ) (hz0 : ∀ r, 0 ≤ z r)
    (hz1 : ∑ r, z r ≤ 1) :
    ∃ Z : Fin p → Finset (Fin m), (∀ r, Z r ⊆ tl m hh) ∧
      (∀ r r', r ≠ r' → Disjoint (Z r) (Z r')) ∧
      ∀ r (wi : Fin m → ℝ), Antitone wi → (∀ g, 0 ≤ wi g) →
        z r * ∑ g ∈ tl m hh, wi g - ext wi hh ≤ ∑ g ∈ Z r, wi g := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ _ => disjoint_empty_left _, ?_⟩
    intro r wi _ _
    simp [ext, tl]
  set L := m - hh with hL
  have hzle : ∀ r, z r ≤ 1 := fun r =>
    (single_le_sum (fun r _ => hz0 r) (mem_univ r)).trans hz1
  set Q : Finset (Fin p × ℕ) := (univ ×ˢ Icc 1 L).filter (fun q => (q.2 : ℝ) ≤ z q.1 * L) with hQ
  set β : Fin p × ℕ → ℕ := fun q => hh + ⌈(q.2 : ℝ) / z q.1⌉₊ with hβ
  have hzpos : ∀ r (k : ℕ) (c : ℝ), 1 ≤ k → (k : ℝ) ≤ z r * c → 0 < z r := fun r k c hk h => by
    rcases (hz0 r).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  have hceil : ∀ r (k c : ℕ), 0 < z r → (⌈(k : ℝ) / z r⌉₊ ≤ c ↔ (k : ℝ) ≤ z r * c) :=
    fun r k c hz => by rw [Nat.ceil_le, div_le_iff₀ hz, mul_comm]
  have hall : ∀ b : ℕ, (Q.filter (fun q => β q ≤ b)).card ≤
      ((tl m hh).filter (fun g => g.val < b)).card := by
    intro b
    set C := min L (b - hh) with hC
    have h1 : C ≤ ((tl m hh).filter (fun g => g.val < b)).card := by
      calc C = (range C).card := (card_range C).symm
        _ ≤ _ := card_le_card_of_injOn
            (fun j => if h : hh + j < m then (⟨hh + j, h⟩ : Fin m) else ⟨0, hm⟩)
            (fun j hj => by
              have hj' : j < C := mem_range.mp hj
              have h2 : hh + j < m := by omega
              simp only [dif_pos h2, tl, mem_coe, mem_filter, mem_univ, true_and]
              omega)
            (fun j1 hj1 j2 hj2 he => by
              have h1' : j1 < C := mem_range.mp hj1
              have h2' : j2 < C := mem_range.mp hj2
              simp only [dif_pos (show hh + j1 < m by omega), dif_pos (show hh + j2 < m by omega),
                Fin.mk.injEq] at he
              omega)
    have hfib : ∀ r, ((Q.filter (fun q => β q ≤ b)).filter (fun q => q.1 = r)).card ≤
        ⌊z r * C⌋₊ := by
      intro r
      calc _ ≤ ({r} ×ˢ Icc 1 ⌊z r * C⌋₊).card := card_le_card (fun q hq => by
              simp only [hQ, mem_filter, mem_product, mem_univ, true_and, mem_Icc] at hq
              obtain ⟨⟨⟨⟨hk1, -⟩, hkz⟩, hb⟩, hr⟩ := hq
              have hz := hzpos q.1 q.2 L hk1 hkz
              have hb' : ⌈(q.2 : ℝ) / z q.1⌉₊ ≤ b - hh := by simp only [hβ] at hb; omega
              have hc := (hceil q.1 q.2 (b - hh) hz).mp hb'
              have hmin : (q.2 : ℝ) ≤ z q.1 * C := by
                rw [hC, Nat.cast_min, mul_min_of_nonneg _ _ (hz0 _)]
                exact le_min hkz hc
              rw [mem_product, mem_singleton, mem_Icc]
              exact ⟨hr, hk1, Nat.le_floor (by rw [← hr]; exact hmin)⟩)
        _ = ⌊z r * C⌋₊ := by simp
    have hcard : (Q.filter (fun q => β q ≤ b)).card ≤ C := by
      have e := card_eq_sum_card_fiberwise (s := Q.filter (fun q => β q ≤ b)) (t := univ)
        (f := Prod.fst) (fun _ _ => mem_coe.mpr (mem_univ _))
      have : ((Q.filter (fun q => β q ≤ b)).card : ℝ) ≤ C := by
        rw [e, Nat.cast_sum]
        refine (sum_le_sum fun r _ => (Nat.cast_le.mpr (hfib r)).trans
          (Nat.floor_le (mul_nonneg (hz0 r) (Nat.cast_nonneg _)))).trans ?_
        rw [← sum_mul]
        have := mul_le_mul_of_nonneg_right hz1 (Nat.cast_nonneg (α := ℝ) C)
        linarith
      exact_mod_cast this
    exact hcard.trans h1
  obtain ⟨f, hfinj, hf⟩ := prefix_hall Q β (tl m hh) hall
  set F : Fin p × ℕ → Fin m := fun q => if h : q ∈ Q then f ⟨q, h⟩ else ⟨0, hm⟩ with hFd
  have hF : ∀ q ∈ Q, F q ∈ tl m hh ∧ (F q).val < β q := fun q hq => by
    simp only [hFd, dif_pos hq]; exact hf _
  have hFinj : ∀ q1 ∈ Q, ∀ q2 ∈ Q, F q1 = F q2 → q1 = q2 := fun q1 h1 q2 h2 he => by
    simp only [hFd, dif_pos h1, dif_pos h2] at he
    exact congrArg Subtype.val (hfinj he)
  refine ⟨fun r => (Q.filter (fun q => q.1 = r)).image F, fun r g hg => ?_, fun r r' hrr => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp hg
    exact (hF q (mem_filter.mp hq).1).1
  · refine disjoint_left.mpr fun g hg hg' => ?_
    obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hg
    obtain ⟨q2, hq2, he⟩ := mem_image.mp hg'
    have := hFinj q2 (mem_filter.mp hq2).1 q1 (mem_filter.mp hq1).1 he
    exact hrr ((mem_filter.mp hq1).2.symm.trans (this ▸ (mem_filter.mp hq2).2))
  intro r wi hw hw0
  set c : ℕ → ℝ := fun k => (if hh ≤ k then z r else 0) - (if k = hh then 1 else 0) with hcd
  have hcs : ∀ k, ∑ j ∈ range k, c j = if hh < k then z r * ((k : ℝ) - hh) - 1 else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      simp only [hcd]
      split_ifs <;> first | omega | (push_cast; ring) | skip
      all_goals (subst_vars; push_cast; ring)
  have hc : ∀ k, k ≤ m → ∑ j ∈ range k, c j ≤
      (((Q.filter (fun q => q.1 = r)).image F).filter (fun g => g.val < k)).card := by
    intro k hk
    rw [hcs k]
    split_ifs with hk'
    · set N := ⌊z r * ((k - hh : ℕ) : ℝ)⌋₊ with hN
      have hlt : z r * ((k : ℝ) - hh) - 1 < N := by
        have := Nat.lt_floor_add_one (z r * ((k - hh : ℕ) : ℝ))
        rw [← hN, Nat.cast_sub hk'.le] at this
        linarith
      have hmem : ∀ k'' ∈ Icc 1 N, (r, k'') ∈ Q ∧ β (r, k'') ≤ k := fun k'' hk'' => by
        have hk1 := (mem_Icc.mp hk'').1
        have hkz : (k'' : ℝ) ≤ z r * ((k - hh : ℕ) : ℝ) :=
          (Nat.le_floor_iff (mul_nonneg (hz0 r) (Nat.cast_nonneg _))).mp (mem_Icc.mp hk'').2
        have hzr := hzpos r k'' _ hk1 hkz
        have hx : (k'' : ℝ) ≤ ((k - hh : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_right (hzle r) (Nat.cast_nonneg (α := ℝ) (k - hh))
          linarith
        have hx' : k'' ≤ k - hh := by exact_mod_cast hx
        refine ⟨?_, ?_⟩
        · rw [hQ, mem_filter, mem_product, mem_Icc]
          refine ⟨⟨mem_univ _, hk1, by omega⟩, hkz.trans ?_⟩
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show k - hh ≤ L by omega)) (hz0 r)
        · have := (hceil r k'' (k - hh) hzr).mpr hkz
          simp only [hβ]
          omega
      have hNc : N ≤ (((Q.filter (fun q => q.1 = r)).image F).filter (fun g => g.val < k)).card := by
        calc N = (Icc 1 N).card := by simp
          _ ≤ _ := card_le_card_of_injOn (fun k'' => F (r, k''))
              (fun k'' hk'' => by
                obtain ⟨hQ', hβk⟩ := hmem k'' hk''
                rw [mem_coe, mem_filter, mem_image]
                exact ⟨⟨(r, k''), mem_filter.mpr ⟨hQ', rfl⟩, rfl⟩,
                  lt_of_lt_of_le (hF _ hQ').2 hβk⟩)
              (fun k1 hk1 k2 hk2 he =>
                (Prod.ext_iff.mp (hFinj _ (hmem k1 hk1).1 _ (hmem k2 hk2).1 he)).2)
      have := (Nat.cast_le (α := ℝ)).mpr hNc
      linarith
    · exact Nat.cast_nonneg _
  have hab := abel_fin hw hw0 _ c hc
  have e1 : ∑ k ∈ range m, ext wi k * c k = z r * ∑ k ∈ range m, (if hh ≤ k then ext wi k else 0) -
      ∑ k ∈ range m, (if k = hh then ext wi k else 0) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [hcd]
    split_ifs <;> ring
  have e2 : ∑ k ∈ range m, (if hh ≤ k then ext wi k else 0) = ∑ g ∈ tl m hh, wi g := by
    rw [sum_range_ext, tl, sum_filter]
    simp only [ext_val]
  have e3 : ∑ k ∈ range m, (if k = hh then ext wi k else 0) ≤ ext wi hh := by
    rw [sum_ite_eq']
    split_ifs
    exacts [le_rfl, ext_nonneg hw0 hh]
  rw [e1, e2] at hab
  linarith

end OMA79H1
end

section
/-!
Section 3.4.3, final assignment: bundles are the selected eligible parts (`inl i`) and the kept
baseline parts (`inr j`). Patches are the eligible parts of consensus agents and the baseline
parts. Matched ordinary agents keep their part, unmatched ordinary agents choose patches first,
consensus agents take the rest.
-/

open Finset

namespace OMA79H1

variable {n m : ℕ} {w : Fin n → Fin m → ℝ} {P : Fin n → Fin m → Fin n}

def bX (sel' J : Finset (Fin n)) : Finset (Fin n ⊕ Fin n) := sel'.disjSum (univ \ J)

def bIt (P : Fin n → Fin m → Fin n) (hh : ℕ) (bk : Fin n → Fin n) (istar : Fin n) :
    Fin n ⊕ Fin n → Finset (Fin m) :=
  Sum.elim (fun i => itmS P hh i (bk i)) (fun j => itmS P hh istar j)

def bO (Nc : Finset (Fin n)) : Fin n ⊕ Fin n → Prop := Sum.elim (fun i => i ∉ Nc) (fun _ => False)

noncomputable def bBd (w : Fin n → Fin m → ℝ) (st : ℕ → ℕ) (q : ℕ) : Fin n ⊕ Fin n → Fin m → ℕ :=
  Sum.elim (fun i g => bnd (lv (w i)) (st (tix st q g.val))
    (st (tix st q g.val + 1) - st (tix st q g.val)) g.val) (fun _ _ => 0)

theorem moved_val {wi wj : Fin m → ℝ} (hi : ∀ g, 0 ≤ wi g) (S : Finset (Fin m))
    (φ : Fin m → Fin m) (hinj : Set.InjOn φ S) (hbig : ∀ g ∈ S, 1 / 10 < wj g)
    (hlv : ∀ g ∈ S, lv wj g.val ≤ lv wi (φ g).val) :
    9 / 10 * ∑ g ∈ S, wj g ≤ ∑ g ∈ S.image φ, wi g := by
  rw [sum_image hinj, mul_sum]
  exact sum_le_sum fun g hg => lv_cmp hi (hbig g hg) (hlv g hg)

theorem part_count {hh : ℕ} {st : ℕ → ℕ} (i : Fin n) (t : ℕ) (hle : st (t + 1) ≤ hh)
    (hhm : hh ≤ m) :
    ∑ k, ((itmS P hh i k).filter (fun g => g ∈ Iv st t)).card = st (t + 1) - st t := by
  classical
  rw [← card_Iv t (hle.trans hhm), card_eq_sum_card_fiberwise (s := Iv st t) (t := univ)
    (f := P i) (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun k _ => congrArg card ?_
  ext g
  simp only [itmS, mmsB, Iv, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
  · rintro ⟨h3, h1⟩; exact ⟨⟨h1, by omega⟩, h3⟩

theorem ext_small (h : NIDO n m w P) {i : Fin n} {hh : ℕ} (hi : bc w i = hh) :
    ext (w i) hh ≤ 1 / 10 := by
  unfold ext
  split_ifs with hlt
  · by_contra hc
    have := (big_iff h i ⟨hh, hlt⟩).mp (lt_of_not_ge hc)
    simp only [hi] at this
    exact lt_irrefl _ this
  · norm_num

theorem ext_le_one (h : NIDO n m w P) (i : Fin n) (hh : ℕ) : ext (w i) hh ≤ 1 := by
  unfold ext
  split_ifs
  · exact good_le_one h i _
  · norm_num

theorem m1_add_m2 (h : NIDO n m w P) (i : Fin n) (hh : ℕ) :
    ∑ g ∈ univ.filter (fun g : Fin m => g.val < hh), w i g + ∑ g ∈ tl m hh, w i g = n := by
  rw [← total_w h i, ← sum_filter_add_sum_filter_not univ (fun g : Fin m => g.val < hh) (w i)]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext g
  simp [tl]

set_option maxHeartbeats 4000000 in
theorem assemble (h : NIDO n m w P) (hn : 0 < n) {hh : ℕ} (hhm : hh ≤ m) {V0 : ℝ}
    (hsum : ∑ i, (∑ g ∈ tl m hh, w i g + max ((hh : ℝ) - bc w i) 0 / 10) ≤ 4 * n * V0)
    {q K : ℕ} {st F : ℕ → ℕ} (hst : Monotone st) (hst0 : st 0 = 0)
    (hst1 : ∀ t, q ≤ t → st t = hh)
    (hmk : ∀ t, 2 * marks (fun i => lv (w i)) (st t) (st (t + 1)) < n)
    {Nc : Finset (Fin n)} {γ : ℕ} (hNc : Nc.card = γ) (hγ1 : 1 ≤ γ)
    (hNcA : ∀ i ∈ Nc, bc w i = hh)
    (hfront : ∀ t, ∀ i ∈ Nc, ∀ k, st t ≤ k → k < st (t + 1) → k < st t + K → lv (w i) k = F t)
    (hK : 36 * γ ≤ K) {B : ℕ}
    (hB : ∀ (n : ℕ) (sel : Finset (Fin n)) (a b : Fin n → Fin (q + 1) → ℕ),
      (∀ i t, a i t ≤ 9) → (∀ j t, b j t ≤ 9) → (∀ t, ∑ i ∈ sel, a i t ≤ ∑ j, b j t) →
      ∃ sel' ⊆ sel, ∃ J : Finset (Fin n), (∀ t, ∑ i ∈ sel', a i t = ∑ j ∈ J, b j t) ∧
        (sel \ sel').card ≤ B * ∑ t, (∑ j, b j t - ∑ i ∈ sel, a i t))
    (hγ : 90 * (B + 1) * (440 * V0 + 6 * q * (1 + q * 9)) ≤ γ) (hγn : 200 * γ ≤ n) :
    ∃ a : Fin m → Fin n, ∀ i, 4 / 5 ≤ bundle (w i) a i := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have e := total_w h ⟨0, hn⟩
    rw [Fin.sum_univ_zero] at e
    linarith
  have hstle : ∀ t, st t ≤ hh := fun t =>
    (hst (le_max_left t q)).trans (hst1 _ (le_max_right _ _)).le
  have hqh : st q = hh := hst1 q le_rfl
  have hanti : ∀ i, Antitone (lv (w i)) := fun i => lv_anti (h.2.1 i) (h.1 i)
  obtain ⟨istar, hsNc, hsmin⟩ := exists_min_image Nc (fun i => ∑ g ∈ tl m hh, w i g)
    (card_pos.mp (by omega))
  have hstar := hNcA istar hsNc
  obtain ⟨sel', J, bk, hbk', hcardJ, hmatch, hordd, hchg, h90⟩ :=
    select_stage h hn hhm hsum hst hst0 hst1 hmk hNc hstar hB hγ
  -- the bundles
  have hitM1 : ∀ x, ∀ g ∈ bIt P hh bk istar x, g.val < hh := by
    intro x g hg
    rcases x with i | j
    · exact (mem_filter.mp hg).2
    · exact (mem_filter.mp hg).2
  have hinlX : ∀ i, Sum.inl i ∈ bX sel' J ↔ i ∈ sel' := fun i => by simp [bX]
  have hit9 : ∀ x ∈ bX sel' J, (bIt P hh bk istar x).card ≤ 9 := by
    intro x hx
    rcases x with i | j
    · exact elig_card h (hbk' i ((hinlX i).mp hx))
    · exact base_card h hstar j
  have hXO : (bX sel' J).filter (bO Nc) = (sel' \ Nc).disjSum ∅ := by
    ext x; rw [mem_filter]; rcases x with i | j <;> simp [bX, bO]
  set R := (bX sel' J).filter (fun x => ¬ bO Nc x) with hRdef
  have hR : R = (sel' ∩ Nc).disjSum (univ \ J) := by
    ext x; rw [hRdef, mem_filter]; rcases x with i | j <;> simp [bX, bO]
  have hRX : ∀ x ∈ R, x ∈ bX sel' J := fun x hx => (mem_filter.mp hx).1
  have hRO : ∀ x ∈ R, ¬ bO Nc x := fun x hx => (mem_filter.mp hx).2
  have hcount : ∀ t < q, ∑ x ∈ bX sel' J, ((bIt P hh bk istar x).filter
      (fun g => g ∈ Iv st t)).card = st (t + 1) - st t := by
    intro t ht
    rw [bX, sum_disjSum]
    simp only [bIt, Sum.elim_inl, Sum.elim_inr]
    rw [hmatch t ht, ← part_count istar t (hstle (t + 1)) hhm, ← sum_sdiff (subset_univ J)]
    exact add_comm _ _
  have hshort : ∀ t < q, ∑ x ∈ (bX sel' J).filter (bO Nc),
      ∑ g ∈ (bIt P hh bk istar x).filter (fun g => g ∈ Iv st t),
      (if bBd w st q x g < st (t + 1) - st t then 1 / (bBd w st q x g : ℝ) else 0) ≤ 1 / 2 := by
    intro t ht
    rw [hXO, sum_disjSum, sum_empty, add_zero]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun g hg => ?_))
      (hchg t ht)
    have hgt : g ∈ (Iv st t : Finset (Fin m)) := (mem_filter.mp hg).2
    have h2 := (mem_filter.mp hgt).2
    have e : tix st q g.val = t := tix_eq hst ht h2.1 h2.2
    simp only [bBd, Sum.elim_inl, e, chg]
  have hpos : ∀ x ∈ bX sel' J, bO Nc x → ∀ g ∈ bIt P hh bk istar x, 1 ≤ bBd w st q x g := by
    intro x _ hOx g hg
    rcases x with i | j
    · have hg' : g.val < st q := by rw [hqh]; exact hitM1 _ g hg
      obtain ⟨hgt, _⟩ := tix_mem hst hst0 hg'
      have h2 := (mem_filter.mp hgt).2
      have := bnd_ge (ℓ := lv (w i)) h2.1 (by omega :
        g.val < st (tix st q g.val) + (st (tix st q g.val + 1) - st (tix st q g.val)))
      simp only [bBd, Sum.elim_inl]
      omega
    · exact absurd hOx (by simp [bO])
  obtain ⟨f, hfinj, hfprop, hfval⟩ := assign_m1 hst hst0 hm (by rw [hqh]; exact hhm)
    (bX sel' J) (bIt P hh bk istar) (fun x _ g hg => by rw [hqh]; exact hitM1 x g hg)
    (bO Nc) (bBd w st q) hcount hpos hshort
  -- counting
  have hsplitc : ∀ t < q, ∑ y ∈ R, ((bIt P hh bk istar y).filter (fun g => g ∈ Iv st t)).card +
      ∑ i ∈ sel' \ Nc, ((itmS P hh i (bk i)).filter (fun g => g ∈ Iv st t)).card =
      st (t + 1) - st t := by
    intro t ht
    have e := sum_filter_add_sum_filter_not (bX sel' J) (bO Nc)
      (fun x => ((bIt P hh bk istar x).filter (fun g => g ∈ Iv st t)).card)
    rw [hXO, sum_disjSum, sum_empty, add_zero, hcount t ht] at e
    rw [hRdef]
    have e2 : ∑ i ∈ sel' \ Nc, ((bIt P hh bk istar (Sum.inl i)).filter (fun g => g ∈ Iv st t)).card =
        ∑ i ∈ sel' \ Nc, ((itmS P hh i (bk i)).filter (fun g => g ∈ Iv st t)).card := rfl
    omega
  have hpδ : ∀ t < q, (γ : ℝ) / n * ((st (t + 1) - st t : ℕ) : ℝ) ≤
      ∑ y ∈ R, (((bIt P hh bk istar y).filter (fun g => g ∈ Iv st t)).card : ℝ) := by
    intro t ht
    have e := hsplitc t ht
    have e' : (∑ y ∈ R, (((bIt P hh bk istar y).filter (fun g => g ∈ Iv st t)).card : ℝ)) +
        ∑ i ∈ sel' \ Nc, (((itmS P hh i (bk i)).filter (fun g => g ∈ Iv st t)).card : ℝ) =
        ((st (t + 1) - st t : ℕ) : ℝ) := by exact_mod_cast e
    have := hordd t ht
    linarith
  have hRc0 : R.card = (sel' ∩ Nc).card + (n - J.card) := by
    rw [hR, card_disjSum, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  set U0 := (univ \ Nc) \ sel' with hU0
  have hU0c : U0.card + (sel' \ Nc).card + γ = n := by
    have e1 := card_sdiff_add_card_inter (univ \ Nc) sel'
    have e2 : (univ \ Nc) ∩ sel' = sel' \ Nc := by
      ext i; simp only [mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    rw [e2, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hNc] at e1
    have : γ ≤ n := hNc ▸ (card_le_univ Nc).trans (by simp)
    rw [← hU0] at e1
    omega
  have hsel := card_inter_add_card_sdiff sel' Nc
  have hJn : J.card ≤ n := (card_le_univ J).trans (by simp)
  have hselNc : (sel' ∩ Nc).card ≤ γ := hNc ▸ card_le_card inter_subset_right
  have hRc : R.card = γ + U0.card := by omega
  have hu : 90 * U0.card ≤ γ := by omega
  have hpc9 : ∀ t, ∑ y ∈ R, ((bIt P hh bk istar y).filter (fun g => g ∈ Iv st t)).card ≤
      9 * R.card := fun t => by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun y hy => (card_le_card (filter_subset _ _)).trans (hit9 y (hRX y hy))
  have hK2 : ∀ t, 2 * ∑ y ∈ R, ((bIt P hh bk istar y).filter (fun g => g ∈ Iv st t)).card ≤ K :=
    fun t => by have := hpc9 t; omega
  -- facts on the assignment
  have hF : ∀ x ∈ bX sel' J, ∀ g ∈ bIt P hh bk istar x, ∃ t < q,
      g ∈ (Iv st t : Finset (Fin m)) ∧ f x g ∈ (Iv st t : Finset (Fin m)) ∧
      (bO Nc x → (f x g).val < st t + bBd w st q x g) ∧
      (¬ bO Nc x → (f x g).val < st t + K) ∧ tix st q g.val = t := by
    intro x hx g hg
    have hg' : g.val < st q := by rw [hqh]; exact hitM1 _ g hg
    obtain ⟨hgt, htq⟩ := tix_mem hst hst0 hg'
    obtain ⟨h1, h2, h3⟩ := hfprop x hx g hg _ hgt
    refine ⟨_, htq, hgt, h1, h2, fun hO => ?_, rfl⟩
    have := h3 hO
    have := hK2 (tix st q g.val)
    rw [← hRdef] at *
    omega
  have hfM1 : ∀ x ∈ bX sel' J, ∀ g ∈ bIt P hh bk istar x, (f x g).val < hh := by
    intro x hx g hg
    obtain ⟨t, _, _, hft, -⟩ := hF x hx g hg
    have := (mem_filter.mp hft).2
    have := hstle (t + 1)
    omega
  have hfinjOn : ∀ x ∈ bX sel' J, Set.InjOn (f x) (bIt P hh bk istar x) :=
    fun x hx g hg g' hg' he => (hfinj x hx x hx g hg g' hg' he).2
  -- shares of `M2`
  set Vs := ∑ g ∈ tl m hh, w istar g with hVs
  have hVs0 : 0 ≤ Vs := sum_nonneg fun g _ => h.1 istar g
  have hθ0 : ∀ j, 0 ≤ m2v w P hh istar j := fun j => m2v_nonneg h hh istar j
  have hθV : ∀ j, m2v w P hh istar j ≤ Vs := fun j => by
    rw [hVs, ← sum_m2v hh istar]
    exact single_le_sum (fun k _ => hθ0 k) (mem_univ j)
  set zz : Fin n ⊕ Fin n → ℝ := fun x => if x ∈ R then
    Sum.elim (fun _ => 10 / (n : ℝ)) (fun j => 10 / n + 9 / 10 * (m2v w P hh istar j / Vs)) x
    else 0 with hzz
  have hzz0 : ∀ x, 0 ≤ zz x := fun x => by
    simp only [hzz]
    split_ifs
    · rcases x with i | j
      · simp only [Sum.elim_inl]; positivity
      · simp only [Sum.elim_inr]
        have := div_nonneg (hθ0 j) hVs0
        positivity
    · exact le_rfl
  have hzzR : ∀ x ∈ R, 10 / (n : ℝ) ≤ zz x := fun x hx => by
    simp only [hzz, if_pos hx]
    rcases x with i | j
    · simp only [Sum.elim_inl]; exact le_rfl
    · simp only [Sum.elim_inr]
      have := div_nonneg (hθ0 j) hVs0
      linarith
  have hzz1 : ∑ x, zz x ≤ 1 := by
    have e1 : ∑ x, zz x = ∑ x ∈ R, Sum.elim (fun _ => 10 / (n : ℝ))
        (fun j => 10 / n + 9 / 10 * (m2v w P hh istar j / Vs)) x := by
      simp only [hzz]
      rw [sum_ite_mem, univ_inter]
    have hθs : ∑ j ∈ univ \ J, m2v w P hh istar j / Vs ≤ 1 := by
      rw [← sum_div]
      rcases eq_or_lt_of_le hVs0 with hV | hV
      · rw [← hV, div_zero]; norm_num
      · rw [div_le_one hV, hVs, ← sum_m2v hh istar]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hθ0 k
    rw [e1, hR, sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc : (((sel' ∩ Nc).card : ℕ) : ℝ) + ((univ \ J).card : ℕ) ≤ 2 * γ := by
      have : (sel' ∩ Nc).card + (univ \ J).card = R.card := by rw [hR, card_disjSum]
      have h2 : (sel' ∩ Nc).card + (univ \ J).card ≤ 2 * γ := by omega
      exact_mod_cast h2
    have hγn' : (200 * γ : ℝ) ≤ n := by exact_mod_cast hγn
    have h10 : (((sel' ∩ Nc).card : ℕ) : ℝ) * (10 / n) + ((univ \ J).card : ℕ) * (10 / n) ≤ 1 / 10 := by
      rw [← add_mul, mul_div_assoc', div_le_iff₀ hn']
      nlinarith
    nlinarith
  set z : Fin (n + n) → ℝ := fun r => zz (finSumFinEquiv.symm r) with hz
  have hz1 : ∑ r, z r ≤ 1 := by
    rw [hz, Fintype.sum_equiv finSumFinEquiv.symm _ zz (fun r => rfl)]
    exact hzz1
  obtain ⟨Z, hZsub, hZdisj, hZval⟩ := shares hh hhm z (fun r => hzz0 _) hz1
  have hZ' : ∀ x (wi : Fin m → ℝ), Antitone wi → (∀ g, 0 ≤ wi g) →
      zz x * ∑ g ∈ tl m hh, wi g - ext wi hh ≤ ∑ g ∈ Z (finSumFinEquiv x), wi g := by
    intro x wi h1 h2
    have := hZval (finSumFinEquiv x) wi h1 h2
    simp only [hz, Equiv.symm_apply_apply] at this
    exact this
  -- completed bundles
  set full : Fin n ⊕ Fin n → Finset (Fin m) := fun x =>
    (bIt P hh bk istar x).image (f x) ∪ Z (finSumFinEquiv x) with hfull
  have hdisjM : ∀ x ∈ bX sel' J, ∀ y, Disjoint ((bIt P hh bk istar x).image (f x))
      (Z (finSumFinEquiv y)) := by
    intro x hx y
    rw [disjoint_left]
    intro g hg hgZ
    obtain ⟨g0, hg0, rfl⟩ := mem_image.mp hg
    have h1 := hfM1 x hx g0 hg0
    have h2 := (mem_filter.mp (hZsub _ hgZ)).2
    omega
  have hfullval : ∀ x ∈ bX sel' J, ∀ i, ∑ g ∈ full x, w i g =
      ∑ g ∈ bIt P hh bk istar x, w i (f x g) + ∑ g ∈ Z (finSumFinEquiv x), w i g := by
    intro x hx i
    rw [hfull]
    dsimp only
    rw [sum_union (hdisjM x hx x), sum_image (hfinjOn x hx)]
  have hfulldisj : ∀ x ∈ bX sel' J, ∀ y ∈ bX sel' J, x ≠ y → Disjoint (full x) (full y) := by
    intro x hx y hy hxy
    rw [hfull]
    dsimp only
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_, hdisjM x hx y⟩,
      disjoint_union_right.mpr ⟨(hdisjM y hy x).symm, hZdisj _ _ ?_⟩⟩
    · rw [disjoint_left]
      intro g hg hg'
      obtain ⟨g0, hg0, rfl⟩ := mem_image.mp hg
      obtain ⟨g1, hg1, he⟩ := mem_image.mp hg'
      exact hxy (hfinj x hx y hy g0 hg0 g1 hg1 he.symm).1
    · exact fun he => hxy (finSumFinEquiv.injective he)
  have hext1 : ∀ i, ext (w i) hh ≤ 1 := fun i => ext_le_one h i hh
  -- matched ordinary agents
  have hV1 : ∀ i ∈ sel' \ Nc, 4 / 5 ≤ ∑ g ∈ full (Sum.inl i), w i g := by
    intro i hi
    have hiX : Sum.inl i ∈ bX sel' J := (hinlX i).mpr (mem_sdiff.mp hi).1
    have hOi : bO Nc (Sum.inl i) := (mem_sdiff.mp hi).2
    have hk := hbk' i (mem_sdiff.mp hi).1
    have hmv := moved_val (h.1 i) (itmS P hh i (bk i)) (f (Sum.inl i)) (hfinjOn _ hiX)
      (fun g hg => elig_big hk hg) (fun g hg => by
        obtain ⟨t, _, hgt, _, h1, -, htix⟩ := hF _ hiX g hg
        have hb := h1 hOi
        simp only [bBd, Sum.elim_inl, htix] at hb
        have h2 := (mem_filter.mp hgt).2
        exact bnd_prefix (hanti i) h2.1 (by omega) hb)
    have hv := elig_val h hk
    have hsub : ∑ g ∈ (itmS P hh i (bk i)).image (f (Sum.inl i)), w i g ≤
        ∑ g ∈ full (Sum.inl i), w i g :=
      sum_le_sum_of_subset_of_nonneg subset_union_left fun g _ _ => h.1 i g
    linarith
  -- consensus agents
  have hlvR : ∀ x ∈ R, ∀ g ∈ bIt P hh bk istar x, ∀ i ∈ Nc, ∀ j0 ∈ Nc,
      lv (w j0) g.val ≤ lv (w i) (f x g).val := by
    intro x hx g hg i hi j0 hj0
    obtain ⟨t, _, hgt, hft, -, h2, -⟩ := hF x (hRX x hx) g hg
    have hK' := h2 (hRO x hx)
    have hf2 := (mem_filter.mp hft).2
    have hg2 := (mem_filter.mp hgt).2
    have e1 := hfront t i hi _ hf2.1 hf2.2 hK'
    have e2 := hfront t j0 hj0 (st t) le_rfl (by omega) (by omega)
    have := hanti j0 hg2.1
    omega
  have hV2 : ∀ i ∈ Nc, ∀ x ∈ R, 4 / 5 ≤ ∑ g ∈ full x, w i g := by
    intro i hi x hx
    rw [hfullval x (hRX x hx) i]
    have hZn : 0 ≤ ∑ g ∈ Z (finSumFinEquiv x), w i g := sum_nonneg fun g _ => h.1 i g
    rcases x with i' | j
    · have hi' : i' ∈ sel' ∩ Nc := by
        have := hx; rw [hR] at this; simpa using this
      have hk := hbk' i' (mem_inter.mp hi').1
      have hmv := moved_val (h.1 i) (itmS P hh i' (bk i')) (f (Sum.inl i'))
        (hfinjOn _ (hRX _ hx)) (fun g hg => elig_big hk hg)
        (fun g hg => hlvR _ hx g hg i hi i' (mem_inter.mp hi').2)
      have hinj' : Set.InjOn (f (Sum.inl i')) (itmS P hh i' (bk i')) := hfinjOn _ (hRX _ hx)
      rw [sum_image hinj'] at hmv
      have hv := elig_val h hk
      have : ∑ g ∈ bIt P hh bk istar (Sum.inl i'), w i (f (Sum.inl i') g) =
          ∑ g ∈ itmS P hh i' (bk i'), w i (f (Sum.inl i') g) := rfl
      linarith
    · have hmv := moved_val (h.1 i) (itmS P hh istar j) (f (Sum.inr j))
        (hfinjOn _ (hRX _ hx)) (fun g hg => base_big h hstar (mem_filter.mp hg).2)
        (fun g hg => hlvR _ hx g hg i hi istar hsNc)
      have hinj' : Set.InjOn (f (Sum.inr j)) (itmS P hh istar j) := hfinjOn _ (hRX _ hx)
      rw [sum_image hinj'] at hmv
      have hv := itm_add_m2 h hh istar j
      have hZ := hZ' (Sum.inr j) (w i) (h.2.1 i) (h.1 i)
      have hzj : zz (Sum.inr j) = 10 / n + 9 / 10 * (m2v w P hh istar j / Vs) := by
        simp only [hzz, if_pos hx, Sum.elim_inr]
      rw [hzj] at hZ
      have hvi : Vs ≤ ∑ g ∈ tl m hh, w i g := hsmin i hi
      have hvi0 : 0 ≤ ∑ g ∈ tl m hh, w i g := hVs0.trans hvi
      have key : m2v w P hh istar j ≤ m2v w P hh istar j / Vs * ∑ g ∈ tl m hh, w i g := by
        rcases eq_or_lt_of_le hVs0 with hV | hV
        · have : m2v w P hh istar j = 0 := le_antisymm ((hθV j).trans hV.symm.le) (hθ0 j)
          rw [this]; simp
        · rw [div_mul_eq_mul_div, le_div_iff₀ hV]
          exact mul_le_mul_of_nonneg_left hvi (hθ0 j)
      have h10 : 0 ≤ 10 / (n : ℝ) * ∑ g ∈ tl m hh, w i g := by positivity
      have hex := ext_small h (hNcA i hi)
      have : ∑ g ∈ bIt P hh bk istar (Sum.inr j), w i (f (Sum.inr j) g) =
          ∑ g ∈ itmS P hh istar j, w i (f (Sum.inr j) g) := rfl
      nlinarith
  -- unmatched ordinary agents
  have hM1le : ∀ i, ∀ x ∈ bX sel' J, ∑ g ∈ bIt P hh bk istar x, w i (f x g) ≤ 9 := by
    intro i x hx
    calc _ ≤ ∑ _g ∈ bIt P hh bk istar x, (1 : ℝ) := sum_le_sum fun g _ => good_le_one h i _
      _ = (bIt P hh bk istar x).card := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 9 := by exact_mod_cast hit9 x hx
  have hM2 : ∀ i, ∀ x ∈ R, (∑ g ∈ tl m hh, w i g) / n - 1 / 10 ≤
      ∑ g ∈ Z (finSumFinEquiv x), w i g := by
    intro i x hx
    have hZ := hZ' x (w i) (h.2.1 i) (h.1 i)
    have hV0 : 0 ≤ ∑ g ∈ tl m hh, w i g := sum_nonneg fun g _ => h.1 i g
    have hZn : 0 ≤ ∑ g ∈ Z (finSumFinEquiv x), w i g := sum_nonneg fun g _ => h.1 i g
    have h1 := mul_le_mul_of_nonneg_right (hzzR x hx) hV0
    have h2 := hext1 i
    have e : (∑ g ∈ tl m hh, w i g) / n = 1 / 10 * (10 / n * ∑ g ∈ tl m hh, w i g) := by
      field_simp
    rw [e]
    linarith
  have hV5 : ∀ i, (γ : ℝ) / n * ∑ g ∈ univ.filter (fun g : Fin m => g.val < hh), w i g ≤
      ∑ x ∈ R, ∑ g ∈ bIt P hh bk istar x, w i (f x g) := by
    intro i
    have hδ0 : (0 : ℝ) ≤ γ / n := by positivity
    have hδ : (γ : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn']
      have : (200 * γ : ℝ) ≤ n := by exact_mod_cast hγn
      linarith
    have e1 : ∑ x ∈ R, ∑ g ∈ bIt P hh bk istar x, w i (f x g) =
        ∑ t ∈ range q, ∑ x ∈ R, ∑ g ∈ (bIt P hh bk istar x).filter (fun g => g ∈ Iv st t),
          w i (f x g) := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      exact (sum_iv hst hst0 q _ (fun g hg => by rw [hqh]; exact hitM1 x g hg) _).symm
    have e2 : ∑ g ∈ univ.filter (fun g : Fin m => g.val < hh), w i g =
        ∑ t ∈ range q, ∑ g ∈ (Iv st t : Finset (Fin m)), w i g := by
      rw [← sum_iv hst hst0 q (univ.filter (fun g : Fin m => g.val < hh))
        (fun g hg => by rw [hqh]; exact (mem_filter.mp hg).2) (w i)]
      refine sum_congr rfl fun t _ => sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [Iv, mem_filter, mem_univ, true_and]
      have := hstle (t + 1)
      constructor
      · intro hg; exact hg.2
      · intro hg; exact ⟨by omega, hg⟩
    rw [e1, e2, mul_sum]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.mp ht
    exact hfval t ht' (w i) (γ / n) (h.2.1 i) (h.1 i) hδ0 hδ (hpδ t ht')
  have hH1 : ∀ i ∈ U0, ∀ T ⊆ R, T.card < U0.card →
      ∃ r ∈ R, r ∉ T ∧ 4 / 5 ≤ ∑ g ∈ full r, w i g := by
    intro i _ T hT hTc
    by_contra hcon
    push Not at hcon
    have hγT : γ ≤ (R \ T).card := by rw [card_sdiff_of_subset hT]; omega
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hγT
    have hSR : S ⊆ R := hS.trans sdiff_subset
    have hSne : S.Nonempty := card_pos.mp (by omega)
    have hlt : ∑ x ∈ S, ∑ g ∈ full x, w i g < ∑ _x ∈ S, (4 / 5 : ℝ) :=
      sum_lt_sum_of_nonempty hSne fun x hx =>
        hcon x (mem_sdiff.mp (hS hx)).1 (mem_sdiff.mp (hS hx)).2
    rw [sum_const, hSc, nsmul_eq_mul] at hlt
    have e1 : ∑ x ∈ S, ∑ g ∈ full x, w i g = ∑ x ∈ S, ∑ g ∈ bIt P hh bk istar x, w i (f x g) +
        ∑ x ∈ S, ∑ g ∈ Z (finSumFinEquiv x), w i g := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => hfullval x (hRX x (hSR hx)) i
    have e2 := sum_sdiff hSR (f := fun x => ∑ g ∈ bIt P hh bk istar x, w i (f x g))
    have hRS : (R \ S).card = U0.card := by rw [card_sdiff_of_subset hSR]; omega
    have e3 : ∑ x ∈ R \ S, ∑ g ∈ bIt P hh bk istar x, w i (f x g) ≤ 9 * U0.card := by
      calc _ ≤ ∑ _x ∈ R \ S, (9 : ℝ) :=
            sum_le_sum fun x hx => hM1le i x (hRX x (mem_sdiff.mp hx).1)
        _ = 9 * U0.card := by rw [sum_const, nsmul_eq_mul, hRS]; ring
    have e4 : ∑ _x ∈ S, ((∑ g ∈ tl m hh, w i g) / n - 1 / 10) ≤
        ∑ x ∈ S, ∑ g ∈ Z (finSumFinEquiv x), w i g :=
      sum_le_sum fun x hx => hM2 i x (hSR hx)
    rw [sum_const, hSc, nsmul_eq_mul] at e4
    have h5 := hV5 i
    have h6 := m1_add_m2 h i hh
    have h7 : (γ : ℝ) / n * (∑ g ∈ univ.filter (fun g : Fin m => g.val < hh), w i g +
        ∑ g ∈ tl m hh, w i g) = γ := by
      rw [h6]; field_simp
    have hu' : (90 * U0.card : ℝ) ≤ γ := by exact_mod_cast hu
    have h8 : (γ : ℝ) * ((∑ g ∈ tl m hh, w i g) / n - 1 / 10) =
        (γ : ℝ) / n * ∑ g ∈ tl m hh, w i g - γ / 10 := by ring
    nlinarith
  have : Inhabited (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  obtain ⟨g1, hg1, hg1inj⟩ := greedy (fun i x => 4 / 5 ≤ ∑ g ∈ full x, w i g) R U0 hH1
  have hH2 : ∀ i ∈ Nc, ∀ T ⊆ R, T.card < Nc.card →
      ∃ r ∈ R, r ∉ T ∧ r ∉ U0.image g1 := by
    intro i _ T _ hTc
    have : (T ∪ U0.image g1).card < R.card :=
      (card_union_le _ _).trans_lt (by have := card_image_le (s := U0) (f := g1); omega)
    obtain ⟨r, hrR, hrn⟩ := exists_mem_notMem_of_card_lt_card this
    exact ⟨r, hrR, fun h' => hrn (mem_union_left _ h'), fun h' => hrn (mem_union_right _ h')⟩
  obtain ⟨g2, hg2, hg2inj⟩ := greedy (fun _ x => x ∉ U0.image g1) R Nc hH2
  -- the final bundles
  set ξ : Fin n → Fin n ⊕ Fin n := fun i =>
    if i ∈ sel' \ Nc then Sum.inl i else if i ∈ Nc then g2 i else g1 i with hξ
  have hU0mem : ∀ i, i ∉ sel' \ Nc → i ∉ Nc → i ∈ U0 := fun i h1 h2 => by
    rw [hU0, mem_sdiff, mem_sdiff]
    exact ⟨⟨mem_univ _, h2⟩, fun h3 => h1 (mem_sdiff.mpr ⟨h3, h2⟩)⟩
  have hξX : ∀ i, ξ i ∈ bX sel' J := fun i => by
    simp only [hξ]
    split_ifs with h1 h2
    · exact (hinlX i).mpr (mem_sdiff.mp h1).1
    · exact hRX _ (hg2 i h2).1
    · exact hRX _ (hg1 i (hU0mem i h1 h2)).1
  have hinlR : ∀ i ∈ sel' \ Nc, Sum.inl i ∉ R := fun i hi hR' => hRO _ hR' (mem_sdiff.mp hi).2
  have hξc : ∀ i, (i ∈ sel' \ Nc ∧ ξ i = Sum.inl i) ∨ (i ∈ Nc ∧ ξ i = g2 i) ∨
      (i ∈ U0 ∧ ξ i = g1 i) := by
    intro i
    simp only [hξ]
    by_cases h1 : i ∈ sel' \ Nc
    · exact Or.inl ⟨h1, if_pos h1⟩
    · by_cases h2 : i ∈ Nc
      · exact Or.inr (Or.inl ⟨h2, by rw [if_neg h1, if_pos h2]⟩)
      · exact Or.inr (Or.inr ⟨hU0mem i h1 h2, by rw [if_neg h1, if_neg h2]⟩)
  have hξinj : ∀ i j, i ≠ j → ξ i ≠ ξ j := by
    intro i j hij he
    rcases hξc i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
    rcases hξc j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj, ej⟩ <;>
    rw [ei, ej] at he <;>
    first
    | exact hij (Sum.inl_injective he)
    | exact hinlR i hi (by rw [he]; first | exact (hg2 j hj).1 | exact (hg1 j hj).1)
    | exact hinlR j hj (by rw [← he]; first | exact (hg2 i hi).1 | exact (hg1 i hi).1)
    | exact hij (hg2inj hi hj he)
    | exact hij (hg1inj hi hj he)
    | exact (hg2 i hi).2 (by rw [he]; exact mem_image_of_mem g1 hj)
    | exact (hg2 j hj).2 (by rw [← he]; exact mem_image_of_mem g1 hi)
  obtain ⟨a, ha⟩ := alloc_of_disjoint hn (fun i => full (ξ i))
    (fun i j hij => hfulldisj _ (hξX i) _ (hξX j) (hξinj i j hij))
  refine ⟨a, fun i => ?_⟩
  have hge : ∑ g ∈ full (ξ i), w i g ≤ bundle (w i) a i := by
    unfold bundle
    exact sum_le_sum_of_subset_of_nonneg (fun g hg => mem_filter.mpr ⟨mem_univ _, ha i g hg⟩)
      fun g _ _ => h.1 i g
  refine le_trans ?_ hge
  simp only [hξ]
  split_ifs with h1 h2
  · exact hV1 i h1
  · exact hV2 i h2 _ (hg2 i h2).1
  · exact (hg1 i (hU0mem i h1 h2)).2

end OMA79H1
end

section
/-!
Small slack, constructing the allocation (Section 3.4 with sigma = 1/10): the constants
`B` (exchange), `γ = 90 (B + 1) (440 ⌈V0⌉ + 6 q (1 + 9 q))` and `K = 36 γ`, consensus
intervals (Section 3.4.1), then `assemble` (Lemma 3.11 and Section 3.4.3). Since
`V0 = O(log^2 n)`, the needed size bounds hold for large `n`.

Inputs, as produced by `quartiles` from Lemma 3.7: a split position `hh` (`M1` = the first
`hh` goods, `M2` = the rest), the bound `∑_i (v_i(M2) + max(hh - b_i, 0)/10) <= 4 n V0` used in
Step 1 of Lemma 3.11, at least `n / (2 (1 + 160 V0))` agents with exactly `hh` big goods (the
initial consensus candidates), and `V0 = O(log^2 n)`.
-/

open Finset

namespace OMA79H1

theorem log_bound (n : ℕ) : Nat.log 2 (2 ^ 27 * n ^ 4) ≤ 4 * (Nat.log 2 n + 1) + 26 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have h2 : n ^ 4 < (2 ^ (Nat.log 2 n + 1)) ^ 4 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : 2 ^ 27 * n ^ 4 < 2 ^ (4 * (Nat.log 2 n + 1) + 27) := by
    calc 2 ^ 27 * n ^ 4 < 2 ^ 27 * (2 ^ (Nat.log 2 n + 1)) ^ 4 :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 2 ^ (4 * (Nat.log 2 n + 1) + 27) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have := Nat.log_lt_of_lt_pow (by positivity) h3
  omega

theorem Rn_bound (n : ℕ) : Rn n ≤ 16384 * (Nat.log 2 n + 1) ^ 2 := by
  unfold Rn
  have := log_bound n
  have h : Nat.log 2 (2 ^ 27 * n ^ 4) + 2 ≤ 32 * (Nat.log 2 n + 1) := by omega
  calc 16 * (Nat.log 2 (2 ^ 27 * n ^ 4) + 2) ^ 2 ≤ 16 * (32 * (Nat.log 2 n + 1)) ^ 2 := by gcongr
    _ = 16384 * (Nat.log 2 n + 1) ^ 2 := by ring

theorem size_bound (B : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ n, N ≤ n → ∀ W : ℕ, W ≤ 2 + 92 * Rn n →
    2 * (1 + 160 * W) * (90 * (B + 1) * (440 * W + 4894260)) *
      (101 * (36 * (90 * (B + 1) * (440 * W + 4894260)) + 1)) ^ 301 < n ∧
    200 * (90 * (B + 1) * (440 * W + 4894260)) ≤ n := by
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℕ, c3 = 90 * (B + 1) * 4894700 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 101 * (36 * c3 + 1) := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℕ, Kc = 1507330 ^ 303 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := eventually_polylog ((322 * c3 * D ^ 301 + 200 * c3) * Kc + 1) 606
  refine ⟨N + 1, by omega, fun n hn W hW => ?_⟩
  have hNn := hN n (by omega)
  have hRn := Rn_bound n
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = Nat.log 2 n + 1 := ⟨_, rfl⟩
  rw [← hL] at hNn hRn
  have hL1 : 1 ≤ L := by omega
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = 1507330 * L ^ 2 := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by omega
  have hWx : W ≤ x := by omega
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 90 * (B + 1) * (440 * W + 4894260) := ⟨_, rfl⟩
  rw [← hG]
  have hGx : G ≤ c3 * x := by
    rw [hG, hc3, mul_assoc (90 * (B + 1)) 4894700 x]
    exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 1 + 160 * W ≤ 161 * x := by omega
  have h2 : 101 * (36 * G + 1) ≤ D * x := by rw [hD]; nlinarith
  have hpoly : 2 * (1 + 160 * W) * G * (101 * (36 * G + 1)) ^ 301 ≤
      (322 * c3 * D ^ 301) * x ^ 303 := by
    calc 2 * (1 + 160 * W) * G * (101 * (36 * G + 1)) ^ 301 ≤
          2 * (161 * x) * (c3 * x) * (D * x) ^ 301 := by gcongr
      _ = (322 * c3 * D ^ 301) * x ^ 303 := by ring
  have hself : x ≤ x ^ 303 := Nat.le_self_pow (by norm_num) x
  have h200 : 200 * G ≤ 200 * c3 * x ^ 303 := by
    calc 200 * G ≤ 200 * (c3 * x) := Nat.mul_le_mul_left 200 hGx
      _ ≤ 200 * (c3 * x ^ 303) := Nat.mul_le_mul_left 200 (Nat.mul_le_mul_left c3 hself)
      _ = 200 * c3 * x ^ 303 := by ring
  have hxL : x ^ 303 = Kc * L ^ 606 := by rw [hx, hKc, mul_pow, ← pow_mul]
  rw [hxL] at hpoly h200
  have hE : 1 ≤ L ^ 606 := Nat.one_le_pow _ _ hL1
  obtain ⟨E, hEd⟩ : ∃ E : ℕ, E = L ^ 606 := ⟨_, rfl⟩
  rw [← hEd] at hpoly h200 hNn hE
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℕ, A1 = 322 * c3 * D ^ 301 := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b1 : ℕ, b1 = 200 * c3 := ⟨_, rfl⟩
  rw [← hA1] at hpoly
  rw [← hb1] at h200
  rw [← hA1, ← hb1] at hNn
  have e : ((A1 + b1) * Kc + 1) * E = A1 * (Kc * E) + b1 * (Kc * E) + E := by ring
  have hz1 := Nat.zero_le (b1 * (Kc * E))
  have hz2 := Nat.zero_le (A1 * (Kc * E))
  constructor
  · have : A1 * (Kc * E) < ((A1 + b1) * Kc + 1) * E := by rw [e]; omega
    exact lt_of_le_of_lt hpoly (lt_of_lt_of_le this hNn)
  · have : b1 * (Kc * E) ≤ ((A1 + b1) * Kc + 1) * E := by rw [e]; omega
    exact h200.trans (this.trans hNn)
theorem small_core : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 0 < n → m ≤ 400 * n →
    ∀ (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n), NIDO n m w P →
    ∀ (hh : ℕ) (V0 : ℝ), 1 ≤ V0 → V0 ≤ 1 + 92 * Rn n → hh ≤ m →
      ∑ i, (∑ g ∈ tl m hh, w i g + max ((hh : ℝ) - bc w i) 0 / 10) ≤ 4 * n * V0 →
      (n : ℝ) ≤ 2 * (1 + 160 * V0) * (univ.filter (fun i => bc w i = hh)).card →
      ∃ a : Fin m → Fin n, ∀ i, 4/5 ≤ bundle (w i) a i := by
  obtain ⟨B, hB⟩ := exchange (301 + 1) 9
  obtain ⟨N, _, hN⟩ := size_bound B
  refine ⟨N, fun n m hNn hn _ w P h hh V0 hV1 hV0 hhm hsum hA => ?_⟩
  classical
  obtain ⟨W, hWd⟩ : ∃ W : ℕ, W = ⌈V0⌉₊ := ⟨_, rfl⟩
  have hVW : V0 ≤ W := hWd ▸ Nat.le_ceil V0
  have hW : W ≤ 2 + 92 * Rn n := by
    have : W ≤ 1 + 92 * Rn n := by
      rw [hWd, Nat.ceil_le]; push_cast; exact hV0
    omega
  obtain ⟨hbig, h200⟩ := hN n hNn W hW
  obtain ⟨γ, hγd⟩ : ∃ γ : ℕ, γ = 90 * (B + 1) * (440 * W + 4894260) := ⟨_, rfl⟩
  rw [← hγd] at hbig h200
  have hγ0 : 0 < γ := by rw [hγd]; positivity
  have hγ : 90 * ((B : ℝ) + 1) * (440 * V0 + 6 * ((301 : ℕ) : ℝ) * (1 + ((301 : ℕ) : ℝ) * 9)) ≤
      (γ : ℝ) := by
    rw [hγd]
    push_cast
    have hB0 : (0 : ℝ) ≤ 90 * ((B : ℝ) + 1) := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 440 * V0 + 4894260 ≤ 440 * (W : ℝ) + 4894260 by linarith) hB0
    linarith
  set A := univ.filter (fun i : Fin n => bc w i = hh) with hAd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hAne : A.Nonempty := by
    rw [← card_pos]
    by_contra h0
    have : A.card = 0 := by omega
    rw [this] at hA
    simp at hA
    linarith
  obtain ⟨st, F, N', hN'A, hAN', hmono, hst0, hst1, hmk, hfront⟩ :=
    consensus (fun i => lv (w i)) (fun i => lv_anti (h.2.1 i) (h.1 i))
      (fun i k => lv_le (good_le_one h i) k) hn (36 * γ) (by omega) hh A hAne
  have hγN : γ ≤ N'.card := by
    obtain ⟨R0, hR0⟩ : ∃ R0 : ℕ, R0 = (101 * (36 * γ + 1)) ^ 301 := ⟨_, rfl⟩
    rw [← hR0] at hAN' hbig
    by_contra hlt
    have hc : A.card ≤ γ * R0 := hAN'.trans (Nat.mul_le_mul_right _ (by omega))
    have hc' : (A.card : ℝ) ≤ (γ : ℝ) * R0 := by exact_mod_cast hc
    have hb' : ((2 * (1 + 160 * W) * γ * R0 : ℕ) : ℝ) < n := by exact_mod_cast hbig
    push_cast at hb'
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have h3 : 2 * (1 + 160 * V0) * (A.card : ℝ) ≤ 2 * (1 + 160 * (W : ℝ)) * A.card :=
      mul_le_mul_of_nonneg_right (by linarith) hA0
    have hpos : (0 : ℝ) ≤ 2 * (1 + 160 * (W : ℝ)) := by
      have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
      linarith
    have h4 := mul_le_mul_of_nonneg_left hc' hpos
    linarith
  obtain ⟨Nc, hNcN', hNc⟩ := exists_subset_card_eq hγN
  exact assemble h hn hhm hsum (q := 301) (K := 36 * γ) hmono hst0 hst1 hmk hNc (by omega)
    (fun i hi => (mem_filter.mp (hN'A (hNcN' hi))).2)
    (fun t i hi k h1 h2 h3 => hfront t i (hNcN' hi) k h1 h2 h3) le_rfl hB hγ h200

end OMA79H1
end

section
/-!
Small slack (Sections 3.3-3.4). Lemma 3.7 (`disagreement`) and Corollary 3.8 (`quartiles`)
reduce the branch to `small_core` with `V0 = 1 + 46 Δ`, `Δ = ∑ (1 - ζ i) < 2 R`.
-/

open Finset

namespace OMA79H1

theorem small_slack : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → 0 < n → m ≤ 400 * n →
    ∀ (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n), NIDO n m w P →
    ∀ p : Fin m → ℝ, Antitone p → (∀ g, 0 ≤ p g) → ∑ g, p g = n → ∀ ζ : Fin n → ℝ,
      (∀ i S, S ∈ cand w P i → ζ i ≤ ∑ g ∈ S, p g) → (n : ℝ) - 2 * Rn n < ∑ i, ζ i →
      ∃ a : Fin m → Fin n, ∀ i, 4/5 ≤ bundle (w i) a i := by
  obtain ⟨N, hN⟩ := small_core
  refine ⟨N, fun n m hNn hn hm w P h p _ hp0 hps ζ hζ hlt => ?_⟩
  have hζ1 := zeta_le_one h hps hζ hn
  have hΔ0 : 0 ≤ ∑ i, (1 - ζ i) := sum_nonneg fun i _ => by linarith [hζ1 i]
  have hΔ : ∑ i, (1 - ζ i) < 2 * Rn n := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  obtain ⟨hh, hhm, hsum, hcnt⟩ := quartiles h hn (disagreement h hn hp0 hps hζ)
  exact hN n m hNn hn hm w P h hh _ (by linarith) (by linarith) hhm hsum hcnt

end OMA79H1
end

section
/-!
The core theorem on normalised ordered instances (Theorem 3.1 with sigma = 1/10, value 4/5).
-/

open Finset

namespace OMA79H1

theorem mmsB_mem_cand {n m : ℕ} (w : Fin n → Fin m → ℝ) (P : Fin n → Fin m → Fin n)
    (i k : Fin n) : mmsB P i k ∈ cand w P i := by
  unfold cand
  exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))

theorem core : Core := by
  obtain ⟨N, hN⟩ := small_slack
  refine ⟨N, fun n m hNn hn hm w P h => ?_⟩
  have hne : ∀ i, (cand w P i).Nonempty := fun i => ⟨_, mmsB_mem_cand w P i ⟨0, hn⟩⟩
  rcases dichotomy hn (cand w P) hne (1 - 2 * (Rn n : ℝ) / n) with
    ⟨x, hx0, hx1, hl⟩ | ⟨p, hp, hp0, hps, ζ, hζ, hlt⟩
  · exact large_slack hn hm h x hx0 hx1 hl
  · refine hN n m hNn hn hm w P h p hp hp0 hps ζ hζ ?_
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : (1 - 2 * (Rn n : ℝ) / n) * n = n - 2 * Rn n := by field_simp
    linarith

end OMA79H1
end

section
/-!
H1 of reduction R1 of g-mms-universal-constant.
-/

namespace OMA79H1

theorem h1 : H1 := h1_of_core core

end OMA79H1
end

theorem OMA.solution : OMA.R_g_mms_universal_constant_R1.H1 := OMA79H1.h1
