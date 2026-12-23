import OMAStatements.S_oeis_a352801
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
Independent formal disproof. We construct the order 27^43 semifield plane and delete
a Fano subplane. In the symmetric case a near-extremal incidence matrix completes
to a plane with polarity, whose seven-by-seven omitted corner is too small.
-/

section

namespace OMA.S_oeis_a352801

open Finset
namespace Corner

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Distinct ordered pairs in each row occur in no other row. -/
theorem pairPacking (R : I → Finset J)
    (h : ∀ i j, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R i, a ∈ R j → b ∈ R j → a = b) :
    (∑ i, ((R i).card * (R i).card - (R i).card)) ≤
      Fintype.card J * Fintype.card J - Fintype.card J ∧
    ((∑ i, ((R i).card * (R i).card - (R i).card)) =
      Fintype.card J * Fintype.card J - Fintype.card J →
      ∀ a b : J, a ≠ b → ∃ i, a ∈ R i ∧ b ∈ R i) := by
  let B (i : I) := (R i).offDiag
  have hp : (↑(univ : Finset I) : Set I).PairwiseDisjoint B := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hpi hpj
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hpi
    obtain ⟨hc,hd,_⟩ := mem_offDiag.mp hpj
    exact hn (h i j ne p.1 ha p.2 hb hc hd)
  have hs : (univ.biUnion B) ⊆ (univ : Finset J).offDiag := by
    intro p hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp hi).2.2⟩
  have hc : (univ.biUnion B).card = ∑ i, ((R i).card * (R i).card - (R i).card) := by
    rw [card_biUnion hp]
    simp only [B, offDiag_card]
  have ht : (univ : Finset J).offDiag.card = Fintype.card J * Fintype.card J - Fintype.card J := by
    rw [offDiag_card, card_univ]
  constructor
  · rw [← hc, ← ht]
    exact card_le_card hs
  · intro he a b hn
    have heq := eq_of_subset_of_card_le hs (by rw [hc, ht, he])
    have hp' : (a,b) ∈ univ.biUnion B := heq.symm ▸
      (show (a,b) ∈ (univ : Finset J).offDiag from mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hn⟩)
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp'
    exact ⟨i,(mem_offDiag.mp hi).1,(mem_offDiag.mp hi).2.1⟩

private theorem sharp (r : ℕ) : 5*r ≤ r*r-r+9 ∧ (5*r = r*r-r+9 → r=3) := by
  have h : r * r + 9 = 6*r + (r-3)*(r-3) ∨ r ≤ 2 := by
    by_cases hr : r ≤ 2
    · exact Or.inr hr
    · left
      have : r = (r-3)+3 := by omega
      nlinarith
  rcases h with h|h
  · have : (r - 3) * (r - 3) = 0 → r ≤ 3 := by simp; omega
    by_cases hr : r ≤ 2
    · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    omega
  · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

theorem seven (R : I → Finset J) (hi : Fintype.card I = 7) (hj : Fintype.card J = 7)
    (h : ∀ i j, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R i, a ∈ R j → b ∈ R j → a = b) :
    (∑ i, (R i).card) ≤ 21 ∧
    ((∑ i, (R i).card) = 21 →
      (∀ i, (R i).card = 3) ∧ (∀ a b : J, a ≠ b → ∃ i, a ∈ R i ∧ b ∈ R i)) := by
  obtain ⟨hbound,hhit⟩ := pairPacking R h
  rw [hj] at hbound hhit
  have step : ∀ i ∈ (univ : Finset I),
      5*(R i).card ≤ (R i).card*(R i).card-(R i).card+9 := fun i _ => (sharp _).1
  have le := sum_le_sum step
  have eq := sum_eq_sum_iff_of_le step
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, hi, show (7 • (9 : ℕ)) = 63 by decide] at le eq
  constructor
  · omega
  · intro wt
    constructor
    · intro i
      exact (sharp _).2 (eq.mp (by omega) i (mem_univ _))
    · exact hhit (by omega)

def rows {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) :=
  univ.filter fun j => (i,j) ∈ S

theorem rowSum {n : ℕ} (S : Finset (Fin n × Fin n)) : (∑ i, (rows S i).card) = S.card := by
  have H : univ.filter (fun x => x ∈ S) = S := by ext; simp
  conv_rhs => rw [← H, card_filter, ← univ_product_univ, sum_product]
  simp only [rows, card_filter]

theorem matrix (S : Finset (Fin 7 × Fin 7)) (h : RectFree S) :
    S.card ≤ 21 ∧
    (S.card = 21 → (∀ i, (rows S i).card = 3) ∧
      (∀ a b, a ≠ b → ∃ i, a ∈ rows S i ∧ b ∈ rows S i)) := by
  rw [← rowSum]
  apply seven _ (Fintype.card_fin _) (Fintype.card_fin _)
  intro i j ne a ha b hb hc hd
  simp only [rows, mem_filter, mem_univ, true_and] at ha hb hc hd
  exact by_contra fun ab => h i j a b ne ab ⟨ha,hb,hc,hd⟩

end Corner
end OMA.S_oeis_a352801


open Matrix
namespace OMA.S_oeis_a352801.Polarity
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem proj (A J : Matrix I I ℝ) (d t v : ℝ) (ht : t ≠ 0) (hv : v ≠ 0)
    (hv' : v = d^2 - t^2)
    (hA : A * A = t^2 • (1 : Matrix I I ℝ) + J)
    (hAJ : A * J = d • J) (hJA : J * A = d • J)
    (hJ : J * J = v • J) :
    IsIdempotentElem ((2*t)⁻¹ • (A + t • (1 : Matrix I I ℝ) - ((d+t)/v) • J)) := by
  let B := A + t • (1 : Matrix I I ℝ) - ((d+t)/v) • J
  have hb : B * B = (2*t) • B := by
    dsimp only [B]
    simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hA, hAJ, hJA, hJ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    rw [hv']
    ring
  change ((2*t)⁻¹ • B) * ((2*t)⁻¹ • B) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, hb, inv_smul_smul₀ (by positivity : 2*t ≠ 0)]

private theorem trace_proj_nat (E : Matrix I I ℝ) (hE : IsIdempotentElem E) :
    ∃ k : ℕ, E.trace = k := by
  have h : IsIdempotentElem E.toLin' := by
    change E.toLin' ∘ₗ E.toLin' = _
    rw [← Matrix.toLin'_mul, show E * E = E from hE]
  exact ⟨_, (Matrix.trace_toLin'_eq E).symm.trans (LinearMap.IsIdempotentElem.isProj_range _ h).trace⟩

private theorem irr (q : ℕ) (h : ¬ IsSquare q) (a b : ℚ)
    (he : (a : ℝ) = b * Real.sqrt q) : a = 0 := by
  by_cases hb : b = 0
  · simpa [hb] using he
  exfalso
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hr : ((a/b : ℚ) : ℝ) = Real.sqrt q := by
    rw [Rat.cast_div, div_eq_iff hbr, he, mul_comm]
  apply h
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨a/b, ?_⟩
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_mul, Rat.cast_natCast, hr, ← sq, Real.sq_sqrt (Nat.cast_nonneg q)]

/-- In a polarity of a plane of nonsquare order q, the trace of its incidence
matrix must be q+1. The argument uses the spectral projection on +√q and
integrality of its trace, without choosing an eigenbasis. -/
theorem trace_eq (q m : ℕ) (hq : 0 < q) (hs : ¬ IsSquare q)
    (A J : Matrix I I ℝ)
    (hv : Fintype.card I = q*q+q+1)
    (hA : A*A = (q : ℝ) • (1 : Matrix I I ℝ) + J)
    (hAJ : A * J = ((q : ℝ)+1) • J) (hJA : J * A = ((q : ℝ)+1) • J)
    (hJ : J * J = (Fintype.card I : ℝ) • J)
    (ha : A.trace = m) (hj : J.trace = Fintype.card I) :
    m = q + 1 := by
  let t := Real.sqrt q
  have ht : t ≠ 0 := (Real.sqrt_pos_of_pos (by exact_mod_cast hq)).ne'
  have ht' : t^2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have hv0 : (Fintype.card I : ℝ) ≠ 0 := by rw [hv]; positivity
  obtain ⟨k,hk⟩ := trace_proj_nat _ (proj A J (q+1) t (Fintype.card I) ht hv0
    (by rw [ht',hv]; push_cast; ring) (by rw [ht',hA]) hAJ hJA hJ)
  rw [trace_smul, trace_sub, trace_add, trace_smul, trace_smul, trace_one, ha, hj] at hk
  simp only [smul_eq_mul] at hk
  rw [div_mul_cancel₀ _ hv0] at hk
  have h2t : (2:ℝ)*t ≠ 0 := mul_ne_zero two_ne_zero ht
  rw [← div_eq_inv_mul, div_eq_iff h2t] at hk
  have he : (((m : ℚ) - (q+1) : ℚ) : ℝ) =
      (((2*k + 1 - (Fintype.card I : ℚ)) : ℚ) : ℝ) * Real.sqrt q := by
    push_cast
    dsimp only [t] at hk
    linarith
  have hm := sub_eq_zero.mp (irr q hs _ _ he)
  exact_mod_cast hm

end OMA.S_oeis_a352801.Polarity

open Finset
namespace OMA.S_oeis_a352801.Polarity
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ} {R : I → Finset I}

structure Plane (q : ℕ) (R : I → Finset I) : Prop where
  size : Fintype.card I = q*q+q+1
  sym : ∀ i j, j ∈ R i ↔ i ∈ R j
  regular : ∀ i, (R i).card = q+1
  pair : ∀ i j, i ≠ j → (R i ∩ R j).card = 1

def aps (R : I → Finset I) := univ.filter fun i => i ∈ R i

theorem Plane.absolute (P : Plane q R) (hq : 0 < q) (hs : ¬ IsSquare q) :
    (aps R).card = q + 1 := by
  let A : Matrix I I ℝ := Matrix.of fun i j => if j ∈ R i then 1 else 0
  let J : Matrix I I ℝ := Matrix.of fun _ _ => 1
  apply trace_eq q _ hq hs A J P.size
  · ext i j
    have h : (A*A) i j = ((R i ∩ R j).card : ℝ) := by
      rw [Matrix.mul_apply]
      have he : (R i ∩ R j) = univ.filter fun k => k ∈ R i ∧ k ∈ R j := by ext; simp
      rw [he, ← sum_boole]
      apply sum_congr rfl
      intro k _
      simp only [A, Matrix.of_apply, P.sym k j]
      split_ifs <;> simp_all
    rw [h]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      J, Matrix.of_apply, smul_eq_mul]
    by_cases e : i = j
    · subst j
      simp [P.regular]
    · simp [P.pair i j e, e]
  · ext i j
    simp [Matrix.mul_apply, A, J, P.regular]
  · ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, A, J, Matrix.of_apply,
      smul_eq_mul, mul_one, one_mul]
    have h : ∀ k, (if j ∈ R k then (1:ℝ) else 0) = if k ∈ R j then 1 else 0 :=
      fun k => if_congr (P.sym k j) rfl rfl
    simp_rw [h]
    simp [P.regular]
  · ext i j; simp [Matrix.mul_apply,J]
  · simp [Matrix.trace,A,aps]
  · simp [Matrix.trace,J]

omit [Fintype I] in
private theorem parity (s : Finset I) (f : I → I → ℕ) (sym : ∀ i j, f i j = f j i) :
    (∑ i ∈ s, ∑ j ∈ s, f i j) % 2 = (∑ i ∈ s, f i i) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [sum_insert hx, sum_add_distrib]
    have hh : (∑ y ∈ s, f x y) = ∑ y ∈ s, f y x := sum_congr rfl fun y _ => sym _ _
    omega

def k (R : I → Finset I) (x : I) := (R x ∩ aps R).card

theorem Plane.nonabs (P : Plane q R) (x : I) (hx : x ∉ aps R) :
    (q+1)%2 = k R x % 2 := by
  let f (i j : I) : ℕ := if j ∈ R i then 1 else 0
  have sym : ∀ i j, f i j = f j i := fun i j => if_congr (P.sym i j) rfl rfl
  have step : ∀ i ∈ R x, (∑ j ∈ R x, f i j) = 1 := by
    intro i hi
    have hn : x ≠ i := by
      rintro rfl
      exact hx (mem_filter.mpr ⟨mem_univ _,hi⟩)
    simpa only [f, ← card_filter, filter_mem_eq_inter] using
      (show (∑ j ∈ R x, if j ∈ R i then 1 else 0) = (1:ℕ) by
        rw [← card_filter, filter_mem_eq_inter, P.pair x i hn])
  have h := parity (R x) f sym
  have ht : k R x = ∑ i ∈ R x, f i i := by
    have he : (R x ∩ aps R) = (R x).filter fun i => i ∈ R i := by ext; simp [aps]
    rw [k, he, card_filter]
  rw [sum_congr rfl step, sum_const, smul_eq_mul, mul_one, P.regular, ← ht] at h
  exact h

theorem Plane.abs_le_one (P : Plane q R) (x : I) (hx : x ∈ aps R) : k R x ≤ 1 := by
  have hl : ∀ y ∈ R x ∩ aps R, y = x := by
    intro y hy
    obtain ⟨hxy, hy'⟩ := mem_inter.mp hy
    by_contra hn
    exact hn (card_le_one.mp (P.pair y x hn).le y
      (mem_inter.mpr ⟨(mem_filter.mp hy').2,hxy⟩) x
      (mem_inter.mpr ⟨(P.sym x y).mp hxy,(mem_filter.mp hx).2⟩))
  exact card_le_one.mpr fun a ha b hb => (hl a ha).trans (hl b hb).symm

theorem Plane.sum_k (P : Plane q R) : (∑ i, k R i) = (aps R).card * (q + 1) := by
  have h : ∀ i, k R i = ∑ y ∈ aps R, if i ∈ R y then (1:ℕ) else 0 := by
    intro i
    rw [k,inter_comm, ← filter_mem_eq_inter,card_filter]
    exact sum_congr rfl fun y _ => if_congr (P.sym i y) rfl rfl
  simp_rw [h]
  rw [sum_comm]
  simp [P.regular]

theorem Plane.pairs_k (P : Plane q R) :
    (∑ i, (k R i * k R i - k R i)) ≤ (aps R).card * (aps R).card - (aps R).card := by
  let B (i : I) := (R i ∩ aps R).offDiag
  have hp : (↑(univ : Finset I) : Set I).PairwiseDisjoint B := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hpi hpj
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hpi
    obtain ⟨hc,hd,_⟩ := mem_offDiag.mp hpj
    exact hn (card_le_one.mp (P.pair i j ne).le _ (mem_inter.mpr
      ⟨(mem_inter.mp ha).1,(mem_inter.mp hc).1⟩) _ (mem_inter.mpr
      ⟨(mem_inter.mp hb).1,(mem_inter.mp hd).1⟩))
  have hs : (univ.biUnion B) ⊆ (aps R).offDiag := by
    intro p hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨ha,hb,hn⟩ := mem_offDiag.mp hi
    exact mem_offDiag.mpr ⟨(mem_inter.mp ha).2,(mem_inter.mp hb).2,hn⟩
  have le := card_le_card hs
  rw [card_biUnion hp] at le
  simpa only [B, offDiag_card, k] using le

/-- In any odd nonsquare projective plane no line has three absolute points. -/
theorem Plane.odd_bound (P : Plane q R) (hq : q%2=1) (hs : ¬ IsSquare q) :
    ∀ x, k R x ≤ 2 := by
  have ha := P.absolute (by omega) hs
  have step : ∀ i ∈ (univ : Finset I),
      k R i ≤ (k R i * k R i - k R i) + (if i ∈ aps R then 1 else 0) := by
    intro i _
    split
    next h => have := P.abs_le_one i h; omega
    next h =>
      have := P.nonabs i h
      by_cases hz : k R i = 0
      · omega
      have hi : 2 ≤ k R i := by omega
      have := Nat.mul_le_mul_right (k R i) hi
      omega
  have h := P.pairs_k
  have eq := sum_eq_sum_iff_of_le step
  rw [P.sum_k, sum_add_distrib, ← card_filter, filter_mem_eq_inter,univ_inter, ha] at eq
  rw [ha] at h
  have ge := sum_le_sum step
  rw [P.sum_k, sum_add_distrib, ← card_filter, filter_mem_eq_inter,univ_inter, ha] at ge
  intro x
  have hv : q+1 ≤ (q+1)*(q+1) := by nlinarith
  have he := eq.mp (by omega) x (mem_univ _)
  by_contra! hn
  have h3 := Nat.mul_le_mul_right (k R x) (show 3 ≤ k R x by omega)
  omega

/-- Every polarity of a plane of order two has three collinear absolute points. -/
theorem Plane.fano_triple (P : Plane 2 R) : ∃ x, 3 ≤ k R x := by
  have hs : ¬ IsSquare 2 := by
    rintro ⟨r,hr⟩
    by_cases h : r ≤ 1
    · have := Nat.mul_le_mul h h
      omega
    · have h' : 2 ≤ r := by omega
      have := Nat.mul_le_mul h' h'
      omega
  have ha := P.absolute (by decide) hs
  by_contra! h
  have step : ∀ i ∈ (univ : Finset I), k R i ≤ 1 := by
    intro i _
    by_cases hx : i ∈ aps R
    · exact P.abs_le_one i hx
    · have := P.nonabs i hx
      specialize h i
      omega
  have le := sum_le_sum step
  rw [P.sum_k, ha, sum_const, card_univ, P.size, smul_eq_mul] at le
  omega

end OMA.S_oeis_a352801.Polarity

namespace OMA.S_oeis_a352801.Polarity
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ} {R : I → Finset I}

/-- A symmetric seven-by-seven corner with 21 incidences would itself be a
polarity of a Fano plane. Its three collinear absolute points are incompatible
with the odd nonsquare ambient plane. -/
theorem Plane.seven_corner_le (P : Plane q R) (hq : q%2=1) (hs : ¬ IsSquare q)
    (C : Finset I) (hc : C.card = 7) : (∑ x ∈ C, (R x ∩ C).card) ≤ 20 := by
  let F (i : C) := (R i.val).subtype fun j => j ∈ C
  have hm (i j : C) : j ∈ F i ↔ j.val ∈ R i.val := mem_subtype
  have hsym (i j : C) : j ∈ F i ↔ i ∈ F j := by rw [hm, hm, P.sym]
  have hrect : ∀ i j, i ≠ j → ∀ a ∈ F i, ∀ b ∈ F i, a ∈ F j → b ∈ F j → a = b := by
    intro i j ne a ha b hb hc' hd
    apply Subtype.ext
    exact card_le_one.mp (P.pair i j (fun h => ne (Subtype.ext h))).le
      a.val (mem_inter.mpr ⟨(hm i a).mp ha,(hm j a).mp hc'⟩)
      b.val (mem_inter.mpr ⟨(hm i b).mp hb,(hm j b).mp hd⟩)
  have hs7 : Fintype.card C = 7 := (Fintype.card_coe _).trans hc
  have hsum : (∑ i, (F i).card) = (∑ x ∈ C, (R x ∩ C).card) := by
    simp only [F,card_subtype,filter_mem_eq_inter]
    exact sum_attach C (fun x => (R x ∩ C).card)
  rw [← hsum]
  obtain ⟨hub,heq⟩ := Corner.seven F hs7 hs7 hrect
  by_contra h
  obtain ⟨hreg,hhit⟩ := heq (by omega)
  have pf : Plane 2 F := by
    refine ⟨hs7,hsym,hreg,?_⟩
    intro i j ne
    apply le_antisymm
    · apply card_le_one.mpr
      intro a ha b hb
      exact hrect i j ne a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
        (mem_inter.mp ha).2 (mem_inter.mp hb).2
    · obtain ⟨x,hx,hy⟩ := hhit i j ne
      exact one_le_card.mpr ⟨x,mem_inter.mpr ⟨(hsym x i).mp hx,(hsym x j).mp hy⟩⟩
  obtain ⟨x,hx⟩ := pf.fano_triple
  have hle : k F x ≤ k R x.val := by
    apply card_le_card_of_injOn (fun y : C => y.val)
    · intro y hy
      obtain ⟨ha,hb⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨(hm x y).mp ha,mem_filter.mpr
        ⟨mem_univ _,(hm y y).mp (mem_filter.mp hb).2⟩⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
  have := P.odd_bound hq hs x.val
  omega

end OMA.S_oeis_a352801.Polarity
open Finset
namespace OMA.S_oeis_a352801.Polarity
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {q n d : ℕ} {R : I → Finset J}

def weight (R : I → Finset J) (A : Finset I) (B : Finset J) :=
  ∑ x ∈ A, (R x ∩ B).card

/-- Deleting rows A and columns B subtracts the sum of their degrees, then
adds back exactly the number of entries of the common corner. -/
theorem deletion (hr : ∀ x, (R x).card = d)
    (hc : ∀ y, (univ.filter fun x => y ∈ R x).card = d)
    (A : Finset I) (B : Finset J) :
    weight R Aᶜ Bᶜ + (A.card + B.card)*d =
      Fintype.card I*d + weight R A B := by
  have h1 : weight R Aᶜ Bᶜ + weight R Aᶜ B = Aᶜ.card*d := by
    rw [weight,weight, ← sum_add_distrib]
    have step : ∀ i ∈ Aᶜ, (R i ∩ Bᶜ).card + (R i ∩ B).card = d := by
      intro i _
      rw [← sdiff_eq_inter_compl,add_comm,card_inter_add_card_sdiff,hr]
    rw [sum_congr rfl step,sum_const,smul_eq_mul]
  have h2 : weight R Aᶜ B + weight R A B = B.card*d := by
    rw [weight,weight,sum_compl_add_sum]
    simp_rw [inter_comm (R _) B, ← filter_mem_eq_inter,card_filter]
    rw [sum_comm]
    simp_rw [← card_filter,hc]
    rw [sum_const,smul_eq_mul]
  have h3 : Aᶜ.card*d + A.card*d = Fintype.card I*d := by
    rw [← add_mul,card_compl,Nat.sub_add_cancel (card_le_univ _)]
  rw [add_mul]
  omega

omit [Fintype I] [Fintype J] in
/-- Row/column labels allow an arbitrary embedded subset, not necessarily
an induced submatrix (erased entries are permitted). -/
theorem embedding_le (S : Finset (Fin n × Fin n)) (f : Fin n ↪ I) (g : Fin n ↪ J)
    (hi : ∀ i j, (i,j) ∈ S → g j ∈ R (f i)) :
    S.card ≤ weight R (univ.image f) (univ.image g) := by
  rw [← Corner.rowSum, weight, sum_image f.injective.injOn]
  apply sum_le_sum
  intro i _
  apply card_le_card_of_injOn g _ g.injective.injOn
  intro j hj
  exact mem_inter.mpr ⟨hi i j (mem_filter.mp hj).2,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

/-- A projective plane, or any biregular rectangle-free relation admitting
a 21-entry deleted corner, supplies a large unrestricted matrix. -/
theorem lower_of_corner
    (hr : ∀ x, (R x).card = d)
    (hc : ∀ y, (univ.filter fun x => y ∈ R x).card = d)
    (hp : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1)
    (A : Finset I) (B : Finset J)
    (ha : A.card = 7) (hb : B.card = 7)
    (hI : Fintype.card I = n+7) (hJ : Fintype.card J = n+7)
    (hw : weight R A B = 21) :
    ∃ S : Finset (Fin n × Fin n), RectFree S ∧
      S.card + 14*d = (n+7)*d + 21 := by
  let f := (Fintype.equivFinOfCardEq (show Fintype.card ↥(Aᶜ) = n by
    rw [Fintype.card_coe,card_compl,hI,ha];omega)).symm
  let g := (Fintype.equivFinOfCardEq (show Fintype.card ↥(Bᶜ) = n by
    rw [Fintype.card_coe,card_compl,hJ,hb];omega)).symm
  let S := univ.filter fun p : Fin n × Fin n => (g p.2).val ∈ R (f p.1).val
  have hm (i j) : (i,j) ∈ S ↔ (g j).val ∈ R (f i).val := by simp [S]
  refine ⟨S,?_,?_⟩
  · rintro i i' j j' hne hne' ⟨a,b,c,e⟩
    have hnn : (f i).val ≠ (f i').val :=
      fun h => hne (f.injective (Subtype.ext h))
    exact hne' (g.injective (Subtype.ext (card_le_one.mp
      (hp _ _ hnn) _ (mem_inter.mpr ⟨(hm _ _).mp a,(hm _ _).mp c⟩)
      _ (mem_inter.mpr ⟨(hm _ _).mp b,(hm _ _).mp e⟩))))
  · have hs : S.card = weight R Aᶜ Bᶜ := by
      rw [← Corner.rowSum,weight]
      refine sum_bij (fun i _ => (f i).val) (fun i _ => (f i).property)
        (fun _ _ _ _ h => f.injective (Subtype.ext h)) ?_ ?_
      · intro x hx
        obtain ⟨i,hi⟩ := f.surjective ⟨x,hx⟩
        exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
      · intro i _
        refine card_bij (fun j _ => (g j).val) ?_
          (fun _ _ _ _ h => g.injective (Subtype.ext h)) ?_
        · intro j hj
          exact mem_inter.mpr ⟨(hm i j).mp (mem_filter.mp hj).2,(g j).property⟩
        · intro y hy
          obtain ⟨hy1,hy2⟩ := mem_inter.mp hy
          obtain ⟨j,hj⟩ := g.surjective ⟨y,hy2⟩
          have hv : (g j).val = y := congrArg Subtype.val hj
          exact ⟨j,mem_filter.mpr ⟨mem_univ _, (hm i j).mpr (hv ▸ hy1)⟩,hv⟩
    have ht := deletion hr hc A B
    rw [ha,hb,hI,hw] at ht
    rw [hs]
    exact ht

/-- The only completion statement needed for disproof: every sufficiently
dense *symmetric* matrix embeds equivariantly. -/
def Completes (q n : ℕ) : Prop :=
  ∀ S : Finset (Fin n × Fin n), Symm S → RectFree S →
    (n+7)*(q+1) ≤ S.card + 14*(q+1) →
    ∃ (K : Type) (_fi : Fintype K) (_de : DecidableEq K) (M : K → Finset K)
      (f : Fin n ↪ K), Plane q M ∧ ∀ i j, (i,j) ∈ S → f j ∈ M (f i)

theorem symmetric_bound (hq : q%2=1) (hs : ¬ IsSquare q)
    (hn : q*q+q+1 = n+7) (hc : Completes q n)
    (S : Finset (Fin n × Fin n)) (sym : Symm S) (rf : RectFree S) :
    S.card + 14*(q+1) ≤ (n+7)*(q+1) + 20 := by
  by_cases hd : (n+7)*(q+1) ≤ S.card + 14*(q+1)
  · obtain ⟨K, fi, de, M, f, P, hi⟩ := hc S sym rf hd
    have hcol : ∀ y, (univ.filter fun x => y ∈ M x).card = q+1 := by
      intro y
      have he : (univ.filter fun x => y ∈ M x) = M y := by
        ext x; simp only [mem_filter,mem_univ,true_and,P.sym x y]
      exact he ▸ P.regular y
    let C := (univ.image f)ᶜ
    have hC : C.card = 7 := by
      rw [show C = _ from rfl, card_compl,card_image_of_injective _ f.injective,card_univ,
        Fintype.card_fin,P.size,hn]
      omega
    have hab : weight M C C ≤ 20 := P.seven_corner_le hq hs C hC
    have he := deletion P.regular hcol C C
    have hcc : Cᶜ = univ.image f := compl_compl _
    rw [hcc,hC,P.size,hn] at he
    have hem := embedding_le S f f hi
    omega
  · omega

/-- Exact negation of the platform formula, conditional only on the upper
completion and the unrestricted construction. No score without both. -/
theorem refutation (hq : q%2=1) (hs : ¬ IsSquare q) (hn : q*q+q+1 = n+7)
    (hn1 : 1 ≤ n) (hc : Completes q n)
    (hl : ∃ S : Finset (Fin n × Fin n), RectFree S ∧
      S.card + 14*(q+1) = (n+7)*(q+1) + 21) :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
      IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), Symm S ∧ RectFree S ∧ S.card = k} m ↔
      IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), RectFree S ∧ S.card = k} m) := by
  classical
  intro h
  obtain ⟨S,hS,hcard⟩ := hl
  let F := (univ : Finset (Finset (Fin n × Fin n))).filter RectFree
  have hm T : T ∈ F ↔ RectFree T := by simp [F]
  obtain ⟨T,hT,hmax⟩ := exists_max_image F Finset.card ⟨S,(hm S).mpr hS⟩
  have hg : IsGreatest {k : ℕ | ∃ U : Finset (Fin n × Fin n), RectFree U ∧ U.card = k} T.card := by
    refine ⟨⟨T,(hm T).mp hT,rfl⟩,?_⟩
    rintro k ⟨U,hU,rfl⟩
    exact hmax U ((hm U).mpr hU)
  obtain ⟨W,sym,rf,hw⟩ := ((h n hn1 T.card).mpr hg).1
  have bound := symmetric_bound hq hs hn hc W sym rf
  have le := hmax S ((hm S).mpr hS)
  omega

end OMA.S_oeis_a352801.Polarity

namespace OMA.S_oeis_a352801.Polarity

def Q : ℕ := 27^43
def N : ℕ := Q*Q+Q-6
theorem q_big : 10^60 ≤ Q := by decide
theorem q_odd : Q%2=1 := by decide
theorem q_nsq : ¬ IsSquare Q := by
  rintro ⟨a,ha⟩
  have he : Q % 4 = 3 := by decide
  rw [ha,Nat.mul_mod] at he
  have hb : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 := by omega
  rcases hb with h | h | h | h <;> rw [h] at he <;> contradiction

theorem fixed_refutation (hc : Completes Q N)
    (hl : ∃ S : Finset (Fin N × Fin N), RectFree S ∧
      S.card + 14*(Q+1) = (N+7)*(Q+1) + 21) :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
      IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), Symm S ∧ RectFree S ∧ S.card = k} m ↔
      IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), RectFree S ∧ S.card = k} m) :=
  refutation q_odd q_nsq (n := N) (by decide) (by decide) hc hl

end OMA.S_oeis_a352801.Polarity
open Finset
namespace OMA.S_oeis_a352801.Polarity.Semifield
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Coord (K : Type) := Option (Option K × K)

def reg (x y : K) : Coord K := some (some x,y)
def ideal (x : K) : Coord K := some (none,x)

def row (f : K → K → K) : Coord K → Finset (Coord K)
  | none => insert none (univ.image ideal)
  | some (none,b) => insert none (univ.image (reg b))
  | some (some m,b) => insert (ideal m) (univ.image fun x => reg x (f m x - b))

variable (f : K → K → K)

omit [Field K] [DecidableEq K] in
theorem size : Fintype.card (Coord K) = Fintype.card K * Fintype.card K + Fintype.card K + 1 := by
  simp only [Coord, Fintype.card_option, Fintype.card_prod]
  ring

theorem regular : ∀ x, (row f x).card = Fintype.card K + 1 := by
  rintro (_|⟨(_|x),y⟩)
  · have hi : Function.Injective (ideal : K → Coord K) := by intro a b; simp [ideal]
    rw [row,card_insert_of_notMem (by simp [ideal]),card_image_of_injective _ hi,card_univ]
  · have hi : Function.Injective (reg y) := by intro a b; simp [reg]
    rw [row,card_insert_of_notMem (by simp [reg]),card_image_of_injective _ hi,card_univ]
  · have hi : Function.Injective (fun a => reg a (f x a - y)) := by
      intro a b; simp [reg]; tauto
    rw [row,card_insert_of_notMem (by simp [reg,ideal]),card_image_of_injective _ hi,card_univ]

@[simp] theorem reg_reg (m b x y : K) :
    reg x y ∈ row f (reg m b) ↔ f m x - b = y := by
  simp [reg,row,ideal]

theorem sym (hs : ∀ x y, f x y = f y x) : ∀ i j, j ∈ row f i ↔ i ∈ row f j := by
  rintro (_|⟨(_|x),y⟩) (_|⟨(_|a),b⟩)
  all_goals simp [reg,ideal,row]
  rw [hs x a,sub_eq_iff_eq_add,sub_eq_iff_eq_add']

theorem meet (hu : ∀ m n x y, m ≠ n → f m x - f n x = f m y - f n y → x = y) :
    ∀ i j, i ≠ j → (row f i ∩ row f j).card ≤ 1 := by
  intro i j h
  apply card_le_one.mpr
  rintro a ha b hb
  rcases i with (_|⟨(_|m),c⟩) <;> rcases j with (_|⟨(_|n),d⟩)
  all_goals simp [row,reg,ideal] at h ha hb
  all_goals try grind
  have hh (x : K) (e : f m x - c = f n x - d) : m ≠ n := by
    intro hmn
    apply h hmn
    rw [hmn] at e
    exact sub_right_injective e
  have hh' (x y : K) (e : f m x - c = f n x - d)
      (e' : f m y - c = f n y - d) : x = y :=
    hu m n x y (hh x e) (by rw [← sub_sub_sub_cancel_right _ _ c, ← sub_sub_sub_cancel_right (f m y) _ c, e, e']; abel)
  grind

end OMA.S_oeis_a352801.Polarity.Semifield

open Polynomial
namespace OMA.S_oeis_a352801.Polarity.Semifield
private theorem Q_eq : Q = 3^129 := by decide

/-- Fixed field of the 129th Frobenius in characteristic three. -/
private def FF (u : ℕ) (hu : u = Q) (F : Type) [Field F] [CharP F 3] : Subfield F where
  carrier := {x | x^u = x}
  add_mem' := by
    intro x y hx hy
    change (x+y)^u = x+y
    rw [hu, Q_eq,add_pow_char_pow,← Q_eq,← hu,show x^u = x from hx,show y^u = y from hy]
  mul_mem' := by
    intro x y hx hy
    change (x*y)^u = x*y
    rw [mul_pow,show x^u = x from hx,show y^u = y from hy]
  inv_mem' := by
    intro x hx
    change (x⁻¹)^u = x⁻¹
    rw [inv_pow,show x^u = x from hx]
  one_mem' := one_pow _
  zero_mem' := zero_pow (by rw [hu]; decide : u ≠ 0)
  neg_mem' := by
    intro x hx
    change (-x)^u = -x
    rw [neg_pow,show x^u = x from hx,(Nat.odd_iff.mpr (hu.symm ▸ q_odd)).neg_one_pow,neg_one_mul]

private theorem degreeP (u : ℕ) (hu : u = Q) (F : Type) [Field F] : (X^u-X : F[X]).natDegree = u := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X,natDegree_X_pow]
  rw [hu]; decide

private theorem nonzeroP (u : ℕ) (hu : u = Q) (F : Type) [Field F] : (X^u-X : F[X]) ≠ 0 := by
  intro h
  have ha := degreeP u hu F
  rw [h,natDegree_zero] at ha
  exact (by rw [hu]; decide : 0 ≠ u) ha

private theorem sepP (u : ℕ) (hu : 3 ∣ u) (F : Type) [Field F] [CharP F 3] : (X^u-X : F[X]).Separable := by
  have h : (u : F) = 0 := (CharP.cast_eq_zero_iff F 3 u).mpr hu
  use 1, X^u - X - 1
  rw [derivative_sub, derivative_X_pow, derivative_X, h]
  simp

private theorem cubic (m : ℕ) (F : Type) [Field F] [CharP F 3] :
    (X^3-X-1 : F[X]) ∣ (X^(27^m : ℕ)-X) := by
  have ha : (3 : F[X]) = 0 := by simpa using CharP.cast_eq_zero F[X] 3
  have h : (X^3-X-1 : F[X]) ∣ (X^27-X) := by
    let p := (X^3-X-1 : F[X])
    have he : X^27-X = p^9+p^3+p := by
      have he' : (X^3-X-1 : F[X])^3 = X^9-X^3-1 := by
        rw [sub_pow_char,sub_pow_char,← pow_mul,one_pow]
      have he'' : (X^3-X-1 : F[X])^9 = X^27-X^9-1 := by
        rw [show 9=3*3 by decide,pow_mul,he',sub_pow_char,sub_pow_char,← pow_mul,← pow_mul,one_pow]
      dsimp only [p]
      rw [he'',he']
      calc
        _ = X^27-X-(3:F[X]) := by rw [ha,sub_zero]
        _ = _ := by ring
    rw [he]
    exact dvd_add (dvd_add (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))) (dvd_refl _)
  apply h.trans
  suffices ht : ∀ k : ℕ, (X^27-X : F[X]) ∣ X^((27:ℕ)^k)-X from ht m
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (27:ℕ) k,pow_mul]
    rw [← sub_add_sub_cancel ((X^(27^k : ℕ) : F[X]) ^ 27) (X^27) X]
    exact dvd_add (ih.trans (sub_dvd_pow_sub_pow _ _ 27)) (dvd_refl _)


private theorem aux_field (u : ℕ) (hu : u = Q) :
    ∃ (K : Type) (_field : Field K) (_fi : Fintype K) (_cp : CharP K 3),
      Fintype.card K = u ∧ ∃ t : K, t^3 = t+1 := by
  classical
  let g := (X^u-X : (ZMod 3)[X])
  let F := SplittingField g
  have : CharP F 3 := by infer_instance
  let K := FF u hu F
  have he (x : F) : x ∈ K ↔ x ∈ g.rootSet F := by
    rw [mem_rootSet_of_ne (nonzeroP u hu (ZMod 3))]
    simp only [g,map_sub,aeval_X_pow,aeval_X,sub_eq_zero]
    rfl
  let e : K ≃ ↥(g.rootSet F) := Equiv.subtypeEquivRight he
  let : Fintype K := Fintype.ofEquiv _ e.symm
  have hc : Fintype.card K = u := by
    rw [Fintype.card_congr e]
    exact (card_rootSet_eq_natDegree (sepP u (by rw [hu]; decide) (ZMod 3))
      (SplittingField.splits g)).trans (degreeP u hu (ZMod 3))
  have hp : (X^u-X : F[X]).Splits := by
    simpa only [g, Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X]
      using SplittingField.splits g
  have hd : (X^3-X-1 : F[X]) ∣ (X^u-X) := by
    have hq : (27:ℕ)^(43:ℕ) = u := hu.symm
    simpa only [hq] using cubic 43 F
  have ht : (X^3-X-1 : F[X]).degree ≠ 0 := by
    have ht' : (X^3-X-1 : F[X]).natDegree = 3 := by
      rw [← C_1,natDegree_sub_C,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
      simp
    intro h
    rw [natDegree,h] at ht'
    contradiction
  obtain ⟨t,ht'⟩ := (hp.of_dvd (nonzeroP u hu F) hd).exists_eval_eq_zero ht
  have hmem : t ∈ K := by
    have he' := (map_dvd (evalRingHom t) hd)
    simp only [coe_evalRingHom,ht',zero_dvd_iff,eval_sub,eval_pow,eval_X,sub_eq_zero] at he'
    exact he'
  refine ⟨K,inferInstance,inferInstance,inferInstance,hc,⟨t,hmem⟩,?_⟩
  apply Subtype.ext
  simp only [eval_sub,eval_one,eval_pow,eval_X,sub_eq_zero] at ht'
  exact (sub_eq_iff_eq_add'.mp ht')

theorem exists_field :
    ∃ (K : Type) (_field : Field K) (_fi : Fintype K) (_cp : CharP K 3),
      Fintype.card K = Q ∧ ∃ t : K, t^3 = t+1 := aux_field Q rfl
end OMA.S_oeis_a352801.Polarity.Semifield

namespace OMA.S_oeis_a352801.Polarity.Semifield
variable {K : Type} [Field K] [CharP K 3] [Fintype K] [DecidableEq K]
omit [Fintype K] [DecidableEq K] in
theorem one_ne_neg : (1:K) ≠ -1 := by
  intro h
  have h1 : (1:K)+1 = 0 := by rw [← neg_eq_iff_add_eq_zero]; exact h.symm
  have h3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have h01 : (0:K)=1 := calc
    0 = 3 := h3.symm
    _ = 1+1+1 := by ring
    _ = 1 := by rw [h1,zero_add]
  exact zero_ne_one h01

theorem nosq (h : Fintype.card K = Q) (x : K) : x^2 ≠ -1 := by
  intro hx
  have hz : x ≠ 0 := by intro hz; simp [hz] at hx
  let u : Kˣ := Units.mk0 x hz
  have he : x^(Q-1) = 1 := by
    have hu := congrArg (fun a : Kˣ => (a:K)) (pow_card_eq_one (x := u))
    rw [Fintype.card_units, h] at hu
    simpa [u] using hu
  have hpow : Q-1 = 2*((Q-1)/2) := by decide
  have hodd : Odd ((Q-1)/2) := Nat.odd_iff.mpr (by decide)
  rw [hpow,pow_mul,hx,hodd.neg_one_pow] at he
  exact one_ne_neg he.symm

def f (m x : K) := m^3*x + m*x^3

omit [Fintype K] [DecidableEq K] [CharP K 3] in
theorem fsym (x y : K) : f x y = f y x := by unfold f; ring

theorem injective_step (h : Fintype.card K = Q) (m n x y : K)
    (hne : m ≠ n) (he : f m x - f n x = f m y - f n y) : x = y := by
  by_contra hxy
  have hn : m-n ≠ 0 := sub_ne_zero.mpr hne
  have hx : x-y ≠ 0 := sub_ne_zero.mpr hxy
  have hf : (m-n)*(x-y)*((m-n)^2+(x-y)^2) = 0 := by
    calc
      _ = (m-n)^3*(x-y)+(m-n)*(x-y)^3 := by ring
      _ = (f m x - f n x) - (f m y - f n y) := by
        rw [sub_pow_char,sub_pow_char]
        unfold f
        ring
      _ = 0 := sub_eq_zero.mpr he
  have he' := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hn hx)
  apply nosq h ((m-n)/(x-y))
  rw [div_pow,div_eq_iff (pow_ne_zero _ hx),neg_one_mul]
  exact eq_neg_of_add_eq_zero_left he'

end OMA.S_oeis_a352801.Polarity.Semifield

namespace A352801Fano

def digit (x i : ℕ) : ℕ := x / 3^i % 3
def mk (a b c : ℕ) : ℕ := a%3 + 3*(b%3) + 9*(c%3)
def add (x y : ℕ) : ℕ :=
  mk (digit x 0 + digit y 0) (digit x 1 + digit y 1) (digit x 2 + digit y 2)
def mul (x y : ℕ) : ℕ :=
  let a := digit x 0; let b := digit x 1; let c := digit x 2
  let d := digit y 0; let e := digit y 1; let f := digit y 2
  let j := b*f+c*e; let k := c*f
  mk (a*d+j) (a*e+b*d+j+k) (a*f+b*e+c*d+k)
def cb (x : ℕ) : ℕ := mul (mul x x) x
def star (x y : ℕ) : ℕ := add (mul (cb x) y) (mul x (cb y))

def points : List (ℕ × ℕ) := [(0,0),(1,0),(0,1),(10,11),(7,0),(0,9),(21,10)]
def lines : List (Option ℕ × ℕ) :=
  [(some 0,0),(some 26,1),(none,0),(some 15,9),(some 11,0),(some 1,1),(some 10,9)]
def inc (l : Option ℕ × ℕ) (p : ℕ × ℕ) : Bool :=
  match l with
  | (none,b) => p.1 == b
  | (some m,b) => p.2 == add (star m p.1) b

end A352801Fano


open Finset A352801Fano
namespace OMA.S_oeis_a352801.Polarity.Semifield
variable {K : Type} [Field K] [CharP K 3]

def read (t : K) (x : ℕ) : K := digit x 0 + digit x 1 * t + digit x 2 * t^2

theorem read_mk (t : K) (a b c : ℕ) :
    read t (mk a b c) = (a:K) + b*t + c*t^2 := by
  have h0 : digit (mk a b c) 0 = a%3 := by unfold digit A352801Fano.mk; norm_num; omega
  have h1 : digit (mk a b c) 1 = b%3 := by unfold digit A352801Fano.mk; norm_num; omega
  have h2 : digit (mk a b c) 2 = c%3 := by unfold digit A352801Fano.mk; norm_num; omega
  rw [read,h0,h1,h2,← CharP.cast_eq_mod K 3 a,← CharP.cast_eq_mod K 3 b,
    ← CharP.cast_eq_mod K 3 c]

theorem read_add (t : K) (x y : ℕ) : read t (add x y) = read t x + read t y := by
  rw [A352801Fano.add,read_mk,read,read]
  push_cast
  ring

theorem read_mul (t : K) (ht : t^3=t+1) (x y : ℕ) :
    read t (mul x y) = read t x * read t y := by
  have ht' : t^4=t^2+t := by rw [pow_succ,ht];ring
  unfold mul
  rw [read_mk,read,read]
  push_cast
  ring_nf
  rw [ht,ht']
  ring

theorem read_star (t : K) (ht : t^3=t+1) (x y : ℕ) :
    read t (star x y) = f (read t x) (read t y) := by
  simp only [A352801Fano.star,cb,read_add,read_mul t ht,f]
  ring

private theorem invCert : ∀ x : Fin 27, x.val ≠ 0 → ∃ y : Fin 27, mul x.val y.val = 1 := by decide

private theorem subCert : ∀ x y : Fin 27, add x.val (add y.val y.val) < 27 ∧
    (add x.val (add y.val y.val) = 0 → x.val = y.val) := by decide

theorem read_inj (t : K) (ht : t^3=t+1) {x y : ℕ} (hx : x<27) (hy : y<27)
    (he : read t x = read t y) : x=y := by
  let z := add x (add y y)
  have hz := subCert ⟨x,hx⟩ ⟨y,hy⟩
  apply hz.2
  change z=0
  by_contra hn
  obtain ⟨w,hw⟩ := invCert ⟨z,hz.1⟩ hn
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have ha : read t z = 0 := by
    rw [show z = _ from rfl,read_add,read_add,he]
    calc
      _ = 3 * read t y := by ring
      _ = _ := by rw [h3,zero_mul]
  have heq : read t (mul z w.val) = read t 1 := congrArg (read t) hw
  rw [read_mul t ht,ha,zero_mul] at heq
  have h1 : read t 1 = 1 := by norm_num [read,digit]
  exact zero_ne_one (heq.trans h1)

end OMA.S_oeis_a352801.Polarity.Semifield

open Finset A352801Fano
namespace OMA.S_oeis_a352801.Polarity.Semifield
variable {K : Type} [Field K] [CharP K 3]

def pp (i : Fin 7) := points[i.val]?.getD (0,0)
def ll (i : Fin 7) := lines[i.val]?.getD (none,0)
def Xp (t : K) (i : Fin 7) := reg (read t (pp i).1) (read t (pp i).2)
def Yl (t : K) (i : Fin 7) : Coord K :=
  match (ll i).1 with
  | none => ideal (read t (ll i).2)
  | some m => reg (read t m) (-read t (ll i).2)

private theorem smallp : ∀ i, (pp i).1 < 27 ∧ (pp i).2 < 27 := by decide
private theorem smalll : ∀ i, (ll i).2 < 27 ∧ ∀ m, (ll i).1 = some m → m < 27 := by
  have h : ∀ i, ((ll i).1.getD 0 < 27) ∧ (ll i).2 < 27 := by decide
  intro i
  refine ⟨(h i).2,?_⟩
  intro m hm
  simpa only [hm,Option.getD_some] using (h i).1

theorem Xinj (t : K) (ht : t^3=t+1) : Function.Injective (Xp t) := by
  have hx : ∀ i j, pp i = pp j → i=j := by decide
  intro i j he
  simp only [Xp,reg,Option.some.injEq,Prod.mk.injEq] at he
  exact hx i j (Prod.ext (read_inj t ht (smallp i).1 (smallp j).1 he.1)
    (read_inj t ht (smallp i).2 (smallp j).2 he.2))

theorem Yinj (t : K) (ht : t^3=t+1) : Function.Injective (Yl t) := by
  have hy : ∀ i j, ll i = ll j → i=j := by decide
  intro i j he
  apply hy i j
  unfold Yl at he
  cases hi : (ll i).1 <;> cases hj : (ll j).1 <;>
    simp only [hi,hj,reg,ideal,Option.some.injEq,Prod.mk.injEq,neg_inj] at he
  · exact Prod.ext (hi.trans hj.symm)
      (read_inj t ht (smalll i).1 (smalll j).1 he.2)
  · cases he.1
  · cases he.1
  · exact Prod.ext (hi.trans ((congrArg some (read_inj t ht ((smalll i).2 _ hi)
      ((smalll j).2 _ hj) he.1)).trans hj.symm))
      (read_inj t ht (smalll i).1 (smalll j).1 he.2)

private theorem sumsmall (x y : ℕ) : add x y < 27 := by
  unfold A352801Fano.add A352801Fano.mk
  omega

variable [Fintype K] [DecidableEq K]

theorem incidence (t : K) (ht : t^3=t+1) (i j : Fin 7) :
    Xp t j ∈ row f (Yl t i) ↔ inc (ll i) (pp j) = true := by
  unfold Xp Yl
  cases hi : (ll i).1 with
  | none =>
    have hl : ll i = (none,(ll i).2) := Prod.ext hi rfl
    conv_rhs => rw [hl]
    simp only [inc,beq_iff_eq]
    simp [row,ideal,reg]
    exact ⟨fun h => (read_inj t ht (smalll i).1 (smallp j).1 h).symm,
      fun h => congrArg (read t) h.symm⟩
  | some m =>
    have hl : ll i = (some m,(ll i).2) := Prod.ext hi rfl
    conv_rhs => rw [hl]
    rw [reg_reg,sub_neg_eq_add,← read_star t ht,← read_add]
    simp only [inc,beq_iff_eq]
    exact ⟨fun h => (read_inj t ht (sumsmall _ _) (smallp j).2 h).symm,
      fun h => congrArg (read t) h.symm⟩

private theorem wt : (∑ i : Fin 7, ∑ j : Fin 7, if inc (ll i) (pp j) then 1 else 0) = 21 := by
  decide

theorem corner (t : K) (ht : t^3=t+1) :
    weight (row f) (univ.image (Yl t)) (univ.image (Xp t)) = 21 := by
  rw [weight,sum_image (Yinj t ht).injOn,← wt]
  apply sum_congr rfl
  intro i _
  rw [inter_comm,←filter_mem_eq_inter,filter_image,card_image_of_injective _ (Xinj t ht),card_filter]
  apply sum_congr rfl
  intro j _
  exact if_congr (incidence t ht i j) rfl rfl


theorem lower :
    ∃ S : Finset (Fin N × Fin N), RectFree S ∧
      S.card + 14*(Q+1) = (N+7)*(Q+1) + 21 := by
  classical
  obtain ⟨K,fieldK,fi,cp,hc,t,ht⟩ := exists_field
  have hnum : Fintype.card (Coord K) = N+7 := by
    rw [size,hc]
    decide
  have hr : ∀ x : Coord K, (row f x).card = Q+1 := by
    intro x
    rw [regular,hc]
  have hcol : ∀ y : Coord K, (univ.filter fun x => y ∈ row f x).card = Q+1 := by
    intro y
    have he : (univ.filter fun x => y ∈ row f x) = row f y := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      exact sym f fsym x y
    rw [he,hr]
  apply lower_of_corner hr hcol (meet f (injective_step hc))
    (univ.image (Yl t)) (univ.image (Xp t)) _ _ hnum hnum (corner t ht)
  · rw [card_image_of_injective _ (Yinj t ht),card_univ,Fintype.card_fin]
  · rw [card_image_of_injective _ (Xinj t ht),card_univ,Fintype.card_fin]

theorem refute_of_completion (hc : Completes Q N) :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
      IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), Symm S ∧ RectFree S ∧ S.card = k} m ↔
      IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), RectFree S ∧ S.card = k} m) :=
  fixed_refutation hc lower

end OMA.S_oeis_a352801.Polarity.Semifield
end

section
open Finset

namespace OMA.S_oeis_a352801.Polarity.Pencils
variable {I : Type*} [Fintype I] [DecidableEq I]
  {q a : ℕ} {G : I → Finset I} {d : I → ℕ}

/-- Disjointness on the trimmed old rows. Either direction may instantiate
this incidence-free lemma. Each displayed additive error is absolute. -/
structure Data (q a : ℕ) (G : I → Finset I) (d : I → ℕ) : Prop where
  big : 10^60 ≤ q
  cap : a ≤ 10^5
  sym : ∀ x y, y ∈ G x ↔ x ∈ G y
  loop : ∀ x, x ∉ G x
  small : ∀ x, d x ≤ 10^5
  zeroG : ∀ x, d x = 0 → G x = ∅
  degree : ∀ x, q*d x ≤ (G x).card + 10^11 ∧ (G x).card ≤ q*d x + 10^11
  edge : ∀ x y, y ∈ G x → q ≤ (G x ∩ G y).card + 10^11 ∧ (G x ∩ G y).card ≤ q + 10^11
  nonedge : ∀ x y, x ≠ y → y ∉ G x → (G x ∩ G y).card ≤ 10^11
  total : a*(q+1) ≤ (∑ x, d x) + 10^9 ∧ (∑ x, d x) ≤ a*(q+1) + 10^9

def closed (G : I → Finset I) (x : I) := insert x (G x)
def blocks (G : I → Finset I) (d : I → ℕ) :=
  (univ.filter (fun x => d x = 1)).image (closed G)
def Clique (G : I → Finset I) (C : Finset I) :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → y ∈ G x

theorem mem_blocks {B : Finset I} :
    B ∈ blocks G d ↔ ∃ s, d s = 1 ∧ closed G s = B := by
  simp [blocks]

namespace Data
variable (P : Data q a G d)
include P

theorem pos {x y : I} (h : y ∈ G x) : 1 ≤ d x := by
  by_contra! he
  rw [P.zeroG x (by omega)] at h
  contradiction

theorem support_bound :
    (univ.filter (fun x => 1 ≤ d x)).card ≤ q * 10^6 := by
  have hstep : ∀ x ∈ (univ : Finset I), (if 1 ≤ d x then 1 else 0) ≤ d x := by
    intro x _
    split <;> omega
  have h := sum_le_sum hstep
  rw [← card_filter] at h
  have hq := P.big
  have ht := P.total.2
  have ha := Nat.mul_le_mul_right (q+1) P.cap
  omega

theorem double_count (S T : Finset I) :
    ∑ s ∈ S, (G s ∩ T).card = ∑ t ∈ T, (G t ∩ S).card := by
  simp_rw [inter_comm _ T,inter_comm _ S,← filter_mem_eq_inter,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  exact if_congr (P.sym s t) rfl rfl

/-- Every edge has a common neighbor of defect exactly one. If not, each of
its common neighbors supplies at least q/2 neighbors outside the first
endpoint's neighborhood. Double-counting these paths yields a contradiction. -/
theorem edge_light {x y : I} (hy : y ∈ G x) :
    ∃ s ∈ G x ∩ G y, d s = 1 := by
  let S := G x ∩ G y
  let T := (univ.filter (fun z => 1 ≤ d z)) \ closed G x
  have hq := P.big
  have hs : q ≤ S.card + 10^11 := (P.edge x y hy).1
  have ht : T.card ≤ q*10^6 := (card_le_card sdiff_subset).trans P.support_bound
  by_contra! hn
  have hlo : ∀ s ∈ S, q ≤ 2 * (G s ∩ T).card := by
    intro s h
    have hxs := (mem_inter.mp h).1
    have hg : 2 ≤ d s := by have := P.pos ((P.sym x s).mp hxs); have := hn s h; omega
    have hl := (P.degree s).1
    have hh := (P.edge x s hxs).2
    have hsub : G s \ closed G x ⊆ G s ∩ T := by
      intro z hz
      obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz
      exact mem_inter.mpr ⟨hz1,mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,P.pos ((P.sym s z).mp hz1)⟩,hz2⟩⟩
    have hlow := card_le_card hsub
    unfold closed at hlow
    have hcnt := card_inter_add_card_sdiff (G s) (closed G x)
    rw [closed,inter_insert_of_mem ((P.sym x s).mp hxs), inter_comm (G s) (G x)] at hcnt
    have hu := card_insert_le x (G x ∩ G s)
    have hm := Nat.mul_le_mul_left q hg
    omega
  have hup : ∀ t ∈ T, (G t ∩ S).card ≤ 10^11 := by
    intro t ht'
    have hn' := (mem_sdiff.mp ht').2
    simp only [closed,mem_insert,not_or] at hn'
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter
      (show S ⊆ G x from inter_subset_left) (Subset.refl (G t)))).trans (P.nonedge x t (Ne.symm hn'.1) hn'.2)
  have h1 := sum_le_sum hlo
  have h2 := sum_le_sum hup
  rw [sum_const,smul_eq_mul,← mul_sum,P.double_count] at h1
  rw [sum_const,smul_eq_mul] at h2
  have h3 : S.card*q ≤ (2*10^6*10^11)*q := by omega
  have h4 := Nat.le_of_mul_le_mul_right h3 (by omega)
  omega

theorem block_size {B : Finset I} (hB : B ∈ blocks G d) :
    q ≤ B.card + 10^11 ∧ B.card ≤ q + 10^11 + 1 := by
  obtain ⟨s,hs,rfl⟩ := mem_blocks.mp hB
  have h := P.degree s
  rw [hs,mul_one] at h
  rw [closed,card_insert_of_notMem (P.loop s)]
  omega

theorem block_clique {B : Finset I} (hB : B ∈ blocks G d) : Clique G B := by
  have hu := (P.block_size hB).2
  have hq := P.big
  obtain ⟨s,hs,rfl⟩ := mem_blocks.mp hB
  intro x hx y hy hne
  rcases mem_insert.mp hx with rfl | hx
  · exact (mem_insert.mp hy).resolve_left (Ne.symm hne)
  rcases mem_insert.mp hy with rfl | hy
  · exact (P.sym _ _).mp hx
  by_contra h
  have hu' := P.nonedge x y hne h
  have hx' := (P.edge s x hx).1
  have hy' := (P.edge s y hy).1
  have hun := card_le_card (union_subset
    (show G s ∩ G x ⊆ G s from inter_subset_left)
    (show G s ∩ G y ⊆ G s from inter_subset_left))
  have hi := card_le_card (inter_subset_inter
    (show G s ∩ G x ⊆ G x from inter_subset_right)
    (show G s ∩ G y ⊆ G y from inter_subset_right))
  have hsum := card_union_add_card_inter (G s ∩ G x) (G s ∩ G y)
  rw [closed,card_insert_of_notMem (P.loop s)] at hu
  omega

theorem block_exterior {B : Finset I} (hB : B ∈ blocks G d) {x : I} (hx : x ∉ B) :
    (G x ∩ B).card ≤ 10^11 := by
  obtain ⟨s,hs,rfl⟩ := mem_blocks.mp hB
  simp only [closed,mem_insert,not_or] at hx
  have hn : s ∉ G x := fun h => hx.2 ((P.sym x s).mp h)
  rw [closed,inter_insert_of_notMem hn]
  exact P.nonedge x s hx.1 hn

theorem covered {x y : I} (h : y ∈ G x) : ∃ B ∈ blocks G d, x ∈ B ∧ y ∈ B := by
  obtain ⟨s,hxy,hs⟩ := P.edge_light h
  obtain ⟨hx,hy⟩ := mem_inter.mp hxy
  exact ⟨closed G s,mem_blocks.mpr ⟨s,hs,rfl⟩,mem_insert_of_mem ((P.sym x s).mp hx),
    mem_insert_of_mem ((P.sym y s).mp hy)⟩

omit P [Fintype I] in
private theorem edge_support {C : Finset I} (hC : Clique G C)
    {x y : I} (hx : x ∈ C) (hy : y ∈ C) :
    C ⊆ insert x (insert y (G x ∩ G y)) := by
  intro z hz
  by_cases h : z = x
  · exact mem_insert.mpr (Or.inl h)
  by_cases h' : z = y
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl h'))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr
    ⟨hC x hx z hz (Ne.symm h),hC y hy z hz (Ne.symm h')⟩))

theorem clique_in_block {B C : Finset I} (hB : B ∈ blocks G d) (hC : Clique G C)
    (hc : q/2 < C.card) {x y : I} (hx : x ∈ C) (hy : y ∈ C)
    (hx' : x ∈ B) (hy' : y ∈ B) (hne : x ≠ y) : C ⊆ B := by
  have hq := P.big
  have h1 := (P.edge x y (hC x hx y hy hne)).2
  have h2 := (P.block_size hB).1
  have h3 := card_le_card (union_subset (edge_support (P.block_clique hB) hx' hy')
    (edge_support hC hx hy))
  have h4 := card_insert_le x (insert y (G x ∩ G y))
  have h5 := card_insert_le y (G x ∩ G y)
  have h6 := card_union_add_card_inter B C
  intro z hz
  by_contra h
  have h7 := P.block_exterior hB h
  have h8 : B ∩ C ⊆ G z ∩ B := by
    intro w hw
    obtain ⟨hw1,hw2⟩ := mem_inter.mp hw
    exact mem_inter.mpr ⟨hC z hz w hw2 (fun e => h (e.symm ▸ hw1)), hw1⟩
  have h9 := card_le_card h8
  omega

theorem unique {B C : Finset I} (hB : B ∈ blocks G d) (hC : C ∈ blocks G d)
    {x y : I} (hx : x ∈ C) (hy : y ∈ C) (hx' : x ∈ B) (hy' : y ∈ B)
    (hne : x ≠ y) : C = B := by
  have hq := P.big
  have hb := (P.block_size hB).1
  have hc := (P.block_size hC).1
  exact Subset.antisymm (P.clique_in_block hB (P.block_clique hC) (by omega) hx hy hx' hy' hne)
    (P.clique_in_block hC (P.block_clique hB) (by omega) hx' hy' hx hy hne)

theorem restore {C : Finset I} (hC : Clique G C) (hc : q/2 < C.card) :
    ∃! B, B ∈ blocks G d ∧ C ⊆ B := by
  have hq := P.big
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < C.card by omega)
  obtain ⟨B,hB,hx',hy'⟩ := P.covered (hC x hx y hy hne)
  exact ⟨B,⟨hB,P.clique_in_block hB hC hc hx hy hx' hy' hne⟩,
    fun D hD => P.unique hB hD.1 (hD.2 hx) (hD.2 hy) hx' hy' hne⟩

omit P [Fintype I] [DecidableEq I] in
theorem quantize {J : Type*} (s : Finset J) (w : J → ℕ) {q r : ℕ}
    (hq : 10^60 ≤ q) (hr : r ≤ 10^30)
    (hw : ∀ i ∈ s, q ≤ w i + 10^12 ∧ w i ≤ q + 10^12)
    (ht : q*r ≤ (∑ i ∈ s, w i) + 10^12 ∧ (∑ i ∈ s, w i) ≤ q*r + 10^12) :
    s.card = r := by
  have lo := sum_le_sum (show ∀ i ∈ s, q - 10^12 ≤ w i by
    intro i hi; have := hw i hi; omega)
  have hi := sum_le_sum (show ∀ i ∈ s, w i ≤ q + 10^12 from fun i hi => (hw i hi).2)
  rw [sum_const,smul_eq_mul,mul_comm] at lo
  rw [sum_const,smul_eq_mul,mul_comm] at hi
  apply le_antisymm
  · by_contra! h
    have hle := Nat.mul_le_mul_left (q-10^12) h
    rw [Nat.mul_succ,Nat.sub_mul] at hle
    omega
  · by_contra! h
    have hle := Nat.mul_le_mul_left q h
    rw [Nat.mul_succ] at hle
    rw [Nat.add_mul] at hi
    omega

theorem incidence (x : I) :
    ((blocks G d).filter (fun B => x ∈ B)).card = d x := by
  let F := (blocks G d).filter fun B => x ∈ B
  let parts (B : Finset I) := B.erase x
  have hd : (↑F : Set (Finset I)).PairwiseDisjoint parts := by
    intro B hb C hc ne
    obtain ⟨hB,hx⟩ := mem_filter.mp hb
    obtain ⟨hC,hx'⟩ := mem_filter.mp hc
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hne,hyb⟩ := mem_erase.mp hy
    exact ne (P.unique hC hB hyb hx (mem_erase.mp hy').2 hx' hne)
  have he : F.biUnion parts = G x := by
    ext y
    rw [mem_biUnion]
    constructor
    · rintro ⟨B,hb,hy⟩
      obtain ⟨hB,hx⟩ := mem_filter.mp hb
      obtain ⟨hne,hyb⟩ := mem_erase.mp hy
      exact P.block_clique hB x hx y hyb hne.symm
    · intro hy
      obtain ⟨B,hB,hx,hyb⟩ := P.covered hy
      exact ⟨B,mem_filter.mpr ⟨hB,hx⟩,mem_erase.mpr
        ⟨fun e => P.loop x (e ▸ hy),hyb⟩⟩
  apply quantize F (fun B => (parts B).card) P.big ((P.small x).trans (by decide))
  · intro B hb
    obtain ⟨hB,hx⟩ := mem_filter.mp hb
    have h := P.block_size hB
    unfold parts
    rw [card_erase_of_mem hx]
    omega
  · rw [← card_biUnion hd,he]
    have h := P.degree x
    omega

theorem count : (blocks G d).card = a := by
  have he : ∑ B ∈ blocks G d, B.card = ∑ x, d x := by
    have h1 : ∀ B ∈ blocks G d, B.card = ∑ x : I, if x ∈ B then 1 else 0 := by
      intro B _
      rw [← card_filter,filter_mem_eq_inter,univ_inter]
    rw [sum_congr rfl h1,sum_comm]
    simp only [← card_filter,P.incidence]
  apply quantize (blocks G d) card P.big (P.cap.trans (by decide))
  · intro B hb
    have := P.block_size hb
    omega
  · rw [he]
    have h := P.total
    have ha := P.cap
    rw [Nat.mul_succ,mul_comm a q] at h
    omega

end Data
end OMA.S_oeis_a352801.Polarity.Pencils
end

section
open Finset
namespace OMA.S_oeis_a352801.Polarity.Pencils
variable {I : Type*} [Fintype I] [DecidableEq I] {q a : ℕ}
  {G : I → Finset I} {d : I → ℕ}

/-- Old rows disjoint from a new row in the trimmed incidence structure. -/
structure Residual (q : ℕ) (G : I → Finset I) (T : Finset I) : Prop where
  inside : ∀ x ∈ T, q ≤ (G x ∩ T).card + 10^48 ∧ (G x ∩ T).card ≤ q + 10^48
  outside : ∀ x ∉ T, (G x ∩ T).card ≤ 10^48

def contained (G : I → Finset I) (d : I → ℕ) (T : Finset I) :=
  (blocks G d).filter fun B => B ⊆ T

namespace Data
variable (P : Data q a G d) {T U : Finset I}
include P

theorem overlap {B C : Finset I} (hb : B ∈ blocks G d) (hc : C ∈ blocks G d)
    (hne : B ≠ C) : (B ∩ C).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xb,xc⟩ := mem_inter.mp hx
  obtain ⟨yb,yc⟩ := mem_inter.mp hy
  exact by_contra fun hn => hne (P.unique hc hb xb yb xc yc hn)

/-- A pair of new rows admits at most one common contained block. -/
theorem common_le_one (hu : (T ∩ U).card ≤ q + 10^48) :
    (contained G d T ∩ contained G d U).card ≤ 1 := by
  apply card_le_one.mpr
  intro B hb C hc
  obtain ⟨hb1,hb2⟩ := mem_inter.mp hb
  obtain ⟨hc1,hc2⟩ := mem_inter.mp hc
  obtain ⟨hb',hb1'⟩ := mem_filter.mp hb1
  obtain ⟨hc',hc1'⟩ := mem_filter.mp hc1
  have hl := card_le_card (union_subset (subset_inter hb1' (mem_filter.mp hb2).2)
    (subset_inter hc1' (mem_filter.mp hc2).2))
  by_contra ne
  have h1 := P.overlap hb' hc' ne
  have h2 := card_union_add_card_inter B C
  have h3 := (P.block_size hb').1
  have h4 := (P.block_size hc').1
  have := P.big
  omega

theorem common_zero (hu : (T ∩ U).card ≤ 10^48) :
    (contained G d T ∩ contained G d U).card = 0 := by
  by_contra hn
  obtain ⟨B,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hb1,hb2⟩ := mem_inter.mp hb
  obtain ⟨hb',hb1'⟩ := mem_filter.mp hb1
  have hl := card_le_card (subset_inter hb1' (mem_filter.mp hb2).2)
  have h3 := (P.block_size hb').1
  have := P.big
  omega

theorem single_cover (r : Residual q G T) {x : I} (hx : x ∈ T) :
    ∃! B, B ∈ contained G d T ∧ x ∈ B := by
  have hq := P.big
  have hh := r.inside x hx
  have ex : ∃ B ∈ contained G d T, x ∈ B := by
    by_contra! hn
    let F := (blocks G d).filter fun B => x ∈ B
    have hlo : G x ∩ T ⊆ F.biUnion (fun B => B ∩ T) := by
      intro y hy
      obtain ⟨hxy,ht⟩ := mem_inter.mp hy
      obtain ⟨B,hB,hx',hy'⟩ := P.covered hxy
      exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,hx'⟩,mem_inter.mpr ⟨hy',ht⟩⟩
    have hhi : ∀ B ∈ F, (B ∩ T).card ≤ 10^48 := by
      intro B hb
      obtain ⟨hB,hx'⟩ := mem_filter.mp hb
      have hs : ¬ B ⊆ T := fun h => hn B (mem_filter.mpr ⟨hB,h⟩) hx'
      obtain ⟨z,hz,hz'⟩ := not_subset.mp hs
      have hi : B ∩ T ⊆ G z ∩ T := by
        intro y hy
        obtain ⟨hy',ht⟩ := mem_inter.mp hy
        exact mem_inter.mpr ⟨P.block_clique hB z hz y hy' (fun e => hz' (e.symm ▸ ht)),ht⟩
      exact (card_le_card hi).trans (r.outside z hz')
    have hcnt := (card_le_card hlo).trans (card_biUnion_le.trans (sum_le_sum hhi))
    rw [sum_const,smul_eq_mul,show F.card = d x from P.incidence x] at hcnt
    have := P.small x
    omega
  obtain ⟨B,hb,hx'⟩ := ex
  refine ⟨B,⟨hb,hx'⟩,?_⟩
  intro C hc
  obtain ⟨hB,ht⟩ := mem_filter.mp hb
  obtain ⟨hC,hu⟩ := mem_filter.mp hc.1
  have h1 := (P.block_size hB).1
  have h2 := (P.block_size hC).1
  have h3 := card_union_add_card_inter C B
  have h4 : C ∪ B ⊆ insert x (G x ∩ T) := by
    intro y hy
    by_cases e : y = x
    · exact mem_insert.mpr (Or.inl e)
    apply mem_insert_of_mem
    rcases mem_union.mp hy with h|h
    · exact mem_inter.mpr ⟨P.block_clique hC x hc.2 y h (Ne.symm e),hu h⟩
    · exact mem_inter.mpr ⟨P.block_clique hB x hx' y h (Ne.symm e),ht h⟩
  have h5 := (card_le_card h4).trans (card_insert_le _ _)
  by_contra ne
  have := P.overlap hC hB ne
  omega

theorem cover_count (r : Residual q G T) {t : ℕ} (ht : t ≤ 10^30)
    (hs : q*t ≤ T.card + 10^12 ∧ T.card ≤ q*t+10^12) :
    (contained G d T).card = t := by
  apply quantize (contained G d T) card P.big ht
  · intro B hb
    have h := P.block_size (mem_filter.mp hb).1
    omega
  · have hd : (↑(contained G d T) : Set (Finset I)).PairwiseDisjoint id := by
      intro B hb C hc ne
      apply disjoint_left.mpr
      intro x hx hy
      have hxt := (mem_filter.mp hb).2 hx
      exact ne ((P.single_cover r hxt).unique ⟨hb,hx⟩ ⟨hc,hy⟩)
    have he : (contained G d T).biUnion id = T := by
      ext x
      rw [mem_biUnion]
      constructor
      · rintro ⟨B,hb,hx⟩
        exact (mem_filter.mp hb).2 hx
      · intro hx
        obtain ⟨B,⟨hb,hx'⟩,_⟩ := P.single_cover r hx
        exact ⟨B,hb,hx'⟩
    rw [← he,card_biUnion hd] at hs
    exact hs

end Data
end OMA.S_oeis_a352801.Polarity.Pencils
end

section
open Finset
namespace OMA.S_oeis_a352801.Polarity.Pencils
variable {I : Type*} [Fintype I] [DecidableEq I] {q a : ℕ}
  {G R : I → Finset I} {d : I → ℕ}

structure Frame (q a : ℕ) (R G : I → Finset I) (d : I → ℕ) : Prop where
  graph : Data q a G d
  size : Fintype.card I + a = q*q + q + 1
  sym : ∀ x y, y ∈ R x ↔ x ∈ R y
  rect : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1
  disj : ∀ x y, y ∈ G x ↔ y ≠ x ∧ Disjoint (R x) (R y)
  fill : ∀ x, (R x).card + d x = q+1
  mass : ∀ x, (∑ y ∈ R x, d y) ≤ 10^5

def avoid (R : I → Finset I) (B : Finset I) := univ.filter fun x => Disjoint (R x) B

omit [Fintype I] in
theorem transposeSum {J : Type*} [DecidableEq J] (S : Finset I) (T : Finset J)
    (R : I → Finset J) (L : J → Finset I) (h : ∀ i j, j ∈ R i ↔ i ∈ L j) :
    ∑ i ∈ S, (R i ∩ T).card = ∑ j ∈ T, (L j ∩ S).card := by
  simp_rw [inter_comm _ T,inter_comm _ S,← filter_mem_eq_inter,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  exact if_congr (h s t) rfl rfl

namespace Frame
variable (P : Frame q a R G d) {B : Finset I}
include P

theorem unique_hit (hB : B ∈ blocks G d) (x : I) : (R x ∩ B).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy',hyb⟩ := mem_inter.mp hy
  obtain ⟨hz',hzb⟩ := mem_inter.mp hz
  by_contra hn
  have hd := ((P.disj y z).mp (P.graph.block_clique hB y hyb z hzb hn)).2
  exact disjoint_left.mp hd ((P.sym x y).mp hy') ((P.sym x z).mp hz')

theorem avoid_sum (hB : B ∈ blocks G d) (S : Finset I) :
    (S ∩ avoid R B).card + (∑ y ∈ B, (R y ∩ S).card) = S.card := by
  rw [transposeSum B S R R P.sym]
  have step : ∀ i ∈ S, (if i ∈ avoid R B then 1 else 0) + (R i ∩ B).card = 1 := by
    intro i _
    have hu := P.unique_hit hB i
    have hv : i ∈ avoid R B ↔ (R i ∩ B).card = 0 := by
      simp [avoid,Finset.disjoint_iff_inter_eq_empty]
    by_cases h : i ∈ avoid R B
    · simp [h,hv.mp h]
    · have hm := mt hv.mpr h
      rw [if_neg h,zero_add]
      exact Nat.le_antisymm hu (Nat.one_le_iff_ne_zero.mpr hm)
  have h := sum_congr rfl step
  rw [sum_add_distrib,←card_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one] at h
  exact h

theorem defect_block (hB : B ∈ blocks G d) :
    B.card ≤ (∑ y ∈ B, d y) ∧ (∑ y ∈ B, d y) ≤ B.card + a := by
  have ht : (∑ y ∈ B, d y) = ∑ C ∈ blocks G d, (B ∩ C).card := by
    simp_rw [← P.graph.incidence,card_filter]
    rw [sum_comm]
    simp_rw [←card_filter,filter_mem_eq_inter]
  rw [ht,←add_sum_erase _ _ hB,inter_self]
  have hstep : ∀ C ∈ (blocks G d).erase B, (B ∩ C).card ≤ 1 := by
    intro C hc
    obtain ⟨hne,hc'⟩ := mem_erase.mp hc
    exact P.graph.overlap hB hc' hne.symm
  have h := sum_le_sum hstep
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hB,P.graph.count] at h
  omega

theorem avoid_size (hB : B ∈ blocks G d) :
    B.card ≤ q+1 ∧
    q*(q+1-B.card) ≤ (avoid R B).card + 10^12 ∧
    (avoid R B).card ≤ q*(q+1-B.card) + 10^12 := by
  have hq := P.graph.big
  have ha := P.graph.cap
  have ht := P.avoid_sum hB univ
  simp only [univ_inter,inter_univ,card_univ] at ht
  have hd := P.defect_block hB
  have hh := P.size
  have h1 := sum_congr (s₁ := B) rfl (fun y _ => P.fill y)
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_succ,mul_comm B.card q] at h1
  have hlu : B.card ≤ q+1 := by
    by_contra! h
    have hc := Nat.mul_le_mul_left q h
    rw [Nat.mul_succ,Nat.mul_succ] at hc
    omega
  rw [Nat.mul_sub,Nat.mul_succ]
  omega

theorem common_card {x z : I} (hne : x ≠ z) :
    (R x ∩ R z).card + (if z ∈ G x then 1 else 0) = 1 := by
  have h := P.rect x z hne
  have hi : z ∈ G x ↔ (R x ∩ R z).card = 0 := by
    rw [P.disj, and_iff_right hne.symm, Finset.disjoint_iff_inter_eq_empty, card_eq_zero]
  by_cases hz : z ∈ G x
  · simp [hz,hi.mp hz]
  · have hm := mt hi.mpr hz
    rw [if_neg hz, add_zero]
    exact Nat.le_antisymm h (Nat.one_le_iff_ne_zero.mpr hm)

theorem count_paths {x y : I} (hn : y ∉ R x) :
    (∑ z ∈ R y, (R z ∩ R x).card) + (G x ∩ R y).card = (R y).card := by
  have h : ∀ z ∈ R y, (R z ∩ R x).card + (if z ∈ G x then 1 else 0) = 1 := by
    intro z hz
    have he : x ≠ z := fun e => hn ((P.sym y x).mp (e.symm ▸ hz))
    rw [inter_comm]
    exact P.common_card he
  have hs := sum_congr rfl h
  rw [sum_add_distrib, ←card_filter,filter_mem_eq_inter,inter_comm (R y) (G x),
    sum_const,smul_eq_mul,mul_one] at hs
  exact hs

theorem no_miss {x y : I} (h : y ∈ R x) : (G x ∩ R y).card = 0 := by
  rw [card_eq_zero,←Finset.disjoint_iff_inter_eq_empty,disjoint_left]
  intro z hz hy
  exact disjoint_left.mp ((P.disj x z).mp hz).2 h ((P.sym y z).mp hy)

theorem balance (x y : I) :
    let lhs := (G x ∩ R y).card + d y
    let rhs := d x + (G y ∩ R x).card
    let e := if y ∈ R x then 10^5 else 0
    lhs ≤ rhs + e ∧ rhs ≤ lhs + e := by
  dsimp only
  split
  next h =>
    rw [P.no_miss h,P.no_miss ((P.sym x y).mp h)]
    have hx := P.graph.small x
    have hy := P.graph.small y
    omega
  next h =>
    have hx := P.count_paths h
    have hy := P.count_paths (show x ∉ R y from fun e => h ((P.sym y x).mp e))
    rw [transposeSum (R y) (R x) R R P.sym] at hx
    have hm := P.fill x
    have hn := P.fill y
    omega
theorem avoid_balance (hB : B ∈ blocks G d) (x : I) :
    let M := ∑ z ∈ R x, (G z ∩ B).card
    let Y := (G x ∩ avoid R B).card
    q ≤ Y + M + 10^18 ∧ Y + M ≤ q + 10^18 := by
  dsimp only
  have h₁ := sum_le_sum (s := B) (fun y _ => (P.balance x y).1)
  have h₂ := sum_le_sum (s := B) (fun y _ => (P.balance x y).2)
  have err : (∑ y ∈ B, if y ∈ R x then 10^5 else 0) ≤ 10^5 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm, sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (P.unique_hit hB x)).trans (le_of_eq (one_mul _))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,
    P.graph.double_count B (R x),inter_comm (G x)] at h₁ h₂
  have hc := P.avoid_sum hB (G x)
  have he := P.graph.degree x
  have hd := P.defect_block hB
  have hb := P.graph.block_size hB
  have hs := P.graph.small x
  have ha := P.graph.cap
  have k₁ := Nat.mul_le_mul_right (d x) hb.1
  have k₂ := Nat.mul_le_mul_right (d x) hb.2
  simp only [Nat.add_mul,one_mul] at k₁ k₂
  omega

theorem residual (hB : B ∈ blocks G d) : Residual q G (avoid R B) := by
  constructor
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    have step : ∀ z ∈ R x, (G z ∩ B).card ≤ 10^11 * d z := by
      intro z hz
      by_cases e : d z = 0
      · simp [P.graph.zeroG z e]
      · have hc := P.graph.block_exterior hB (show z ∉ B from disjoint_left.mp hx' hz)
        exact hc.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e))
    have h := sum_le_sum step
    rw [←mul_sum] at h
    have hm := P.mass x
    have hb := P.avoid_balance hB x
    omega
  · intro x hx
    have hn : ¬Disjoint (R x) B := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp hn
    have sub : B.erase z ⊆ G z ∩ B := by
      intro y hy
      obtain ⟨ne,m⟩ := mem_erase.mp hy
      exact mem_inter.mpr ⟨P.graph.block_clique hB z hz' y m ne.symm,m⟩
    have h := card_le_card sub
    rw [card_erase_of_mem hz'] at h
    have h' := single_le_sum (f := fun z => (G z ∩ B).card) (fun _ _ => Nat.zero_le _) hz
    have hb := P.avoid_balance hB x
    have hs := P.graph.block_size hB
    omega
end Frame
end OMA.S_oeis_a352801.Polarity.Pencils
end

section
open Finset
namespace OMA.S_oeis_a352801.Polarity.Pencils
variable {I : Type*} [Fintype I] [DecidableEq I] {q a : ℕ}
  {G R : I → Finset I} {d : I → ℕ}
abbrev Ext (G : I → Finset I) (d : I → ℕ) := I ⊕ ↥(blocks G d)

def enlarge (R G : I → Finset I) (d : I → ℕ) : Ext G d → Finset (Ext G d)
  | .inl x => (R x).disjSum (((blocks G d).filter fun B => x ∈ B).subtype
      fun B => B ∈ blocks G d)
  | .inr B => B.val.disjSum ((contained G d (avoid R B.val)).subtype
      fun C => C ∈ blocks G d)

@[simp]
theorem inl_inl {x y : I} : Sum.inl y ∈ enlarge R G d (.inl x) ↔ y ∈ R x :=
  inl_mem_disjSum
@[simp]
theorem inl_inr {x : I} {B : ↥(blocks G d)} :
    Sum.inl x ∈ enlarge R G d (.inr B) ↔ x ∈ B.val := inl_mem_disjSum
@[simp]
theorem inr_inl {x : I} {B : ↥(blocks G d)} :
    Sum.inr B ∈ enlarge R G d (.inl x) ↔ x ∈ B.val := by
  simp only [enlarge,inr_mem_disjSum,mem_subtype,mem_filter,B.property,true_and]
@[simp]
theorem inr_inr {B C : ↥(blocks G d)} :
    Sum.inr C ∈ enlarge R G d (.inr B) ↔ C.val ⊆ avoid R B.val := by
  simp only [enlarge,inr_mem_disjSum,mem_subtype,contained,mem_filter,C.property,true_and]

namespace Frame
variable (P : Frame q a R G d)
include P

theorem avoid_comm {B C : Finset I} (h : B ⊆ avoid R C) : C ⊆ avoid R B := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩
  intro y hy hy'
  exact disjoint_left.mp (mem_filter.mp (h hy')).2 ((P.sym x y).mp hy) hx

theorem enlarge_sym (i j : Ext G d) : j ∈ enlarge R G d i ↔ i ∈ enlarge R G d j := by
  cases i <;> cases j <;> simp only [inl_inl,inl_inr,inr_inl,inr_inr]
  · exact P.sym _ _
  · exact ⟨P.avoid_comm,P.avoid_comm⟩

theorem enlarge_reg (i : Ext G d) : (enlarge R G d i).card = q+1 := by
  cases i with
  | inl x =>
    rw [enlarge,card_disjSum,card_subtype,filter_true_of_mem (fun _ h => (mem_filter.mp h).1),
        P.graph.incidence,P.fill]
  | inr B =>
    have h := P.avoid_size B.property
    have ht := P.graph.block_size B.property
    have hl := P.graph.cover_count (P.residual B.property) (by omega : q+1-B.val.card ≤ 10^30) h.2
    rw [enlarge,card_disjSum,card_subtype,filter_true_of_mem (s := contained G d (avoid R B.val)) (fun _ m => (mem_filter.mp m).1),hl]
    omega

theorem old_pair (x : I) (j : Ext G d) (hne : Sum.inl x ≠ j) :
    (enlarge R G d (.inl x) ∩ enlarge R G d j).card = 1 := by
  apply card_eq_one_iff_existsUnique.mpr
  cases j with
  | inl y =>
    have ne : x ≠ y := fun e => hne (congrArg _ e)
    by_cases he : y ∈ G x
    · obtain ⟨B,hB,hx,hy⟩ := P.graph.covered he
      refine ⟨.inr ⟨B,hB⟩,by simp [hx,hy],?_⟩
      intro z hz
      cases z with
      | inl z =>
        simp only [mem_inter,inl_inl] at hz
        exact False.elim (disjoint_left.mp ((P.disj x y).mp he).2 hz.1 hz.2)
      | inr C =>
        simp only [mem_inter,inr_inl] at hz
        exact congrArg _ (Subtype.ext (P.graph.unique hB C.property hz.1 hz.2 hx hy ne))
    · have hxy := P.common_card ne
      rw [if_neg he,add_zero] at hxy
      obtain ⟨z,hz,hu⟩ := card_eq_one_iff_existsUnique.mp hxy
      refine ⟨.inl z,by simpa only [mem_inter,inl_inl] using hz,?_⟩
      intro t ht
      cases t with
      | inl t =>
        exact congrArg _ (hu t (by simpa only [mem_inter,inl_inl] using ht))
      | inr C =>
        simp only [mem_inter,inr_inl] at ht
        exact False.elim (he (P.graph.block_clique C.property x ht.1 y ht.2 ne))
  | inr B =>
    by_cases he : x ∈ avoid R B.val
    · obtain ⟨C,⟨hC,hx⟩,hu⟩ := P.graph.single_cover (P.residual B.property) he
      obtain ⟨hC',hc⟩ := mem_filter.mp hC
      refine ⟨.inr ⟨C,hC'⟩,by simp [hx,hc],?_⟩
      intro z hz
      cases z with
      | inl z =>
        simp only [mem_inter,inl_inl,inl_inr] at hz
        exact False.elim (disjoint_left.mp (mem_filter.mp he).2 hz.1 hz.2)
      | inr U =>
        simp only [mem_inter,inr_inl,inr_inr] at hz
        exact congrArg _ (Subtype.ext (hu _ ⟨mem_filter.mpr ⟨U.property,hz.2⟩,hz.1⟩))
    · have hn : ¬Disjoint (R x) B.val := fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp hn
      refine ⟨.inl z,by simp [hz,hz'],?_⟩
      intro t ht
      cases t with
      | inl t =>
        simp only [mem_inter,inl_inl,inl_inr] at ht
        exact congrArg _ (card_le_one.mp (P.unique_hit B.property x)
          t (mem_inter.mpr ht) z (mem_inter.mpr ⟨hz,hz'⟩))
      | inr U =>
        simp only [mem_inter,inr_inl,inr_inr] at ht
        exact False.elim (he (ht.2 ht.1))

theorem center (B : ↥(blocks G d)) :
    ∃ x : I, x ∈ B.val ∧ ∀ C : ↥(blocks G d), x ∈ C.val → C = B := by
  obtain ⟨x,hx,hB⟩ := mem_blocks.mp B.property
  have hm : x ∈ B.val := hB ▸ mem_insert_self _ _
  refine ⟨x,hm,fun C hc => ?_⟩
  have hs := P.graph.incidence x
  rw [hx] at hs
  exact Subtype.ext (card_le_one.mp hs.le _ (mem_filter.mpr ⟨C.property,hc⟩)
    _ (mem_filter.mpr ⟨B.property,hm⟩))

/-- Use a center of the first block to evaluate the same length-three
walk count in the two directions. All other terms are already known. -/
theorem new_pair (B C : ↥(blocks G d)) (hne : B ≠ C) :
    (enlarge R G d (.inr B) ∩ enlarge R G d (.inr C)).card = 1 := by
  obtain ⟨x,hx,hu⟩ := P.center B
  let E := enlarge R G d
  have hm : Sum.inr B ∈ E (.inl x) := inr_inl.mpr hx
  have ht := transposeSum (E (.inl x)) (E (.inr C)) E E P.enlarge_sym
  have old : ∀ z ∈ E (.inr C), (E z ∩ E (.inl x)).card = 1 := by
    intro z hz
    rw [inter_comm]
    apply P.old_pair
    intro he
    subst z
    exact hne (hu C (inl_inr.mp hz)).symm
  have rest : ∀ z ∈ (E (.inl x)).erase (.inr B), (E z ∩ E (.inr C)).card = 1 := by
    intro z hz
    cases z with
    | inl y => exact P.old_pair y (.inr C) (by simp)
    | inr A =>
      obtain ⟨hn,hz'⟩ := mem_erase.mp hz
      exact False.elim (hn (congrArg _ (hu A (inr_inl.mp hz'))))
  have hr : ∀ i, (E i).card = q+1 := P.enlarge_reg
  rw [←add_sum_erase _ _ hm,sum_congr rfl rest,sum_congr rfl old,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,card_erase_of_mem hm,
    hr,hr] at ht
  change (E (.inr B) ∩ E (.inr C)).card = 1
  omega

theorem plane : Plane q (enlarge R G d) := by
  refine ⟨?_,P.enlarge_sym,P.enlarge_reg,?_⟩
  · unfold Ext
    rw [Fintype.card_sum,Fintype.card_coe,P.graph.count,P.size]
  · intro i j hn
    cases i with
    | inl x => exact P.old_pair x j hn
    | inr B =>
      cases j with
      | inl y => rw [inter_comm]; exact P.old_pair y _ hn.symm
      | inr C => exact P.new_pair B C (fun e => hn (congrArg _ e))

end Frame
end OMA.S_oeis_a352801.Polarity.Pencils
end

section
open Finset
namespace OMA.S_oeis_a352801.Polarity.Pencils
variable {I : Type*} [Fintype I] [DecidableEq I] {q a : ℕ}
  {M : I → Finset I}

theorem dense_avoiding (P : Plane q M) {i j : I} {X Y : Finset I}
    (hx : X ⊆ M i) (hy : Y ⊆ M j) (h : q+1 < X.card+Y.card)
    (avoidance : ∀ y ∈ Y, ∀ x ∈ X, x ∉ M y) : j ∈ M i := by
  by_contra bad
  have inc : ∀ y ∈ Y, (M y ∩ (M i \ X)).card = 1 := by
    intro y hY
    have hn : y ≠ i := fun e => bad ((P.sym _ _).mp (e ▸ hy hY : i ∈ M j))
    have he : M y ∩ (M i \ X) = M y ∩ M i := by
      ext z
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h' => ⟨h'.1,h'.2.1⟩,fun h' => ⟨h'.1,h'.2,fun m => avoidance y hY z m h'.1⟩⟩
    rw [he,P.pair _ _ hn]
  have bound : ∀ z ∈ M i \ X, (M z ∩ Y).card ≤ 1 := by
    intro z hz
    have hn : z ≠ j := fun e => bad (e ▸ (mem_sdiff.mp hz).1)
    exact (card_le_card (inter_subset_inter (Subset.refl _) hy)).trans (P.pair z j hn).le
  have ht := sum_le_sum bound
  rw [← transposeSum Y (M i \ X) M M P.sym, sum_congr rfl inc, sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one] at ht
  have hl := card_sdiff_add_card_eq_card hx
  rw [P.regular] at hl
  omega

variable {V : Type*} [DecidableEq V]
  {Old : Finset V} {R₀ : V → Finset V}

def kept (Old : Finset V) (R₀ : V → Finset V) (x : V) :=
  (R₀ x).subtype (fun y => y ∈ Old)
def trimmed (Old : Finset V) (R₀ : V → Finset V) : ↥Old → Finset ↥Old :=
  fun x => kept Old R₀ x.val

@[simp]
theorem mem_kept {x : V} {y : ↥Old} : y ∈ kept Old R₀ x ↔ y.val ∈ R₀ x := mem_subtype
@[simp]
theorem mem_trimmed {x y : ↥Old} : y ∈ trimmed Old R₀ x ↔ y.val ∈ R₀ x.val := mem_subtype
theorem kept_card (x : V) : (kept Old R₀ x).card = (R₀ x ∩ Old).card := by
  rw [kept,card_subtype,filter_mem_eq_inter]

theorem kept_overlap (hr : ∀ x y, x ≠ y → (R₀ x ∩ R₀ y).card ≤ 1)
    {x y : V} (h : x ≠ y) : (kept Old R₀ x ∩ kept Old R₀ y).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  exact Subtype.ext (card_le_one.mp (hr _ _ h)
    u.val (by simpa only [mem_inter,mem_kept] using hu)
    v.val (by simpa only [mem_inter,mem_kept] using hv))

variable {G : ↥Old → Finset ↥Old} {d : ↥Old → ℕ}

theorem kept_clique (P : Frame q a (trimmed Old R₀) G d)
    (hs : ∀ x y, y ∈ R₀ x ↔ x ∈ R₀ y)
    (hr : ∀ x y, x ≠ y → (R₀ x ∩ R₀ y).card ≤ 1)
    {x : V} (hx : x ∉ Old) : Clique G (kept Old R₀ x) := by
  intro u hu v hv hn
  refine (P.disj u v).mpr ⟨hn.symm,disjoint_left.mpr ?_⟩
  intro w hw hw'
  have hwu := (hs u.val w.val).mp (mem_trimmed.mp hw)
  have hwv := (hs v.val w.val).mp (mem_trimmed.mp hw')
  have hne : x ≠ w.val := fun e => hx (e.symm ▸ w.property)
  exact hn (Subtype.ext (card_le_one.mp (hr _ _ hne)
    u.val (mem_inter.mpr ⟨mem_kept.mp hu,hwu⟩)
    v.val (mem_inter.mpr ⟨mem_kept.mp hv,hwv⟩)))

theorem dark_avoids (hs : ∀ x y, y ∈ R₀ x ↔ x ∈ R₀ y)
    (hr : ∀ x y, x ≠ y → (R₀ x ∩ R₀ y).card ≤ 1)
    {x y : V} (hx : x ∉ Old) (hy : y ∉ Old) (he : y ∈ R₀ x)
    {u v : ↥Old} (hu : u ∈ kept Old R₀ x) (hv : v ∈ kept Old R₀ y) :
    u ∉ trimmed Old R₀ v := by
  intro h
  have hv' := (hs y v.val).mp (mem_kept.mp hv)
  have hne : x ≠ v.val := fun e => hx (e.symm ▸ v.property)
  have h' := card_le_one.mp (hr _ _ hne) y (mem_inter.mpr ⟨he,hv'⟩)
    u.val (mem_inter.mpr ⟨mem_kept.mp hu,mem_trimmed.mp h⟩)
  exact hy (h'.symm ▸ u.property)

theorem restored (P : Frame q a (trimmed Old R₀) G d)
    (hs : ∀ x y, y ∈ R₀ x ↔ x ∈ R₀ y)
    (hr : ∀ x y, x ≠ y → (R₀ x ∩ R₀ y).card ≤ 1)
    (mass : ∀ x ∉ Old, q+1 ≤ (R₀ x ∩ Old).card + 20056) :
    ∃ f : V ↪ Ext G d, ∀ i j, j ∈ R₀ i → f j ∈ enlarge (trimmed Old R₀) G d (f i) := by
  have hq := P.graph.big
  have ml : ∀ x ∉ Old, q+1 ≤ (kept Old R₀ x).card + 20056 := fun x hx =>
    by rw [kept_card]; exact mass x hx
  have lift : ∀ x ∉ Old, ∃ B : ↥(blocks G d), kept Old R₀ x ⊆ B.val := by
    intro x hx
    have k := ml x hx
    obtain ⟨B,⟨hb,hc⟩,_⟩ := P.graph.restore (kept_clique P hs hr hx) (by omega)
    exact ⟨⟨B,hb⟩,hc⟩
  choose B hB using lift
  have distinct : ∀ x (hx : x ∉ Old) y (hy : y ∉ Old), B x hx = B y hy → x = y := by
    intro x hx y hy he
    by_contra hn
    have h1 := ml x hx
    have h2 := ml y hy
    have h3 := kept_overlap (Old := Old) hr hn
    have h4 := hB x hx
    rw [he] at h4
    have h5 := card_le_card (union_subset h4 (hB y hy))
    have h6 := card_union_add_card_inter (kept Old R₀ x) (kept Old R₀ y)
    have h7 := (P.avoid_size (B y hy).property).1
    omega
  let f : V → Ext G d := fun x => if hx : x ∈ Old then .inl ⟨x,hx⟩ else .inr (B x hx)
  have hf : Function.Injective f := by
    intro x y he
    by_cases hx : x ∈ Old <;> by_cases hy : y ∈ Old <;>
      simp only [f, hx, hy, ↓reduceDIte, Sum.inl.injEq, Sum.inr.injEq,
        Subtype.mk.injEq] at he
    · exact he
    · contradiction
    · contradiction
    · exact distinct _ hx _ hy he
  refine ⟨⟨f,hf⟩,?_⟩
  intro i j h
  change f j ∈ enlarge _ _ _ (f i)
  by_cases hi : i ∈ Old <;> by_cases hj : j ∈ Old <;>
    simp only [f,hi,hj,↓reduceDIte,inl_inl,inl_inr,inr_inl,mem_trimmed]
  · exact h
  · exact hB j hj (mem_kept.mpr ((hs _ _).mp h))
  · exact hB i hi (mem_kept.mpr h)
  · let ι : ↥Old ↪ Ext G d := Function.Embedding.inl
    have contain : ∀ x (hx : x ∉ Old), (kept Old R₀ x).map ι ⊆
        enlarge (trimmed Old R₀) G d (.inr (B x hx)) := by
      intro x hx z hz
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      exact inl_inr.mpr (hB x hx hu)
    refine dense_avoiding P.plane (contain _ hi) (contain _ hj) ?_ ?_
    · have h1 := ml i hi
      have h2 := ml j hj
      rw [card_map,card_map]
      omega
    · intro v hv u hu
      obtain ⟨v',hv',rfl⟩ := mem_map.mp hv
      obtain ⟨u',hu',rfl⟩ := mem_map.mp hu
      exact fun e => dark_avoids hs hr hi hj h hu' hv' (inl_inl.mp e)

end OMA.S_oeis_a352801.Polarity.Pencils
end

section
open Finset
namespace OMA.S_oeis_a352801.Polarity.Pencils
variable {I : Type*} [Fintype I] [DecidableEq I] {q a : ℕ}
  {G R : I → Finset I} {d : I → ℕ}

structure Sparse (q a : ℕ) (R G : I → Finset I) (d : I → ℕ) : Prop where
  big : 10^60 ≤ q
  cap : a ≤ 10^5
  size : Fintype.card I + a = q*q + q + 1
  sym : ∀ x y, y ∈ R x ↔ x ∈ R y
  rect : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1
  disj : ∀ x y, y ∈ G x ↔ y ≠ x ∧ Disjoint (R x) (R y)
  fill : ∀ x, (R x).card + d x = q+1
  mass : ∀ x, (∑ y ∈ R x, d y) ≤ 10^5
  small : ∀ x, d x ≤ 10^5
  zeroG : ∀ x, d x = 0 → G x = ∅
  total : a*(q+1) ≤ (∑ x, d x) + 10^9 ∧ (∑ x, d x) ≤ a*(q+1) + 10^9

namespace Sparse
variable (P : Sparse q a R G d)
include P

theorem gsym (x y : I) : y ∈ G x ↔ x ∈ G y := by
  rw [P.disj,P.disj,ne_comm,disjoint_comm]

theorem loop (x : I) : x ∉ G x := fun h => ((P.disj x x).mp h).1 rfl

theorem common_card {x z : I} (hne : x ≠ z) :
    (R x ∩ R z).card + (if z ∈ G x then 1 else 0) = 1 := by
  have h := P.rect x z hne
  have hi : z ∈ G x ↔ (R x ∩ R z).card = 0 := by
    rw [P.disj, and_iff_right hne.symm, Finset.disjoint_iff_inter_eq_empty, card_eq_zero]
  by_cases hz : z ∈ G x
  · simp [hz,hi.mp hz]
  · have hm := mt hi.mpr hz
    rw [if_neg hz, add_zero]
    exact Nat.le_antisymm h (Nat.one_le_iff_ne_zero.mpr hm)

theorem count (x : I) (S : Finset I) :
    (∑ y ∈ S, (R y ∩ R x).card) + (G x ∩ S).card + (if x ∈ S then d x else 0)
      = S.card + (if x ∈ S then q else 0) := by
  have step : ∀ y ∈ S,
      (R y ∩ R x).card + (if y ∈ G x then 1 else 0) + (if x = y then d x else 0)
      = 1 + (if x = y then q else 0) := by
    intro y _
    by_cases h : x = y
    · subst y
      simp only [inter_self,P.loop,if_false,add_zero,if_true]
      rw [P.fill,add_comm]
    · simp only [if_neg h,add_zero,inter_comm (R y)]
      exact P.common_card h
  have h := sum_congr rfl step
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← card_filter,
      filter_mem_eq_inter,inter_comm S (G x),sum_const,smul_eq_mul,mul_one] at h
  simpa only [sum_ite_eq] using h

theorem degree (x : I) :
    (G x).card + a = q*d x + ∑ y ∈ R x, d y := by
  have hc := P.count x univ
  rw [transposeSum univ (R x) R R P.sym] at hc
  simp only [mem_univ,if_true,card_univ,inter_univ] at hc
  have hm := sum_congr (s₁ := R x) rfl (fun y _ => P.fill y)
  rw [sum_add_distrib,sum_const,smul_eq_mul, Nat.mul_succ,mul_comm (R x).card q] at hm
  have hq := congrArg (q * ·) (P.fill x)
  simp only [Nat.mul_add,mul_one] at hq
  have hs := P.size
  have hd := P.fill x
  omega

theorem count_paths {x y : I} (h : y ∉ R x) :
    (∑ z ∈ R y, (R z ∩ R x).card) + (G x ∩ R y).card = (R y).card := by
  simpa only [if_neg (mt (P.sym _ _).mpr h),add_zero] using P.count x (R y)
theorem no_miss {x y : I} (h : y ∈ R x) : (G x ∩ R y).card = 0 := by
  rw [card_eq_zero,←Finset.disjoint_iff_inter_eq_empty,disjoint_left]
  intro z hz hy
  exact disjoint_left.mp ((P.disj x z).mp hz).2 h ((P.sym y z).mp hy)

theorem balance (x y : I) :
    let lhs := (G x ∩ R y).card + d y
    let rhs := d x + (G y ∩ R x).card
    let e := if y ∈ R x then 10^5 else 0
    lhs ≤ rhs + e ∧ rhs ≤ lhs + e := by
  dsimp only
  split
  next h =>
    rw [P.no_miss h,P.no_miss ((P.sym x y).mp h)]
    have hx := P.small x
    have hy := P.small y
    omega
  next h =>
    have hx := P.count_paths h
    have hy := P.count_paths (show x ∉ R y from fun e => h ((P.sym y x).mp e))
    rw [transposeSum (R y) (R x) R R P.sym] at hx
    have hm := P.fill x
    have hn := P.fill y
    omega

/-- G-edges with one endpoint in each of R x and R y are rare:
both endpoints must have positive defect. -/
theorem cross (x y : I) : (∑ z ∈ R y, (G z ∩ R x).card) ≤ 10^10 := by
  have step : ∀ z ∈ R y, (G z ∩ R x).card ≤ 10^5 * d z := by
    intro z _
    by_cases hz : d z = 0
    · simp [P.zeroG z hz]
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz))
    have hl : ∀ u ∈ R x, (if u ∈ G z then 1 else 0) ≤ d u := by
      intro u _
      split
      next h =>
        have hzu := (P.gsym _ _).mp h
        apply Nat.pos_of_ne_zero
        intro he
        rw [P.zeroG u he] at hzu
        contradiction
      next => exact Nat.zero_le _
    have hh := sum_le_sum hl
    rw [← card_filter,filter_mem_eq_inter,inter_comm] at hh
    exact hh.trans (P.mass x)
  have h := sum_le_sum step
  rw [←mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ (P.mass y))

theorem codegree {x y : I} (hne : x ≠ y) :
    let b := if y ∈ G x then q else 0
    b ≤ (G x ∩ G y).card + 10^11 ∧ (G x ∩ G y).card ≤ b + 10^11 := by
  dsimp only
  have herr : (∑ z ∈ R y, if z ∈ R x then 10^5 else 0) ≤ 10^5 := by
    rw [←sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (P.rect y x hne.symm)).trans (le_of_eq (one_mul _))
  have h₁ := sum_le_sum (s := R y) (fun z _ => (P.balance x z).1)
  have h₂ := sum_le_sum (s := R y) (fun z _ => (P.balance x z).2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,inter_comm (G x),
    transposeSum (R y) (G x) R R P.sym] at h₁ h₂
  have h₃ := P.count y (G x)
  rw [inter_comm (G y)] at h₃
  have hd := P.degree x
  have hc := P.cross x y
  have hm := P.mass x
  have hn := P.mass y
  have hx := P.small x
  have hy := P.small y
  have ha := P.cap
  have hxy := Nat.mul_le_mul hy hx
  have hy' := congrArg (· * d x) (P.fill y)
  simp only [Nat.add_mul,one_mul] at hy'
  split <;> rename_i ht <;> simp only [ht,if_true,if_false] at h₃ <;> omega

theorem graph : Data q a G d where
  big := P.big
  cap := P.cap
  sym := P.gsym
  loop := P.loop
  small := P.small
  zeroG := P.zeroG
  degree := by
    intro x
    have hd := P.degree x
    have hm := P.mass x
    have ha := P.cap
    omega
  edge := by
    intro x y h
    simpa only [if_pos h] using P.codegree ((P.disj _ _).mp h).1.symm
  nonedge := by
    intro x y h hn
    simpa only [if_neg hn,zero_add] using (P.codegree h).2
  total := P.total

theorem frame : Frame q a R G d :=
  ⟨P.graph, P.size, P.sym, P.rect, P.disj, P.fill, P.mass⟩

end Sparse

universe u
theorem embedAfterTrim {V : Type u} [DecidableEq V] {Old : Finset V}
    {R₀ : V → Finset V} {q a : ℕ} {d : ↥Old → ℕ}
    (hq : 10^60 ≤ q) (ha : a ≤ 10^5) (size : Old.card+a=q*q+q+1)
    (hs : ∀ x y, y ∈ R₀ x ↔ x ∈ R₀ y) (hr : ∀ x y, x ≠ y → (R₀ x ∩ R₀ y).card ≤ 1)
    (retained : ∀ x ∉ Old, q+1 ≤ (R₀ x ∩ Old).card + 20056)
    (small : ∀ x, d x ≤ 10^5) (fill : ∀ x, (trimmed Old R₀ x).card + d x = q+1)
    (mass : ∀ x, (∑ y ∈ trimmed Old R₀ x, d y) ≤ 10^5)
    (total : a*(q+1) ≤ (∑ x, d x)+10^9 ∧ (∑ x, d x) ≤ a*(q+1)+10^9)
    (universal : ∀ x, d x=0 → ∀ y, x ≠ y → ¬ Disjoint (trimmed Old R₀ x) (trimmed Old R₀ y)) :
    ∃ (K : Type u) (_fi : Fintype K) (_de : DecidableEq K) (M : K → Finset K)
      (f : V ↪ K), Plane q M ∧ ∀ i j, j ∈ R₀ i → f j ∈ M (f i) := by
  let R := trimmed Old R₀
  let G : ↥Old → Finset ↥Old := fun x => univ.filter fun y => y ≠ x ∧ Disjoint (R x) (R y)
  have sp : Sparse q a (trimmed Old R₀) G d := by
    refine ⟨hq,ha,?_,?_,?_,?_,fill,mass,small,?_,total⟩
    · rw [Fintype.card_coe]; exact size
    · intro x y
      simpa only [mem_trimmed] using hs x.val y.val
    · intro x y he
      exact kept_overlap hr (fun ee => he (Subtype.ext ee))
    · intro x y
      simp only [G,R,mem_filter,mem_univ,true_and]
    · intro x hx
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨_,hy',hh⟩ := mem_filter.mp hy
      exact universal x hx y hy'.symm hh
  obtain ⟨f,hf⟩ := restored sp.frame hs hr retained
  exact ⟨Ext G d,inferInstance,inferInstance,enlarge R G d,f,sp.frame.plane,hf⟩

end OMA.S_oeis_a352801.Polarity.Pencils
end

section
open Finset
namespace OMA.S_oeis_a352801.Polarity.Pencils
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {q D : ℕ}
  {R : V → Finset V} {Old : Finset V}

/- A full row and any row through a universal full column have a 
common neighbor. We only use that the rows in the universal column
pairwise meet every other column, not any completion. -/
omit [Fintype V] in
theorem full_meets (hs : ∀ x y, y ∈ R x ↔ x ∈ R y)
    (hr : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1)
    {x y u : V} (hx : (R x).card = D)
    (hu : u ∈ R y) (hu' : (R u).card = D) (hg : ∀ z, u ≠ z → ¬Disjoint (R u) (R z)) :
    ¬Disjoint (R x) (R y) := by
  intro bad
  have hux : u ∉ R x := fun h => disjoint_left.mp bad h hu
  have hxu : x ∉ R u := fun h => hux ((hs _ _).mp h)
  have hit : ∀ z ∈ R x, (R z ∩ R u).card = 1 := by
    intro z hz
    have hn : u ≠ z := fun e => hux (e.symm ▸ hz)
    obtain ⟨w,hw,hw'⟩ := Finset.not_disjoint_iff.mp (hg z hn)
    exact le_antisymm (hr _ _ hn.symm) (card_pos.mpr ⟨w,mem_inter.mpr ⟨hw',hw⟩⟩)
  have atmost : ∀ t ∈ (R u).erase y, (R t ∩ R x).card ≤ 1 := by
    intro t ht
    exact hr _ _ (fun he => hxu (he ▸ (mem_erase.mp ht).2))
  have hc := transposeSum (R x) (R u) R R hs
  rw [sum_congr rfl hit,sum_const,smul_eq_mul,mul_one,←add_sum_erase _ _ ((hs _ _).mp hu),
      Finset.disjoint_iff_inter_eq_empty.mp bad.symm,card_empty,zero_add] at hc
  have hd := sum_le_sum atmost
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem ((hs _ _).mp hu)] at hd
  have hp' := card_pos.mpr ⟨_,(hs _ _).mp hu⟩
  omega

omit [Fintype V] in
theorem full_retained (hs : ∀ x y, y ∈ R x ↔ x ∈ R y)
    (hr : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1)
    (cap : ∀ x, (R x).card ≤ D)
    (good : ∀ x ∈ Old, ∃ u ∈ R x, (R u).card = D ∧ ∀ y, u ≠ y → ¬Disjoint (R u) (R y))
    (x : ↥Old) (h : (R x.val ∩ Old).card = D)
    (y : ↥Old) (_hne : x ≠ y) : ¬ Disjoint (trimmed Old R x) (trimmed Old R y) := by
  have he := eq_of_subset_of_card_le (inter_subset_left (s₁ := R x.val) (s₂ := Old))
    (show (R x.val).card ≤ (R x.val ∩ Old).card by rw [h]; exact cap _)
  have hd := h
  rw [he] at hd
  obtain ⟨u,hu,hu',hg⟩ := good _ y.property
  obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp
    (full_meets hs hr hd hu hu' hg)
  have hm : z ∈ R x.val ∩ Old := he.symm ▸ hz
  exact Finset.not_disjoint_iff.mpr ⟨⟨z,(mem_inter.mp hm).2⟩,mem_trimmed.mpr hz,mem_trimmed.mpr hz'⟩

theorem retain_count (R : V → Finset V) (Old : Finset V) (x : V) :
    (R x ∩ Old).card + (R x ∩ (univ \ Old)).card = (R x).card := by
  rw [←inter_sdiff_assoc,inter_univ,card_inter_add_card_sdiff]

def loss (D : ℕ) (R : V → Finset V) (Old : Finset V) (x : V) :=
  (D - (R x).card) + (R x ∩ (univ \ Old)).card

theorem loss_eq (cap : ∀ x, (R x).card ≤ D) (Old : Finset V) (x : V) :
    (R x ∩ Old).card + loss D R Old x = D := by
  unfold loss
  have hh := retain_count R Old x
  have he := cap x
  omega

theorem loss_mass (hs : ∀ x y, y ∈ R x ↔ x ∈ R y)
    (hr : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1)
    (dark : (univ \ Old).card ≤ 20000) (x : ↥Old)
    (mass : (∑ y ∈ R x.val, (D - (R y).card)) ≤ 56) :
    (∑ y ∈ trimmed Old R x, loss D R Old y.val) ≤ 10^5 := by
  change (∑ y ∈ (R x.val).subtype (fun y => y ∈ Old), loss D R Old y.val) ≤ 10^5
  rw [sum_subtype_eq_sum_filter (loss D R Old)]
  apply le_trans (sum_le_sum_of_subset (filter_subset _ _))
  unfold loss
  rw [sum_add_distrib,transposeSum (R x.val) (univ \ Old) R R hs]
  have step : ∀ t ∈ univ \ Old, (R t ∩ R x.val).card ≤ 1 := by
    intro t ht
    exact hr _ _ (fun e => (mem_sdiff.mp ht).2 (e.symm ▸ x.property))
  have k := sum_le_sum step
  rw [sum_const,smul_eq_mul,mul_one] at k
  omega

theorem loss_total (hs : ∀ x y, y ∈ R x ↔ x ∈ R y)
    (cap : ∀x, (R x).card ≤ D) (short : ∀x, D ≤ (R x).card + 56)
    (dark : (univ \ Old).card ≤ 20000)
    (total : 7*D ≤ (∑ x, (D - (R x).card))+100 ∧ (∑ x, (D - (R x).card)) ≤ 7*D) :
    let a := 7 + (univ \ Old).card
    let s := ∑ x : ↥Old, loss D R Old x.val
    a*D ≤ s+10^9 ∧ s ≤ a*D+10^9 := by
  dsimp only
  rw [sum_coe_sort Old (loss D R Old), Nat.add_mul]
  unfold loss
  rw [sum_add_distrib, transposeSum Old (univ \ Old) R R hs]
  have step : ∀ x ∈ univ \ Old, D ≤ (R x ∩ Old).card + 20056 := by
    intro x _
    have h := retain_count R Old x
    have h' := card_le_card (inter_subset_right (s₁ := R x) (s₂ := univ \ Old))
    have h₁ := short x
    omega
  have upper : ∀ x ∈ univ \ Old, (R x ∩ Old).card ≤ D := fun x _ =>
    (card_le_card inter_subset_left).trans (cap x)
  have deficit : ∀ x ∈ univ \ Old, D - (R x).card ≤ 56 := fun x _ =>
    Nat.sub_le_iff_le_add'.mpr (short x)
  have h₁ := sum_le_sum step
  have h₂ := sum_le_sum upper
  have h₃ := sum_le_sum deficit
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at h₁
  rw [sum_const,smul_eq_mul] at h₂ h₃
  have h₄ := sum_sdiff (f := fun x => D - (R x).card) (subset_univ Old)
  omega

theorem rawEmbedding {R₀ : V → Finset V} (hq : 10^60 ≤ q)
    (size : Fintype.card V + 7 = q*q+q+1)
    (hs : ∀ x y, y ∈ R₀ x ↔ x ∈ R₀ y)
    (hr : ∀ x y, x≠y → (R₀ x ∩ R₀ y).card ≤ 1)
    (cap : ∀ x, (R₀ x).card ≤ q+1)
    (short : ∀ x, q+1 ≤ (R₀ x).card + 56)
    (dark : (univ \ Old).card ≤ 20000)
    (mass : ∀ x ∈ Old, (∑ y ∈ R₀ x, (q+1 - (R₀ y).card)) ≤ 56)
    (total : 7*(q+1) ≤ (∑ x, (q+1 - (R₀ x).card))+100 ∧
      (∑ x, (q+1 - (R₀ x).card)) ≤ 7*(q+1))
    (good : ∀ x ∈ Old, ∃ u ∈ R₀ x, (R₀ u).card = q+1 ∧ ∀ y, u ≠ y → ¬Disjoint (R₀ u) (R₀ y)) :
    ∃ (K : Type u) (_fi : Fintype K) (_de : DecidableEq K) (M : K → Finset K)
      (f : V ↪ K), Plane q M ∧ ∀ i j, j ∈ R₀ i → f j ∈ M (f i) := by
  have retained : ∀ x, q+1 ≤ (R₀ x ∩ Old).card + 20056 := by
    intro x
    have h := retain_count R₀ Old x
    have h' := card_le_card (inter_subset_right (s₁ := R₀ x) (s₂ := univ \ Old))
    have h₁ := short x
    omega
  refine embedAfterTrim (a := 7 + (univ \ Old).card)
    (d := fun x : ↥Old => loss (q+1) R₀ Old x.val) hq (by omega) ?_ hs hr
    (fun x _ => retained x) ?_ ?_ ?_ (loss_total hs cap short dark total) ?_
  · have h := card_sdiff_add_card_eq_card (subset_univ Old)
    rw [card_univ] at h
    omega
  · intro x
    have h := loss_eq cap Old x.val
    have hr' := retained x.val
    omega
  · intro x
    rw [trimmed,kept_card]
    exact loss_eq cap Old x.val
  · intro x
    exact loss_mass hs hr dark x (mass x x.property)
  · intro x hx
    have he := loss_eq cap Old x.val
    rw [hx,add_zero] at he
    exact full_retained hs hr cap good x he

end OMA.S_oeis_a352801.Polarity.Pencils
end

section
open Finset
namespace OMA.S_oeis_a352801.Polarity.Pencils

def Stable {V : Type*} [Fintype V] [DecidableEq V] (q : ℕ) (R : V → Finset V) : Prop :=
  (∀ x, (R x).card ≤ q+1) ∧
  (7*(q+1) ≤ (∑ x, (q+1 - (R x).card))+100 ∧ (∑ x, (q+1 - (R x).card)) ≤ 7*(q+1)) ∧
  (∀ x, 4*q ≤ 5*((R x).card - 1)) ∧
  ∃ Good : Finset V, (univ \ Good).card ≤ 100*q ∧
    ∀ u ∈ Good, (R u).card = q+1 ∧ ∀ y, u ≠ y → ¬Disjoint (R u) (R y)

def RawStability : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (q : ℕ) (R : V → Finset V),
    10^60 ≤ q → Fintype.card V + 7 = q*q+q+1 →
    (∀ x y, y ∈ R x ↔ x ∈ R y) →
    (∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1) →
    Fintype.card V * (q+1) ≤ (∑ x, (R x).card) + 7*(q+1) → Stable q R

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {q : ℕ}
  {R : V → Finset V} {Good : Finset V}

def daylight (R : V → Finset V) (Good : Finset V) :=
  univ.filter fun x => ¬ Disjoint (R x) Good

theorem dark_bound
    (hq : 10^60 ≤ q)
    (hr : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1)
    (coarse : ∀ x, 4*q ≤ 5*((R x).card - 1))
    (bad : (univ \ Good).card ≤ 100*q) :
    (univ \ daylight R Good).card ≤ 20000 := by
  let X := univ \ daylight R Good
  let Y := univ \ Good
  let T := fun x : ↥X => kept Y R x.val
  have same : ∀ x : ↥X, (T x).card = (R x.val).card := by
    intro x
    have ho : x.val ∉ daylight R Good := (mem_sdiff.mp x.property).2
    have h : Disjoint (R x.val) Good := by
      by_contra hn
      exact ho (mem_filter.mpr ⟨mem_univ _,hn⟩)
    have hy : R x.val ⊆ Y := fun y m => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp h m⟩
    change (kept Y R x.val).card = _
    rw [kept_card,inter_eq_left.mpr hy]
  have pack := (Corner.pairPacking T (by
    intro i j h a ha b hb ha' hb'
    exact Subtype.ext (card_le_one.mp (hr i.val j.val (fun e => h (Subtype.ext e)))
      _ (mem_inter.mpr ⟨mem_kept.mp ha,mem_kept.mp ha'⟩)
      _ (mem_inter.mpr ⟨mem_kept.mp hb,mem_kept.mp hb'⟩)))).1
  rw [Fintype.card_coe] at pack
  have step : ∀ x ∈ (univ : Finset ↥X),
      16 * (q*q) ≤ 25 * ((T x).card * (T x).card - (T x).card) := by
    intro x _
    rw [same]
    have h := coarse x.val
    have h' : 4*q ≤ 5*(R x.val).card := by omega
    have hl := Nat.mul_le_mul h' h
    rw [show 4*q*(4*q)=16*(q*q) by ring,
        show 5*(R x.val).card*(5*((R x.val).card-1)) =
         25*((R x.val).card*((R x.val).card-1)) by ring,
        Nat.mul_sub,mul_one] at hl
    exact hl
  have lower := sum_le_sum step
  rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,←mul_sum] at lower
  have up : Y.card * Y.card ≤ 10000 * (q*q) := by
    rw [show 10000 * (q*q) = (100*q)*(100*q) by ring]
    exact Nat.mul_le_mul bad bad
  change X.card ≤ 20000
  by_contra! hn
  have h := Nat.mul_le_mul_right (16*(q*q)) hn
  have hp : 0 < q*q := Nat.mul_pos (by omega) (by omega)
  omega

def deficit (q : ℕ) (R : V → Finset V) (x : V) := q+1 - (R x).card
def mass (q : ℕ) (R : V → Finset V) (x : V) := ∑ y ∈ R x, deficit q R y

theorem walk_sum (hs : ∀ x y, y ∈ R x ↔ x ∈ R y) (x : V) (f : V → ℕ) :
    (∑ z ∈ R x, ∑ y ∈ R z, f y) = ∑ y, (R y ∩ R x).card * f y := by
  have h : ∀ z, (∑ y ∈ R z, f y) = ∑ y, if y ∈ R z then f y else 0 := by
    intro z
    rw [← sum_filter,show (univ.filter fun y => y ∈ R z) = R z by ext; simp]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter,sum_const,smul_eq_mul,inter_comm,←filter_mem_eq_inter]
  congr 2
  ext z
  simp only [mem_filter,hs z y]

omit [Fintype V] [DecidableEq V] in
theorem mass_degree (cap : ∀ x, (R x).card ≤ q+1) (x : V) :
    mass q R x + (∑ z ∈ R x, (R z).card) = (R x).card*(q+1) := by
  have step : ∀ z ∈ R x, deficit q R z + (R z).card = q+1 :=
    fun z _ => Nat.sub_add_cancel (cap z)
  have h := sum_congr rfl step
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  exact h

theorem common_sum (hs : ∀ x y, y ∈ R x ↔ x ∈ R y) (x : V) :
    (∑ z ∈ R x, (R z).card) = ∑ y, (R y ∩ R x).card := by
  simpa only [sum_const,smul_eq_mul,mul_one] using walk_sum hs x (fun _ => 1)

theorem mass_floor (size : Fintype.card V + 7 = q*q+q+1)
    (hs : ∀ x y, y ∈ R x ↔ x ∈ R y) (hr : ∀ x y, x≠y → (R x ∩ R y).card ≤ 1)
    (cap : ∀ x, (R x).card ≤ q+1) (x : V) :
    7 ≤ mass q R x + 7*deficit q R x := by
  by_cases h : deficit q R x = 0
  · have hx : (R x).card = q+1 := le_antisymm (cap x) (Nat.sub_eq_zero_iff_le.mp h)
    have ht := mass_degree cap x
    rw [common_sum hs x,←add_sum_erase _ _ (mem_univ x),inter_self,hx,
        show (q+1)*(q+1) = q*q+q+q+1 by ring] at ht
    have step : ∀ y ∈ univ.erase x, (R y ∩ R x).card ≤ 1 :=
      fun y hy => hr y x (mem_erase.mp hy).1
    have b := sum_le_sum step
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ x),card_univ] at b
    have hn := Fintype.card_pos_iff.mpr (Nonempty.intro x)
    omega
  · omega

theorem at_good (size : Fintype.card V + 7 = q*q+q+1)
    (hs : ∀ x y, y ∈ R x ↔ x ∈ R y) (hr : ∀ x y, x≠y → (R x ∩ R y).card ≤ 1)
    (cap : ∀ x, (R x).card ≤ q+1) {x : V}
    (hx : (R x).card = q+1) (hg : ∀ y, x≠y → ¬Disjoint (R x) (R y)) :
    mass q R x = 7 ∧ (∑ z ∈ R x, mass q R z) = ∑ y, deficit q R y := by
  have meet : ∀ y ∈ univ.erase x, (R y ∩ R x).card = 1 := by
    intro y hy
    have hm := (mem_erase.mp hy).1
    obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp (hg _ hm.symm)
    exact le_antisymm (hr _ _ hm) (card_pos.mpr ⟨z,mem_inter.mpr ⟨hz',hz⟩⟩)
  constructor
  · have ht := mass_degree cap x
    rw [common_sum hs x,←add_sum_erase _ _ (mem_univ x),inter_self,hx,
      show (q+1)*(q+1) = q*q+q+q+1 by ring,sum_congr rfl meet,
      sum_const,smul_eq_mul,mul_one,card_erase_of_mem (mem_univ x),card_univ] at ht
    have hn := Fintype.card_pos_iff.mpr (Nonempty.intro x)
    omega
  · have hd : deficit q R x = 0 := by simp [deficit,hx]
    unfold mass
    rw [walk_sum hs x,←add_sum_erase _ _ (mem_univ x),
      ←add_sum_erase _ (deficit q R) (mem_univ x),hd,mul_zero]
    exact congrArg (0 + ·) (sum_congr rfl (fun y hy => by rw [meet y hy,one_mul]))

theorem daylight_mass (size : Fintype.card V + 7 = q*q+q+1)
    (hs : ∀ x y, y ∈ R x ↔ x ∈ R y) (hr : ∀ x y, x≠y → (R x ∩ R y).card ≤ 1)
    (cap : ∀ x, (R x).card ≤ q+1)
    (total : (∑ x, deficit q R x) ≤ 7*(q+1))
    (hg : ∀ u ∈ Good, (R u).card = q+1 ∧ ∀ y, u≠y → ¬Disjoint (R u) (R y))
    (x : V) (hx : x ∈ daylight R Good) :
    mass q R x ≤ 56 := by
  obtain ⟨u,hu,hg'⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hx).2
  obtain ⟨h₁,h₂⟩ := hg u hg'
  obtain ⟨hw,hsum⟩ := at_good size hs hr cap h₁ h₂
  have htotal : (∑ z ∈ R u, (mass q R z + 7*deficit q R z)) ≤ 7*(q+1)+49 := by
    rw [sum_add_distrib,←mul_sum,hsum,show (∑ z ∈ R u, deficit q R z) = 7 from hw]
    omega
  have step := sum_le_sum (s := (R u).erase x) (fun z _ => mass_floor size hs hr cap z)
  have hm := (hs _ _).mp hu
  rw [←add_sum_erase _ _ hm] at htotal
  rw [sum_const,smul_eq_mul,card_erase_of_mem hm,h₁] at step
  omega

theorem readyEmbedding (hq : 10^60 ≤ q)
    (size : Fintype.card V + 7 = q*q+q+1)
    (hs : ∀ x y, y ∈ R x ↔ x ∈ R y) (hr : ∀ x y, x≠y → (R x ∩ R y).card ≤ 1)
    (h : Stable q R) :
    ∃ (K : Type u) (_fi : Fintype K) (_de : DecidableEq K) (M : K → Finset K)
      (f : V ↪ K), Plane q M ∧ ∀ i j, j ∈ R i → f j ∈ M (f i) := by
  obtain ⟨cap,total,coarse,good,bad,hg⟩ := h
  have dark := dark_bound hq hr coarse bad
  have hmass := daylight_mass size hs hr cap total.2 hg
  have hsmall : ∀ x, q+1 ≤ (R x).card + 56 := by
    intro x
    have ne : ¬ R x ⊆ univ \ daylight R good := by
      intro hn
      have hle := card_le_card hn
      have hc := coarse x
      omega
    obtain ⟨y,hy,hy'⟩ := not_subset.mp ne
    have hd : y ∈ daylight R good := by
      by_contra hx
      exact hy' (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
    have hm := hmass y hd
    have he : deficit q R x ≤ mass q R y :=
      single_le_sum (f := deficit q R) (fun _ _ => Nat.zero_le _) ((hs _ _).mp hy)
    unfold deficit at he
    omega
  refine rawEmbedding hq size hs hr cap hsmall dark hmass total ?_
  intro x hx
  obtain ⟨u,hu,hg'⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hx).2
  exact ⟨u,hu,hg u hg'⟩

theorem completes_of_stable (stable : RawStability) : Completes Q N := by
  intro S sym rf ht
  let R := Corner.rows S
  have hs : ∀ x y, y ∈ R x ↔ x ∈ R y := by
    intro x y
    simpa only [R,Corner.rows,mem_filter,mem_univ,true_and] using sym x y
  have hr : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1 := by
    intro x y hxy
    apply card_le_one.mpr
    intro i hi j hj
    simp only [R,Corner.rows,mem_inter,mem_filter,mem_univ,true_and] at hi hj
    exact by_contra fun hn => rf x y i j hxy hn ⟨hi.1,hj.1,hi.2,hj.2⟩
  have size : Fintype.card (Fin N) + 7 = Q*Q+Q+1 := by rw [Fintype.card_fin]; decide
  have bd : Fintype.card (Fin N)*(Q+1) ≤ (∑ x, (R x).card) + 7*(Q+1) := by
    rw [Fintype.card_fin,Corner.rowSum S]
    rw [Nat.add_mul] at ht
    omega
  obtain ⟨K,fi,de,M,f,P,hf⟩ := readyEmbedding q_big size hs hr (stable _ _ _ q_big size hs hr bd)
  refine ⟨K,fi,de,M,f,P,fun i j h => hf i j ?_⟩
  exact mem_filter.mpr ⟨mem_univ _,h⟩

theorem ultimate (stable : RawStability) :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
      IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), Symm S ∧ RectFree S ∧ S.card = k} m ↔
      IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), RectFree S ∧ S.card = k} m) :=
  Semifield.refute_of_completion (completes_of_stable stable)
end OMA.S_oeis_a352801.Polarity.Pencils
end

section
open Finset
namespace OMA.S_oeis_a352801.Polarity.Pencils
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {R : V → Finset V}

theorem mass_sum (hs : ∀ x y, y ∈ R x ↔ x ∈ R y)
    (cap : ∀ x, (R x).card ≤ q+1) :
    (∑ x, mass q R x) ≤ (q+1) * ∑ x, deficit q R x := by
  have h : ∀ x, mass q R x = ∑ y, if y ∈ R x then deficit q R y else 0 := by
    intro x
    rw [←sum_filter,show (univ.filter fun y => y ∈ R x) = R x by ext; simp]
    rfl
  simp_rw [h]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  have he : (univ.filter fun x => y ∈ R x) = R y := by
    ext x
    simp only [mem_filter,mem_univ,true_and,hs x y]
  rw [←sum_filter,he,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (cap y)

/-- In a dense rectangle-free matrix with degrees at most q+1, sum
the deficits weighted by the degrees. Full rows force a mass of at
least seven; the remaining rows each count at least one unit of deficit. -/
theorem lower_total
    (size : Fintype.card V + 7 = q*q+q+1)
    (hs : ∀ x y, y ∈ R x ↔ x ∈ R y) (hr : ∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1)
    (cap : ∀ x, (R x).card ≤ q+1) :
    7*(q+1) ≤ (∑ x, (q+1 - (R x).card))+100 := by
  let s := ∑ x, deficit q R x
  change 7*(q+1) ≤ s+100
  have h := sum_le_sum (s := (univ : Finset V)) (fun x _ => mass_floor size hs hr cap x)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,←mul_sum] at h
  have h' : Fintype.card V*7 ≤ (q+8)*s := by
    rw [show q+8=q+1+7 by omega,add_mul]
    exact h.trans (Nat.add_le_add_right (mass_sum hs cap) _)
  by_contra! bad
  have k := Nat.mul_le_mul_left (q+8) bad.le
  rw [Nat.mul_add,show (q+8)*(7*(q+1))=7*(q*q)+63*q+56 by ring] at k
  omega

end OMA.S_oeis_a352801.Polarity.Pencils
end

open Finset
namespace A352801Stability

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def cols (R : I → Finset J) (j : J) : Finset I :=
  univ.filter fun i => j ∈ R i

def RectangleFree (R : I → Finset J) : Prop :=
  ∀ i i' : I, i ≠ i' → ∀ x y : J,
    x ∈ R i → y ∈ R i → x ∈ R i' → y ∈ R i' → x = y

def GoodPoint (R : I → Finset J) (D : ℕ) (j : J) : Prop :=
  (cols R j).card = D ∧ ∀ t : J, t ≠ j → ∃ i : I, j ∈ R i ∧ t ∈ R i

/-- A full point outside a line supplies a different joining line for
each point on that line. This rules out all excess line degrees. -/
theorem rowCard_le_of_good_outside (R : I → Finset J) (D : ℕ)
    (hR : RectangleFree R) (i : I) (p : J) (hp : p ∉ R i)
    (hg : GoodPoint R D p) : (R i).card ≤ D := by
  classical
  have he (x : J) (hx : x ∈ R i) : ∃ j : I, p ∈ R j ∧ x ∈ R j :=
    hg.2 x (fun h => hp (h ▸ hx))
  let f (x : J) : I := if h : x ∈ R i then (he x h).choose else i
  have hf (x : J) (hx : x ∈ R i) : p ∈ R (f x) ∧ x ∈ R (f x) := by
    simpa only [f, dif_pos hx] using (he x hx).choose_spec
  rw [← hg.1]
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    exact mem_filter.2 ⟨mem_univ _, (hf x hx).1⟩
  · intro x hx y hy hxy
    have hne : i ≠ f x := fun h => hp (h ▸ (hf x hx).1)
    have hy' : y ∈ R (f x) := hxy.symm ▸ (hf y hy).2
    exact hR i (f x) hne x y hx hy (hf x hx).2 hy'

/-- A uniform outside supply follows whenever a uniform upper bound on row
length is less than the number of good points. -/
theorem all_rowCard_le_of_many_good (R : I → Finset J) (D C : ℕ)
    (hR : RectangleFree R) (U : Finset J)
    (hU : ∀ p ∈ U, GoodPoint R D p) (hN : C < U.card)
    (hC : ∀ i, (R i).card ≤ C) (i : I) : (R i).card ≤ D := by
  classical
  have hs : ¬ U ⊆ R i := fun e => (not_le_of_gt hN) ((card_le_card e).trans (hC i))
  obtain ⟨p,hp,hout⟩ := not_subset.mp hs
  exact rowCard_le_of_good_outside R D hR i p hout (hU p hp)


theorem quantitative_deficit (q A B k n : ℝ)
    (hq : 10000 ≤ q) (hN : n ≤ (1001/1000:ℝ)*q^2)
    (hcount : A ≤ 17*k) (hB : A-8*q ≤ B) (hK : k ≤ n)
    (hcs : q^2*B^2 ≤ (n-k)*(A^2+17*q*A))
    (hsecond : q^2*B ≤ A^2+17*q*A) : A < 10000*q := by
  by_contra! ha
  have hqp : 0 < q := by linarith
  have ha' : 0 < A := by linarith
  have hb : (999/1000:ℝ)*A ≤ B := by linarith
  have hm : A^2+17*q*A ≤ (1002/1000:ℝ)*A^2 := by
    have hx : 17*q ≤ (2/1000:ℝ)*A := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hx ha'.le]
  have hbb : ((999/1000:ℝ)*A)^2 ≤ B^2 := by
    exact pow_le_pow_left₀ (by positivity) hb _
  have hpre : q^2*((999/1000:ℝ)*A)^2 ≤ (n-k)*((1002/1000:ℝ)*A^2) :=
    (mul_le_mul_of_nonneg_left hbb (sq_nonneg q)).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hK)))
  have hc : ((999/1000:ℝ)^2*q^2)*A^2 ≤ ((1002/1000:ℝ)*(n-k))*A^2 := by
    calc
      _ = q^2*((999/1000:ℝ)*A)^2 := by ring
      _ ≤ (n-k)*((1002/1000:ℝ)*A^2) := hpre
      _ = _ := by ring
  have hNk := le_of_mul_le_mul_right hc (sq_pos_of_ne_zero ha'.ne')
  have hk1 : k ≤ (6/1000:ℝ)*q^2 := by
    nlinarith only [hNk, hN, sq_nonneg q]
  have hAl : A ≤ (102/1000:ℝ)*q^2 := by linarith
  have hd := (mul_le_mul_of_nonneg_left hb (sq_nonneg q)).trans hsecond
  have hz : (((999/1000:ℝ)*q^2)*A) ≤ (A+17*q)*A := by
    calc
      _ = q^2*((999/1000:ℝ)*A) := by ring
      _ ≤ A^2+17*q*A := hd
      _ = _ := by ring
  have hAm := le_of_mul_le_mul_right hz ha'
  have hqSq : 10000*q ≤ q^2 := by nlinarith [mul_le_mul_of_nonneg_right hq hqp.le]
  nlinarith only [hAl,hAm,hqSq,hqp]


/-- The other lines met by a line form the disjoint union of the other
lines through each of its points. -/
theorem sum_colCard_sub_le (R : I → Finset J) (hR : RectangleFree R)
    (i : I) : ∑ p ∈ R i, ((cols R p).card - 1) ≤ Fintype.card I - 1 := by
  classical
  let T (p : J) := (cols R p).erase i
  have hp : Set.PairwiseDisjoint ((R i : Finset J) : Set J) T := by
    intro x hx y hy hxy
    change Disjoint (T x) (T y)
    rw [disjoint_left]
    intro j hj hj'
    have hji : j ≠ i := (mem_erase.1 hj).1
    have h1 : x ∈ R j := (mem_filter.1 ((mem_erase.1 hj).2)).2
    have h2 : y ∈ R j := (mem_filter.1 ((mem_erase.1 hj').2)).2
    exact hxy (hR i j hji.symm x y hx hy h1 h2)
  have hs : (R i).biUnion T ⊆ (univ : Finset I).erase i := by
    intro j hj
    obtain ⟨p,_,hp⟩ := mem_biUnion.1 hj
    exact mem_erase.2 ⟨(mem_erase.1 hp).1,mem_univ _⟩
  have hrew :
      (∑ p ∈ R i, (T p).card) = ∑ p ∈ R i, ((cols R p).card - 1) := by
    apply sum_congr rfl
    intro p hp
    exact card_erase_of_mem (mem_filter.2 ⟨mem_univ _,hp⟩)
  rw [← hrew, ← card_biUnion hp, ← card_univ (α:=I), ← card_erase_of_mem (mem_univ i)]
  exact card_le_card hs


noncomputable def rowWeight (R : I → Finset J) (w : J → ℝ) (i : I) : ℝ :=
  ∑ j ∈ R i, w j

/-- Exchange the two sums over an incidence relation without invoking a
matrix-algebra lemma or requiring row and column types to agree. -/
theorem sum_rowWeight (R : I → Finset J) (w : J → ℝ) :
    ∑ i, rowWeight R w i = ∑ j, ((cols R j).card : ℝ)*w j := by
  classical
  unfold rowWeight cols
  calc
    (∑ i : I, ∑ j ∈ R i, w j) =
        ∑ i : I, ∑ j : J, if j ∈ R i then w j else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp
    _ = ∑ j : J, ∑ i : I, if j ∈ R i then w j else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Once r_j=D−d_j on positive columns, the neighbor weight sums to
D ∑d_j − ∑d_j². This identity includes zero weights without any restrictions. -/
theorem sum_deficit_neighbors (R : I → Finset J) (d : J → ℝ) (D : ℝ)
    (hd : ∀ j, d j = 0 ∨ ((cols R j).card : ℝ) = D-d j) :
    ∑ i, rowWeight R d i = D*(∑ j, d j) - ∑ j, (d j)^2 := by
  rw [sum_rowWeight, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases hd j with h | h
  · simp [h]
  · rw [h]
    ring


/-- Weighted counting at one row: the number of other met rows is at most n−1.
The variables d and e can represent the shortages and excesses of column
degrees around D=q+1. -/
theorem rowWeight_relation (R : I → Finset J) (hR : RectangleFree R)
    (i : I) (q h : ℝ) (d e : J → ℝ)
    (hn : (Fintype.card I : ℝ) = q^2+q+1-h)
    (hnpos : 1 ≤ Fintype.card I)
    (hd : ∀ j, ((cols R j).card : ℝ) = q+1-d j+e j) :
    h+q*((R i).card-(q+1)) ≤ rowWeight R d i - rowWeight R e i := by
  classical
  have hCard := sum_colCard_sub_le R hR i
  have hL : (∑ p ∈ R i, (((cols R p).card-1 : ℕ) : ℝ)) ≤
    (((Fintype.card I)-1 : ℕ) : ℝ) := by exact_mod_cast hCard
  have hc : ∀ p ∈ R i, 1 ≤ (cols R p).card := by
    intro p hp
    exact Finset.one_le_card.2 ⟨i, mem_filter.2 ⟨mem_univ _,hp⟩⟩
  have he : (∑ p ∈ R i, (((cols R p).card-1 : ℕ) : ℝ)) =
      (∑ p ∈ R i, (q-d p+e p)) := by
    apply sum_congr rfl
    intro p hp
    rw [Nat.cast_sub (hc p hp), Nat.cast_one, hd p]
    ring
  rw [he, Nat.cast_sub hnpos, Nat.cast_one, hn, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul] at hL
  unfold rowWeight
  linarith only [hL]


/-- Weighted second moment, counted by pairs of incident columns. -/
theorem sum_rowWeight_sq (R : I → Finset J) (d : J → ℝ) :
    ∑ i, (rowWeight R d i)^2 =
      ∑ x : J, ∑ y : J, ((cols R x ∩ cols R y).card : ℝ) * (d x*d y) := by
  classical
  have hw (i : I) : rowWeight R d i = ∑ j : J, if j ∈ R i then d j else 0 := by
    unfold rowWeight
    rw [← sum_filter]
    simp
  have hb (i : I) : (rowWeight R d i)^2 =
      ∑ x : J, ∑ y : J, if x ∈ R i ∧ y ∈ R i then d x*d y else 0 := by
    rw [hw, pow_two, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hx : x ∈ R i <;> by_cases hy : y ∈ R i <;> simp [hx,hy]
  simp_rw [hb]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have hc : (univ : Finset I).filter (fun i => x ∈ R i ∧ y ∈ R i) =
      cols R x ∩ cols R y := by
    ext i
    simp [cols]
  rw [← sum_filter, hc, sum_const, nsmul_eq_mul]

theorem common_cols_card_le_one (R : I → Finset J) (hR : RectangleFree R)
    (x y : J) (hxy : x ≠ y) : (cols R x ∩ cols R y).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have hi' := mem_inter.1 hi
  have hj' := mem_inter.1 hj
  exact hxy (hR i j hne x y (mem_filter.1 hi'.1).2
    (mem_filter.1 hi'.2).2 (mem_filter.1 hj'.1).2 (mem_filter.1 hj'.2).2)


theorem sum_rowWeight_sq_le (R : I → Finset J) (hR : RectangleFree R)
    (d : J → ℝ) (q : ℝ) (hd : ∀ j, 0 ≤ d j)
    (hq : ∀ j, d j ≠ 0 → ((cols R j).card : ℝ) ≤ q) :
    ∑ i, (rowWeight R d i)^2 ≤ (∑ j, d j)^2 + q*(∑ j, (d j)^2) := by
  classical
  rw [sum_rowWeight_sq, pow_two, sum_mul, mul_sum]
  simp_rw [mul_sum]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have he : (∑ y : J, (if y = x then q*(d x)^2 else (0:ℝ))) = q*(d x)^2 := by simp
  rw [← he, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hh : y = x
  · subst y
    simp only [inter_self, if_true]
    by_cases hz : d x = 0
    · simp [hz]
    · have hb := mul_le_mul_of_nonneg_right (hq x hz) (sq_nonneg (d x))
      nlinarith only [hb, sq_nonneg (d x)]
  · simp only [if_neg hh, add_zero]
    have hb : ((cols R x ∩ cols R y).card : ℝ) ≤ 1 := by
      exact_mod_cast common_cols_card_le_one R hR x y (fun h => hh h.symm)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (mul_nonneg (hd x) (hd y))


/-- Combine the two vertex-side lower sums to bound the squared deficits. -/
theorem two_sides_deficit_bound
    (q h n S A₁ A₂ B₁ B₂ k₁ k₂ Z₁ Z₂ : ℝ)
    (hh : 0 ≤ h)
    (s₁ : A₁-B₁ = S) (s₂ : A₂-B₂ = S)
    (u₁ : k₁ ≤ A₁) (u₂ : k₂ ≤ A₂)
    (ht : q*S-h*n ≤ h*(h-1))
    (v₁ : h*(n-k₁)+q*B₁ ≤ (q+1)*A₂-Z₂)
    (v₂ : h*(n-k₂)+q*B₂ ≤ (q+1)*A₁-Z₁) :
    Z₁+Z₂ ≤ (h+1)*(A₁+A₂)+2*h*(h-1) := by
  have e₁ : q*(A₁-B₁) = q*S := congrArg (q*·) s₁
  have e₂ : q*(A₂-B₂) = q*S := congrArg (q*·) s₂
  have d₁ := mul_le_mul_of_nonneg_left u₁ hh
  have d₂ := mul_le_mul_of_nonneg_left u₂ hh
  nlinarith only [e₁,e₂,d₁,d₂,ht,v₁,v₂]

theorem sum_square_majorizes_excess (R : I → Finset J) (hR : RectangleFree R)
    (d : J → ℝ) (e : I → ℝ) (q : ℝ) (hqn : 0 ≤ q)
    (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    (hq : ∀ j, d j ≠ 0 → ((cols R j).card : ℝ) ≤ q)
    (hl : ∀ i, q*e i ≤ rowWeight R d i) :
    q^2*(∑ i, (e i)^2) ≤ (∑ j, d j)^2 + q*(∑ j, (d j)^2) := by
  calc
    _ = ∑ i, (q*e i)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, (rowWeight R d i)^2 :=
      sum_le_sum (fun i _ => pow_le_pow_left₀ (mul_nonneg hqn (he i)) (hl i) _)
    _ ≤ _ := sum_rowWeight_sq_le R hR d q hd hq

/-- Cauchy on only the strictly positive terms; zero terms are immaterial. -/
theorem positive_support_cauchy {K : Type*} [Fintype K] (w : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i)^2 ≤ ({i ∈ (univ : Finset K) | 0 < w i}.card : ℝ)*(∑ i, (w i)^2) := by
  classical
  let S : Finset K := univ.filter fun i => 0 < w i
  have hS (i : K) : i ∉ S → w i = 0 := by
    intro h
    have hz : ¬ 0 < w i := by
      intro hlt
      exact h (mem_filter.2 ⟨mem_univ _,hlt⟩)
    exact le_antisymm (not_lt.1 hz) (hw i)
  have h₁ : (∑ i ∈ S, w i) = ∑ i, w i :=
    sum_subset (subset_univ _) (fun i _ hi => hS i hi)
  have h₂ : (∑ i ∈ S, w i ^ 2) = ∑ i, w i ^ 2 :=
    sum_subset (subset_univ _) (fun i _ hi => by simp [hS i hi])
  have hu := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) w
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hu
  rw [h₁,h₂] at hu
  exact hu


/-- Sum the row inequality on rows at or above full degree. -/
theorem large_rows_weight_lower (R : I → Finset J) (d eCol : J → ℝ)
    (q h : ℝ) (D : ℕ) (eRow : I → ℝ)
    (hd : ∀ j, 0 ≤ d j) (he : ∀ j, 0 ≤ eCol j)
    (hrzero : ∀ i, (R i).card < D → eRow i = 0)
    (hr : ∀ i, D ≤ (R i).card → ((R i).card : ℝ)-(q+1) = eRow i)
    (hl : ∀ i, h+q*((R i).card-(q+1)) ≤ rowWeight R d i - rowWeight R eCol i) :
    h * (({i ∈ (univ : Finset I) | D ≤ (R i).card}.card : ℕ) : ℝ) +
      q*(∑ i, eRow i) ≤ ∑ i, rowWeight R d i := by
  classical
  let U := (univ : Finset I).filter fun i => D ≤ (R i).card
  have hr_sum : (∑ i ∈ U, eRow i) = ∑ i, eRow i := by
    apply sum_subset (subset_univ _)
    intro i _ hnot
    exact hrzero i (lt_of_not_ge fun hh => hnot (mem_filter.2 ⟨mem_univ _,hh⟩))
  have hw (i : I) : 0 ≤ rowWeight R eCol i := sum_nonneg (fun j _ => he j)
  have hsum : (∑ i ∈ U, (h+q*eRow i)) ≤ ∑ i ∈ U, rowWeight R d i := by
    apply sum_le_sum
    intro i hi
    have hp := hl i
    rw [hr i (mem_filter.1 hi).2] at hp
    linarith only [hp,hw i]
  have hf : ∑ i ∈ U, rowWeight R d i ≤ ∑ i, rowWeight R d i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      sum_nonneg (fun j _ => hd j))
  have hh := hsum.trans hf
  simpa only [U, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    show (∑ i ∈ U, eRow i) = _ from hr_sum, mul_comm _ h] using hh


def shortage (D r : ℕ) : ℝ := ((D-r : ℕ) : ℝ)
def excess (D r : ℕ) : ℝ := ((r-D : ℕ) : ℝ)

theorem shortage_excess_balance (D r : ℕ) :
    (r : ℝ) = D - shortage D r + excess D r := by
  unfold shortage excess
  rcases le_total D r with hr | hr
  · rw [Nat.sub_eq_zero_of_le hr, Nat.cast_zero, Nat.cast_sub hr]
    ring
  · rw [Nat.sub_eq_zero_of_le hr, Nat.cast_zero, Nat.cast_sub hr]
    ring

theorem shortage_square_identity (D r : ℕ) :
    (r : ℝ) * shortage D r =
      (D : ℝ) * shortage D r - (shortage D r)^2 := by
  rcases le_total D r with hr | hr
  · simp [shortage, Nat.sub_eq_zero_of_le hr]
  · unfold shortage
    rw [Nat.cast_sub hr]
    ring

theorem sum_excess_less_squares {K : Type*} [Fintype K] (D : ℕ) (r : K → ℕ) :
    (∑ i : K, excess D (r i)) ≤ ∑ i : K, (excess D (r i))^2 := by
  apply sum_le_sum
  intro i _
  unfold excess
  exact_mod_cast (show (r i-D) ≤ (r i-D)^2 by
    rw [pow_two]
    cases h : (r i-D) with
    | zero => simp
    | succ a => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))


variable {V : Type*} [Fintype V] [DecidableEq V]

def Symmetric (R : V → Finset V) : Prop := ∀ i j, j ∈ R i ↔ i ∈ R j

theorem cols_eq_rows (R : V → Finset V) (hs : Symmetric R) (i : V) :
    cols R i = R i := by
  ext j
  simp only [cols, mem_filter, mem_univ, true_and]
  exact hs j i

theorem shortage_nonneg (D r : ℕ) : 0 ≤ shortage D r := by unfold shortage; positivity
theorem excess_nonneg (D r : ℕ) : 0 ≤ excess D r := by unfold excess; positivity

theorem shortage_positive_iff (D r : ℕ) : 0 < shortage D r ↔ r < D := by
  unfold shortage
  exact_mod_cast Nat.sub_pos_iff_lt

theorem excess_zero_of_le (D r : ℕ) (hr : r ≤ D) : excess D r = 0 := by
  simp [excess, Nat.sub_eq_zero_of_le hr]

theorem shortages_support_card (R : V → Finset V) (D : ℕ) :
    ((univ.filter (fun i : V => (R i).card < D)).card : ℝ) ≤
    ∑ i : V, shortage D (R i).card := by
  classical
  let S : Finset V := univ.filter (fun i : V => (R i).card < D)
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp [S]
    _ ≤ ∑ i ∈ S, shortage D (R i).card := by
      apply sum_le_sum
      intro i hi
      unfold shortage
      exact_mod_cast (show 1 ≤ D-(R i).card from by
        have hh := (mem_filter.1 hi).2
        omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => shortage_nonneg D _)

theorem deficit_surplus_identity (R : V → Finset V) (D : ℕ) :
    (∑ i, shortage D (R i).card) - (∑ i, excess D (R i).card) =
      (D : ℝ)*(Fintype.card V : ℝ) - ∑ i, ((R i).card : ℝ) := by
  rw [← sum_sub_distrib, show (D : ℝ)*(Fintype.card V : ℝ) = ∑ _ : V, (D : ℝ) by
    simp [mul_comm], ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  linarith only [shortage_excess_balance D (R i).card]


/-- Symmetry leaves a single shortage/excess moment system rather than
two separately defined row and column datasets. -/
theorem symmetric_initial_moments (R : V → Finset V) (hR : RectangleFree R)
    (hs : Symmetric R) (q : ℕ)
    (hn : (Fintype.card V : ℝ) = (q:ℝ)^2+q+1-7) (hnp : 1 ≤ Fintype.card V) :
    let D := q+1
    let d := fun i : V => shortage D (R i).card
    let e := fun i : V => excess D (R i).card
    let S := (∑ i, d i) - ∑ i, e i
    let k := ((univ.filter fun i : V => (R i).card < D).card : ℝ)
    (S ≤ 7*(q+1:ℝ)) →
        (∑ i, (d i)^2) ≤ 8*(∑ i, d i)+42 ∧
        (q:ℝ)^2*(∑ i, (e i)^2) ≤ (∑ i, d i)^2 + q*(∑ i, (d i)^2) ∧
        (∑ i, d i)^2 ≤ k*(∑ i, (d i)^2) ∧
        (∑ i, e i)^2 ≤ ((Fintype.card V : ℝ)-k)*(∑ i, (e i)^2) := by
  classical
  let D := q+1
  let d := fun i : V => shortage D (R i).card
  let e := fun i : V => excess D (R i).card
  let S := (∑ i, d i) - ∑ i, e i
  let k := ((univ.filter fun i : V => (R i).card < D).card : ℝ)
  dsimp only
  intro hS
  change S ≤ 7*(q+1:ℝ) at hS
  have hc (i : V) : ((cols R i).card : ℝ) = (q:ℝ)+1-d i+e i := by
    rw [cols_eq_rows R hs]
    simpa [D,d,e] using shortage_excess_balance (q+1) (R i).card
  have hl (i : V) := rowWeight_relation R hR i q 7 d e hn hnp hc
  have hlarge := large_rows_weight_lower R d e q 7 D e
      (fun i => shortage_nonneg _ _) (fun i => excess_nonneg _ _)
      (fun i hi => excess_zero_of_le D (R i).card hi.le)
      (fun i hi => by
        dsimp [e,excess]
        rw [Nat.cast_sub hi]
        simp [D])
      hl
  have hshort (i : V) : d i = 0 ∨ ((cols R i).card : ℝ) = (q:ℝ)+1-d i := by
    rw [cols_eq_rows R hs]
    rcases le_total D (R i).card with hi | hi
    · exact Or.inl (by simp [d,shortage,Nat.sub_eq_zero_of_le hi])
    · right
      dsimp [d,shortage]
      rw [Nat.cast_sub hi]
      simp [D]
  have heq := sum_deficit_neighbors R d ((q:ℝ)+1) hshort
  rw [heq] at hlarge
  have hcard_add :=
    card_filter_add_card_filter_not
      (s:=(univ : Finset V)) (p := fun i : V => (R i).card < D)
  simp_rw [not_lt,card_univ] at hcard_add
  have hcard : (((univ : Finset V).filter fun i => D ≤ (R i).card).card : ℝ) =
      (Fintype.card V : ℝ)-k := by
    rw [eq_sub_iff_add_eq]
    dsimp [k]
    exact_mod_cast (add_comm _ _).trans hcard_add
  rw [hcard] at hlarge
  have ht : (q:ℝ)*S-7*(Fintype.card V : ℝ) ≤ 42 := by
    have hp := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ q by positivity)
    rw [hn]
    nlinarith only [hp]
  have hkn : k ≤ ∑ i, d i := shortages_support_card R D
  have hmain := two_sides_deficit_bound (q:ℝ) 7 (Fintype.card V) S
      (∑ i, d i) (∑ i, d i) (∑ i, e i) (∑ i, e i) k k
      (∑ i, (d i)^2) (∑ i, (d i)^2) (by norm_num) rfl rfl hkn hkn
      (by linarith only [ht]) hlarge hlarge
  have hdcard (i : V) (hi : d i ≠ 0) : ((cols R i).card : ℝ) ≤ q := by
    rw [cols_eq_rows R hs]
    have hlt : (R i).card < D :=
      (shortage_positive_iff D (R i).card).mp (lt_of_le_of_ne (shortage_nonneg _ _) hi.symm)
    exact_mod_cast Nat.le_of_lt_succ hlt
  have hweak (i : V) : (q:ℝ)*e i ≤ rowWeight R d i := by
    by_cases hi : D ≤ (R i).card
    · have hp := hl i
      have hx : ((R i).card : ℝ) - (q+1) = e i := by
        dsimp [e,excess]
        rw [Nat.cast_sub hi]
        simp [D]
      rw [hx] at hp
      have hz : 0 ≤ rowWeight R e i := sum_nonneg (fun j _ => excess_nonneg _ _)
      linarith only [hp,hz]
    · simp only [show e i=0 from excess_zero_of_le D _ (le_of_lt (lt_of_not_ge hi)),mul_zero]
      exact sum_nonneg (fun j _ => shortage_nonneg _ _)
  have hsq := sum_square_majorizes_excess R hR d e q (by positivity)
      (fun i => shortage_nonneg _ _) (fun i => excess_nonneg _ _) hdcard hweak
  have hC := positive_support_cauchy d (fun i => shortage_nonneg _ _)
  have hEd := positive_support_cauchy e (fun i => excess_nonneg _ _)
  have hcD : ({i ∈ (univ : Finset V) | 0 < d i}.card : ℝ) = k := by
    simp only [d,shortage_positive_iff,k]
  rw [hcD] at hC
  have hcE : ({i ∈ (univ : Finset V) | 0 < e i}.card : ℝ) ≤ (Fintype.card V : ℝ)-k := by
    rw [← hcard]
    exact_mod_cast card_le_card (show (univ.filter fun i : V => 0 < e i) ⊆
      univ.filter (fun i : V => D ≤ (R i).card) by
        intro i hi
        refine mem_filter.2 ⟨mem_univ _,?_⟩
        by_contra hnot
        have hz : e i = 0 := excess_zero_of_le D _ (lt_of_not_ge hnot).le
        exact (not_lt_of_ge hz.le) (mem_filter.1 hi).2)
  exact ⟨by nlinarith only [hmain], hsq, hC,
    hEd.trans (mul_le_mul_of_nonneg_right hcE (sum_nonneg fun i _ => sq_nonneg _))⟩


theorem symmetric_shortage_bound (R : V → Finset V) (hR : RectangleFree R)
    (hs : Symmetric R) (q : ℕ) (hq : 10000 ≤ q)
    (hn : (Fintype.card V : ℝ) = (q:ℝ)^2+q+1-7) (hnp : 1 ≤ Fintype.card V)
    (hS : (q+1:ℝ)*(Fintype.card V : ℝ) - ∑ i, ((R i).card : ℝ) ≤ 7*(q+1:ℝ)) :
    (∑ i, shortage (q+1) (R i).card) < 10000*(q:ℝ) := by
  classical
  let D := q+1
  let d := fun i : V => shortage D (R i).card
  let e := fun i : V => excess D (R i).card
  let A := ∑ i, d i
  let B := ∑ i, e i
  let k := ((univ.filter fun i : V => (R i).card < D).card : ℝ)
  let n := (Fintype.card V : ℝ)
  have hS' : A-B ≤ 7*(q+1:ℝ) := by
    have heq : A-B = (q+1:ℝ)*n - ∑ i, ((R i).card : ℝ) := by
      simpa [A,B,d,e,D,n] using deficit_surplus_identity R (q+1)
    exact heq ▸ hS
  have hs' : A-8*(q:ℝ) ≤ B := by
    have hqr : (10000:ℝ) ≤ q := by exact_mod_cast hq
    linarith only [hS',hqr]
  obtain ⟨hZ,hE,hC,hD⟩ := symmetric_initial_moments R hR hs q hn hnp hS'
  change (∑ i, (d i)^2) ≤ 8*A+42 at hZ
  change (q:ℝ)^2*(∑ i, (e i)^2) ≤ A^2+q*(∑ i, (d i)^2) at hE
  change A^2 ≤ k*(∑ i, (d i)^2) at hC
  change B^2 ≤ (n-k)*(∑ i, (e i)^2) at hD
  change A < 10000*(q:ℝ)
  by_contra! hbad
  have hqr : (10000:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q:ℝ) := by linarith
  have hA : 0 < A := by linarith only [hbad,hqr]
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hkn : k ≤ n := by
    dsimp [k,n]
    exact_mod_cast card_filter_le (s:=(univ : Finset V)) (p:=fun i => (R i).card < D)
      |>.trans_eq card_univ
  have hZ' : (∑ i, (d i)^2) ≤ 17*A := by linarith only [hZ,hbad,hqr]
  have hAk : A ≤ 17*k := by
    have hp := hC.trans (mul_le_mul_of_nonneg_left hZ' hk0)
    have hp' : A*A ≤ (17*k)*A := by nlinarith only [hp]
    exact le_of_mul_le_mul_right hp' hA
  have hE' : (q:ℝ)^2*(∑ i, (e i)^2) ≤ A^2+17*q*A := by
    have he' := mul_le_mul_of_nonneg_left hZ' hqpos.le
    nlinarith only [hE,he']
  have hsmall : (q:ℝ)^2*B ≤ A^2+17*q*A :=
    (mul_le_mul_of_nonneg_left (sum_excess_less_squares D (fun i => (R i).card))
       (sq_nonneg (q:ℝ))).trans hE'
  have hbig : (q:ℝ)^2*B^2 ≤ (n-k)*(A^2+17*q*A) := by
    calc
      _ ≤ (q:ℝ)^2*((n-k)*∑ i, (e i)^2) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg (q:ℝ))
      _ = (n-k)*((q:ℝ)^2*∑ i, (e i)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE' (sub_nonneg.mpr hkn)
  have hnn : n ≤ (1001/1000:ℝ)*(q:ℝ)^2 := by
    change (Fintype.card V : ℝ) ≤ _
    rw [hn]
    nlinarith only [mul_le_mul_of_nonneg_right hqr hqpos.le]
  exact (not_lt_of_ge hbad)
    (quantitative_deficit q A B k n hqr hnn hAk hs' hkn hbig hsmall)


/-- Coarse degree concentration with deliberately ample constants, before ruling
out positive excesses by good outside points. -/
theorem symmetric_coarse_degrees (R : V → Finset V) (hR : RectangleFree R)
    (hs : Symmetric R) (q : ℕ) (hq : 10^10 ≤ q)
    (hn : (Fintype.card V : ℝ) = (q:ℝ)^2+q+1-7) (hnp : 1 ≤ Fintype.card V)
    (hS : (q+1:ℝ)*(Fintype.card V : ℝ) - ∑ i, ((R i).card : ℝ) ≤ 7*(q+1:ℝ)) :
    ((∑ i, excess (q+1) (R i).card) < 2*10^8) ∧
    ∀ i : V, (99/100:ℝ)*q ≤ ((R i).card : ℝ) ∧ ((R i).card : ℝ) ≤ 2*q := by
  classical
  let D := q+1
  let d := fun i : V => shortage D (R i).card
  let e := fun i : V => excess D (R i).card
  let A := ∑ i, d i
  let Id := ∑ i, (d i)^2
  let Ie := ∑ i, (e i)^2
  have hqr : (10:ℝ)^10 ≤ q := by exact_mod_cast hq
  have hqSmall : 10000 ≤ q := by omega
  have hqpos : 0 < (q:ℝ) := by linarith
  have hA0 : 0 ≤ A := sum_nonneg (fun i _ => shortage_nonneg _ _)
  have hA : A < 10000*(q:ℝ) := symmetric_shortage_bound R hR hs q hqSmall hn hnp hS
  have hSB : (∑ i, d i) - (∑ i, e i) ≤ 7*(q+1:ℝ) := by
    rw [show (∑ i, d i) - (∑ i, e i) = (q+1:ℝ)*(Fintype.card V : ℝ) -
        ∑ i, ((R i).card : ℝ) by simpa [D,d,e] using deficit_surplus_identity R (q+1)]
    exact hS
  obtain ⟨hZd,hZe,_,_⟩ := symmetric_initial_moments R hR hs q hn hnp hSB
  change Id ≤ 8*A+42 at hZd
  change (q:ℝ)^2*Ie ≤ A^2+q*Id at hZe
  have hId : Id < 100000*(q:ℝ) := by linarith only [hZd,hA,hqr]
  have hIe : Ie < (2*10^8:ℝ) := by
    by_contra! hne
    have hq2 := mul_le_mul_of_nonneg_left hne (sq_nonneg (q:ℝ))
    have hAs := pow_le_pow_left₀ hA0 hA.le 2
    have hIds := mul_le_mul_of_nonneg_left hId.le hqpos.le
    nlinarith only [hq2,hAs,hIds,hZe,sq_pos_of_ne_zero hqpos.ne']
  have hB := (sum_excess_less_squares D (fun i => (R i).card)).trans_lt hIe
  refine ⟨hB,?_⟩
  intro i
  have hdi : (d i)^2 ≤ Id :=
    single_le_sum (f:=fun j : V => (d j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hei : (e i)^2 ≤ Ie :=
    single_le_sum (f:=fun j : V => (e j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  have hdsmall : d i ≤ (q:ℝ)/100 := by
    by_contra! hnot
    have hsq := pow_le_pow_left₀ (show 0 ≤ (q:ℝ)/100 by positivity) hnot.le 2
    have hqs := mul_le_mul_of_nonneg_right hqr hqpos.le
    nlinarith only [hdi,hId,hsq,hqs,hqpos]
  have hesmall : e i ≤ (q:ℝ)/2 := by
    by_contra! hnot
    have hsq := pow_le_pow_left₀ (show 0 ≤ (q:ℝ)/2 by positivity) hnot.le 2
    have hqs := pow_le_pow_left₀ (show (0:ℝ) ≤ 10^10 by positivity) hqr 2
    nlinarith only [hei,hIe,hsq,hqs]
  have hb := shortage_excess_balance D (R i).card
  have hD : (D:ℝ) = (q:ℝ)+1 := by simp [D]
  rw [hD] at hb
  change ((R i).card : ℝ) = ↑q+1-d i+e i at hb
  constructor <;>
    linarith only [hb,hdsmall,hesmall,shortage_nonneg D (R i).card,excess_nonneg D (R i).card,hqr]


def meets (R : V → Finset V) (i : V) : Finset V :=
  univ.filter fun j => j ≠ i ∧ (R j ∩ R i).Nonempty

theorem meets_subset (R : V → Finset V) (i : V) :
    meets R i ⊆ univ.erase i := by
  intro j hj
  exact mem_erase.2 ⟨(mem_filter.1 hj).2.1,mem_univ _⟩

theorem meets_card_exact (R : V → Finset V) (hR : RectangleFree R) (i : V) :
    (meets R i).card = ∑ p ∈ R i, ((cols R p).card - 1) := by
  classical
  let F (p : V) := (cols R p).erase i
  have hF : Set.PairwiseDisjoint ((R i : Finset V) : Set V) F := by
    intro x hx y hy hxy
    change Disjoint (F x) (F y)
    rw [disjoint_left]
    intro j hj hj'
    have hji : j ≠ i := (mem_erase.1 hj).1
    have h1 : x ∈ R j := (mem_filter.1 ((mem_erase.1 hj).2)).2
    have h2 : y ∈ R j := (mem_filter.1 ((mem_erase.1 hj').2)).2
    exact hxy (hR i j hji.symm x y hx hy h1 h2)
  have he : (R i).biUnion F = meets R i := by
    ext j
    rw [mem_biUnion, meets, mem_filter]
    constructor
    · rintro ⟨p,hp,hj⟩
      exact ⟨mem_univ _, (mem_erase.1 hj).1,
        ⟨p,mem_inter.2 ⟨(mem_filter.1 ((mem_erase.1 hj).2)).2,hp⟩⟩⟩
    · rintro ⟨_,hne,⟨p,hp⟩⟩
      exact ⟨p,(mem_inter.1 hp).2,mem_erase.2 ⟨hne,mem_filter.2 ⟨mem_univ _,(mem_inter.1 hp).1⟩⟩⟩
  rw [← he,card_biUnion hF]
  apply sum_congr rfl
  intro p hp
  exact card_erase_of_mem (mem_filter.2 ⟨mem_univ _,hp⟩)

theorem calibrated_good (R : V → Finset V) (hs : Symmetric R) (D : ℕ) (i : V) :
    GoodPoint R D i ↔ (R i).card = D ∧ meets R i = univ.erase i := by
  unfold GoodPoint
  rw [cols_eq_rows R hs]
  constructor
  · rintro ⟨hd,hh⟩
    refine ⟨hd, Subset.antisymm (meets_subset R i) ?_⟩
    intro t ht
    obtain ⟨j,hj,hj'⟩ := hh t (mem_erase.1 ht).1
    exact mem_filter.2 ⟨mem_univ _,(mem_erase.1 ht).1,
      ⟨j,mem_inter.2 ⟨(hs j t).1 hj',(hs j i).1 hj⟩⟩⟩
  · rintro ⟨hd,hh⟩
    refine ⟨hd,?_⟩
    intro t ht
    have hmem : t ∈ meets R i := hh ▸ mem_erase.2 ⟨ht,mem_univ _⟩
    obtain ⟨j,hj⟩ := (mem_filter.1 hmem).2.2
    exact ⟨j,(hs i j).1 (mem_inter.1 hj).2,(hs t j).1 (mem_inter.1 hj).1⟩


theorem meets_card_eq_weight (R : V → Finset V) (hR : RectangleFree R)
    (i : V) (q : ℝ) (d e : V → ℝ)
    (hd : ∀ j, ((cols R j).card : ℝ) = q+1-d j+e j) :
    ((meets R i).card : ℝ) =
      q*((R i).card : ℝ) - rowWeight R d i + rowWeight R e i := by
  have hh : ∀ p ∈ R i, 1 ≤ (cols R p).card := by
    intro p hp
    exact one_le_card.2 ⟨i,mem_filter.2 ⟨mem_univ _,hp⟩⟩
  rw [meets_card_exact R hR i, Nat.cast_sum]
  have hsum : (∑ p ∈ R i, (((cols R p).card-1 : ℕ) : ℝ)) =
    ∑ p ∈ R i, (q-d p+e p) := by
    apply sum_congr rfl
    intro p hp
    rw [Nat.cast_sub (hh p hp),Nat.cast_one,hd p]
    ring
  rw [hsum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ q]
  rfl

theorem bad_full_extra (R : V → Finset V) (hR : RectangleFree R)
    (hs : Symmetric R) (q : ℕ)
    (hn : (Fintype.card V : ℝ) = (q:ℝ)^2+q+1-7)
    (hnp : 1 ≤ Fintype.card V)
    (i : V) (hi : (R i).card = q+1)
    (hbad : ¬ GoodPoint R (q+1) i) :
    8 ≤ rowWeight R (fun j => shortage (q+1) (R j).card) i := by
  have hne : meets R i ≠ univ.erase i := fun hh => hbad ((calibrated_good R hs _ i).2 ⟨hi,hh⟩)
  have hc : (meets R i).card < (univ.erase i).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨meets_subset R i,hne⟩)
  rw [card_erase_of_mem (mem_univ i), card_univ] at hc
  have hc' : ((meets R i).card : ℝ) + 1 ≤ (Fintype.card V : ℝ) - 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub hnp]
    exact_mod_cast (Nat.succ_le_of_lt hc)
  let d := fun j : V => shortage (q+1) (R j).card
  let e := fun j : V => excess (q+1) (R j).card
  have hW : ((meets R i).card : ℝ) =
    q*((R i).card : ℝ) - rowWeight R d i + rowWeight R e i := by
    apply meets_card_eq_weight R hR i q d e
    intro j
    rw [cols_eq_rows R hs]
    simpa [d,e] using shortage_excess_balance (q+1) (R j).card
  have he : 0 ≤ rowWeight R e i := sum_nonneg (fun j _ => excess_nonneg _ _)
  rw [hW,hi,Nat.cast_add,Nat.cast_one,hn] at hc'
  change 8 ≤ rowWeight R d i
  nlinarith only [hc',he]


noncomputable def goodSet (R : V → Finset V) (D : ℕ) : Finset V := by
  classical
  exact univ.filter (GoodPoint R D)

theorem card_bad_bound (R : V → Finset V) (hR : RectangleFree R)
    (hs : Symmetric R) (q : ℕ)
    (hn : (Fintype.card V : ℝ) = (q:ℝ)^2+q+1-7) (hnp : 1 ≤ Fintype.card V)
    (hE : (q+1:ℝ)*(Fintype.card V : ℝ) - ∑ i, ((R i).card : ℝ) ≤ 7*(q+1:ℝ)) :
    ((univ \ goodSet R (q+1)).card : ℝ) ≤
      8*(∑ i, shortage (q+1) (R i).card) +
      ((q:ℝ)+1)*(∑ i, excess (q+1) (R i).card) + 42 := by
  classical
  let D := q+1
  let d := fun i : V => shortage D (R i).card
  let e := fun i : V => excess D (R i).card
  let A := ∑ i, d i
  let B := ∑ i, e i
  let S := A-B
  let U := (univ : Finset V).filter (fun i => D ≤ (R i).card)
  let k := ((univ.filter fun i : V => (R i).card < D).card : ℝ)
  have heq : A-B = (q+1:ℝ)*(Fintype.card V : ℝ) - ∑ i, ((R i).card : ℝ) := by
    simpa [A,B,d,e,D] using deficit_surplus_identity R (q+1)
  have hS : S ≤ 7*(q+1:ℝ) := by simpa only [S, heq] using hE
  have hterm (i : V) : ((cols R i).card : ℝ) = (q:ℝ)+1-d i+e i := by
    rw [cols_eq_rows R hs]
    simpa [D,d,e] using shortage_excess_balance (q+1) (R i).card
  have hW7 (i : V) (hi : D ≤ (R i).card) : 7 ≤ rowWeight R d i := by
    have hi' : (q:ℝ)+1 ≤ ((R i).card : ℝ) := by exact_mod_cast hi
    have hl := rowWeight_relation R hR i q 7 d e hn hnp hterm
    have he : 0 ≤ rowWeight R e i := sum_nonneg (fun j _ => excess_nonneg _ _)
    have hnon := mul_nonneg (show 0 ≤ (q:ℝ) by positivity) (sub_nonneg.mpr hi')
    linarith only [hl,he,hnon]
  have hb (i : V) :
      (if i ∈ (univ \ goodSet R D) then (1:ℝ) else 0) ≤
        d i+e i+(if i ∈ U then rowWeight R d i-7 else 0) := by
    have hd := shortage_nonneg D (R i).card
    have he := excess_nonneg D (R i).card
    have hI : 0 ≤ (if i ∈ U then rowWeight R d i-7 else 0) := by
      split
      · next hi => exact sub_nonneg.mpr (hW7 i (mem_filter.1 hi).2)
      · exact le_rfl
    split
    · next hbad =>
      have hNot : ¬ GoodPoint R D i := by simpa [goodSet] using hbad
      rcases lt_trichotomy (R i).card D with h | h | h
      · have hh : 1 ≤ d i := by
          dsimp [d,shortage]
          exact_mod_cast (show 1 ≤ D-(R i).card by omega)
        linarith only [hh,he,hI]
      · have hu : i ∈ U := mem_filter.2 ⟨mem_univ _,h.ge⟩
        have hi8 := bad_full_extra R hR hs q hn hnp i h hNot
        rw [if_pos hu]
        linarith only [hi8,hd,he]
      · have hh : 1 ≤ e i := by
          dsimp [e,excess]
          exact_mod_cast (show 1 ≤ (R i).card-D by omega)
        linarith only [hh,hd,hI]
    · linarith only [hd,he,hI]
  have hB := sum_le_sum (s:= (univ : Finset V)) (fun i _ => hb i)
  have hsumW : (∑ i, rowWeight R d i) ≤ (q:ℝ)*A := by
    rw [sum_rowWeight,mul_sum]
    apply sum_le_sum
    intro j _
    by_cases hj : d j = 0
    · simp [hj]
    · have hdpos := lt_of_le_of_ne (shortage_nonneg D (R j).card) (fun h => hj h.symm)
      have hlt := (shortage_positive_iff D (R j).card).mp hdpos
      have hdeg : ((cols R j).card : ℝ) ≤ q := by
        rw [cols_eq_rows R hs]
        exact_mod_cast Nat.le_of_lt_succ hlt
      exact mul_le_mul_of_nonneg_right hdeg hdpos.le
  have hsU : ∑ i ∈ U, rowWeight R d i ≤ ∑ i, rowWeight R d i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      sum_nonneg (fun j _ => shortage_nonneg D (R j).card))
  have hCardU : (U.card : ℝ) = (Fintype.card V : ℝ) - k := by
    rw [eq_sub_iff_add_eq]
    have hp := Finset.card_filter_add_card_filter_not
      (s:=(univ : Finset V)) (p:= fun i : V => (R i).card < D)
    simp_rw [not_lt,card_univ] at hp
    dsimp [U,k]
    exact_mod_cast (add_comm _ _).trans hp
  have hBadI : (∑ i : V, if i ∈ (univ \ goodSet R D) then (1:ℝ) else 0) =
      ((univ \ goodSet R D).card : ℝ) := by
    rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
    have he : (univ.filter fun x : V => x ∈ univ \ goodSet R D) = univ \ goodSet R D := by ext; simp
    rw [he]
  have hUI : (∑ i : V, if i ∈ U then rowWeight R d i-7 else 0) =
      (∑ i ∈ U, rowWeight R d i) - 7*(U.card : ℝ) := by
    rw [← sum_filter, sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (7:ℝ)]
    simp
  rw [hBadI,sum_add_distrib,sum_add_distrib,hUI,hCardU] at hB
  have ht : (q:ℝ)*S-7*(Fintype.card V : ℝ) ≤ 42 := by
    have hx := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ q by positivity)
    rw [hn]
    nlinarith only [hx]
  have hk : k ≤ A := shortages_support_card R D
  have hf : (q:ℝ)*S = (q:ℝ)*(A-B) := rfl
  change ((univ \ goodSet R D).card : ℝ) ≤ 8*A+((q:ℝ)+1)*B+42
  nlinarith only [hB, hsumW, hsU, ht, hk, hf]


theorem exact_cap_and_good_count (R : V → Finset V) (hR : RectangleFree R)
    (hs : Symmetric R) (q : ℕ) (hq : 10^60 ≤ q)
    (hn : (Fintype.card V : ℝ) = (q:ℝ)^2+q+1-7) (hnp : 1 ≤ Fintype.card V)
    (hE : (q+1:ℝ)*(Fintype.card V : ℝ) - ∑ i, ((R i).card : ℝ) ≤ 7*(q+1:ℝ)) :
    (∀ i, (R i).card ≤ q+1) ∧ (univ \ goodSet R (q+1)).card ≤ 100*q := by
  classical
  let D := q+1
  let G := goodSet R D
  let bad := ((univ \ G).card : ℝ)
  let A := ∑ i, shortage D (R i).card
  let B := ∑ i, excess D (R i).card
  have qBig : (10:ℝ)^60 ≤ q := by exact_mod_cast hq
  have q10 : 10^10 ≤ q := by
    exact (show (10:ℕ)^10 ≤ 10^60 by decide).trans hq
  have q4 : 10000 ≤ q := (by decide : 10000 ≤ (10:ℕ)^10).trans q10
  obtain ⟨hB,hcoarse⟩ := symmetric_coarse_degrees R hR hs q q10 hn hnp hE
  have hA : A < 10000*(q:ℝ) := symmetric_shortage_bound R hR hs q q4 hn hnp hE
  have hbad : bad ≤ 8*A+((q:ℝ)+1)*B+42 := card_bad_bound R hR hs q hn hnp hE
  have hqpos : 0 < (q:ℝ) := by linarith
  have hBadCoarse : bad < (10:ℝ)^9*(q:ℝ) := by
    have hp := mul_le_mul_of_nonneg_left hB.le (show 0 ≤ (q:ℝ)+1 by positivity)
    nlinarith only [hp,hbad,hA,qBig]
  have hcard : bad + (G.card : ℝ) = Fintype.card V := by
    dsimp [bad]
    exact_mod_cast (show (univ \ G).card + G.card = Fintype.card V by
      rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ])
  have hMany : 2*q < G.card := by
    have hq2 := mul_le_mul_of_nonneg_right qBig hqpos.le
    have hg : (2:ℝ)*q < (G.card : ℝ) := by
      nlinarith only [hcard,hBadCoarse,hn,hq2,qBig]
    exact_mod_cast hg
  have hcap (i : V) : (R i).card ≤ D :=
    all_rowCard_le_of_many_good R D (2*q) hR G
      (fun p hp => (mem_filter.1 hp).2) hMany
      (fun i => by exact_mod_cast (hcoarse i).2) i
  have hB0 : B = 0 := by
    unfold B
    apply sum_eq_zero
    intro i _
    exact excess_zero_of_le _ _ (hcap i)
  have hS : A-B ≤ 7*((q:ℝ)+1) := by
    rw [show A-B = ((q:ℝ)+1)*(Fintype.card V : ℝ) - ∑ i, ((R i).card : ℝ) by
      simpa [A,B,D] using deficit_surplus_identity R D]
    exact hE
  have hSharp : bad ≤ 100*(q:ℝ) := by
    rw [hB0] at hS hbad
    linarith only [hS,hbad,qBig]
  refine ⟨hcap, ?_⟩
  dsimp [bad,G,D] at hSharp
  exact_mod_cast hSharp

end A352801Stability

open Finset
namespace OMA.S_oeis_a352801.Polarity.Pencils

def LowerShortage : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (q : ℕ) (R : V → Finset V),
    10^60 ≤ q → Fintype.card V+7=q*q+q+1 →
    (∀ x y, y ∈ R x ↔ x ∈ R y) →
    (∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1) →
    (∀ i, (R i).card ≤ q+1) →
    7*(q+1) ≤ (∑ x, (q+1 - (R x).card))+100

theorem stability_of_lowerShortage (lower : LowerShortage) : RawStability := by
  classical
  intro V _ _ q R hq size sym rect weight
  have hR : A352801Stability.RectangleFree R := by
    intro i i' hi x y hx hy hx' hy'
    exact card_le_one.mp (rect i i' hi) _ (mem_inter.2 ⟨hx,hx'⟩) _
      (mem_inter.2 ⟨hy,hy'⟩)
  have hs : A352801Stability.Symmetric R := sym
  have hqr : (10:ℝ)^60 ≤ q := by exact_mod_cast hq
  have hn : (Fintype.card V : ℝ) = (q:ℝ)^2+q+1-7 := by
    have hh : (Fintype.card V : ℝ)+7 = (q:ℝ)*(q:ℝ)+q+1 := by exact_mod_cast size
    linarith only [hh, pow_two (q:ℝ)]
  have hnp : 1 ≤ Fintype.card V := by
    have hqn : 100 ≤ q := (by decide : 100 ≤ 10^60).trans hq
    omega
  have hE : (q+1:ℝ)*(Fintype.card V : ℝ) - ∑ i, ((R i).card : ℝ) ≤ 7*(q+1:ℝ) := by
    have hh : (Fintype.card V : ℝ)*((q:ℝ)+1) ≤
        (∑ i, ((R i).card : ℝ)) + 7*((q:ℝ)+1) := by exact_mod_cast weight
    linarith only [hh]
  obtain ⟨hcap,hbad⟩ := A352801Stability.exact_cap_and_good_count R hR hs q hq hn hnp hE
  have hql : 10^10 ≤ q := (by decide : (10:ℕ)^10 ≤ 10^60).trans hq
  have hcoarse := (A352801Stability.symmetric_coarse_degrees R hR hs q hql hn hnp hE).2
  refine ⟨hcap, ⟨lower V q R hq size sym rect hcap,?_⟩, ?_, ?_⟩
  · have he : ∑ i, A352801Stability.excess (q+1) (R i).card = 0 := by
      apply sum_eq_zero
      intro i _
      exact A352801Stability.excess_zero_of_le _ _ (hcap i)
    have hg := A352801Stability.deficit_surplus_identity R (q+1)
    rw [he,sub_zero,Nat.cast_add,Nat.cast_one] at hg
    have hu : (∑ i, A352801Stability.shortage (q+1) (R i).card) ≤ 7*(q+1:ℝ) :=
      hg.symm ▸ hE
    unfold A352801Stability.shortage at hu
    exact_mod_cast hu
  · intro i
    have hi : 1 ≤ (R i).card := by
      have hb := (hcoarse i).1
      have hk : (1:ℝ) ≤ ((R i).card : ℝ) := by linarith only [hb,hqr]
      exact_mod_cast hk
    have hb : (4:ℝ)*q ≤ 5*(((R i).card : ℝ)-1) := by
      linarith only [(hcoarse i).1,hqr]
    rw [← Nat.cast_one, ← Nat.cast_sub hi] at hb
    exact_mod_cast hb
  · refine ⟨A352801Stability.goodSet R (q+1), hbad,?_⟩
    intro u hu
    have hp : A352801Stability.GoodPoint R (q+1) u := by
      exact (mem_filter.1 hu).2
    refine ⟨(A352801Stability.calibrated_good R hs _ u).1 hp |>.1, ?_⟩
    intro y hy hnDis
    obtain ⟨j,hj,hy'⟩ := hp.2 y (fun he => hy he.symm)
    exact disjoint_left.1 hnDis ((sym j u).1 hj) ((sym j y).1 hy')


theorem stable_now : RawStability :=
  stability_of_lowerShortage (fun _V _ _ _q _R _ hn hs hr cap => lower_total hn hs hr cap)

end OMA.S_oeis_a352801.Polarity.Pencils


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352801.main) :=
  OMA.S_oeis_a352801.Polarity.Pencils.ultimate OMA.S_oeis_a352801.Polarity.Pencils.stable_now
