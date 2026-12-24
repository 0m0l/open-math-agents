import OMAReductions.R_Erdos643_erdos_643_variants_exact_t_ge_four_R1
import Mathlib

/-!
This closes the existing stability hypothesis H1 using the accepted parent
proof by @aliuyar1234, PR #37257, commit
141863dab065f84022c1d53c28d14b7a01088e7f.
https://github.com/lefttosolve2/open-math-agents/pull/37257
All original mathematical and formalization attribution is retained.
The final proof body already constructs this exact H1; only its initial
application of the parent reduction is omitted. No new mathematical result
or proof priority is claimed.
-/

/-!
# The exact extremal number for Erdős problem 643

Mathematical argument: Hao Huang, Jie Ma and Tianchi Yang,
"Extremal hypergraphs without generalized 4-cycles", arXiv:2609.37744.

Lean formalization assembled from open-math-agents (Apache-2.0).
The exact reduction, star-deficit bounds, off-star count and stability reduction
are by @justusklocke-cloud. The local starification, common-center stability and
logarithmic-deficit adaptation are by @peyton-thalman (PRs 17305, 19724 and 16483).
This file integrates the two reductions, sharing their common incidence estimates.
-/

alias Qa:=Finset.mem_filter
alias Qb:=Finset.card_le_card
alias Qc:=Nat.mul_le_mul_right
alias Qd:=Nat.mul_le_mul_left
alias Qe:=Finset.disjoint_left
alias Qf:=Finset.sum_le_sum
alias Qg:=mul_le_mul_of_nonneg_left
alias Qh:=mul_le_mul_of_nonneg_right
alias Qi:=Finset.not_nonempty_iff_eq_empty
alias Qj:=Finset.card_erase_of_mem
alias Qk:=Function.update_of_ne
alias Ql:=Finset.eq_of_subset_of_card_le
alias Qm:=Finset.card_pos
alias Qn:=Finset.mem_insert_self
alias Qo:=Finset.sum_congr
alias Qp:=Finset.mem_image
alias Qq:=Finset.card_sdiff_of_subset
alias Qr:=Finset.mem_union_right
alias Qs:=Finset.mem_erase
alias Qt:=Finset.mem_union_left
alias Qu:=Finset.card_sdiff_add_card_inter
alias Qv:=Finset.insert_erase
alias Qw:=Finset.mem_of_mem_erase
alias Qx:=Finset.mem_sdiff
alias Qy:=Finset.card_filter_add_card_filter_not
alias Qz:=Finset.card_filter
alias Q1:=Finset.card_union_le
alias Q2:=Finset.card_union_of_disjoint
alias Q3:=Finset.card_image_le
alias Q4:=Nat.pow_le_pow_left
alias Q5:=Finset.mem_univ
alias Q6:=Finset.filter_subset
alias Q7:=Finset.card_union_add_card_inter
alias Q8:=Nat.pow_le_pow_right
alias Q9:=Finset.sdiff_union_of_subset
alias QA:=Finset.disjoint_iff_inter_eq_empty
alias QB:=mul_comm
alias QC:=Finset.card_eq_sum_card_fiberwise
alias QD:=Finset.subset_univ
alias QE:=Finset.mem_insert_of_mem
alias QF:=Finset.card_product
alias QG:=Finset.inter_subset_inter
alias QH:=Finset.disjoint_union_right
alias QI:=Finset.sum_comm
alias QJ:=Sym2.congr_right
alias QK:=Nat.mul_le_mul
alias QL:=Finset.mem_sigma
alias QM:=Finset.card_pair
alias QN:=Nat.cast_sub
alias QO:=Nat.sub_le
alias QP:=le_trans
alias QQ:=div_le_div_of_nonneg_right
alias QR:=Nat.le_of_mul_le_mul_right
alias QS:=Finset.ne_of_mem_erase
alias QT:=Sym2.mem_iff
alias QU:=Finset.exists_subset_card_eq
alias QV:=Nat.add_le_add_left
alias QW:=Finset.singleton_subset_iff
alias QX:=dif_pos
alias QY:=Finset.insert_comm
alias QZ:=Nat.add_sub_cancel
alias Za:=Nat.choose_le_pow
alias Zc:=Nat.add_mul_div_right
alias Zd:=Finset.erase_insert
alias Ze:=add_le_add
alias Zf:=Finset.mem_union
alias Zg:=Finset.disjoint_of_subset_left
alias Zh:=Finset.card_sigma
alias Zi:=Nat.choose_le_choose
alias Zj:=Finset.one_lt_card
alias Zk:=Nat.div_mul_le_self
alias Zl:=Finset.inter_comm
alias Zm:=mul_nonneg
alias Zn:=Nat.sub_add_cancel
alias Zo:=Finset.mem_product
alias Zp:=div_le_div_of_nonneg_left
alias Zq:=Finset.erase_subset
alias Zr:=Finset.card_le_univ
alias Zs:=Nat.div_eq_of_lt
alias Zt:=Finset.not_disjoint_iff
alias Zu:=min_le_right
alias Zv:=le_of_mul_le_mul_right
alias Zw:=Finset.union_subset
alias Zx:=Finset.inter_subset_left
alias Zy:=lt_or_gt_of_ne
alias Zz:=lt_of_le_of_lt
alias Z0:=Nat.cast_le
alias Z1:=Function.update_comm
alias Z2:=Finset.sum_const_nat
alias Z3:=Finset.card_le_one
alias Z4:=pow_add
alias Z5:=Finset.sum_le_sum_of_subset_of_nonneg
alias Z6:=Finset.mem_image_of_mem
alias Z7:=Finset.card_sdiff
alias Z8:=div_nonneg
alias Z9:=Nat.eq_zero_or_pos
alias ZA:=add_mul
alias ZB:=Finset.sdiff_subset
alias ZC:=Finset.mem_insert
alias ZD:=Finset.sum_le_sum_of_subset
alias ZE:=Finset.disjoint_right
alias ZF:=Finset.disjoint_of_subset_right
alias ZG:=pow_succ'
alias ZH:=Sym2.mem_mk_left
alias ZI:=Finset.union_sdiff_cancel_left
alias ZJ:=Finset.card_univ
alias ZK:=Finset.card_image_of_injective
alias ZL:=min_le_left
alias ZM:=Nat.le_ceil
alias ZN:=add_left_cancel
alias ZO:=Quot.exists_rep
alias ZP:=Finset.subset_insert
alias ZQ:=Finset.disjoint_insert_right
alias ZR:=Finset.card_erase_le
alias ZS:=mul_pos
alias ZT:=Nat.mul_lt_mul_of_pos_right
alias ZU:=Finset.filter_subset_filter
alias ZV:=Finset.disjoint_insert_left
alias ZW:=Nat.add_le_add
alias ZX:=Finset.card_insert_le
alias ZY:=sq_sum_le_card_mul_sum_sq
alias ZZ:=Nat.add_one_mul_choose_eq
alias Xa:=Finset.mem_powerset
alias Xb:=Nat.choose_succ_right_eq
alias Xc:=ssubset_of_subset_of_ne
alias Xd:=sq_nonneg
alias Xe:=Finset.exists_min_image
alias Xf:=pow_pos
alias Xg:=not_lt_of_ge
alias Xh:=mul_add
alias Xi:=le_rfl
alias Xj:=Nat.lt_or_ge
alias Xk:=Nat.eq_zero_of_le_zero
alias Xl:=Finset.sum_sub_distrib
alias Xm:=Finset.sum_lt_sum_of_nonempty
alias Xn:=Finset.sum_add_distrib
alias Xo:=Finset.singleton_union
alias Xp:=Equiv.apply_symm_apply
alias Xq:=le_of_mul_le_mul_left
alias Xr:=Nat.le_div_iff_mul_le
alias Xs:=Finset.card_filter_le
alias Xt:=zero_add
alias Xu:=Nat.zero_le
alias Xv:=Nat.add_le_add_right
alias Xw:=Finset.mem_singleton
alias Xx:=Sym2.mem_iff_exists
alias Xy:=Nat.sub_le_sub_left
alias Xz:=Finset.union_insert
alias X0:=Finset.insert_union
alias X1:=Finset.disjoint_map
alias X2:=Finset.card_bij
alias X3:=Finset.card_attach
alias X4:=le_refl
alias X5:=Fintype.card_prod
alias X6:=Finset.sum_nonneg
alias X7:=Finset.sum_filter
alias X8:=Finset.sum_fiberwise_of_maps_to
alias X9:=add_right_cancel
alias XA:=Nat.le_add_right
alias XC:=Finset.mem_inter
section

/-
# Exact extremal lower construction for Erdős Problem 643

Credit: @justusklocke-cloud
Reference: https://arxiv.org/abs/2609.37744
-/

namespace OMA.Exact

open Filter
open Finset

private theorem star_union_matching_free {α : Type*} [DecidableEq α]
    {S M : Finset (Finset α)} {v : α} {t : ℕ} (ht : 0 < t)
    (hS : ∀ E ∈ S, v ∈ E) (hM : ∀ E ∈ M, v ∉ E)
    (d3 : ∀ {E F}, E ∈ M → F ∈ M → E ≠ F → Disjoint E F)
    (hU : (S ∪ M).IsUniform t) : ¬ (S ∪ M).HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, au, fd, a4, _, _, gh, hAD, pz, hBD⟩
  have matching_of_avoids {E : Finset α} (hE : E ∈ S ∪ M) (hnv : v ∉ E) : E ∈ M :=
    (Zf.mp hE).resolve_left λ h ↦ hnv (hS E h)
  have pick_matching {X Y : Finset α} (hX : X ∈ S ∪ M) (hY : Y ∈ S ∪ M)
      (aq : Disjoint X Y) : ∃ E ∈ M, E = X ∨ E = Y := by
    by_cases oj : v ∈ X
    · exact ⟨Y, matching_of_avoids hY (Qe.mp aq oj), Or.inr rfl⟩
    · exact ⟨X, matching_of_avoids hX oj, Or.inl rfl⟩
  by_cases hv : v ∈ A ∪ B
  · obtain ⟨E, dg, hE⟩ := pick_matching hA hB au
    obtain ⟨F, wn, hF⟩ := pick_matching hC hD fd
    have a0 : E ≠ F := by
      rcases hE with rfl | rfl <;> rcases hF with rfl | rfl <;> assumption
    have zk : E ⊆ A ∪ B := by
      rcases hE with rfl | rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have zi : F ⊆ A ∪ B := by
      rw [a4]
      rcases hF with rfl | rfl
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have a67 : v ∉ E ∪ F := by simp [hM E dg, hM F wn]
    have g6 := Qb (Finset.insert_subset hv (Zw zk zi))
    rw [Finset.card_insert_of_notMem a67, Q2 (d3 dg wn a0),
      hU _ (Qr S dg), hU _ (Qr S wn),
      Q2 au, hU _ hA, hU _ hB] at g6
    omega
  · have j8 : v ∉ C ∪ D := a4 ▸ hv
    have hAM := matching_of_avoids hA λ hm ↦ hv (Qt B hm)
    have hCM := matching_of_avoids hC λ hm ↦ j8 (Qt D hm)
    have hDM := matching_of_avoids hD λ hm ↦ j8 (Qr C hm)
    have zm : 0 < A.card := (hU _ hA).symm ▸ ht
    obtain ⟨x, fn⟩ := Qm.mp zm
    have hx : x ∈ C ∪ D := a4 ▸ Qt B fn
    rcases Zf.mp hx with hxC | hxD
    · exact Qe.mp (d3 hAM hCM gh) fn hxC
    · exact Qe.mp (d3 hAM hDM hAD) fn hxD

/-- The explicit Füredi construction attains the predicted extremal quantity from below. -/
private theorem starPlusBlocksLower (n t : ℕ) (hn : 0 < n) (ht : 0 < t) :
    (n - 1).choose (t - 1) + (n - 1) / t ≤
      Hypergraph.extremalNumber n t (λ H ↦ ¬ H.HasRepeatedDisjointUnion) := by
  classical
  let v : Fin n := ⟨0, hn⟩
  let m := (n - 1) / t
  have hm : m * t ≤ n - 1 := Zk _ _
  have i4 (i : Fin m) (j : Fin t) : 1 + i.val * t + j.val < n := by
    have hi := Qc t (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hi
    have hj := j.isLt
    omega
  let emb (i : Fin m) : Fin t ↪ Fin n := ⟨λ j ↦ ⟨1 + i.val * t + j.val, i4 i j⟩, by
    intro j k h
    apply Fin.ext
    have he := congrArg Fin.val h
    change 1 + i.val * t + j.val = 1 + i.val * t + k.val at he
    omega⟩
  let block (i : Fin m) : Finset (Fin n) := (Finset.univ : Finset (Fin t)).map (emb i)
  have a6 (i : Fin m) : (block i).card = t := by simp [block]
  have ao (i : Fin m) : v ∉ block i := by
    intro hi
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
    have he := congrArg Fin.val hj
    change 1 + i.val * t + j.val = 0 at he
    omega
  have disjoint_of_lt (i j : Fin m) (ua : i.val < j.val) : Disjoint (block i) (block j) := by
    apply Qe.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hy
    have he := congrArg Fin.val (ha.trans hb.symm)
    change 1 + i.val * t + a.val = 1 + j.val * t + b.val at he
    have g6 := Qc t (Nat.succ_le_of_lt ua)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at g6
    have m4 := a.isLt
    omega
  have fy {i j : Fin m} (a0 : i ≠ j) : Disjoint (block i) (block j) := by
    rcases Zy (λ h ↦ a0 (Fin.ext h)) with h | h
    · exact disjoint_of_lt i j h
    · exact (disjoint_of_lt j i h).symm
  have f5 : Function.Injective block := by
    intro i j he
    by_contra! ua
    have hd := fy ua
    rw [he] at hd
    obtain ⟨x, hx⟩ := Qm.mp (show 0 < (block j).card by rwa [a6])
    exact Qe.mp hd hx hx
  let S := ((Finset.univ : Finset (Fin n)).powersetCard t).filter λ E ↦ {v} ⊆ E
  let M := (Finset.univ : Finset (Fin m)).image block
  have ex : S.card = (n - 1).choose (t - 1) := by
    simpa [S] using Finset.card_filter_powersetCard_subset ({v} : Finset (Fin n))
      Finset.univ t (by simp) (by simpa using Nat.succ_le_of_lt ht)
  have wd : M.card = m := by simp [M, ZK _ f5]
  have hS (E : Finset (Fin n)) (hE : E ∈ S) : v ∈ E :=
    (Qa.mp hE).2 (by simp)
  have hM (E : Finset (Fin n)) (hE : E ∈ M) : v ∉ E := by
    obtain ⟨i, _, rfl⟩ := Qp.mp hE
    exact ao i
  have d3 {E F : Finset (Fin n)} (hE : E ∈ M) (hF : F ∈ M) (a0 : E ≠ F) : Disjoint E F := by
    obtain ⟨i, _, rfl⟩ := Qp.mp hE
    obtain ⟨j, _, rfl⟩ := Qp.mp hF
    exact fy (λ h ↦ a0 (congrArg block h))
  have f0 : (S ∪ M).IsUniform t := by
    intro E hE
    rcases Zf.mp hE with hE | hE
    · exact (Finset.mem_powersetCard.mp (Qa.mp hE).1).2
    · obtain ⟨i, _, rfl⟩ := Qp.mp hE
      exact a6 i
  have a5 := star_union_matching_free ht hS hM d3 f0
  have hd : Disjoint S M := by
    apply Qe.mpr
    intro E hES dg
    exact hM E dg (hS E hES)
  have sv : (S ∪ M).card = (n - 1).choose (t - 1) + (n - 1) / t := by
    rw [Q2 hd, ex, wd]
  by_contra! h
  have ud : Erdos643.forcingThreshold n t ≤ (S ∪ M).card := by
    rw [sv, Erdos643.forcingThreshold]
    omega
  exact a5 ((Erdos643.forcingThreshold_le_iff n t _).mp ud _ f0 Xi)

private theorem correction_le_deficit {n c m : ℕ} (hn : 0 < n)
    (hc : 4 * c ≤ n) (b3 : 4 * c ^ 2 * m ≤ n ^ 2) :
    2 * (c * m / n) * (c * m / n + 1) ≤ m := by
  let k := c * m / n
  have hk : k * n ≤ c * m := Zk _ _
  have tv : (k + 1) * n ≤ c * m + n := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Xv hk n
  have hcn := Qc n hc
  have yq : 2 * c * (c * m + n) ≤ n * n := by
    nlinarith only [b3, hcn]
  apply QR _ (Nat.mul_pos hn hn)
  calc
    (2 * k * (k + 1)) * (n * n) = 2 * ((k * n) * ((k + 1) * n)) := by ring
    _ ≤ 2 * ((c * m) * (c * m + n)) :=
      Qd 2 (QK hk tv)
    _ = m * (2 * c * (c * m + n)) := by ring
    _ ≤ m * (n * n) := Qd m yq

private theorem degree_le_star {n t : ℕ} {F : Finset (Finset (Fin n))}
    (ht : 1 ≤ t) (hF : F.IsUniform t) (v : Fin n) :
    (F.filter (λ e ↦ v ∈ e)).card ≤ (n - 1).choose (t - 1) := by
  calc
    (F.filter (λ e ↦ v ∈ e)).card ≤
        (((Finset.univ : Finset (Fin n)).powersetCard t).filter
          (λ e ↦ {v} ⊆ e)).card := by
      apply Qb
      intro e he
      obtain ⟨he, hv⟩ := Qa.mp he
      exact Qa.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨QD _, hF e he⟩,
          QW.mpr hv⟩
    _ = (n - 1).choose (t - 1) := by
      simpa using Finset.card_filter_powersetCard_subset
        ({v} : Finset (Fin n)) Finset.univ t (QD _) (by simpa using ht)

private theorem edge_bound {n t c : ℕ} {F : Finset (Finset (Fin n))}
    (hn : 0 < n) (ht : 2 ≤ t) (hc : 4 * c ≤ n) (hF : F.IsUniform t) (v : Fin n)
    (b3 : 4 * c ^ 2 * ((n - 1).choose (t - 1) - (F.filter (λ e ↦ v ∈ e)).card) ≤ n ^ 2)
    (k8   :
      let m := (n - 1).choose (t - 1) - (F.filter (λ e ↦ v ∈ e)).card
      let k := c * m / n
      t * (F.filter (λ e ↦ v ∉ e)).card ≤ m + (n - 1) + 2 * k * (k + 1)) :
    F.card ≤ (n - 1).choose (t - 1) + (n - 1) / t := by
  let star := (F.filter (λ e ↦ v ∈ e)).card
  let off := (F.filter (λ e ↦ v ∉ e)).card
  let m := (n - 1).choose (t - 1) - star
  have yo := correction_le_deficit hn hc b3
  have xz : t * off ≤ (n - 1) + t * m := by
    have e23 : 2 * m ≤ t * m := Qc m ht
    change t * off ≤ m + (n - 1) + 2 * (c * m / n) * (c * m / n + 1) at k8
    change 2 * (c * m / n) * (c * m / n + 1) ≤ m at yo
    omega
  have nc : off ≤ ((n - 1) + t * m) / t :=
    (Xr (by omega)).mpr (by simpa [Nat.mul_comm] using xz)
  rw [Nat.add_mul_div_left _ _ (by omega)] at nc
  have dl : star ≤ (n - 1).choose (t - 1) := degree_le_star (by omega) hF v
  have i2 : star + off = F.card := Qy (s := F) (λ e ↦ v ∈ e)
  have f8 : star + m = (n - 1).choose (t - 1) := by
    dsimp only [m]
    omega
  omega

/-- A sufficiently large almost-extremal family has a vertex with small star deficit. -/
def H1 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
      (n - 1).choose (t - 1) + (n - 1) / t ≤ F.card →
      ∃ v : Fin n,
        (↑((n - 1).choose (t - 1) - (F.filter (λ e ↦ v ∈ e)).card) : ℝ) ≤
          δ * ↑((n - 1).choose (t - 1))

/-- For a sufficiently full star, the deficit is smaller than a fixed multiple of n squared. -/
def H2 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
      (n - 1).choose (t - 1) + (n - 1) / t ≤ F.card → ∀ v : Fin n,
        let s := (n - 1).choose (t - 1)
        let m := s - (F.filter (λ e ↦ v ∈ e)).card
        let c := 4 * t ^ (2 * t)
        (m : ℝ) ≤ δ * (s : ℝ) → 4 * c ^ 2 * m ≤ n ^ 2

/-- With this small deficit, the off-star edges satisfy the finite degree bound from (11). -/
def H3 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
      ∀ v : Fin n,
        let m := (n - 1).choose (t - 1) - (F.filter (λ e ↦ v ∈ e)).card
        let c := 4 * t ^ (2 * t)
        let k := c * m / n
        4 * c ^ 2 * m ≤ n ^ 2 →
          t * (F.filter (λ e ↦ v ∉ e)).card ≤ m + (n - 1) + 2 * k * (k + 1)

theorem main : H1 → H2 → H3 → type_of% @Erdos643.erdos_643.variants.exact_t_ge_four := by
  intro gp di mq t ht
  obtain ⟨δ, hδ, i1⟩ := di t ht
  let c := 4 * t ^ (2 * t)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (4 * c),
    gp t ht δ hδ, i1, mq t ht] with n hn hc xo b3 k8
  have jl := starPlusBlocksLower n t (by omega) (by omega)
  refine le_antisymm ?_ jl
  obtain ⟨F, hF, p5, b07⟩ := Erdos643.exists_avoiding_maximizer n t
  have a6 : F.card = Hypergraph.extremalNumber n t (λ H ↦ ¬ H.HasRepeatedDisjointUnion) := by
    unfold Erdos643.forcingThreshold at b07
    omega
  have f8 : (n - 1).choose (t - 1) + (n - 1) / t ≤ F.card := by
    rw [a6]
    exact jl
  obtain ⟨v, hv⟩ := xo F hF p5 f8
  have fo := b3 F hF p5 f8 v hv
  have qf := k8 F hF p5 v fo
  rw [← a6]
  exact edge_bound (c := c) (by omega) (by omega) hc hF v fo qf

end OMA.Exact

end

section

namespace OMA.Stability

open Filter
open scoped Topology

private theorem power_le_binomial_multiple {n k : ℕ} (hn : 0 < n) (f7 : 2 * k ≤ n) :
    (n : ℝ) ^ k ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * (((n - 1).choose k : ℕ) : ℝ) := by
  have f8 : n ≤ 2 * (n - k) := by omega
  have s9 : (n - k) ^ k ≤ (n - 1).descFactorial k := by
    simpa only [Zn (show 1 ≤ n by omega)] using
      (n - 1).pow_sub_le_descFactorial k
  have ef : n ^ k ≤ 2 ^ k * k.factorial * (n - 1).choose k := by
    calc
      n ^ k ≤ (2 * (n - k)) ^ k := Q4 f8 k
      _ = 2 ^ k * (n - k) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (n - 1).descFactorial k := Qd _ s9
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
  exact_mod_cast ef

/-- A single small density coefficient controls the exceptional set, the
density loss and the logarithmic comparison for all large natural orders. -/
private theorem stability_scales {t : ℕ} (ht : 4 ≤ t) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {ε u m : ℝ}, ε ≤ ε₀ → 0 ≤ u → u ≤ ε * (n : ℝ) →
        let S : ℝ := ((n - 1).choose (t - 1) : ℕ)
        δ * S < m →
        u ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) ∧
        K * u ^ (t - 1) ≤ m ∧ ε * S ≤ m / (2 * (t : ℝ)) ∧
        (n : ℝ) * Real.log n < m := by
  let k := t - 1
  let D : ℝ := (2 : ℝ) ^ k * (k.factorial : ℝ)
  let A : ℝ := 50 * (t : ℝ) ^ (4 * t + 3)
  let B : ℝ := 2 * (t : ℝ)
  let ε₀ : ℝ := min 1 (min (1 / A) (min (δ / B) (δ / (K * D))))
  have c60 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have zq : 0 < ε₀ := by
    exact lt_min (by norm_num) (lt_min (one_div_pos.mpr hA)
      (lt_min (div_pos hδ hB) (div_pos hδ (ZS hK hD))))
  have xc : ε₀ ≤ 1 := ZL _ _
  have hεA : ε₀ ≤ 1 / A := (Zu _ _).trans (ZL _ _)
  have fj : ε₀ ≤ min (δ / B) (δ / (K * D)) := (Zu _ _).trans (Zu _ _)
  have hεB : ε₀ ≤ δ / B := fj.trans (ZL _ _)
  have a49 : ε₀ ≤ δ / (K * D) := fj.trans (Zu _ _)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have xa : ε₀ ^ k ≤ ε₀ := pow_le_of_le_one zq.le xc (by omega)
  have mw : Tendsto (λ x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [mul_one, one_mul, add_zero, pow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have ay : ∀ᶠ n : ℕ in atTop, Real.log n / (n : ℝ) < δ / D :=
    (mw.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (div_pos hδ hD))
  refine ⟨ε₀, zq, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * k), ay] with n qn ya
  intro ε u m hε hu hUn
  let S : ℝ := (((n - 1).choose k : ℕ) : ℝ)
  change δ * S < m → u ≤ (n : ℝ) / A ∧
    K * u ^ k ≤ m ∧ ε * S ≤ m / B ∧ (n : ℝ) * Real.log n < m
  intro i1
  have hn : 0 < n := by omega
  have jg : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have i5 : (0 : ℝ) < n := zero_lt_one.trans_le jg
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have vh : u ≤ ε₀ * (n : ℝ) := hUn.trans (Qh hε i5.le)
  have s9 := power_le_binomial_multiple hn qn
  change (n : ℝ) ^ k ≤ D * S at s9
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      u ≤ ε₀ * (n : ℝ) := vh
      _ ≤ (1 / A) * (n : ℝ) := Qh hεA i5.le
      _ = (n : ℝ) / A := by ring
  · calc
      K * u ^ k ≤ K * (ε₀ * (n : ℝ)) ^ k :=
        Qg (pow_le_pow_left₀ hu vh _) hK.le
      _ = (K * ε₀ ^ k) * (n : ℝ) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ (K * ε₀) * (n : ℝ) ^ k :=
        Qh (Qg xa hK.le) (by positivity)
      _ ≤ (K * ε₀) * (D * S) := Qg s9 (by positivity)
      _ = (ε₀ * (K * D)) * S := by ring
      _ ≤ δ * S :=
        Qh ((le_div_iff₀ (ZS hK hD)).mp a49) hS
      _ ≤ m := i1.le
  · apply (le_div_iff₀ hB).mpr
    calc
      (ε * S) * B ≤ (ε₀ * S) * B :=
        Qh (Qh hε hS) hB.le
      _ = (ε₀ * B) * S := by ring
      _ ≤ δ * S := Qh ((le_div_iff₀ hB).mp hεB) hS
      _ ≤ m := i1.le
  · have yi := (div_lt_iff₀ i5).mp ya
    calc
      (n : ℝ) * Real.log n < (n : ℝ) * ((δ / D) * (n : ℝ)) :=
        mul_lt_mul_of_pos_left yi i5
      _ = (δ / D) * (n : ℝ) ^ 2 := by ring
      _ ≤ (δ / D) * (n : ℝ) ^ k :=
        Qg (pow_le_pow_right₀ jg hk) (Z8 hδ.le hD.le)
      _ ≤ (δ / D) * (D * S) := Qg s9 (Z8 hδ.le hD.le)
      _ = δ * S := by field_simp
      _ < m := i1

/-- Outside the exceptional set, an off-star link has at most one completion. -/
private theorem outside_neighbors_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : Finset (Finset V)} {W : Finset V}
    {v : V} {t : ℕ}
    (y5     : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ S : Finset V, S.card = t - 1 →
      x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S) :
    let U := Finset.univ.erase v \ W
    let H := G.filter (λ E ↦ v ∉ E)
    ∀ S : Finset V, S.card = t - 1 →
      ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1 := by
  intro U H S hS
  let neighbors := (Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)) \ U
  change neighbors.card ≤ 1
  have e7   {x} (hx : x ∈ neighbors) : x ∈ W ∧ x ∉ S ∧ insert x S ∈ G ∧ v ∉ S := by
    obtain ⟨qp, o3⟩ := Qx.mp hx
    obtain ⟨_, g5, se⟩ := Qa.mp qp
    obtain ⟨q8, hv⟩ := Qa.mp se
    have ct : x ≠ v := by
      rintro rfl
      exact hv (Qn _ _)
    have bf : x ∈ W := by
      by_contra xf
      exact o3 (Qx.mpr
        ⟨Qs.mpr ⟨ct, Q5 _⟩, xf⟩)
    exact ⟨bf, g5, q8, λ hs ↦ hv (QE hs)⟩
  apply Z3.mpr
  intro x hx y hy
  by_contra a0
  obtain ⟨bf, g5, q8, o4⟩ := e7 hx
  obtain ⟨hyW, v3, ip, _⟩ := e7 hy
  exact o4 (y5 x bf y hyW a0 S hS g5 v3 q8 ip)

/-- The exceptional set omits every vertex in `W`, regardless of whether `v` lies in `W`. -/
private theorem exceptional_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (W : Finset V) :
    (Finset.univ.erase v \ W).card ≤ Fintype.card V - W.card := by
  rw [← ZJ, ← Qq (QD W)]
  exact Qb
    (Finset.sdiff_subset_sdiff_left W (Zq v Finset.univ))

private theorem degree_le_star {n t : ℕ} {F : Finset (Finset (Fin n))}
    (ht : 1 ≤ t) (hF : F.IsUniform t) (v : Fin n) :
    (F.filter (λ e ↦ v ∈ e)).card ≤ (n - 1).choose (t - 1) := by
  calc
    (F.filter (λ e ↦ v ∈ e)).card ≤
        (((Finset.univ : Finset (Fin n)).powersetCard t).filter
          (λ e ↦ {v} ⊆ e)).card := by
      apply Qb
      intro e he
      obtain ⟨he, hv⟩ := Qa.mp he
      exact Qa.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨QD _, hF e he⟩,
          QW.mpr hv⟩
    _ = (n - 1).choose (t - 1) := by
      simpa using Finset.card_filter_powersetCard_subset
        ({v} : Finset (Fin n)) Finset.univ t (QD _) (by simpa using ht)

/-- Local starification after deleting a small fraction of the edges. -/
def H1 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
      (n - 1).choose (t - 1) ≤ F.card →
      ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.IsUniform t ∧
        ¬ G.HasRepeatedDisjointUnion ∧
        (1 - ε) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ) ∧
        (∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Finset (Fin n),
          S.card = t - 1 → x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S)

/-- At high density, most pairs of vertices can share one center. -/
def H2 : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ γ : ℝ, 0 < γ → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : Finset (Finset (Fin n)), G.IsUniform t → ¬ G.HasRepeatedDisjointUnion →
      (1 - ε) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ) →
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Finset (Fin n),
        S.card = t - 1 → x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S) →
      ∃ (v : Fin n) (W : Finset (Fin n)), (n : ℝ) - (W.card : ℝ) ≤ γ * (n : ℝ) ∧
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ S : Finset (Fin n), S.card = t - 1 →
          x ∉ S → y ∉ S → insert x S ∈ G → insert y S ∈ G → v ∈ S)

/-- The star deficit is logarithmic under the alignment and density bounds. -/
def H3 : Prop :=
  ∃ K : ℕ → ℕ, (∀ t : ℕ, 4 ≤ t → 0 < K t) ∧
    ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in atTop,
      ∀ G : Finset (Finset (Fin n)), G.IsUniform t → ¬ G.HasRepeatedDisjointUnion →
        ∀ (v : Fin n) (U : Finset (Fin n)), U ⊆ Finset.univ.erase v →
          let H := G.filter (λ E ↦ v ∉ E)
          let m := (n - 1).choose (t - 1) - (G.filter (λ E ↦ v ∈ E)).card
          (2 * t - 1) * m ≤ 2 * t * H.card →
          (U.card : ℝ) ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) →
          ((K t : ℕ) : ℝ) * (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) →
          (∀ S : Finset (Fin n), S.card = t - 1 →
            ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1) →
          (m : ℝ) ≤ (n : ℝ) * Real.log n

theorem stability_of_star_size : H1 → H2 → H3 →
    ∀ t : ℕ, 4 ≤ t → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
        (n - 1).choose (t - 1) ≤ F.card → ∃ v : Fin n,
          ((((n - 1).choose (t - 1) - (F.filter λ E ↦ v ∈ E).card : ℕ)) : ℝ) ≤
            δ * ((n - 1).choose (t - 1) : ℝ) := by
  intro qq y5 i1 t ht δ hδ
  obtain ⟨K, hK, i1⟩ := i1
  have we : (0 : ℝ) < K t := by exact_mod_cast hK t ht
  obtain ⟨γ, hγ, qk⟩ := stability_scales ht hδ we
  obtain ⟨ε, hε, y5⟩ := y5 t ht γ hγ
  let η := min γ ε
  have hη : 0 < η := lt_min hγ hε
  have hηγ : η ≤ γ := ZL _ _
  have hηε : η ≤ ε := Zu _ _
  filter_upwards [qq t ht η hη, y5, i1 t ht, qk] with n nu wt b76 vr
  intro F hF a5 ez
  let S := (n - 1).choose (t - 1)
  obtain ⟨G, f9, fb, cc, fc, rf⟩ := nu F hF a5 ez
  change (1 - η) * (S : ℝ) ≤ (G.card : ℝ) at fc
  have ew : (0 : ℝ) ≤ S := by positivity
  have rd : (1 - ε) * (S : ℝ) ≤ (G.card : ℝ) :=
    (Qh (sub_le_sub_left hηε 1) ew).trans fc
  obtain ⟨v, W, qw, qx⟩ := wt G fb cc rd rf
  let U := Finset.univ.erase v \ W
  let H := G.filter λ E ↦ v ∉ E
  let d := (G.filter λ E ↦ v ∈ E).card
  let m := S - d
  have hdS : d ≤ S := degree_le_star (by omega) fb v
  have hdm : (d : ℝ) + (m : ℝ) = (S : ℝ) := by
    exact_mod_cast (show d + m = S by dsimp only [m]; omega)
  have hdH : (d : ℝ) + (H.card : ℝ) = (G.card : ℝ) := by
    exact_mod_cast (Qy (s := G) (λ E ↦ v ∈ E))
  have qy : (U.card : ℝ) ≤ (n : ℝ) - (W.card : ℝ) := by
    have vc : W.card ≤ n := by simpa using Zr W
    rw [← QN vc]
    exact_mod_cast (show U.card ≤ n - W.card by simpa [U] using exceptional_card_le v W)
  have yb    : (m : ℝ) ≤ δ * (S : ℝ) := by
    by_contra! hm
    obtain ⟨hu, xk, ze, rb⟩ :=
      vr (ε := γ) Xi (by positivity) (qy.trans qw) hm
    have iy : η * (S : ℝ) ≤ (m : ℝ) / (2 * (t : ℝ)) :=
      (Qh hηγ ew).trans ze
    have j3 : 0 < 2 * (t : ℝ) := by positivity
    have fg := (le_div_iff₀ j3).mp iy
    have f3 : (m : ℝ) ≤ (H.card : ℝ) + η * (S : ℝ) := by
      nlinarith only [fc, hdm, hdH]
    have ff := Qg f3 j3.le
    have jj : (2 * (t : ℝ) - 1) * (m : ℝ) ≤ 2 * (t : ℝ) * (H.card : ℝ) := by
      nlinarith only [fg, ff]
    have mu : (2 * t - 1) * m ≤ 2 * t * H.card := by
      have u9 : (((2 * t - 1) * m : ℕ) : ℝ) ≤ ((2 * t * H.card : ℕ) : ℝ) := by
        push_cast [QN (show 1 ≤ 2 * t by omega)]
        exact jj
      exact_mod_cast u9
    have ay : (m : ℝ) ≤ (n : ℝ) * Real.log n :=
      b76  G fb     cc     v U ZB mu       hu xk
        (outside_neighbors_card_le_one qx)
    exact (Xg ay) rb
  refine ⟨v, ?_⟩
  have qr : d ≤ (F.filter λ E ↦ v ∈ E).card :=
    Qb (ZU _ f9)
  have nd : S - (F.filter λ E ↦ v ∈ E).card ≤ m := Xy qr S
  exact (show ((S - (F.filter λ E ↦ v ∈ E).card : ℕ) : ℝ) ≤ (m : ℝ) by
    exact_mod_cast nd).trans yb

end OMA.Stability

end

section

/-
# Erdős 643: local starification with a linear edge budget

An elementary proof of Lemma 2.1 of Huang, Ma and Yang (arXiv:2609.37744) in the weak form
needed here: deleting an `ε`-fraction of the edges suffices. The Hilton–Milner and Frankl
bounds of the paper are replaced by counting the `k`-sets that contain a fixed small set,
and every `n^δ` parameter by a constant.
-/

namespace OMA_E643LS

open Finset

variable {n : ℕ}

/- ## Counting supersets -/

lemma card_supersets_le (k : ℕ) (T : Finset (Fin n)) :
    ((univ.powersetCard k).filter (λ S : Finset (Fin n) ↦ T ⊆ S)).card ≤
      n ^ (k - T.card) := by
  classical
  calc ((univ.powersetCard k).filter (λ S : Finset (Fin n) ↦ T ⊆ S)).card
      ≤ (univ.powersetCard (k - T.card) : Finset (Finset (Fin n))).card := by
        apply card_le_card_of_injOn (λ S ↦ S \ T)
        · intro S hS
          rw [mem_coe, mem_filter, mem_powersetCard] at hS
          rw [mem_coe, mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          rw [Qq hS.2, hS.1.2]
        · intro S hS S' hS' h
          rw [mem_coe, mem_filter, mem_powersetCard] at hS hS'
          have h' : S \ T = S' \ T := h
          rw [← Q9 hS.2, ← Q9 hS'.2, h']
    _ = n.choose (k - T.card) := by simp
    _ ≤ n ^ (k - T.card) := Za _ _

/-- A family of `k`-sets, each containing one of the sets `f i` (`i ∈ I`), all of size `p`. -/
lemma card_le_cover {ι : Type*} (A : Finset (Finset (Fin n))) (k p : ℕ) (I : Finset ι)
    (f : ι → Finset (Fin n)) (hf : ∀ i ∈ I, (f i).card = p)
    (hA : ∀ S ∈ A, S.card = k ∧ ∃ i ∈ I, f i ⊆ S) :
    A.card ≤ I.card * n ^ (k - p) := by
  classical
  calc A.card ≤ (I.biUnion (λ i ↦
        (univ.powersetCard k).filter (λ S : Finset (Fin n) ↦ f i ⊆ S))).card := by
        apply Qb
        intro S hS
        obtain ⟨hk, i, hi, a7⟩ := hA S hS
        simp only [mem_biUnion, mem_filter, mem_powersetCard, subset_univ, true_and]
        exact ⟨i, hi, hk, a7⟩
    _ ≤ ∑ i ∈ I, ((univ.powersetCard k).filter (λ S : Finset (Fin n) ↦ f i ⊆ S)).card :=
        card_biUnion_le
    _ ≤ ∑ _i ∈ I, n ^ (k - p) := by
        apply Qf
        intro i hi
        have := card_supersets_le k (f i)
        rwa [hf i hi] at this
    _ = I.card * n ^ (k - p) := by simp

lemma card_three {a b c : Fin n} (a8 : a ≠ b) (i0 : a ≠ c) (g7 : b ≠ c) :
    ({a, b, c} : Finset (Fin n)).card = 3 := by
  rw [card_insert_of_notMem (by simp [a8, i0]), QM g7]

/- ## Intersecting families in which every vertex misses many members -/

lemma abc_lemma {k U : ℕ} (v0 : Fin n) (A : Finset (Finset (Fin n)))
    (a6 : ∀ S ∈ A, S.card = k)
    (hint : ∀ S ∈ A, ∀ S' ∈ A, (S ∩ S').Nonempty)
    (a0 : A.Nonempty)
    (k9 : ¬ ∃ v, ∀ S ∈ A, v ∈ S)
    (o9 : ∀ v, U ≤ (A.filter (λ S ↦ v ∉ S)).card)
    (hU : k ^ 3 * n ^ (k - 3) < U) :
    ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ S ∈ A, (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S) := by
  classical
  have jm : k ^ 2 * n ^ (k - 3) ≤ k ^ 3 * n ^ (k - 3) := by
    apply Qc
    rcases Z9 k with h | h
    · simp [h]
    · exact Q8 h (by norm_num)
  have hk1 : k * n ^ (k - 3) ≤ k ^ 3 * n ^ (k - 3) := by
    apply Qc
    rcases Z9 k with h | h
    · simp [h]
    · simpa using Q8 h (show 1 ≤ 3 by norm_num)
  push Not at k9
  
  have us : ∀ B : Finset (Finset (Fin n)), (∃ v, A.filter (λ S ↦ v ∉ S) ⊆ B) →
      U ≤ B.card := λ B ⟨v, hv⟩ ↦ (o9 v).trans (Qb hv)
  have e34 : U ≤ A.card := us A ⟨v0, Q6 _ _⟩
  
  have d5     : ∃ a b, ∀ S ∈ A, a ∈ S ∨ b ∈ S := by
    by_contra h2
    push Not at h2
    obtain ⟨A1, qc⟩ := a0
    choose! A2 kz using k9
    choose! A3 gi using h2
    let I : Finset (Fin n × Fin n × Fin n) := A1.biUnion (λ a ↦ (A2 a).biUnion
      (λ b ↦ (A3 a b).image (λ c ↦ (a, b, c))))
    have hI : I.card ≤ k ^ 3 := by
      calc I.card ≤ ∑ a ∈ A1, ((A2 a).biUnion
            (λ b ↦ (A3 a b).image (λ c ↦ (a, b, c)))).card := card_biUnion_le
        _ ≤ ∑ _a ∈ A1, k * k := by
            apply Qf
            intro a ha
            calc ((A2 a).biUnion (λ b ↦ (A3 a b).image (λ c ↦ (a, b, c)))).card
                ≤ ∑ b ∈ A2 a, ((A3 a b).image (λ c ↦ (a, b, c))).card := card_biUnion_le
              _ ≤ ∑ _b ∈ A2 a, k := by
                  apply Qf
                  intro b hb
                  exact Q3.trans (a6 _ (gi a b).1).le
              _ = k * k := by simp [a6 _ (kz a).1]
        _ = k ^ 3 := by simp [a6 _ qc]; ring
    have g6  : A.card ≤ I.card * n ^ (k - 3) := by
      apply card_le_cover A k 3 I (λ x ↦ {x.1, x.2.1, x.2.2})
      · intro x hx
        simp only [I, mem_biUnion, mem_image] at hx
        obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := hx
        have uu : b ≠ a := λ h ↦ (kz a).2 (h ▸ hb)
        have x9 : c ≠ a := λ h ↦ (gi a b).2.1 (h ▸ hc)
        have bt : c ≠ b := λ h ↦ (gi a b).2.2 (h ▸ hc)
        exact card_three uu.symm x9.symm bt.symm
      · intro S hS
        refine ⟨a6 S hS, ?_⟩
        obtain ⟨a, ha⟩ := hint S hS A1 qc
        obtain ⟨b, hb⟩ := hint S hS (A2 a) (kz a).1
        obtain ⟨c, hc⟩ := hint S hS (A3 a b) (gi a b).1
        rw [mem_inter] at ha hb hc
        refine ⟨(a, b, c), ?_, ?_⟩
        · simp only [I, mem_biUnion, mem_image]
          exact ⟨a, ha.2, b, hb.2, c, hc.2, rfl⟩
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          exacts [ha.1, hb.1, hc.1]
    have := g6.trans (Qc _ hI)
    omega
  obtain ⟨a, b, a8⟩ := d5
  have er : a ≠ b := by
    rintro rfl
    obtain ⟨S, hS, db⟩ := k9 a
    rcases a8 S hS with h | h <;> exact db h
  
  set Aa := A.filter (λ S ↦ b ∉ S) with wv
  set Ab := A.filter (λ S ↦ a ∉ S) with wu
  have b87 : U ≤ Aa.card := o9 b
  have b86 : U ≤ Ab.card := o9 a
  have qb : ∀ S ∈ Aa, a ∈ S := by
    intro S hS
    rw [wv, mem_filter] at hS
    exact (a8 S hS.1).resolve_right hS.2
  have zn : ∀ S ∈ Ab, b ∈ S := by
    intro S hS
    rw [wu, mem_filter] at hS
    exact (a8 S hS.1).resolve_left hS.2
  
  have gg      : ∀ S1 ∈ Aa, ∀ S2 ∈ Aa, ((S1.erase a) ∩ (S2.erase a)).Nonempty := by
    intro S1 j5 S2 o6
    by_contra f6
    rw [Qi] at f6
    have g6  : Ab.card ≤ ((S1.erase a) ×ˢ (S2.erase a)).card * n ^ (k - 3) := by
      apply card_le_cover Ab k 3 _ (λ x ↦ {b, x.1, x.2})
      · intro x hx
        rw [mem_product] at hx
        have y3 : b ≠ x.1 := by
          rintro h
          have := (mem_filter.1 j5).2
          exact this (h ▸ Qw hx.1)
        have an : b ≠ x.2 := by
          rintro h
          have := (mem_filter.1 o6).2
          exact this (h ▸ Qw hx.2)
        have dh : x.1 ≠ x.2 := by
          intro h
          have : x.1 ∈ (S1.erase a) ∩ (S2.erase a) := mem_inter.2 ⟨hx.1, h ▸ hx.2⟩
          rw [f6] at this
          exact absurd this (notMem_empty _)
        exact card_three y3 an dh
      · intro T hT
        have kg : T ∈ A := (mem_filter.1 hT).1
        have es : a ∉ T := (mem_filter.1 hT).2
        refine ⟨a6 T kg, ?_⟩
        obtain ⟨s1, or⟩ := hint T kg S1 (mem_filter.1 j5).1
        obtain ⟨s2, oq⟩ := hint T kg S2 (mem_filter.1 o6).1
        rw [mem_inter] at or oq
        have a76 : s1 ≠ a := λ h ↦ es (h ▸ or.1)
        have a75 : s2 ≠ a := λ h ↦ es (h ▸ oq.1)
        refine ⟨(s1, s2), mem_product.2 ⟨Qs.2 ⟨a76, or.2⟩,
          Qs.2 ⟨a75, oq.2⟩⟩, ?_⟩
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [zn T hT, or.1, oq.1]
    have hc : ((S1.erase a) ×ˢ (S2.erase a)).card ≤ k ^ 2 := by
      rw [QF]
      have h1 := ZR (s := S1) (a := a)
      have h2 := ZR (s := S2) (a := a)
      rw [a6 S1 (mem_filter.1 j5).1] at h1
      rw [a6 S2 (mem_filter.1 o6).1] at h2
      calc _ ≤ k * k := QK h1 h2
        _ = k ^ 2 := by ring
    have := g6.trans (Qc _ hc)
    omega
  
  have ky : Aa.Nonempty := by
    rw [← Qm]
    have : 0 < U := Zz (Xu _) hU
    omega
  have b26  : ∃ c, c ≠ a ∧ ∀ S ∈ Aa, c ∈ S := by
    by_contra r0
    push Not at r0
    choose! S2 o6 using r0
    obtain ⟨S1, j5⟩ := ky
    let I : Finset (Fin n × Fin n) := (S1.erase a).biUnion
      (λ s ↦ ((S2 s).erase a).image (λ s' ↦ (s, s')))
    have hI : I.card ≤ k ^ 2 := by
      calc I.card ≤ ∑ s ∈ S1.erase a, (((S2 s).erase a).image (λ s' ↦ (s, s'))).card :=
            card_biUnion_le
        _ ≤ ∑ _s ∈ S1.erase a, k := by
            apply Qf
            intro s hs
            have cx : s ≠ a := (Qs.1 hs).1
            calc _ ≤ ((S2 s).erase a).card := Q3
              _ ≤ (S2 s).card := ZR
              _ = k := a6 _ (mem_filter.1 (o6 s cx).1).1
        _ ≤ k * k := by
            rw [sum_const, smul_eq_mul]
            apply Qc
            calc _ ≤ S1.card := ZR
              _ = k := a6 _ (mem_filter.1 j5).1
        _ = k ^ 2 := by ring
    have g6  : Aa.card ≤ I.card * n ^ (k - 3) := by
      apply card_le_cover Aa k 3 I (λ x ↦ {a, x.1, x.2})
      · intro x hx
        simp only [I, mem_biUnion, mem_image] at hx
        obtain ⟨s, hs, s', bk, rfl⟩ := hx
        have cx : s ≠ a := (Qs.1 hs).1
        have a77 : s' ≠ a := (Qs.1 bk).1
        have a74 : s ≠ s' := by
          rintro rfl
          exact (o6 s cx).2 (Qw bk)
        exact card_three cx.symm a77.symm a74
      · intro S hS
        refine ⟨a6 S (mem_filter.1 hS).1, ?_⟩
        obtain ⟨s, hs⟩ := gg S hS S1 j5
        rw [mem_inter] at hs
        have cx : s ≠ a := (Qs.1 hs.1).1
        obtain ⟨s', bk⟩ := gg S hS (S2 s) (o6 s cx).1
        rw [mem_inter] at bk
        refine ⟨(s, s'), ?_, ?_⟩
        · simp only [I, mem_biUnion, mem_image]
          exact ⟨s, hs.2, s', bk.2, rfl⟩
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          exacts [qb S hS, Qw hs.1, Qw bk.1]
    have := g6.trans (Qc _ hI)
    omega
  obtain ⟨c, x9, ng⟩ := b26
  have bt : c ≠ b := by
    rintro rfl
    obtain ⟨S1, j5⟩ := ky
    exact (mem_filter.1 j5).2 (ng S1 j5)
  
  have b30  : ∀ T ∈ Ab, c ∈ T := by
    by_contra r0
    push Not at r0
    obtain ⟨T0, vp, b28⟩ := r0
    have b38 : a ∉ T0 := (mem_filter.1 vp).2
    have g6 : Aa.card ≤ T0.card * n ^ (k - 3) := by
      apply card_le_cover Aa k 3 T0 (λ s ↦ {a, c, s})
      · intro s hs
        have cx : s ≠ a := λ h ↦ b38 (h ▸ hs)
        have hsc : s ≠ c := λ h ↦ b28 (h ▸ hs)
        exact card_three x9.symm cx.symm hsc.symm
      · intro S hS
        refine ⟨a6 S (mem_filter.1 hS).1, ?_⟩
        obtain ⟨s, hs⟩ := hint S (mem_filter.1 hS).1 T0 (mem_filter.1 vp).1
        rw [mem_inter] at hs
        refine ⟨s, hs.2, ?_⟩
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [qb S hS, ng S hS, hs.1]
    rw [a6 T0 (mem_filter.1 vp).1] at g6
    omega
  refine ⟨a, b, c, er, x9.symm, bt.symm, ?_⟩
  intro S hS
  by_cases db : a ∈ S
  · by_cases fz : b ∈ S
    · exact Or.inl ⟨db, fz⟩
    · exact Or.inr (Or.inl ⟨db, ng S (mem_filter.2 ⟨hS, fz⟩)⟩)
  · have fz : b ∈ S := (a8 S hS).resolve_left db
    exact Or.inr (Or.inr ⟨fz, b30 S (mem_filter.2 ⟨hS, db⟩)⟩)

/- ## Many pairs with two disjoint common links -/

/-- The pairs `(u, v)` having two disjoint common links `P`, `Q` in `R`. -/
def GoodPair (R : Finset (Finset (Fin n))) (u v : Fin n) : Prop :=
  ∃ P Q : Finset (Fin n), Disjoint P Q ∧ u ∉ P ∧ v ∉ P ∧ u ∉ Q ∧ v ∉ Q ∧
    insert u P ∈ R ∧ insert v P ∈ R ∧ insert u Q ∈ R ∧ insert v Q ∈ R

open scoped Classical in
lemma good_pairs {m q : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (R : Finset (Finset (Fin n)))
    (hR : ∀ S ∈ R, S.card = m) (km : q * n ^ (m - 1) ≤ R.card) :
    q ^ 2 ≤ (univ.offDiag.filter (λ p : Fin n × Fin n ↦ GoodPair R p.1 p.2)).card + m * n := by
  set Pc : Finset (Finset (Fin n)) := univ.powersetCard (m - 1) with gb
  set Nb : Finset (Fin n) → Finset (Fin n) :=
    λ P ↦ univ.filter (λ u ↦ u ∉ P ∧ insert u P ∈ R) with hNb
  set good := univ.offDiag.filter (λ p : Fin n × Fin n ↦ GoodPair R p.1 p.2) with aa
  set O : Finset (Fin n × Fin n) := univ.offDiag with hO
  have cn : Pc.card ≤ n ^ (m - 1) := by
    rw [gb, card_powersetCard, card_univ, Fintype.card_fin]
    exact Za _ _
  
  have qi      : R.card ≤ ∑ P ∈ Pc, (Nb P).card := by
    rw [← Zh]
    have a0 : ∀ S ∈ R, S.Nonempty := λ S hS ↦ by
      rw [← Qm, hR S hS]; omega
    apply card_le_card_of_injOn (λ S ↦ if h : S.Nonempty then
      (⟨S.erase h.choose, h.choose⟩ : Σ _ : Finset (Fin n), Fin n) else ⟨∅, ⟨0, hn⟩⟩)
    · intro S hS
      have hS' : S ∈ R := hS
      simp only [QX (a0 S hS'), coe_sigma, Set.mem_sigma_iff, mem_coe, gb, hNb,
        mem_powersetCard, subset_univ, true_and, mem_filter, mem_univ]
      have hc := (a0 S hS').choose_spec
      refine ⟨?_, notMem_erase _ _, ?_⟩
      · rw [Qj hc, hR S hS']
      · rw [Qv hc]; exact hS'
    · intro S hS S' hS' h
      have j5 : S ∈ R := hS
      have ns : S' ∈ R := hS'
      simp only [QX (a0 S j5), QX (a0 S' ns)] at h
      rw [Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      have s8 : (a0 S j5).choose = (a0 S' ns).choose := eq_of_heq h2
      rw [← Qv (a0 S j5).choose_spec, ← Qv (a0 S' ns).choose_spec,
        h1, s8]
  
  have qh      : ∑ P ∈ Pc, (Nb P).card ≤ n ^ (m - 1) * n := by
    calc ∑ P ∈ Pc, (Nb P).card ≤ ∑ _P ∈ Pc, n := by
          apply Qf
          intro P _
          calc (Nb P).card ≤ (univ : Finset (Fin n)).card := Qb (subset_univ _)
            _ = n := by simp
      _ = Pc.card * n := by simp
      _ ≤ n ^ (m - 1) * n := Qc _ cn
  
  have wq : (∑ P ∈ Pc, (Nb P).card) ^ 2 ≤ Pc.card * ∑ P ∈ Pc, (Nb P).card ^ 2 :=
    ZY
  
  have dz : ∀ P, (Nb P).card ^ 2 = ((Nb P).offDiag).card + (Nb P).card := by
    intro P
    rw [offDiag_card, sq]
    have : (Nb P).card ≤ (Nb P).card * (Nb P).card := Nat.le_mul_self _
    omega
  
  set cd : Fin n × Fin n → ℕ := λ p ↦ (Pc.filter (λ P ↦ p ∈ (Nb P).offDiag)).card
    with v7
  have o8    : ∑ P ∈ Pc, ((Nb P).offDiag).card = ∑ p ∈ O, cd p := by
    have h1 : ∀ P ∈ Pc, ((Nb P).offDiag).card = ∑ p ∈ O, if p ∈ (Nb P).offDiag then 1 else 0 := by
      intro P _
      rw [← Qz]
      congr 1
      ext p
      constructor
      · intro h
        exact mem_filter.2 ⟨by rw [hO, mem_offDiag]; exact ⟨mem_univ _, mem_univ _,
          (mem_offDiag.1 h).2.2⟩, h⟩
      · intro h
        exact (mem_filter.1 h).2
    rw [Qo rfl h1, QI]
    apply Qo rfl
    intro p _
    simp only [v7, Qz]
  
  have nf : ∀ p ∈ good, cd p ≤ n ^ (m - 1) := λ p _ ↦
    (Qb (Q6 _ _)).trans cn
  have qs      : ∀ p ∈ O.filter (λ p ↦ ¬ GoodPair R p.1 p.2),
      cd p ≤ (m - 1) * n ^ (m - 2) := by
    intro p hp
    rw [mem_filter] at hp
    set Cp := Pc.filter (λ P ↦ p ∈ (Nb P).offDiag) with hCp
    have bo : ∀ P ∈ Cp, P.card = m - 1 ∧ p.1 ∉ P ∧ insert p.1 P ∈ R ∧
        p.2 ∉ P ∧ insert p.2 P ∈ R := by
      intro P hP
      simp only [hCp, mem_filter, gb, mem_powersetCard, subset_univ, true_and, mem_offDiag,
        hNb, mem_univ] at hP
      exact ⟨hP.1, hP.2.1.1, hP.2.1.2, hP.2.2.1.1, hP.2.2.1.2⟩
    have hint : ∀ P ∈ Cp, ∀ Q ∈ Cp, (P ∩ Q).Nonempty := by
      intro P hP Q hQ
      by_contra f6
      rw [Qi, ← QA] at f6
      obtain ⟨_, h1P, h1R, h2P, wx⟩ := bo P hP
      obtain ⟨_, h1Q, b83, h2Q, b81⟩ := bo Q hQ
      exact hp.2 ⟨P, Q, f6, h1P, h2P, h1Q, h2Q, h1R, wx, b83, b81⟩
    change Cp.card ≤ _
    rcases Cp.eq_empty_or_nonempty with he | ⟨P0, hP0⟩
    · rw [he]; simp
    · obtain ⟨b57, -⟩ := bo P0 hP0
      have := card_le_cover Cp (m - 1) 1 P0 (λ z ↦ {z}) (λ _ _ ↦ card_singleton _)
        (λ   P hP ↦  ⟨(bo P hP).1, by
          obtain ⟨z, hz⟩ := hint P hP P0 hP0
          rw [mem_inter] at hz
          exact ⟨z, hz.2, QW.2 hz.1⟩⟩)
      rw [b57] at this
      simpa [Nat.sub_sub] using this
  have i2     : ∑ p ∈ O, cd p ≤ good.card * n ^ (m - 1) + (m - 1) * n ^ m := by
    rw [← sum_filter_add_sum_filter_not O (λ p ↦ GoodPair R p.1 p.2)]
    apply Ze
    · calc _ ≤ ∑ _p ∈ good, n ^ (m - 1) := Qf nf
        _ = good.card * n ^ (m - 1) := by simp
    · calc _ ≤ ∑ _p ∈ O.filter (λ p ↦ ¬ GoodPair R p.1 p.2), (m - 1) * n ^ (m - 2) :=
            Qf qs
        _ ≤ O.card * ((m - 1) * n ^ (m - 2)) := by
            rw [sum_const, smul_eq_mul]
            exact Qc _ (Qb (Q6 _ _))
        _ ≤ (n * n) * ((m - 1) * n ^ (m - 2)) := by
            apply Qc
            rw [hO, offDiag_card, card_univ, Fintype.card_fin]
            exact QO _ _
        _ ≤ (m - 1) * n ^ m := by
            rcases Xj m 2 with h | h
            · have : m - 1 = 0 := by omega
              simp [this]
            · have : n ^ m = n * n * n ^ (m - 2) := by
                rw [← pow_two, ← Z4]; congr 1; omega
              rw [this]; ring_nf; exact X4 _
  
  have fv : 0 < n ^ (m - 1) := Xf hn _
  have key : q ^ 2 * (n ^ (m - 1) * n ^ (m - 1)) ≤
      (good.card + m * n) * (n ^ (m - 1) * n ^ (m - 1)) := by
    calc q ^ 2 * (n ^ (m - 1) * n ^ (m - 1)) = (q * n ^ (m - 1)) ^ 2 := by ring
      _ ≤ R.card ^ 2 := Q4 km 2
      _ ≤ (∑ P ∈ Pc, (Nb P).card) ^ 2 := Q4 qi 2
      _ ≤ Pc.card * ∑ P ∈ Pc, (Nb P).card ^ 2 := wq
      _ ≤ n ^ (m - 1) * ∑ P ∈ Pc, (Nb P).card ^ 2 := Qc _ cn
      _ = n ^ (m - 1) * (∑ p ∈ O, cd p + ∑ P ∈ Pc, (Nb P).card) := by
          rw [Qo rfl (λ P _ ↦ dz P), sum_add_distrib, o8]
      _ ≤ n ^ (m - 1) * (good.card * n ^ (m - 1) + (m - 1) * n ^ m + n ^ (m - 1) * n) := by
          apply Qd
          exact Ze i2 qh
      _ = (good.card + m * n) * (n ^ (m - 1) * n ^ (m - 1)) := by
          have : n ^ m = n ^ (m - 1) * n := by
            rw [← pow_succ]; congr 1; omega
          rw [this]
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [QZ]
          ring
  exact QR key (Nat.mul_pos fv fv)

/- ## Common neighbourhoods and the non-star count -/

/-- The common link `CN(x, y)` of a `t`-graph: `(t-1)`-sets completing both `x` and `y`. -/
def CN (t : ℕ) (G : Finset (Finset (Fin n))) (x y : Fin n) : Finset (Finset (Fin n)) :=
  (univ.powersetCard (t - 1)).filter
    (λ S ↦ x ∉ S ∧ y ∉ S ∧ insert x S ∈ G ∧ insert y S ∈ G)

/-- A star: some vertex lies in every member (the empty family is a star). -/
def Star (A : Finset (Finset (Fin n))) : Prop := ∃ v, ∀ S ∈ A, v ∈ S

open scoped Classical in
/-- The number of ordered pairs whose common link is not a star. -/
noncomputable def NS (t : ℕ) (G : Finset (Finset (Fin n))) : ℕ :=
  (univ.offDiag.filter (λ p : Fin n × Fin n ↦ ¬ Star (CN t G p.1 p.2))).card

lemma mem_CN {t : ℕ} {G : Finset (Finset (Fin n))} {x y : Fin n} {S : Finset (Fin n)} :
    S ∈ CN t G x y ↔ S.card = t - 1 ∧ x ∉ S ∧ y ∉ S ∧ insert x S ∈ G ∧ insert y S ∈ G := by
  simp [CN, mem_powersetCard]

lemma CN_mono {t : ℕ} {G G' : Finset (Finset (Fin n))} (h : G' ⊆ G) (x y : Fin n) :
    CN t G' x y ⊆ CN t G x y := by
  intro S hS
  rw [mem_CN] at hS ⊢
  exact ⟨hS.1, hS.2.1, hS.2.2.1, h hS.2.2.2.1, h hS.2.2.2.2⟩

lemma star_mono {A A' : Finset (Finset (Fin n))} (h : A' ⊆ A) (hA : Star A) : Star A' := by
  obtain ⟨v, hv⟩ := hA
  exact ⟨v, λ S hS ↦ hv S (h hS)⟩

open scoped Classical in
lemma NS_add_le {t : ℕ} {G G' : Finset (Finset (Fin n))} (h : G' ⊆ G)
    (Q : Finset (Fin n × Fin n))
    (hQ : ∀ p ∈ Q, p.1 ≠ p.2 ∧ ¬ Star (CN t G p.1 p.2) ∧ Star (CN t G' p.1 p.2)) :
    NS t G' + Q.card ≤ NS t G := by
  unfold NS
  rw [← Q2]
  · apply Qb
    intro p hp
    rw [mem_union] at hp
    simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hp ⊢
    rcases hp with hp | hp
    · exact ⟨hp.1, λ hs ↦ hp.2 (star_mono (CN_mono h _ _) hs)⟩
    · exact ⟨(hQ p hp).1, (hQ p hp).2.1⟩
  · rw [Qe]
    intro p hp tg
    simp only [mem_filter] at hp
    exact hp.2 (hQ p tg).2.2

open scoped Classical in
lemma NS_le_sq (t : ℕ) (G : Finset (Finset (Fin n))) : NS t G ≤ n * n := by
  unfold NS
  calc _ ≤ (univ.offDiag : Finset (Fin n × Fin n)).card := Qb (Q6 _ _)
    _ ≤ n * n := by rw [offDiag_card, card_univ, Fintype.card_fin]; exact QO _ _

lemma hasRDU_mono {G F : Finset (Finset (Fin n))} (h : G ⊆ F) :
    G.HasRepeatedDisjointUnion → F.HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, rest⟩
  exact ⟨A, h hA, B, h hB, C, h hC, D, h hD, rest⟩

/-- Avoiding repeated disjoint unions makes every common link intersecting. -/
lemma CN_intersecting {t : ℕ} (ht : 2 ≤ t) {F G : Finset (Finset (Fin n))} (f9 : G ⊆ F)
    (hF : ¬ F.HasRepeatedDisjointUnion) {x y : Fin n} (c5 : x ≠ y)
    {S S' : Finset (Fin n)} (hS : S ∈ CN t G x y) (hS' : S' ∈ CN t G x y) :
    (S ∩ S').Nonempty := by
  rw [mem_CN] at hS hS'
  obtain ⟨ey, g5, v3, a58, a55⟩ := hS
  obtain ⟨e42, du, gj, xg, xe⟩ := hS'
  by_contra f6
  rw [Qi, ← QA] at f6
  have b49 : S.Nonempty := by rw [← Qm, ey]; omega
  have bb : S ≠ S' := by
    rintro rfl
    obtain ⟨z, hz⟩ := b49
    exact Qe.1 f6 hz hz
  have ty : ∀ {a : Fin n} {T T' : Finset (Fin n)}, a ∉ T → a ∉ T' →
      insert a T = insert a T' → T = T' := by
    intro a T T' es no h
    rw [← Zd es, ← Zd no, h]
  apply hF
  refine ⟨insert x S, f9 a58, insert y S', f9 xe, insert y S, f9 a55,
    insert x S', f9 xg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Qe]
    intro z k7 m7
    rw [mem_insert] at k7 m7
    rcases k7 with rfl | k7 <;> rcases m7 with h2 | m7
    · exact c5 h2
    · exact du m7
    · exact v3 (h2 ▸ k7)
    · exact Qe.1 f6 k7 m7
  · rw [Qe]
    intro z k7 m7
    rw [mem_insert] at k7 m7
    rcases k7 with rfl | k7 <;> rcases m7 with h2 | m7
    · exact c5 h2.symm
    · exact gj m7
    · exact g5 (h2 ▸ k7)
    · exact Qe.1 f6 k7 m7
  · ext z; simp only [mem_union, mem_insert]; tauto
  · intro h
    have : x ∈ insert y S' := h ▸ Qn x S
    rw [mem_insert] at this
    rcases this with h1 | h1
    exacts [c5 h1, du h1]
  · intro h
    have : y ∈ insert x S' := h ▸ Qn y S
    rw [mem_insert] at this
    rcases this with h1 | h1
    exacts [c5 h1.symm, gj h1]
  · intro h
    have : x ∈ insert y S := h ▸ Qn x S
    rw [mem_insert] at this
    rcases this with h1 | h1
    exacts [c5 h1, g5 h1]
  · exact λ h ↦ bb (ty g5 du h)
  · exact λ h ↦ bb (ty gj v3 h).symm
  · intro h
    have : y ∈ insert x S' := h ▸ Qn y S'
    rw [mem_insert] at this
    rcases this with h1 | h1
    exacts [c5 h1.symm, gj h1]

/- ## The minimal subfamily -/

section Minimal

variable {t U B : ℕ} {F G : Finset (Finset (Fin n))}

/-- Deleting fewer than `U * j` edges cannot turn `j` non-star pairs into stars. -/
lemma no_cheap_improvement
    (hP : F.card + U * NS t G ≤ G.card + B)
    (n0 : ∀ G' ⊆ G, F.card + U * NS t G' ≤ G'.card + B → G.card ≤ G'.card)
    {G' : Finset (Finset (Fin n))} (z0 : G' ⊆ G) {j : ℕ} (hj : 1 ≤ j)
    (kp : NS t G' + j ≤ NS t G) (j4 : G.card < G'.card + U * j) : False := by
  have wa : F.card + U * NS t G' ≤ G'.card + B := by
    have h1 : U * NS t G' + U * j ≤ U * NS t G := by
      rw [← Xh]; exact Qd _ kp
    omega
  have g6 := n0 G' z0 wa
  have a0 : G' ≠ G := by
    rintro rfl
    omega
  have := card_lt_card (Xc z0 a0)
  omega

open scoped Classical in
/-- In the minimal subfamily, every vertex misses at least `U` members of a non-star link. -/
lemma miss_ge
    (hP : F.card + U * NS t G ≤ G.card + B)
    (n0 : ∀ G' ⊆ G, F.card + U * NS t G' ≤ G'.card + B → G.card ≤ G'.card)
    {x y : Fin n} (c5 : x ≠ y) (k9 : ¬ Star (CN t G x y)) (v : Fin n) :
    U ≤ ((CN t G x y).filter (λ S ↦ v ∉ S)).card := by
  by_contra i6
  push Not at i6
  set Dl := ((CN t G x y).filter (λ S ↦ v ∉ S)).image (insert x) with hDl
  set G' := G \ Dl with z0
  have bc : G' ⊆ G := sdiff_subset
  have dl : Star (CN t G' x y) := by
    refine ⟨v, λ S hS ↦ ?_⟩
    by_contra o4
    have kj : S ∈ CN t G x y := CN_mono bc x y hS
    rw [mem_CN] at hS
    have : insert x S ∈ Dl := mem_image.2 ⟨S, mem_filter.2 ⟨kj, o4⟩, rfl⟩
    exact (mem_sdiff.1 hS.2.2.2.1).2 this
  have kp : NS t G' + 1 ≤ NS t G := by
    have := NS_add_le bc {(x, y)} (by
      intro p hp
      rw [mem_singleton] at hp
      subst hp
      exact ⟨c5, k9, dl⟩)
    simpa using this
  have j4 : G.card < G'.card + U * 1 := by
    have h1 : G.card ≤ G'.card + Dl.card := by
      rw [z0]
      have := Qu G Dl
      have h2 : (G ∩ Dl).card ≤ Dl.card := Qb inter_subset_right
      omega
    have h2 : Dl.card < U := Zz Q3 i6
    omega
  exact no_cheap_improvement hP n0 bc Xi kp j4

/-- Root sets: `2 |S ∩ R| > |R|` for every member `S` of the link. -/
lemma rt_exists (ht : 4 ≤ t) (hn : 0 < n) (hF : ¬ F.HasRepeatedDisjointUnion) (f9 : G ⊆ F)
    (hP : F.card + U * NS t G ≤ G.card + B)
    (n0 : ∀ G' ⊆ G, F.card + U * NS t G' ≤ G'.card + B → G.card ≤ G'.card)
    (hU : (t - 1) ^ 3 * n ^ (t - 4) < U) (p : Fin n × Fin n) :
    ∃ R : Finset (Fin n), R.card ≤ 3 ∧
      (p.1 ≠ p.2 → ∀ S ∈ CN t G p.1 p.2, R.card < 2 * (S ∩ R).card) := by
  classical
  by_cases hp : p.1 = p.2
  · exact ⟨∅, by simp, λ h ↦ absurd hp h⟩
  by_cases hs : Star (CN t G p.1 p.2)
  · obtain ⟨v, hv⟩ := hs
    refine ⟨{v}, by simp, λ _ S hS ↦ ?_⟩
    have : S ∩ {v} = {v} := by
      rw [inter_singleton_of_mem (hv S hS)]
    rw [this]; simp
  · have a0  : (CN t G p.1 p.2).Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro he
      exact hs ⟨⟨0, hn⟩, by simp [he]⟩
    obtain ⟨a, b, c, a8, i0, g7, b35⟩ := abc_lemma (k := t - 1) (U := U) ⟨0, hn⟩ (CN t G p.1 p.2)
      (λ S hS ↦ (mem_CN.1 hS).1)
      (λ S hS S' hS' ↦ CN_intersecting (by omega) f9 hF hp hS hS')
      a0 hs (miss_ge hP n0 hp hs)
      (by have : t - 1 - 3 = t - 4 := by omega
          rw [this]; exact hU)
    refine ⟨{a, b, c}, by rw [card_three a8 i0 g7], λ _ S hS ↦ ?_⟩
    rw [card_three a8 i0 g7]
    have h2 : 2 ≤ (S ∩ {a, b, c}).card := by
      rcases b35 S hS with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · calc 2 = ({a, b} : Finset (Fin n)).card := (QM a8).symm
          _ ≤ _ := Qb (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp_all)
      · calc 2 = ({a, c} : Finset (Fin n)).card := (QM i0).symm
          _ ≤ _ := Qb (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp_all)
      · calc 2 = ({b, c} : Finset (Fin n)).card := (QM g7).symm
          _ ≤ _ := Qb (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> simp_all)
    omega

end Minimal

lemma inter_nonempty_of_rt {M1 M2 R : Finset (Fin n)} (h1 : R.card < 2 * (M1 ∩ R).card)
    (h2 : R.card < 2 * (M2 ∩ R).card) : ∃ z, z ∈ M1 ∧ z ∈ M2 ∧ z ∈ R := by
  classical
  obtain ⟨z, hz⟩ : ((M1 ∩ R) ∩ (M2 ∩ R)).Nonempty := by
    rw [← Qm]
    have h := Q7 (M1 ∩ R) (M2 ∩ R)
    have hu : ((M1 ∩ R) ∪ (M2 ∩ R)).card ≤ R.card :=
      Qb (Zw inter_subset_right inter_subset_right)
    omega
  simp only [mem_inter] at hz
  exact ⟨z, hz.1.1, hz.2.1, hz.1.2⟩

/-- A root set of a non-star link has exactly three elements, each member containing two. -/
lemma rt_card_three {t : ℕ} {G : Finset (Finset (Fin n))} {x y : Fin n}
    (k9 : ¬ Star (CN t G x y)) {R : Finset (Fin n)} (n9 : R.card ≤ 3)
    (hR : ∀ S ∈ CN t G x y, R.card < 2 * (S ∩ R).card) : R.card = 3 := by
  classical
  by_contra h3
  apply k9
  have g6 : R.card ≤ 2 := by omega
  rcases Xj R.card 1 with h0 | h1
  · have hR0 : R.card = 0 := by omega
    refine ⟨x, λ S hS ↦ ?_⟩
    have := hR S hS
    rw [hR0] at this
    have h' : (S ∩ R).card ≤ R.card := Qb inter_subset_right
    omega
  · obtain ⟨w, hw⟩ := Qm.1 (show 0 < R.card by omega)
    rcases Xj R.card 2 with w6 | h2
    · refine ⟨w, λ S hS ↦ ?_⟩
      have := hR S hS
      obtain ⟨z, hz⟩ := Qm.1 (show 0 < (S ∩ R).card by omega)
      rw [mem_inter] at hz
      have : z = w := Z3.1 (by omega) z hz.2 w hw
      exact this ▸ hz.1
    · refine ⟨w, λ S hS ↦ ?_⟩
      have := hR S hS
      have a7 : S ∩ R = R := Ql inter_subset_right (by omega)
      have : w ∈ S ∩ R := by rw [a7]; exact hw
      exact (mem_inter.1 this).1

lemma two_le_of_rt {S R : Finset (Fin n)} (n9 : R.card = 3) (h : R.card < 2 * (S ∩ R).card) :
    2 ≤ (S ∩ R).card := by omega

/-- A non-star link with a root set of size three has at most `3 n^(t-3)` members. -/
lemma card_CN_le {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))} {x y : Fin n}
    {R : Finset (Fin n)} (n9 : R.card = 3)
    (hR : ∀ S ∈ CN t G x y, R.card < 2 * (S ∩ R).card) :
    (CN t G x y).card ≤ 3 * n ^ (t - 3) := by
  classical
  have := card_le_cover (CN t G x y) (t - 1) 2 (R.powersetCard 2) id
    (λ   T hT ↦  (mem_powersetCard.1 hT).2) (by
      intro S hS
      refine ⟨(mem_CN.1 hS).1, ?_⟩
      obtain ⟨T, hT, v9⟩ := QU (two_le_of_rt n9 (hR S hS))
      exact ⟨T, mem_powersetCard.2 ⟨hT.trans inter_subset_right, v9⟩,
        hT.trans Zx⟩)
  rw [card_powersetCard, n9] at this
  have h : t - 1 - 2 = t - 3 := by omega
  rw [h] at this
  simpa using this

/- ## Heavy vertices -/

lemma mem_pair_of_rt {S R : Finset (Fin n)} {a b c : Fin n} (hR : R = {a, b, c})
    (h2 : 2 ≤ (S ∩ R).card) (hc : c ∉ S) : a ∈ S ∧ b ∈ S := by
  classical
  have a7 : S ∩ R ⊆ {a, b} := by
    intro z hz
    rw [mem_inter, hR] at hz
    simp only [mem_insert, mem_singleton] at hz ⊢
    rcases hz with ⟨hzS, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hzS hc
  by_contra a8
  have : S ∩ R ⊆ ({a, b} : Finset (Fin n)).filter (λ z ↦ z ∈ S) := by
    intro z hz
    exact mem_filter.2 ⟨a7 hz, (mem_inter.1 hz).1⟩
  have da : (({a, b} : Finset (Fin n)).filter (λ z ↦ z ∈ S)).card ≤ 1 := by
    rw [Z3]
    intro z hz w hw
    simp only [mem_filter, mem_insert, mem_singleton] at hz hw
    rcases hz with ⟨rfl | rfl, hz⟩ <;> rcases hw with ⟨rfl | rfl, hw⟩ <;> tauto
  have := Qb this
  omega

lemma build_mem {t : ℕ} {G : Finset (Finset (Fin n))} {x y w u v a b : Fin n}
    {P S1 S2 : Finset (Fin n)}
    (j5 : S1 ∈ CN t G x y) (o6 : S2 ∈ CN t G x y)
    (hw : ∀ S ∈ CN t G x y, w ∉ S ∧ insert w S ∈ G)
    (v1 : S1 = insert a (insert b (insert u P)))
    (dq : S2 = insert a (insert b (insert v P)))
    (nn : a ∉ insert u P) (nj : b ∉ insert u P)
    (nm : a ∉ insert v P) (ni : b ∉ insert v P)
    (_huv : u ≠ v) (fr : u ∉ P) (iu : v ∉ P) :
    insert w (insert a (insert b P)) ∈ CN t G u v := by
  have si := (hw S1 j5).1
  have a63 := (hw S2 o6).1
  have om : u ≠ a := λ h ↦ nn (h ▸ Qn u P)
  have hub : u ≠ b := λ h ↦ nj (h ▸ Qn u P)
  have hva : v ≠ a := λ h ↦ nm (h ▸ Qn v P)
  have sl : v ≠ b := λ h ↦ ni (h ▸ Qn v P)
  have bh : u ≠ w := λ h ↦ si (by rw [v1, ← h]; simp)
  have it : v ≠ w := λ h ↦ a63 (by rw [dq, ← h]; simp)
  have a62 : w ∉ insert a (insert b P) := by
    intro h
    apply si
    rw [v1]
    exact insert_subset_insert a (insert_subset_insert b (ZP u P)) h
  have a70 : u ∉ insert a (insert b P) := by
    simp only [mem_insert, not_or]; exact ⟨om, hub, fr⟩
  rw [mem_CN]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem a62]
    have h1 := (mem_CN.1 j5).1
    rw [v1, QY b u, QY a u, card_insert_of_notMem a70] at h1
    exact h1
  · simp only [mem_insert, not_or]; exact ⟨bh, om, hub, fr⟩
  · simp only [mem_insert, not_or]; exact ⟨it, hva, sl, iu⟩
  · rw [QY u w, QY u a, QY u b, ← v1]
    exact (hw S1 j5).2
  · rw [QY v w, QY v a, QY v b, ← dq]
    exact (hw S2 o6).2

section Heavy

variable {t U B q : ℕ} {F G : Finset (Finset (Fin n))} (Rt : Fin n × Fin n → Finset (Fin n))

open scoped Classical in
/-- How many ordered pairs have `z` in their root set. -/
noncomputable def rootCount (z : Fin n) : ℕ :=
  (univ.offDiag.filter (λ p : Fin n × Fin n ↦ z ∈ Rt p)).card

open scoped Classical in
noncomputable def Heavy (q : ℕ) : Finset (Fin n) :=
  univ.filter (λ z ↦ q ^ 2 ≤ 4 * rootCount Rt z)

open scoped Classical in
lemma heavy_card (n5 : ∀ p, (Rt p).card ≤ 3) :
    (Heavy Rt q).card * q ^ 2 ≤ 12 * (n * n) := by
  have k6   : ∑ z, rootCount Rt z ≤ 3 * (n * n) := by
    have h1 : ∑ z, rootCount Rt z =
        ∑ p ∈ (univ.offDiag : Finset (Fin n × Fin n)), (Rt p).card := by
      unfold rootCount
      simp_rw [Qz]
      rw [QI]
      apply Qo rfl
      intro p _
      rw [← Qz]
      congr 1
      ext z; simp
    rw [h1]
    calc _ ≤ ∑ _p ∈ (univ.offDiag : Finset (Fin n × Fin n)), 3 := Qf (λ p _ ↦ n5 p)
      _ ≤ 3 * (n * n) := by
          rw [sum_const, smul_eq_mul, offDiag_card, card_univ, Fintype.card_fin, QB]
          exact Qd _ (QO _ _)
  calc (Heavy Rt q).card * q ^ 2 = ∑ _z ∈ Heavy Rt q, q ^ 2 := by simp
    _ ≤ ∑ z ∈ Heavy Rt q, 4 * rootCount Rt z := by
        apply Qf
        intro z hz
        exact (mem_filter.1 hz).2
    _ ≤ ∑ z, 4 * rootCount Rt z := ZD (subset_univ _)
    _ = 4 * ∑ z, rootCount Rt z := by rw [mul_sum]
    _ ≤ 12 * (n * n) := by omega

/-- The first vertex of a non-star pair is not one of its roots. -/
lemma fst_notin_rt {x y : Fin n} (k9 : ¬ Star (CN t G x y)) (n9 : (Rt (x, y)).card = 3)
    (hR : ∀ S ∈ CN t G x y, (Rt (x, y)).card < 2 * (S ∩ Rt (x, y)).card) :
    x ∉ Rt (x, y) := by
  classical
  intro hx
  apply k9
  obtain ⟨w, hw⟩ : ((Rt (x, y)).erase x).Nonempty := by
    rw [← Qm, Qj hx, n9]; norm_num
  refine ⟨w, λ S hS ↦ ?_⟩
  have h2 := hR S hS
  have g5 : x ∉ S := (mem_CN.1 hS).2.1
  have a7 : S ∩ Rt (x, y) ⊆ (Rt (x, y)).erase x := by
    intro z hz
    rw [mem_inter] at hz
    exact Qs.2 ⟨λ h ↦ g5 (h ▸ hz.1), hz.2⟩
  have hc : ((Rt (x, y)).erase x).card = 2 := by rw [Qj hx, n9]
  have a4 : S ∩ Rt (x, y) = (Rt (x, y)).erase x :=
    Ql a7 (by rw [hc]; omega)
  have : w ∈ S ∩ Rt (x, y) := a4 ▸ hw
  exact (mem_inter.1 this).1

variable (n5 : ∀ p, (Rt p).card ≤ 3)
  (s6 : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → ∀ S ∈ CN t G p.1 p.2, (Rt p).card < 2 * (S ∩ Rt p).card)

include n5 s6 in
open scoped Classical in
/-- Two roots of a non-star pair: one of them is heavy. -/
lemma heavy_pair (ht : 4 ≤ t) (hn : 0 < n)
    (hP : F.card + U * NS t G ≤ G.card + B)
    (n0 : ∀ G' ⊆ G, F.card + U * NS t G' ≤ G'.card + B → G.card ≤ G'.card)
    (kf : q * n ^ (t - 4) ≤ U) (ft : 2 * (t - 3) * n ≤ q ^ 2)
    {x y : Fin n} (c5 : x ≠ y) (k9 : ¬ Star (CN t G x y))
    {a b : Fin n} (ha : a ∈ Rt (x, y)) (hb : b ∈ Rt (x, y)) (a8 : a ≠ b) :
    a ∈ Heavy Rt q ∨ b ∈ Heavy Rt q := by
  set R := Rt (x, y) with e26
  have kl : ∀ S ∈ CN t G x y, R.card < 2 * (S ∩ R).card := s6 (x, y) c5
  have n9 : R.card = 3 := rt_card_three k9 (n5 _) kl
  obtain ⟨c, hc⟩ : ((R.erase a).erase b).Nonempty := by
    rw [← Qm, Qj (Qs.2 ⟨a8.symm, hb⟩), Qj ha, n9]
    norm_num
  have bt : c ≠ b := (Qs.1 hc).1
  have x9 : c ≠ a := (Qs.1 (Qw hc)).1
  have up : c ∈ R := Qw (Qw hc)
  have nt : R = {a, b, c} := by
    symm
    apply Ql
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h | h | h
      · rw [h]; exact ha
      · rw [h]; exact hb
      · rw [h]; exact up
    · rw [n9, card_three a8 x9.symm bt.symm]
  
  set Mc := (CN t G x y).filter (λ S ↦ c ∉ S) with hMc
  have rc : U ≤ Mc.card := miss_ge hP n0 c5 k9 c
  have bz : ∀ S ∈ Mc, a ∈ S ∧ b ∈ S := by
    intro S hS
    rw [hMc, mem_filter] at hS
    exact mem_pair_of_rt nt (two_le_of_rt n9 (kl S hS.1)) hS.2
  set 𝓡 := Mc.image (λ S ↦ S \ {a, b}) with h𝓡
  have ck : ∀ S ∈ Mc, ({a, b} : Finset (Fin n)) ⊆ S := by
    intro S hS z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [(bz S hS).1, (bz S hS).2]
  have rk : 𝓡.card = Mc.card := by
    apply card_image_of_injOn
    intro S hS S' hS' h
    have h' : S \ {a, b} = S' \ {a, b} := h
    rw [← Q9 (ck S hS), ← Q9 (ck S' hS'), h']
  have h𝓡m : ∀ T ∈ 𝓡, T.card = t - 3 := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
    rw [Qq (ck S hS), QM a8,
      (mem_CN.1 (mem_filter.1 hS).1).1]
    omega
  
  have unpack : ∀ T ∈ 𝓡, ∃ S ∈ CN t G x y, S = insert a (insert b T) ∧ a ∉ T ∧ b ∉ T := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
    refine ⟨S, (mem_filter.1 hS).1, ?_, by simp, by simp⟩
    ext z
    simp only [mem_insert, mem_sdiff, mem_singleton]
    constructor
    · intro hz
      by_cases h1 : z = a
      · exact Or.inl h1
      · by_cases h2 : z = b
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨hz, by tauto⟩)
    · rintro (rfl | rfl | ⟨hz, -⟩)
      exacts [(bz S hS).1, (bz S hS).2, hz]
  
  have aa := good_pairs (m := t - 3) (q := q) hn (by omega) 𝓡 h𝓡m (by
    have : t - 3 - 1 = t - 4 := by omega
    rw [this, rk]; exact kf.trans rc)
  set good := univ.offDiag.filter (λ p : Fin n × Fin n ↦ GoodPair 𝓡 p.1 p.2) with my
  
  have build : ∀ (w : Fin n) (u v : Fin n) (P : Finset (Fin n)),
      (∀ S ∈ CN t G x y, w ∉ S ∧ insert w S ∈ G) → u ≠ v → u ∉ P → v ∉ P →
      insert u P ∈ 𝓡 → insert v P ∈ 𝓡 →
      insert w (insert a (insert b P)) ∈ CN t G u v ∧ ∃ S1 ∈ CN t G x y, P ⊆ S1 := by
    intro w u v P hw f4 fr iu hu hv
    obtain ⟨S1, j5, v1, nn, nj⟩ := unpack _ hu
    obtain ⟨S2, o6, dq, nm, ni⟩ := unpack _ hv
    refine ⟨build_mem j5 o6 hw v1 dq nn nj nm ni f4 fr iu, S1, j5, ?_⟩
    rw [v1]
    exact (ZP u P).trans ((ZP _ _).trans (ZP _ _))
  have jo        : good ⊆ univ.offDiag.filter (λ p : Fin n × Fin n ↦ a ∈ Rt p) ∪
      univ.offDiag.filter (λ p : Fin n × Fin n ↦ b ∈ Rt p) := by
    intro p hp
    rw [my, mem_filter] at hp
    obtain ⟨th, P, Q, hPQ, fr, iu, huQ, hvQ, h1, h2, h3, h4⟩ := hp
    have f4 : p.1 ≠ p.2 := (mem_offDiag.1 th).2.2
    have t7 : ∀ S ∈ CN t G x y, x ∉ S ∧ insert x S ∈ G :=
      λ S hS ↦ ⟨(mem_CN.1 hS).2.1, (mem_CN.1 hS).2.2.2.1⟩
    have ru : ∀ S ∈ CN t G x y, y ∉ S ∧ insert y S ∈ G :=
      λ S hS ↦ ⟨(mem_CN.1 hS).2.2.1, (mem_CN.1 hS).2.2.2.2⟩
    obtain ⟨hM1, S1, j5, hP1⟩ := build x p.1 p.2 P t7 f4 fr iu h1 h2
    obtain ⟨hM2, S3, hS3, hQ1⟩ := build y p.1 p.2 Q ru f4 huQ hvQ h3 h4
    have a56 : y ∉ S1 := (mem_CN.1 j5).2.2.1
    have a59 : x ∉ S3 := (mem_CN.1 hS3).2.1
    have hr1 := s6 p f4 _ hM1
    have hr2 := s6 p f4 _ hM2
    obtain ⟨z, hz⟩ := inter_nonempty_of_rt hr1 hr2
    obtain ⟨k7, m7, zs⟩ := hz
    have a52 : z = a ∨ z = b := by
      rw [mem_insert, mem_insert, mem_insert] at k7 m7
      rcases k7 with rfl | rfl | rfl | zt
      · rcases m7 with h | h | h | rp
        · exact absurd h c5
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hQ1 rp) a59
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases m7 with rfl | h | h | rp
        · exact absurd (hP1 zt) a56
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd rp (Qe.1 hPQ zt)
    rw [mem_union, mem_filter, mem_filter]
    rcases a52 with rfl | rfl
    · exact Or.inl ⟨th, zs⟩
    · exact Or.inr ⟨th, zs⟩
  have d4 : good.card ≤ rootCount Rt a + rootCount Rt b :=
    (Qb jo).trans (Q1 _ _)
  have h2 : 2 * (t - 3) * n = 2 * ((t - 3) * n) := by ring
  unfold Heavy
  simp only [mem_filter, mem_univ, true_and]
  omega

end Heavy

/- ## Few non-star pairs -/

open scoped Classical in
/-- Every vertex lies in at most `J |H|²` non-star pairs of the minimal subfamily. -/
lemma few_nonstar {t U B q J : ℕ} {F G : Finset (Finset (Fin n))}
    (Rt : Fin n × Fin n → Finset (Fin n)) (n5 : ∀ p, (Rt p).card ≤ 3)
    (s6 : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → ∀ S ∈ CN t G p.1 p.2, (Rt p).card < 2 * (S ∩ Rt p).card)
    (ht : 4 ≤ t) (hn : 0 < n) (j0 : ∀ E ∈ G, E.card = t)
    (hP : F.card + U * NS t G ≤ G.card + B)
    (n0 : ∀ G' ⊆ G, F.card + U * NS t G' ≤ G'.card + B → G.card ≤ G'.card)
    (kf : q * n ^ (t - 4) ≤ U) (ft : 2 * (t - 3) * n ≤ q ^ 2)
    (hJ : n ^ (t - 3) < U * (J + 1)) (x : Fin n) :
    (univ.filter (λ y ↦ x ≠ y ∧ ¬ Star (CN t G x y))).card ≤
      (Heavy Rt q ×ˢ Heavy Rt q).card * J := by
  set H := Heavy Rt q
  set Y := univ.filter (λ y ↦ x ≠ y ∧ ¬ Star (CN t G x y)) with hY
  have d3    : ∀ y ∈ Y, ∃ ab ∈ H ×ˢ H, ab.1 ≠ ab.2 ∧ ab.1 ∈ Rt (x, y) ∧ ab.2 ∈ Rt (x, y) := by
    intro y hy
    simp only [hY, mem_filter, mem_univ, true_and] at hy
    have n9 := rt_card_three hy.2 (n5 _) (s6 (x, y) hy.1)
    obtain ⟨a, b, c, a8, i0, g7, hR⟩ := card_eq_three.1 n9
    have ha : a ∈ Rt (x, y) := by rw [hR]; simp
    have hb : b ∈ Rt (x, y) := by rw [hR]; simp
    have hc : c ∈ Rt (x, y) := by rw [hR]; simp
    have hp := λ {a b} ha hb a8 ↦
      heavy_pair (F := F) (U := U) (B := B) Rt n5 s6 ht hn hP n0 kf ft hy.1 hy.2
        (a := a) (b := b) ha hb a8
    by_cases pf : a ∈ H
    · rcases hp hb hc g7 with h | h
      · exact ⟨(a, b), mem_product.2 ⟨pf, h⟩, a8, ha, hb⟩
      · exact ⟨(a, c), mem_product.2 ⟨pf, h⟩, i0, ha, hc⟩
    · have hbH := (hp ha hb a8).resolve_left pf
      have hcH := (hp ha hc i0).resolve_left pf
      exact ⟨(b, c), mem_product.2 ⟨hbH, hcH⟩, g7, hb, hc⟩
  choose! f hf using d3
  by_contra i6
  push Not at i6
  obtain ⟨ab, a8, na⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (λ y hy ↦ (hf y hy).1) i6
  set Yab := Y.filter (λ y ↦ f y = ab) with e40
  obtain ⟨y0, iq⟩ : Yab.Nonempty := by rw [← Qm]; omega
  have sa : y0 ∈ Y := (mem_filter.1 iq).1
  have b16 : f y0 = ab := (mem_filter.1 iq).2
  obtain ⟨-, dn, ha0, y4⟩ := hf y0 sa
  rw [b16] at dn ha0 y4
  set a := ab.1
  set b := ab.2
  have av : x ≠ y0 ∧ ¬ Star (CN t G x y0) := by
    simpa [hY] using sa
  have yz := rt_card_three av.2 (n5 _) (s6 (x, y0) av.1)
  have zz := fst_notin_rt Rt av.2 yz (s6 (x, y0) av.1)
  have hxa : x ≠ a := λ h ↦ zz (h ▸ ha0)
  have sc : x ≠ b := λ h ↦ zz (h ▸ y4)
  set G' := G.filter (λ E ↦ ¬ ({x, a, b} ⊆ E)) with z0
  have bc : G' ⊆ G := Q6 _ _
  have j4    : G.card ≤ G'.card + n ^ (t - 3) := by
    have h1 : G.card ≤ G'.card + (G.filter (λ E ↦ {x, a, b} ⊆ E)).card := by
      calc G.card ≤ (G' ∪ G.filter (λ E ↦ {x, a, b} ⊆ E)).card := by
            apply Qb
            intro E hE
            by_cases h : {x, a, b} ⊆ E
            · exact Qr _ (mem_filter.2 ⟨hE, h⟩)
            · exact Qt _ (mem_filter.2 ⟨hE, h⟩)
        _ ≤ _ := Q1 _ _
    have h2 : (G.filter (λ E ↦ {x, a, b} ⊆ E)).card ≤ n ^ (t - 3) := by
      have := card_supersets_le t ({x, a, b} : Finset (Fin n))
      rw [card_three hxa sc dn] at this
      refine QP (Qb ?_) this
      intro E hE
      rw [mem_filter] at hE ⊢
      exact ⟨mem_powersetCard.2 ⟨subset_univ _, j0 E hE.1⟩, hE.2⟩
    omega
  set Q := Yab.image (λ y ↦ (x, y)) with hQ
  have d63 : Q.card = Yab.card := card_image_of_injective _ (λ y y' h ↦ by
    simpa using h)
  have kp  : NS t G' + Q.card ≤ NS t G := by
    apply NS_add_le bc
    intro p hp
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hp
    have zx : y ∈ Y := (mem_filter.1 hy).1
    have hfy : f y = ab := (mem_filter.1 hy).2
    have fl : x ≠ y ∧ ¬ Star (CN t G x y) := by simpa [hY] using zx
    refine ⟨fl.1, fl.2, ?_⟩
    obtain ⟨-, d36, m4, e6⟩ := hf y zx
    rw [hfy] at m4 e6
    have kl := s6 (x, y) fl.1
    have n9 := rt_card_three fl.2 (n5 _) kl
    obtain ⟨c, hc⟩ : (((Rt (x, y)).erase a).erase b).Nonempty := by
      rw [← Qm, Qj (Qs.2 ⟨dn.symm, e6⟩),
        Qj m4, n9]
      norm_num
    have bt : c ≠ b := (Qs.1 hc).1
    have x9 : c ≠ a := (Qs.1 (Qw hc)).1
    have up : c ∈ Rt (x, y) := Qw (Qw hc)
    have nt : Rt (x, y) = {a, b, c} := by
      symm
      apply Ql
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with h | h | h
        · rw [h]; exact m4
        · rw [h]; exact e6
        · rw [h]; exact up
      · rw [n9, card_three dn x9.symm bt.symm]
    refine ⟨c, λ S hS ↦ ?_⟩
    have kj : S ∈ CN t G x y := CN_mono bc x y hS
    by_contra un
    obtain ⟨db, fz⟩ := mem_pair_of_rt nt (two_le_of_rt n9 (kl S kj)) un
    have du : insert x S ∈ G' := (mem_CN.1 hS).2.2.2.1
    apply (mem_filter.1 du).2
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Qn _ _
    · exact QE db
    · exact QE fz
  apply no_cheap_improvement hP n0 bc (j := Q.card) (by omega) kp
  have : U * (J + 1) ≤ U * Q.card := Qd _ (by omega)
  omega

/- ## Starification for a fixed order -/

open scoped Classical in
lemma starify {t U B q J h0 : ℕ} (ht : 4 ≤ t) (hn : 0 < n)
    (F : Finset (Finset (Fin n))) (pw : F.IsUniform t) (hF : ¬ F.HasRepeatedDisjointUnion)
    (hB : n * n * U ≤ B)
    (vk : (t - 1) ^ 3 * n ^ (t - 4) < U) (kf : q * n ^ (t - 4) ≤ U)
    (ft : 2 * (t - 3) * n ≤ q ^ 2) (hJ : n ^ (t - 3) < U * (J + 1))
    (hH : ∀ h : ℕ, h * q ^ 2 ≤ 12 * (n * n) → h ≤ h0) :
    ∃ G ⊆ F, (∀ x y : Fin n, x ≠ y → Star (CN t G x y)) ∧
      F.card ≤ G.card + B + n * (h0 * h0 * J) * (3 * n ^ (t - 3)) := by
  set S := F.powerset.filter (λ G ↦ F.card + U * NS t G ≤ G.card + B) with hS
  have hFS : F ∈ S := by
    rw [hS, mem_filter]
    refine ⟨mem_powerset_self F, ?_⟩
    have := Qd U (NS_le_sq t F)
    have : U * (n * n) = n * n * U := by ring
    omega
  obtain ⟨G, hGS, zh⟩ := Xe S card ⟨F, hFS⟩
  rw [hS, mem_filter, Xa] at hGS
  obtain ⟨f9, hP⟩ := hGS
  have n0 : ∀ G' ⊆ G, F.card + U * NS t G' ≤ G'.card + B → G.card ≤ G'.card := by
    intro G' z0 wa
    exact zh G' (by rw [hS, mem_filter, Xa]; exact ⟨z0.trans f9, wa⟩)
  have j0 : ∀ E ∈ G, E.card = t := λ E hE ↦ pw E (f9 hE)
  choose Rt n5 s6 using rt_exists (t := t) ht hn hF f9 hP n0 vk
  have b53 : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → ∀ S ∈ CN t G p.1 p.2,
      (Rt p).card < 2 * (S ∩ Rt p).card := s6
  have hHc : (Heavy Rt q).card ≤ h0 := hH _ (heavy_card Rt n5)
  have b17 : ∀ x : Fin n, (univ.filter (λ y ↦ x ≠ y ∧ ¬ Star (CN t G x y))).card ≤
      h0 * h0 * J := by
    intro x
    refine (few_nonstar Rt n5 b53 ht hn j0 hP n0 kf ft hJ x).trans ?_
    rw [QF]
    exact Qc _ (QK hHc hHc)
  set NSs := univ.offDiag.filter (λ p : Fin n × Fin n ↦ ¬ Star (CN t G p.1 p.2)) with ik
  have ko        : NSs.card ≤ n * (h0 * h0 * J) := by
    rw [QC (f := Prod.fst) (t := univ) (λ p _ ↦ mem_univ _)]
    calc ∑ x ∈ univ, (NSs.filter (λ p ↦ p.1 = x)).card
        ≤ ∑ _x ∈ (univ : Finset (Fin n)), h0 * h0 * J := by
          apply Qf
          intro x _
          refine QP ?_ (b17 x)
          apply card_le_card_of_injOn Prod.snd
          · intro p hp
            simp only [coe_filter, ik, mem_filter, mem_offDiag, mem_univ, true_and,
              Set.mem_ofPred_eq] at hp ⊢
            obtain ⟨⟨a0, k9⟩, rfl⟩ := hp
            exact ⟨a0, k9⟩
          · intro p hp p' q9 h
            simp only [coe_filter, ik, mem_filter, Set.mem_ofPred_eq] at hp q9
            exact Prod.ext (hp.2.trans q9.2.symm) h
      _ = n * (h0 * h0 * J) := by simp
  set Del := NSs.biUnion (λ p ↦ (CN t G p.1 p.2).image (insert p.1)) with nu
  have a42       : Del.card ≤ n * (h0 * h0 * J) * (3 * n ^ (t - 3)) := by
    calc Del.card ≤ ∑ p ∈ NSs, ((CN t G p.1 p.2).image (insert p.1)).card := card_biUnion_le
      _ ≤ ∑ _p ∈ NSs, 3 * n ^ (t - 3) := by
          apply Qf
          intro p hp
          simp only [ik, mem_filter, mem_offDiag, mem_univ, true_and] at hp
          refine Q3.trans ?_
          exact card_CN_le ht (rt_card_three hp.2 (n5 p) (s6 p hp.1)) (s6 p hp.1)
      _ = NSs.card * (3 * n ^ (t - 3)) := by simp
      _ ≤ _ := Qc _ ko
  refine ⟨G \ Del, ZB.trans f9, ?_, ?_⟩
  · intro x y c5
    by_cases hs : Star (CN t G x y)
    · exact star_mono (CN_mono sdiff_subset x y) hs
    · refine ⟨⟨0, hn⟩, λ S hS ↦ ?_⟩
      exfalso
      have kj : S ∈ CN t G x y := CN_mono sdiff_subset x y hS
      have h1 : insert x S ∈ G \ Del := (mem_CN.1 hS).2.2.2.1
      apply (mem_sdiff.1 h1).2
      rw [nu, mem_biUnion]
      refine ⟨(x, y), ?_, mem_image.2 ⟨S, kj, rfl⟩⟩
      simp only [ik, mem_filter, mem_offDiag, mem_univ, true_and]
      exact ⟨c5, hs⟩
  · have h1 : G.card ≤ (G \ Del).card + Del.card := by
      have := Qu G Del
      have h2 : (G ∩ Del).card ≤ Del.card := Qb inter_subset_right
      omega
    omega

/- ## The binomial lower bound -/

lemma power_le_binomial {n k : ℕ} (hn : 0 < n) (f7 : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * k.factorial * (n - 1).choose k := by
  have f8 : n ≤ 2 * (n - k) := by omega
  have s9 : (n - k) ^ k ≤ (n - 1).descFactorial k := by
    simpa only [Zn (show 1 ≤ n by omega)] using
      (n - 1).pow_sub_le_descFactorial k
  calc
    n ^ k ≤ (2 * (n - k)) ^ k := Q4 f8 k
    _ = 2 ^ k * (n - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (n - 1).descFactorial k := Qd _ s9
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

end OMA_E643LS

open OMA_E643LS in
theorem OMA.localStars : OMA.Stability.H1 := by
  intro t ht ε hε
  set C : ℕ := 2 ^ (t - 1) * (t - 1).factorial with hC
  have e33 : 0 < C := by positivity
  set L : ℕ := ⌈2 * (C : ℝ) / ε⌉₊ + 1 with hL
  have s7 : 0 < L := by omega
  have hLε : 2 * (C : ℝ) ≤ ε * L := by
    have h1 : 2 * (C : ℝ) / ε ≤ ⌈2 * (C : ℝ) / ε⌉₊ := ZM _
    have h2 : (⌈2 * (C : ℝ) / ε⌉₊ : ℝ) ≤ L := by rw [hL]; push_cast; linarith
    rw [div_le_iff₀ hε] at h1
    nlinarith
  set h0 : ℕ := 48 * L ^ 2 with hh0
  set J : ℕ := 2 * L with zf
  set K : ℕ := h0 * h0 * J with hK
  set Q0 : ℕ := (t - 1) ^ 3 + 4 * L * (t - 3) + 1 with hQ0
  set N1 : ℕ := ⌈6 * (K : ℝ) * C / ε⌉₊ with hN1
  rw [Filter.eventually_atTop]
  refine ⟨L * Q0 + 2 * (t - 1) + 2 * L + N1 + 1, λ n hn ↦ ?_⟩
  intro F pw hF d0
  have v5 : 0 < n := by omega
  set q := n / L with hq
  have e39 : Q0 ≤ q := by rw [hq, Xr s7]; nlinarith
  have hq1 : 1 ≤ q := by omega
  have tl : n ≤ 2 * L * q := by
    have h1 := Nat.div_add_mod n L
    have h2 := Nat.mod_lt n s7
    rw [← hq] at h1
    nlinarith
  have ou : 0 < n ^ (t - 4) := Xf v5 _
  set U := q * n ^ (t - 4) with hU
  set B := n * n * U with hB
  have vk : (t - 1) ^ 3 * n ^ (t - 4) < U := ZT (by omega) ou
  have ft : 2 * (t - 3) * n ≤ q ^ 2 := by
    calc 2 * (t - 3) * n ≤ 2 * (t - 3) * (2 * L * q) := Qd _ tl
      _ = (4 * L * (t - 3)) * q := by ring
      _ ≤ q * q := Qc _ (by omega)
      _ = q ^ 2 := by ring
  have hJ : n ^ (t - 3) < U * (J + 1) := by
    have he : n ^ (t - 3) = n * n ^ (t - 4) := by
      rw [← ZG]; congr 1; omega
    rw [he, hU]
    have : n < q * (J + 1) := by rw [zf]; nlinarith
    calc n * n ^ (t - 4) < q * (J + 1) * n ^ (t - 4) := ZT this ou
      _ = q * n ^ (t - 4) * (J + 1) := by ring
  have hH : ∀ h : ℕ, h * q ^ 2 ≤ 12 * (n * n) → h ≤ h0 := by
    intro h hh
    have h1 : 12 * (n * n) ≤ h0 * q ^ 2 := by
      calc 12 * (n * n) ≤ 12 * ((2 * L * q) * (2 * L * q)) :=
            Qd _ (QK tl tl)
        _ = h0 * q ^ 2 := by rw [hh0]; ring
    exact QR (hh.trans h1) (by positivity)
  obtain ⟨G, f9, dl, a6⟩ := starify (J := J) (h0 := h0) ht v5 F pw hF Xi
    vk Xi ft hJ hH
  refine ⟨G, f9, λ E hE ↦ pw E (f9 hE), λ h ↦ hF (hasRDU_mono f9 h), ?_, ?_⟩
  · 
    clear_value C L h0 J K Q0 N1 q U B
    set s := (n - 1).choose (t - 1) with hs
    have t4 : n ^ (t - 1) ≤ C * s := by
      have := power_le_binomial (k := t - 1) v5 (by omega)
      rw [hC]; linarith
    have hLB : L * B ≤ C * s := by
      refine QP ?_ t4
      have hLq : L * q ≤ n := by rw [hq]; exact Nat.mul_div_le n L
      have he : n ^ (t - 1) = n * n * n * n ^ (t - 4) := by
        rw [show t - 1 = (t - 4) + 3 by omega, Z4]; ring
      rw [he, hB, hU]
      calc L * (n * n * (q * n ^ (t - 4))) = n * n * (L * q) * n ^ (t - 4) := by ring
        _ ≤ n * n * n * n ^ (t - 4) := by gcongr
    set X := n * K * (3 * n ^ (t - 3)) with hX
    have hnX : n * X ≤ 3 * K * (C * s) := by
      refine QP ?_ (Qd (3 * K) t4)
      have he : n ^ (t - 1) = n * n * n ^ (t - 3) := by
        rw [show t - 1 = (t - 3) + 2 by omega, Z4]; ring
      rw [he, hX]; ring_nf; exact X4 _
    clear_value s X
    have a94 : 6 * (K : ℝ) * C / ε ≤ n := by
      have := ZM (6 * (K : ℝ) * C / ε)
      have h2 : (N1 : ℝ) ≤ n := (Z0 (α := ℝ)).2 (show N1 ≤ n by omega)
      rw [← hN1] at this; linarith only [this, h2]
    have hεn : 6 * (K : ℝ) * C ≤ ε * n := by
      rw [QB ε]; exact (div_le_iff₀ hε).1 a94
    have ul : (F.card : ℝ) ≤ G.card + B + X := by
      have h := (Z0 (α := ℝ)).2 (show F.card ≤ G.card + B + X by
        rw [hX, hB, hK]; exact a6)
      rwa [Nat.cast_add, Nat.cast_add] at h
    have b68 : (s : ℝ) ≤ F.card := (Z0 (α := ℝ)).2 d0
    have b62 : (L : ℝ) * B ≤ C * s := by
      have h := (Z0 (α := ℝ)).2 hLB
      rwa [Nat.cast_mul, Nat.cast_mul] at h
    have a93 : (n : ℝ) * X ≤ 3 * K * (C * s) := by
      have h := (Z0 (α := ℝ)).2 hnX
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3] at h
      exact h
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have hBR : 2 * (B : ℝ) ≤ ε * s := by
      have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 s7
      have : (L : ℝ) * (2 * B) ≤ L * (ε * s) := by
        calc (L : ℝ) * (2 * B) = 2 * (L * B) := by ring
          _ ≤ 2 * (C * s) := by linarith only [b62]
          _ = (2 * C) * s := by ring
          _ ≤ (ε * L) * s := Qh hLε hs0
          _ = L * (ε * s) := by ring
      exact Xq this hL0
    have hXR : 2 * (X : ℝ) ≤ ε * s := by
      have b05 : (0 : ℝ) < n := Nat.cast_pos.2 v5
      have : (n : ℝ) * (2 * X) ≤ n * (ε * s) := by
        calc (n : ℝ) * (2 * X) = 2 * (n * X) := by ring
          _ ≤ 2 * (3 * K * (C * s)) := by linarith only [a93]
          _ = (6 * K * C) * s := by ring
          _ ≤ (ε * n) * s := Qh hεn hs0
          _ = n * (ε * s) := by ring
      exact Xq this b05

    linarith only [ul, b68, hBR, hXR]
  · intro x y c5
    obtain ⟨v, hv⟩ := dl x y c5
    refine ⟨v, λ S hS g5 v3 q8 ip ↦ hv S ?_⟩
    rw [mem_CN]
    exact ⟨hS, g5, v3, q8, ip⟩

end

section

/-
# A graph-deletion lemma with compatibility (HMY, Lemma 6.1)

Bipartite graph `H ⊆ X × Y`, with a symmetric compatibility relation on `X`.
Given target pairs `PX` (in `X`) and `PY` (in `Y`) such that every diagonal outside the targets
is compatible, delete at most `|PX| + |PY| + |𝒯(H)|` edges so that every incompatible target
pair in `X` has no common neighbour.
-/

namespace OMA_DL

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

section Defs

variable (H : Finset (X × Y))

def NY (x : X) : Finset Y := univ.filter (λ y ↦ (x, y) ∈ H)
def NX (y : Y) : Finset X := univ.filter (λ x ↦ (x, y) ∈ H)
def cdX (x x' : X) : ℕ := (NY H x ∩ NY H x').card
def cdY (y y' : Y) : ℕ := (NX H y ∩ NX H y').card

omit [Fintype X] in
@[simp] lemma mem_NY {x : X} {y : Y} : y ∈ NY H x ↔ (x, y) ∈ H := by simp [NY]
omit [Fintype Y] in
@[simp] lemma mem_NX {x : X} {y : Y} : x ∈ NX H y ↔ (x, y) ∈ H := by simp [NX]

omit [Fintype X] in
lemma cdX_comm (x x' : X) : cdX H x x' = cdX H x' x := by simp [cdX, Zl]
omit [Fintype Y] in
lemma cdY_comm (y y' : Y) : cdY H y y' = cdY H y' y := by simp [cdY, Zl]

variable (compat : X → X → Prop)

/-- Every diagonal outside the targets is compatible. -/
def Inv (PX : Finset (Sym2 X)) (PY : Finset (Sym2 Y)) : Prop :=
  (∀ a b : X, a ≠ b → 2 ≤ cdX H a b → s(a, b) ∉ PX → compat a b) ∧
  (∀ c d : Y, c ≠ d → 2 ≤ cdY H c d → s(c, d) ∉ PY →
    ∀ a ∈ NX H c ∩ NX H d, ∀ b ∈ NX H c ∩ NX H d, a ≠ b → compat a b)

open scoped Classical in
/-- Ordered compatible chains `x₁ ↔ x₂ ↔ x₃` of diagonals with a common neighbour. -/
noncomputable def Tset : Finset (X × X × X) :=
  univ.filter (λ p : X × X × X ↦ p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
    2 ≤ cdX H p.1 p.2.1 ∧ 2 ≤ cdX H p.2.1 p.2.2 ∧ compat p.1 p.2.1 ∧ compat p.2.1 p.2.2 ∧
    (NY H p.1 ∩ NY H p.2.1 ∩ NY H p.2.2).Nonempty)

end Defs

omit [Fintype X] in
lemma NY_mono {H H' : Finset (X × Y)} (h : H' ⊆ H) (x : X) : NY H' x ⊆ NY H x := by
  intro y; simp only [mem_NY]; exact λ hy ↦ h hy
omit [Fintype Y] in
lemma NX_mono {H H' : Finset (X × Y)} (h : H' ⊆ H) (y : Y) : NX H' y ⊆ NX H y := by
  intro x; simp only [mem_NX]; exact λ hx ↦ h hx
omit [Fintype X] in
lemma cdX_mono {H H' : Finset (X × Y)} (h : H' ⊆ H) (x x' : X) : cdX H' x x' ≤ cdX H x x' :=
  Qb (QG (NY_mono h x) (NY_mono h x'))
omit [Fintype Y] in
lemma cdY_mono {H H' : Finset (X × Y)} (h : H' ⊆ H) (y y' : Y) : cdY H' y y' ≤ cdY H y y' :=
  Qb (QG (NX_mono h y) (NX_mono h y'))

open scoped Classical in
lemma Tset_mono {compat : X → X → Prop} {H H' : Finset (X × Y)} (h : H' ⊆ H) :
    Tset H' compat ⊆ Tset H compat := by
  intro p hp
  simp only [Tset, mem_filter, mem_univ, true_and] at hp ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  refine ⟨h1, h2, h3, h4.trans (cdX_mono h _ _), h5.trans (cdX_mono h _ _), h6, h7, ?_⟩
  obtain ⟨w, hw⟩ := h8
  exact ⟨w, QG (QG (NY_mono h _) (NY_mono h _))
    (NY_mono h _) hw⟩

/-- Two distinct elements in a set of size at least two: one avoids a given point. -/
lemma exists_ne_of_two_le {α : Type*} [DecidableEq α] {s : Finset α} (hs : 2 ≤ s.card) (a : α) :
    ∃ b ∈ s, b ≠ a := by
  by_contra h
  push Not at h
  have : s ⊆ {a} := λ b hb ↦ mem_singleton.2 (h b hb)
  have := Qb this
  simp at this
  omega

lemma two_le_card_of_ne {α : Type*} [DecidableEq α] {s : Finset α} {a b : α} (ha : a ∈ s)
    (hb : b ∈ s) (a8 : a ≠ b) : 2 ≤ s.card := by
  have : ({a, b} : Finset α) ⊆ s := by
    intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have h2 := Qb this
  rw [QM a8] at h2
  exact h2

/- ## One deletion step -/

section Step

variable {compat : X → X → Prop} (b0 : ∀ a b, compat a b → compat b a)
  {H : Finset (X × Y)} {PX : Finset (Sym2 X)} {PY : Finset (Sym2 Y)}
  (g8 : Inv H compat PX PY)
  {x x' : X} {y : Y} (d6 : x ≠ x') (hP : s(x, x') ∈ PX) (c5 : (x, y) ∈ H)
  (gl : (x', y) ∈ H)

open scoped Classical

/-- The sets of Case 3. -/
noncomputable def sU (PX : Finset (Sym2 X)) (H : Finset (X × Y)) (x : X) (y : Y) : Finset X :=
  univ.filter (λ u ↦ u ≠ x ∧ s(x, u) ∈ PX ∧ (u, y) ∈ H)
noncomputable def sU' (PX : Finset (Sym2 X)) (H : Finset (X × Y)) (x : X) (y : Y) : Finset X :=
  univ.filter (λ u ↦ u ≠ x ∧ s(x, u) ∉ PX ∧ 2 ≤ cdX H x u ∧ (u, y) ∈ H)
noncomputable def sV (PY : Finset (Sym2 Y)) (H : Finset (X × Y)) (x : X) (y : Y) : Finset Y :=
  univ.filter (λ v ↦ v ≠ y ∧ s(y, v) ∈ PY ∧ (x, v) ∈ H)
noncomputable def sV' (PY : Finset (Sym2 Y)) (H : Finset (X × Y)) (x : X) (y : Y) : Finset Y :=
  univ.filter (λ v ↦ v ≠ y ∧ s(y, v) ∉ PY ∧ 2 ≤ cdY H y v ∧ (x, v) ∈ H)
noncomputable def sU'' (compat : X → X → Prop) (PX : Finset (Sym2 X)) (H : Finset (X × Y))
    (x : X) (y : Y) : Finset X :=
  (sU' PX H x y).filter (λ u ↦ ∃ u₂ ∈ sU' PX H x y, u₂ ≠ u ∧ ¬ compat u u₂)
noncomputable def sT (compat : X → X → Prop) (PX : Finset (Sym2 X)) (H : Finset (X × Y))
    (x : X) (y : Y) : Finset (X × X × X) :=
  ((sU' PX H x y ×ˢ sU' PX H x y).filter (λ p ↦ p.1 ≠ p.2 ∧ ¬ compat p.1 p.2)).image
    (λ p ↦ (p.1, x, p.2))
noncomputable def sR (compat : X → X → Prop) (PX : Finset (Sym2 X)) (PY : Finset (Sym2 Y))
    (H : Finset (X × Y)) (x : X) (y : Y) : Finset (X × Y) :=
  (sV PY H x y).image (λ v ↦ (x, v)) ∪
    (sU PX H x y ∪ sU'' compat PX H x y).image (λ u ↦ (u, y))
noncomputable def sPX (PX : Finset (Sym2 X)) (H : Finset (X × Y)) (x : X) (y : Y) :
    Finset (Sym2 X) :=
  PX \ (sU PX H x y).image (λ u ↦ s(x, u))
noncomputable def sPY (PY : Finset (Sym2 Y)) (H : Finset (X × Y)) (x : X) (y : Y) :
    Finset (Sym2 Y) :=
  PY \ (sV PY H x y).image (λ v ↦ s(y, v))

lemma mem_sR {a : X} {b : Y} :
    (a, b) ∈ sR compat PX PY H x y ↔ (a = x ∧ b ∈ sV PY H x y) ∨
      (b = y ∧ (a ∈ sU PX H x y ∨ a ∈ sU'' compat PX H x y)) := by
  simp only [sR, mem_union, mem_image, Prod.mk.injEq]
  constructor
  · rintro (⟨v, hv, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hv⟩
    · exact Or.inr ⟨rfl, hu⟩
  · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
    · exact Or.inl ⟨b, hb, rfl, rfl⟩
    · exact Or.inr ⟨a, ha, rfl, rfl⟩

lemma mem_sR_diff {a : X} {b : Y} :
    (a, b) ∈ H \ sR compat PX PY H x y ↔ (a, b) ∈ H ∧ ¬ (a = x ∧ b ∈ sV PY H x y) ∧
      ¬ (b = y ∧ a ∈ sU PX H x y ∪ sU'' compat PX H x y) := by
  rw [mem_sdiff, mem_sR, mem_union]
  tauto


/-- Common neighbours of `x` and a vertex `u` adjacent to `y`: `y` itself, or in `V ∪ V'`. -/
lemma cn_x {u : X} (hux : u ≠ x) (huy : (u, y) ∈ H) (c5 : (x, y) ∈ H) {w : Y}
    (t7 : (x, w) ∈ H) (bh : (u, w) ∈ H) (cv : w ≠ y) :
    w ∈ sV PY H x y ∨ w ∈ sV' PY H x y := by
  have h2 : 2 ≤ cdY H y w :=
    two_le_card_of_ne (a := x) (b := u) (by simp [c5, t7]) (by simp [huy, bh]) hux.symm
  by_cases hp : s(y, w) ∈ PY
  · left; simp [sV, cv, hp, t7]
  · right; simp [sV', cv, hp, h2, t7]


lemma cn_y {v : Y} (hvy : v ≠ y) (ct : (x, v) ∈ H) (c5 : (x, y) ∈ H) {z : X}
    (io : (z, y) ∈ H) (ob : (z, v) ∈ H) (oa : z ≠ x) :
    z ∈ sU PX H x y ∨ z ∈ sU' PX H x y := by
  have h2 : 2 ≤ cdX H x z :=
    two_le_card_of_ne (a := y) (b := v) (by simp [c5, io]) (by simp [ct, ob]) hvy.symm
  by_cases hp : s(x, z) ∈ PX
  · left; simp [sU, oa, hp, io]
  · right; simp [sU', oa, hp, h2, io]

include g8 in
/-- The key compatibility fact: common neighbours of `y` and `w ∈ V'` are compatible. -/
lemma kc {w : Y} (hw : w ∈ sV' PY H x y) {a b : X} (hay : (a, y) ∈ H) (haw : (a, w) ∈ H)
    (hby : (b, y) ∈ H) (hbw : (b, w) ∈ H) (a8 : a ≠ b) : compat a b := by
  simp only [sV', mem_filter, mem_univ, true_and] at hw
  exact g8.2 y w hw.1.symm hw.2.2.1 hw.2.1 a (by simp [hay, haw]) b (by simp [hby, hbw]) a8

include g8 in
/-- No common neighbour of `x` and `u ∈ U` survives except through compatibility. -/
lemma step_cd_zero {u : X} (hu : u ∈ sU PX H x y) (c5 : (x, y) ∈ H) (b6 : ¬ compat x u) :
    cdX (H \ sR compat PX PY H x y) x u = 0 := by
  rw [cdX, card_eq_zero, eq_empty_iff_forall_notMem]
  intro w hw
  simp only [mem_inter, mem_NY, mem_sR_diff] at hw
  obtain ⟨⟨t7, hxV, -⟩, ⟨bh, -, huU⟩⟩ := hw
  have d9 := hu
  simp only [sU, mem_filter, mem_univ, true_and] at d9
  have cv : w ≠ y := λ h ↦ huU ⟨h, Qt _ hu⟩
  rcases cn_x (PY := PY) d9.1 d9.2.2 c5 t7 bh cv with hV | ke
  · exact hxV (by simp [hV])
  · exact b6 (kc g8 ke c5 t7 d9.2.2 bh d9.1.symm)

include g8 b0 in
lemma step_inv (c5 : (x, y) ∈ H) :
    Inv (H \ sR compat PX PY H x y) compat (sPX PX H x y) (sPY PY H x y) := by
  constructor
  · intro a b a8 h2 e5
    by_cases kn : s(a, b) ∈ PX
    · 
      have : s(a, b) ∈ (sU PX H x y).image (λ u ↦ s(x, u)) := by
        by_contra h; exact e5 (mem_sdiff.2 ⟨kn, h⟩)
      obtain ⟨u, hu, ix⟩ := mem_image.1 this
      have d9 := hu
      simp only [sU, mem_filter, mem_univ, true_and] at d9
      have key : compat x u := by
        have s8 : 2 ≤ cdX (H \ sR compat PX PY H x y) x u := by
          rcases Sym2.eq_iff.1 ix with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2
          · rwa [cdX_comm]
        obtain ⟨w, hw, cv⟩ := exists_ne_of_two_le s8 y
        simp only [mem_inter, mem_NY, mem_sR_diff] at hw
        obtain ⟨⟨t7, hxV, -⟩, ⟨bh, -, -⟩⟩ := hw
        rcases cn_x (PY := PY) d9.1 d9.2.2 c5 t7 bh cv with hV | ke
        · exact absurd (by simp [hV]) hxV
        · exact kc g8 ke c5 t7 d9.2.2 bh d9.1.symm
      rcases Sym2.eq_iff.1 ix with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key
      · exact b0 _ _ key
    · exact g8.1 a b a8 (h2.trans (cdX_mono sdiff_subset _ _)) kn
  · intro c d v7 h2 e5 a ha b hb a8
    by_cases gb : s(c, d) ∈ PY
    · have : s(c, d) ∈ (sV PY H x y).image (λ v ↦ s(y, v)) := by
        by_contra h; exact e5 (mem_sdiff.2 ⟨gb, h⟩)
      obtain ⟨v, hv, hve⟩ := mem_image.1 this
      have j8 := hv
      simp only [sV, mem_filter, mem_univ, true_and] at j8
      
      have ej : ∀ z ∈ NX (H \ sR compat PX PY H x y) c ∩ NX (H \ sR compat PX PY H x y) d,
          z ∈ sU' PX H x y ∧ z ∉ sU'' compat PX H x y := by
        intro z hz
        have t6 : (z, y) ∈ H \ sR compat PX PY H x y ∧ (z, v) ∈ H \ sR compat PX PY H x y := by
          simp only [mem_inter, mem_NX] at hz
          rcases Sym2.eq_iff.1 hve with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz
          · exact ⟨hz.2, hz.1⟩
        rw [mem_sR_diff, mem_sR_diff] at t6
        obtain ⟨⟨io, -, hzU⟩, ⟨ob, hzV, -⟩⟩ := t6
        have oa : z ≠ x := λ h ↦ hzV ⟨h, hv⟩
        have ro : z ∉ sU PX H x y ∪ sU'' compat PX H x y := λ h ↦ hzU ⟨rfl, h⟩
        rcases cn_y (PX := PX) j8.1 j8.2.2 c5 io ob oa with h | h
        · exact absurd (Qt _ h) ro
        · exact ⟨h, λ h' ↦ ro (Qr _ h')⟩
      obtain ⟨b37, ys⟩ := ej a ha
      obtain ⟨b32, -⟩ := ej b hb
      by_contra b6
      exact ys (mem_filter.2 ⟨b37, b, b32, a8.symm, b6⟩)
    · have a7 : NX (H \ sR compat PX PY H x y) c ∩ NX (H \ sR compat PX PY H x y) d ⊆
          NX H c ∩ NX H d := QG (NX_mono sdiff_subset _) (NX_mono sdiff_subset _)
      exact g8.2 c d v7 (h2.trans (cdY_mono sdiff_subset _ _)) gb a (a7 ha) b (a7 hb) a8

include g8 b0 in
lemma step_T (c5 : (x, y) ∈ H) :
    (sT compat PX H x y).card + (Tset (H \ sR compat PX PY H x y) compat).card ≤
      (Tset H compat).card := by
  rw [← Q2]
  · apply Qb
    apply Zw _ (Tset_mono sdiff_subset)
    intro p hp
    obtain ⟨⟨u₁, u₂⟩, hq, rfl⟩ := mem_image.1 hp
    simp only [mem_filter, mem_product] at hq
    obtain ⟨⟨h1, h2⟩, a0, b6⟩ := hq
    simp only [sU', mem_filter, mem_univ, true_and] at h1 h2
    simp only [Tset, mem_filter, mem_univ, true_and]
    refine ⟨h1.1, h2.1.symm, a0, by rw [cdX_comm]; exact h1.2.2.1, h2.2.2.1,
      b0 _ _ (g8.1 x u₁ h1.1.symm h1.2.2.1 h1.2.1), g8.1 x u₂ h2.1.symm h2.2.2.1 h2.2.1,
      ⟨y, by simp [h1.2.2.2, c5, h2.2.2.2]⟩⟩
  · rw [Qe]
    intro p hp hpT
    obtain ⟨⟨u₁, u₂⟩, hq, rfl⟩ := mem_image.1 hp
    simp only [mem_filter, mem_product] at hq
    obtain ⟨⟨h1, h2⟩, a0, b6⟩ := hq
    have xj : u₁ ∈ sU'' compat PX H x y := mem_filter.2 ⟨h1, u₂, h2, a0.symm, b6⟩
    simp only [sU', mem_filter, mem_univ, true_and] at h1 h2
    simp only [Tset, mem_filter, mem_univ, true_and] at hpT
    obtain ⟨w, hw⟩ := hpT.2.2.2.2.2.2.2
    simp only [mem_inter, mem_NY, mem_sR_diff] at hw
    obtain ⟨⟨⟨sr, -, a69⟩, ⟨t7, hxV, -⟩⟩, ⟨hu₂w, -, -⟩⟩ := hw
    have cv : w ≠ y := λ h ↦ a69 ⟨h, Qr _ xj⟩
    rcases cn_x (PY := PY) h1.1 h1.2.2.2 c5 t7 sr cv with hV | ke
    · exact hxV (by simp [hV])
    · exact b6 (kc g8 ke h1.2.2.2 sr h2.2.2.2 hu₂w a0)

lemma step_cost :
    (sR compat PX PY H x y).card + (sPX PX H x y).card + (sPY PY H x y).card ≤
      PX.card + PY.card + (sT compat PX H x y).card := by
  have hR : (sR compat PX PY H x y).card ≤ (sV PY H x y).card + (sU PX H x y).card +
      (sU'' compat PX H x y).card := by
    calc _ ≤ ((sV PY H x y).image (λ v ↦ (x, v))).card +
          ((sU PX H x y ∪ sU'' compat PX H x y).image (λ u ↦ (u, y))).card :=
          Q1 _ _
      _ ≤ (sV PY H x y).card + (sU PX H x y ∪ sU'' compat PX H x y).card :=
          Ze Q3 Q3
      _ ≤ _ := by
          have := Q1 (sU PX H x y) (sU'' compat PX H x y); omega
  have e41  : (sU'' compat PX H x y).card ≤ (sT compat PX H x y).card := by
    calc _ ≤ ((sT compat PX H x y).image (λ p ↦ p.1)).card := by
          apply Qb
          intro u hu
          obtain ⟨d9, u₂, hu₂, a0, b6⟩ := mem_filter.1 hu
          exact mem_image.2 ⟨(u, x, u₂), mem_image.2 ⟨(u, u₂), by
            simp only [mem_filter, mem_product]; exact ⟨⟨d9, hu₂⟩, a0.symm, b6⟩, rfl⟩, rfl⟩
      _ ≤ _ := Q3
  have hPX : (sPX PX H x y).card + (sU PX H x y).card = PX.card := by
    have a7 : (sU PX H x y).image (λ u ↦ s(x, u)) ⊆ PX := by
      intro p hp
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
      exact (mem_filter.1 hu).2.2.1
    have f5 : ((sU PX H x y).image (λ u ↦ s(x, u))).card = (sU PX H x y).card :=
      card_image_of_injective _ (λ u u' h ↦ by
        simpa using (QJ.1 h))
    rw [sPX, Qq a7, f5]
    have := Qb a7
    omega
  have hPY : (sPY PY H x y).card + (sV PY H x y).card = PY.card := by
    have a7 : (sV PY H x y).image (λ v ↦ s(y, v)) ⊆ PY := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      exact (mem_filter.1 hv).2.2.1
    have f5 : ((sV PY H x y).image (λ v ↦ s(y, v))).card = (sV PY H x y).card :=
      card_image_of_injective _ (λ v v' h ↦ by
        simpa using (QJ.1 h))
    rw [sPY, Qq a7, f5]
    have := Qb a7
    omega
  omega

lemma step_sR_sub (_hxy : (x, y) ∈ H) : sR compat PX PY H x y ⊆ H := by
  intro e he
  simp only [sR, mem_union, mem_image] at he
  rcases he with ⟨v, hv, rfl⟩ | ⟨u, hu, rfl⟩
  · exact (mem_filter.1 hv).2.2.2
  · rcases hu with hu | hu
    · exact (mem_filter.1 hu).2.2.2
    · exact (mem_filter.1 (mem_filter.1 hu).1).2.2.2.2

omit [Fintype Y] in
lemma step_lt (d6 : x ≠ x') (hP : s(x, x') ∈ PX) (gl : (x', y) ∈ H) :
    (sPX PX H x y).card < PX.card := by
  apply card_lt_card
  refine ⟨sdiff_subset, λ h ↦ ?_⟩
  have v4 : x' ∈ sU PX H x y := by simp [sU, d6.symm, hP, gl]
  have := h hP
  simp only [sPX, mem_sdiff, mem_image] at this
  exact this.2 ⟨x', v4, rfl⟩

omit [Fintype Y] in
lemma step_removed {a b : X} (ha : s(a, b) ∈ PX) (hb : s(a, b) ∉ sPX PX H x y) :
    ∃ u ∈ sU PX H x y, s(a, b) = s(x, u) := by
  simp only [sPX, mem_sdiff, mem_image, not_and, not_not] at hb
  obtain ⟨u, hu, he⟩ := hb ha
  exact ⟨u, hu, he.symm⟩

end Step

/- ## The lemma -/

open scoped Classical in
theorem graph_deletion {compat : X → X → Prop} (b0 : ∀ a b, compat a b → compat b a) :
    ∀ (k : ℕ) (H : Finset (X × Y)) (PX : Finset (Sym2 X)) (PY : Finset (Sym2 Y)),
      PX.card ≤ k → Inv H compat PX PY →
      ∃ R ⊆ H, R.card ≤ PX.card + PY.card + (Tset H compat).card ∧
        ∀ a b : X, s(a, b) ∈ PX → a ≠ b → ¬ compat a b → cdX (H \ R) a b = 0 := by
  intro k
  induction k with
  | zero =>
    intro H PX PY hk _
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro a b a8
    rw [card_eq_zero.1 (Nat.le_zero.1 hk)] at a8
    simp at a8
  | succ k ih =>
    intro H PX PY hk g8
    by_cases g9 : ∃ x x' : X, s(x, x') ∈ PX ∧ x ≠ x' ∧ ¬ compat x x'
    swap
    · push Not at g9
      refine ⟨∅, empty_subset _, by simp, ?_⟩
      intro a b a8 a0 b6
      exact absurd (g9 a b a8 a0) b6
    obtain ⟨x, x', hP, d6, b6⟩ := g9
    by_cases v7 : cdX H x x' = 0
    · 
      set PX' := PX.erase s(x, x')
      have i6 : PX'.card < PX.card := card_erase_lt_of_mem hP
      have zg : Inv H compat PX' PY := by
        refine ⟨λ a b a8 h2 e5 ↦ ?_, g8.2⟩
        by_cases he : s(a, b) = s(x, x')
        · exfalso
          rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · rw [cdX_comm] at h2; omega
        · exact g8.1 a b a8 h2 (λ h ↦ e5 (Qs.2 ⟨he, h⟩))
      obtain ⟨R, vx, km, hR⟩ := ih H PX' PY (by omega) zg
      refine ⟨R, vx, by omega, ?_⟩
      intro a b a8 a0 p9
      by_cases he : s(a, b) = s(x, x')
      · have h0 : cdX H a b = 0 := by
          rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact v7
          · rw [cdX_comm]; exact v7
        exact Xk (h0 ▸ cdX_mono sdiff_subset a b)
      · exact hR a b (Qs.2 ⟨he, a8⟩) a0 p9
    · 
      obtain ⟨y, hy⟩ := Qm.1 (Nat.pos_of_ne_zero v7)
      simp only [mem_inter, mem_NY] at hy
      obtain ⟨c5, gl⟩ := hy
      set Hs := H \ sR compat PX PY H x y
      have i6 := step_lt (H := H) (y := y) d6 hP gl
      obtain ⟨R, vx, km, hR⟩ := ih Hs (sPX PX H x y) (sPY PY H x y) (by omega)
        (step_inv b0 g8 c5)
      refine ⟨sR compat PX PY H x y ∪ R, Zw (step_sR_sub c5)
        (vx.trans sdiff_subset), ?_, ?_⟩
      · have h1 : (sR compat PX PY H x y).card + (sPX PX H x y).card + (sPY PY H x y).card ≤
            PX.card + PY.card + (sT compat PX H x y).card := step_cost
        have h2 : (sT compat PX H x y).card + (Tset Hs compat).card ≤ (Tset H compat).card :=
          step_T b0 g8 c5
        have h3 := Q1 (sR compat PX PY H x y) R
        omega
      · intro a b a8 a0 p9
        have a7 : H \ (sR compat PX PY H x y ∪ R) = Hs \ R := by
          rw [sdiff_union_distrib]; ext e; simp [Hs]; tauto
        rw [a7]
        by_cases ej : s(a, b) ∈ sPX PX H x y
        · exact hR a b ej a0 p9
        · obtain ⟨u, hu, he⟩ := step_removed a8 ej
          have yd : ¬ compat x u := by
            rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact p9
            · exact λ h ↦ p9 (b0 _ _ h)
          have h0 := step_cd_zero g8 hu c5 yd
          have ma : cdX Hs a b = 0 := by
            rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h0
            · rw [cdX_comm]; exact h0
          exact Xk (ma ▸ cdX_mono sdiff_subset a b)

end OMA_DL

/-
# The deletion lemma for bipartite 3-graphs: definitions and the Y-link pass (HMY §6.3)

`F ⊆ X × Sym2 (Fin m)`: an edge `(x, s(y, y'))` is the triple `x y y'`.
-/

namespace OMA_DL

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {m : ℕ}

section Defs

variable (F : Finset (X × Sym2 (Fin m)))

/-- Neighbourhood of a `Y`-pair. -/
def Nb (e : Sym2 (Fin m)) : Finset X := univ.filter (λ x ↦ (x, e) ∈ F)
/-- Common neighbourhood of two `X`-vertices: a graph on `Y`. -/
def CNX (x x' : X) : Finset (Sym2 (Fin m)) := univ.filter (λ e ↦ (x, e) ∈ F ∧ (x', e) ∈ F)
/-- The link of `y ∈ Y`: a bipartite graph between `X` and `Y`. -/
def Lk (y : Fin m) : Finset (X × Fin m) := univ.filter (λ p ↦ (p.1, s(y, p.2)) ∈ F)

@[simp] lemma mem_Nb {e : Sym2 (Fin m)} {x : X} : x ∈ Nb F e ↔ (x, e) ∈ F := by simp [Nb]
omit [Fintype X] in
@[simp] lemma mem_CNX {x x' : X} {e : Sym2 (Fin m)} :
    e ∈ CNX F x x' ↔ (x, e) ∈ F ∧ (x', e) ∈ F := by simp [CNX]
@[simp] lemma mem_Lk {y : Fin m} {p : X × Fin m} : p ∈ Lk F y ↔ (p.1, s(y, p.2)) ∈ F := by
  simp [Lk]

omit [Fintype X] in
lemma CNX_comm (x x' : X) : CNX F x x' = CNX F x' x := by ext e; simp [and_comm]

/-- A star of `Y`-pairs: some vertex lies in every edge. -/
def IsStarE (S : Finset (Sym2 (Fin m))) : Prop := ∃ c, ∀ e ∈ S, c ∈ e

/-- The triangle `abc` as a set of three `Y`-pairs. -/
def tri (a b c : Fin m) : Finset (Sym2 (Fin m)) := {s(a, b), s(b, c), s(a, c)}

def IsTri (S : Finset (Sym2 (Fin m))) : Prop := ∃ a b c : Fin m, a < b ∧ b < c ∧ S = tri a b c

end Defs

omit [Fintype X] in
lemma CNX_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (x x' : X) :
    CNX F' x x' ⊆ CNX F x x' := by
  intro e; simp only [mem_CNX]; exact λ ⟨h1, h2⟩ ↦ ⟨h h1, h h2⟩
lemma Nb_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (e : Sym2 (Fin m)) :
    Nb F' e ⊆ Nb F e := by
  intro x; simp only [mem_Nb]; exact λ h1 ↦ h h1
lemma Lk_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (y : Fin m) :
    Lk F' y ⊆ Lk F y := by
  intro p; simp only [mem_Lk]; exact λ h1 ↦ h h1

/- ## Triangles -/

lemma mem_tri {a b c : Fin m} {e : Sym2 (Fin m)} :
    e ∈ tri a b c ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(a, c) := by simp [tri]

lemma verts_of_tri {a b c a' b' c' : Fin m} (h1 : a < b) (h2 : b < c) (w6 : a' < b')
    (s8 : b' < c') (h : tri a b c = tri a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have a8 : s(a, b) ∈ tri a' b' c' := h ▸ (by simp [tri])
  have g7 : s(b, c) ∈ tri a' b' c' := h ▸ (by simp [tri])
  have i0 : s(a, c) ∈ tri a' b' c' := h ▸ (by simp [tri])
  simp only [mem_tri, Sym2.eq_iff] at a8 g7 i0
  omega

lemma not_star_tri {a b c : Fin m} (h1 : a < b) (h2 : b < c) : ¬ IsStarE (tri a b c) := by
  rintro ⟨z, hz⟩
  have a8 := hz _ (show s(a, b) ∈ tri a b c by simp [tri])
  have g7 := hz _ (show s(b, c) ∈ tri a b c by simp [tri])
  have i0 := hz _ (show s(a, c) ∈ tri a b c by simp [tri])
  simp only [QT] at a8 g7 i0
  omega

/-- Two distinct pairs through `y` determine the centre of a star. -/
lemma star_center_eq {S : Finset (Sym2 (Fin m))} {y y₁ y₂ c : Fin m} (h1 : s(y, y₁) ∈ S)
    (h2 : s(y, y₂) ∈ S) (a0 : y₁ ≠ y₂) (hc : ∀ e ∈ S, c ∈ e) : c = y := by
  have := hc _ h1
  have := hc _ h2
  simp only [QT] at *
  omega

/- ## The assignment of `X`-pairs to links -/

open scoped Classical in
/-- The link assigned to a common neighbourhood: the least vertex of a triangle, or a centre. -/
noncomputable def gS (S : Finset (Sym2 (Fin m))) (h0 : Fin m) : Fin m :=
  if h : IsTri S then h.choose else if h' : IsStarE S then h'.choose else h0

lemma gS_tri {S : Finset (Sym2 (Fin m))} {a b c : Fin m} (h1 : a < b) (h2 : b < c)
    (hS : S = tri a b c) (h0 : Fin m) : gS S h0 = a := by
  classical
  have ht : IsTri S := ⟨a, b, c, h1, h2, hS⟩
  rw [gS, QX ht]
  obtain ⟨b', c', w6, s8, hS'⟩ := ht.choose_spec
  exact (verts_of_tri w6 s8 h1 h2 (hS'.symm.trans hS)).1

lemma gS_star {S : Finset (Sym2 (Fin m))} (hs : IsStarE S) (ht : ¬ IsTri S) (h0 : Fin m) :
    ∀ e ∈ S, gS S h0 ∈ e := by
  classical
  rw [gS, dif_neg ht, QX hs]
  exact hs.choose_spec

/- ## The Y-link pass -/

section Pass

variable (compat : X → X → Prop)

/-- `Y`-diagonals: two common neighbours in some link. -/
def YDiag (F : Finset (X × Sym2 (Fin m))) (u v : Fin m) : Prop :=
  ∃ y, 2 ≤ (Nb F s(u, y) ∩ Nb F s(v, y)).card

def CompatSet (A : Finset X) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → compat a b

/-- Goodness (3) for a `Y`-pair `q` with witness `w`. -/
def G3 (F : Finset (X × Sym2 (Fin m))) (q : Sym2 (Fin m)) (w : Fin m) : Prop :=
  ∀ u v y : Fin m, q = s(u, v) → y ≠ u → y ≠ v → y ≠ w →
    CompatSet compat (Nb F s(u, y) ∩ Nb F s(v, y))

open scoped Classical in
noncomputable def wY (F : Finset (X × Sym2 (Fin m))) (q : Sym2 (Fin m)) (h0 : Fin m) : Fin m :=
  if h : ∃ w, G3 compat F q w then h.choose else h0

open scoped Classical in
/-- `X`-targets of the link `k`. -/
noncomputable def TX (F : Finset (X × Sym2 (Fin m))) (E0 : Finset (Sym2 X)) (h0 k : Fin m) :
    Finset (Sym2 X) :=
  ((univ : Finset X).offDiag.filter (λ p ↦ ¬ compat p.1 p.2 ∧ (CNX F p.1 p.2).Nonempty ∧
    s(p.1, p.2) ∉ E0 ∧ gS (CNX F p.1 p.2) h0 = k)).image (λ p ↦ s(p.1, p.2))

open scoped Classical in
/-- `Y`-targets of the link `k`. -/
noncomputable def TY (F : Finset (X × Sym2 (Fin m))) (h0 k : Fin m) : Finset (Sym2 (Fin m)) :=
  ((univ : Finset (Fin m)).offDiag.filter (λ p ↦ YDiag F p.1 p.2 ∧
    wY compat F s(p.1, p.2) h0 = k)).image (λ p ↦ s(p.1, p.2))

variable {compat}

lemma mem_TX (b0 : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    {E0 : Finset (Sym2 X)} {h0 k : Fin m} {a b : X} :
    s(a, b) ∈ TX compat F E0 h0 k ↔ a ≠ b ∧ ¬ compat a b ∧ (CNX F a b).Nonempty ∧
      s(a, b) ∉ E0 ∧ gS (CNX F a b) h0 = k := by
  classical
  constructor
  · intro h
    obtain ⟨⟨p1, p2⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hp
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    · refine ⟨hp.1.symm, λ h ↦ hp.2.1 (b0 _ _ h), ?_, ?_, ?_⟩
      · rw [CNX_comm]; exact hp.2.2.1
      · rw [Sym2.eq_swap]; exact hp.2.2.2.1
      · rw [CNX_comm]; exact hp.2.2.2.2
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact mem_image.2 ⟨(a, b), by simp [h1, h2, h3, h4, h5], rfl⟩

lemma mem_TY {F : Finset (X × Sym2 (Fin m))} {h0 k : Fin m} {c d : Fin m} :
    s(c, d) ∈ TY compat F h0 k ↔ c ≠ d ∧ (YDiag F c d ∨ YDiag F d c) ∧
      wY compat F s(c, d) h0 = k := by
  classical
  constructor
  · intro h
    obtain ⟨⟨p1, p2⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hp
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hp.1, Or.inl hp.2.1, hp.2.2⟩
    · exact ⟨hp.1.symm, Or.inr hp.2.1, by rw [Sym2.eq_swap]; exact hp.2.2⟩
  · rintro ⟨h1, h2 | h2, h3⟩
    · exact mem_image.2 ⟨(c, d), by simp [h1, h2, h3], rfl⟩
    · exact mem_image.2 ⟨(d, c), by simp [h1.symm, h2, Sym2.eq_swap, h3], Sym2.eq_swap⟩

lemma two_le_cdX_Lk {F : Finset (X × Sym2 (Fin m))} {y : Fin m} {a b : X}
    (h : 2 ≤ cdX (Lk F y) a b) : ∃ y₁ y₂, y₁ ≠ y₂ ∧ s(y, y₁) ∈ CNX F a b ∧ s(y, y₂) ∈ CNX F a b := by
  rw [cdX] at h
  obtain ⟨y₁, h1, y₂, h2, a0⟩ :=
    Zj.1 (show 1 < (NY (Lk F y) a ∩ NY (Lk F y) b).card by omega)
  simp only [mem_inter, mem_NY, mem_Lk] at h1 h2
  exact ⟨y₁, y₂, a0, by simp [h1.1, h1.2], by simp [h2.1, h2.2]⟩

lemma Lk_sdiff_image {F : Finset (X × Sym2 (Fin m))} {y : Fin m} {R : Finset (X × Fin m)} :
    Lk (F \ R.image (λ p ↦ (p.1, s(y, p.2)))) y = Lk F y \ R := by
  ext ⟨x, y'⟩
  simp only [mem_Lk, mem_sdiff, mem_image, Prod.mk.injEq, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, λ h ↦ h2 (x, y') h rfl rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, λ q hq hx hy ↦ ?_⟩
    have : q.2 = y' := QJ.1 hy
    exact h2 (by rw [← hx, ← this]; exact hq)

/-- The pass over the first `k` links. -/
theorem pass (b0 : ∀ a b, compat a b → compat b a) (F0 : Finset (X × Sym2 (Fin m)))
    (E0 : Finset (Sym2 X)) (h0 : Fin m) (j9 : ∀ p ∈ F0, ¬ p.2.IsDiag)
    (b7 : ∀ x x', x ≠ x' → ¬ compat x x' → IsStarE (CNX F0 x x') ∨ IsTri (CNX F0 x x'))
    (el : ∀ u v, u ≠ v → YDiag F0 u v → ∃ w, G3 compat F0 s(u, v) w)
    (wo : ∀ x x', s(x, x') ∈ E0 → (CNX F0 x x').card ≤ 1) :
    ∀ k ≤ m, ∃ Fk ⊆ F0, F0.card ≤ Fk.card + ∑ j ∈ (univ : Finset (Fin m)).filter (·.val < k),
        ((TX compat F0 E0 h0 j).card + (TY compat F0 h0 j).card + (Tset (Lk F0 j) compat).card) ∧
      ∀ x x', x ≠ x' → ¬ compat x x' → (CNX F0 x x').Nonempty → s(x, x') ∉ E0 →
        (gS (CNX F0 x x') h0).val < k → ∀ e ∈ CNX Fk x x', gS (CNX F0 x x') h0 ∉ e := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨F0, subset_refl _, by simp, λ x x' _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨Fk, df, j4, hI2⟩ := ih (by omega)
    set yk : Fin m := ⟨k, by omega⟩ with rv
    set L := Lk Fk yk with hL
    have zd : L ⊆ Lk F0 yk := Lk_mono df yk

    have g8   : Inv L compat (TX compat F0 E0 h0 yk) (TY compat F0 h0 yk) := by
      constructor
      · intro a b a8 h2 e5
        by_contra b6
        obtain ⟨y₁, y₂, a0, h1, s8⟩ := two_le_cdX_Lk h2
        have w6 := CNX_mono df a b h1
        have ny := CNX_mono df a b s8
        have tm : (CNX F0 a b).Nonempty := ⟨_, w6⟩
        have hE : s(a, b) ∉ E0 := by
          intro hE
          have := wo a b hE
          have dh : s(yk, y₁) ≠ s(yk, y₂) := λ h ↦ a0 (QJ.1 h)
          have : 2 ≤ (CNX F0 a b).card := two_le_card_of_ne w6 ny dh
          omega
        have hg : gS (CNX F0 a b) h0 ≠ yk := λ hg ↦
          e5 ((mem_TX b0).2 ⟨a8, b6, tm, hE, hg⟩)
        by_cases mg : IsTri (CNX F0 a b)
        · obtain ⟨a', b', c', m4, e6, hS⟩ := mg
          have jp := gS_tri m4 e6 hS h0
          rw [jp] at hg
          have i6 : a' < yk := by
            have m1 := hS ▸ w6
            simp only [mem_tri, Sym2.eq_iff] at m1
            rcases Zy hg with h | h
            · exact h
            · exfalso; omega
          have hI := hI2 a b a8 b6 tm hE (by rw [jp]; exact i6)
          rw [jp] at hI
          have n1 := hI _ h1
          have n2 := hI _ s8
          have m1 := hS ▸ w6
          have m2 := hS ▸ ny
          simp only [mem_tri, Sym2.eq_iff, QT] at m1 m2 n1 n2
          omega
        · rcases b7 a b a8 b6 with hs | ht
          · have := star_center_eq w6 ny a0 (gS_star hs mg h0)
            exact hg this
          · exact mg ht
      · intro c d v7 h2 e5 a ha b hb a8
        have a7 : NX L c ∩ NX L d ⊆ Nb F0 s(c, yk) ∩ Nb F0 s(d, yk) := by
          intro z hz
          simp only [mem_inter, mem_NX, hL, mem_Lk, mem_Nb] at hz ⊢
          exact ⟨Sym2.eq_swap ▸ df hz.1, Sym2.eq_swap ▸ df hz.2⟩
        have s4 : YDiag F0 c d := ⟨yk, h2.trans (Qb a7)⟩
        obtain ⟨w, hw⟩ := el c d v7 s4
        have g9 : ∃ w, G3 compat F0 s(c, d) w := ⟨w, hw⟩
        have ir : wY compat F0 s(c, d) h0 ≠ yk := λ h ↦
          e5 (mem_TY.2 ⟨v7, Or.inl s4, h⟩)
        have uy := ha
        simp only [mem_inter, mem_NX, hL, mem_Lk] at uy
        have hkc : yk ≠ c := λ h ↦ j9 _ (df uy.1) (by simp [h])
        have hkd : yk ≠ d := λ h ↦ j9 _ (df uy.2) (by simp [h])
        have gq : G3 compat F0 s(c, d) (wY compat F0 s(c, d) h0) := by
          rw [wY, QX g9]; exact g9.choose_spec
        exact gq c d yk rfl hkc hkd (Ne.symm ir) a (a7 ha) b (a7 hb) a8
    obtain ⟨R, hRL, km, hR⟩ := graph_deletion b0 (TX compat F0 E0 h0 yk).card L _ _ Xi g8
    set Fk1 := Fk \ R.image (λ p ↦ (p.1, s(yk, p.2))) with b72
    refine ⟨Fk1, ZB.trans df, ?_, ?_⟩
    · have mz : (univ : Finset (Fin m)).filter (·.val < k + 1) =
          insert yk ((univ : Finset (Fin m)).filter (·.val < k)) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, rv, Fin.ext_iff]; omega
      have e5 : yk ∉ (univ : Finset (Fin m)).filter (·.val < k) := by simp [rv]
      rw [mz, sum_insert e5]
      have h1 : Fk.card ≤ Fk1.card + R.card := by
        have := Qu Fk (R.image (λ p ↦ (p.1, s(yk, p.2))))
        have h2 := Qb (inter_subset_right (s₁ := Fk)
          (s₂ := R.image (λ p ↦ (p.1, s(yk, p.2)))))
        have h3 := Q3 (s := R) (f := λ p ↦ (p.1, s(yk, p.2)))
        rw [b72]; omega
      have h2 : (Tset L compat).card ≤ (Tset (Lk F0 yk) compat).card :=
        Qb (Tset_mono zd)
      omega
    · intro x x' d6 b6 a0 hE i6 e he
      have h9 : e ∈ CNX Fk x x' := CNX_mono sdiff_subset x x' he
      by_cases hj : (gS (CNX F0 x x') h0).val < k
      · exact hI2 x x' d6 b6 a0 hE hj e h9
      · have hgk : gS (CNX F0 x x') h0 = yk := by
          rw [Fin.ext_iff, rv]; simp only; omega
        rw [hgk]
        intro tu
        have hT : s(x, x') ∈ TX compat F0 E0 h0 yk := (mem_TX b0).2 ⟨d6, b6, a0, hE, hgk⟩
        have ma := hR x x' hT d6 b6
        obtain ⟨y', rfl⟩ : ∃ y', e = s(yk, y') := by
          obtain ⟨y', fl⟩ := Xx.1 tu
          exact ⟨y', fl⟩
        have hLk : Lk Fk1 yk = L \ R := Lk_sdiff_image
        have e7 : y' ∈ NY (L \ R) x ∩ NY (L \ R) x' := by
          rw [← hLk]
          simp only [mem_CNX] at he
          simp [he.1, he.2]
        rw [cdX, card_eq_zero] at ma
        rw [ma] at e7
        exact absurd e7 (notMem_empty _)

end Pass

/- ## Counting the cost of the pass -/

section Count

variable {compat : X → X → Prop}

open scoped Classical in
/-- Ordered compatible pairs whose common neighbourhood is not a star. -/
noncomputable def alphaO (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Finset (X × X) :=
  (univ : Finset X).offDiag.filter (λ p ↦ compat p.1 p.2 ∧ ¬ IsStarE (CNX F p.1 p.2))

open scoped Classical in
noncomputable def cnb (compat : X → X → Prop) (x : X) : Finset X :=
  univ.filter (λ x' ↦ x' ≠ x ∧ compat x x')

open scoped Classical in
lemma T_sum {D : ℕ} (hD : ∀ x, (cnb compat x).card ≤ D) (F : Finset (X × Sym2 (Fin m))) :
    ∑ j : Fin m, (Tset (Lk F j) compat).card ≤
      Fintype.card X * D * D + m * (D * (alphaO compat F).card) := by
  set C : Finset (X × X × X) := univ.filter (λ p ↦ p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧
    compat p.1 p.2.1 ∧ compat p.2.1 p.2.2) with hC
  have hTC : ∀ j, Tset (Lk F j) compat ⊆ C := by
    intro j p hp
    simp only [Tset, mem_filter, mem_univ, true_and] at hp
    simp only [hC, mem_filter, mem_univ, true_and]
    exact ⟨hp.1, hp.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩
  set N : X × X × X → ℕ := λ p ↦ (univ.filter (λ j : Fin m ↦ p ∈ Tset (Lk F j) compat)).card
  have o8    : ∑ j : Fin m, (Tset (Lk F j) compat).card = ∑ p ∈ C, N p := by
    have h1 : ∀ j : Fin m, (Tset (Lk F j) compat).card =
        ∑ p ∈ C, if p ∈ Tset (Lk F j) compat then 1 else 0 := by
      intro j
      rw [← Qz]
      congr 1
      ext p
      simp only [mem_filter]
      exact ⟨λ h ↦ ⟨hTC j h, h⟩, λ h ↦ h.2⟩
    rw [Qo rfl (λ j _ ↦ h1 j), QI]
    apply Qo rfl
    intro p _
    simp only [N, Qz]
  have hN : ∀ p ∈ C, N p ≤ 1 + if (p.1, p.2.1) ∈ alphaO compat F then m else 0 := by
    intro p hp
    split_ifs with ha
    · calc N p ≤ (univ : Finset (Fin m)).card := Qb (Q6 _ _)
        _ = m := by simp
        _ ≤ 1 + m := by omega
    · by_contra i6
      push Not at i6
      obtain ⟨j₁, ow, j₂, hj₂, a0⟩ := Zj.1 (show 1 < N p by omega)
      simp only [mem_filter, mem_univ, true_and, Tset] at ow hj₂
      obtain ⟨y₁, y₂, hy, e1, e2⟩ := two_le_cdX_Lk ow.2.2.2.1
      obtain ⟨z₁, z₂, hz, f1, f2⟩ := two_le_cdX_Lk hj₂.2.2.2.1
      apply ha
      simp only [alphaO, mem_filter, mem_offDiag, mem_univ, true_and]
      refine ⟨ow.1, ow.2.2.2.2.2.1, ?_⟩
      rintro ⟨c, hc⟩
      exact a0 ((star_center_eq e1 e2 hy hc).symm.trans (star_center_eq f1 f2 hz hc))
  have hCc : C.card ≤ Fintype.card X * D * D := by
    calc C.card ≤ ((univ : Finset X).biUnion (λ x₁ ↦ (cnb compat x₁).biUnion
          (λ x₂ ↦ (cnb compat x₂).image (λ x₃ ↦ (x₁, x₂, x₃))))).card := by
          apply Qb
          intro p hp
          simp only [hC, mem_filter, mem_univ, true_and] at hp
          simp only [mem_biUnion, mem_univ, true_and, mem_image, cnb, mem_filter]
          exact ⟨p.1, p.2.1, ⟨hp.1.symm, hp.2.2.1⟩, p.2.2, ⟨hp.2.1.symm, hp.2.2.2⟩, rfl⟩
      _ ≤ ∑ x₁ : X, ((cnb compat x₁).biUnion
          (λ x₂ ↦ (cnb compat x₂).image (λ x₃ ↦ (x₁, x₂, x₃)))).card := card_biUnion_le
      _ ≤ ∑ _x₁ : X, D * D := by
          apply Qf
          intro x₁ _
          calc _ ≤ ∑ x₂ ∈ cnb compat x₁, ((cnb compat x₂).image (λ x₃ ↦ (x₁, x₂, x₃))).card :=
                card_biUnion_le
            _ ≤ ∑ _x₂ ∈ cnb compat x₁, D :=
                Qf (λ x₂ _ ↦ Q3.trans (hD x₂))
            _ ≤ D * D := by rw [sum_const, smul_eq_mul]; exact Qc _ (hD x₁)
      _ = Fintype.card X * D * D := by rw [sum_const, card_univ, smul_eq_mul, mul_assoc]
  have hCa : (C.filter (λ p ↦ (p.1, p.2.1) ∈ alphaO compat F)).card ≤
      D * (alphaO compat F).card := by
    calc _ ≤ ((alphaO compat F).biUnion (λ q ↦ (cnb compat q.2).image
          (λ x₃ ↦ (q.1, q.2, x₃)))).card := by
          apply Qb
          intro p hp
          simp only [hC, mem_filter, mem_univ, true_and] at hp
          simp only [mem_biUnion, mem_image, cnb, mem_filter, mem_univ, true_and]
          exact ⟨(p.1, p.2.1), hp.2, p.2.2, ⟨hp.1.2.1.symm, hp.1.2.2.2⟩, rfl⟩
      _ ≤ ∑ q ∈ alphaO compat F, ((cnb compat q.2).image (λ x₃ ↦ (q.1, q.2, x₃))).card :=
          card_biUnion_le
      _ ≤ ∑ _q ∈ alphaO compat F, D := Qf (λ q _ ↦ Q3.trans (hD q.2))
      _ = D * (alphaO compat F).card := by rw [sum_const, smul_eq_mul, QB]
  rw [o8]
  calc ∑ p ∈ C, N p ≤ ∑ p ∈ C, (1 + if (p.1, p.2.1) ∈ alphaO compat F then m else 0) :=
        Qf hN
    _ = C.card + m * (C.filter (λ p ↦ (p.1, p.2.1) ∈ alphaO compat F)).card := by
        rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero]; simp [QB]
    _ ≤ _ := Ze hCc (Qd _ hCa)

open scoped Classical in
/-- Incompatible `X`-pairs with a nonempty common neighbourhood. -/
noncomputable def CXI (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Finset (Sym2 X) :=
  ((univ : Finset X).offDiag.filter (λ p ↦ ¬ compat p.1 p.2 ∧
    (CNX F p.1 p.2).Nonempty)).image (λ p ↦ s(p.1, p.2))

open scoped Classical in
/-- `Y`-diagonals. -/
noncomputable def DYs (F : Finset (X × Sym2 (Fin m))) : Finset (Sym2 (Fin m)) :=
  ((univ : Finset (Fin m)).offDiag.filter (λ p ↦ YDiag F p.1 p.2)).image (λ p ↦ s(p.1, p.2))

lemma sum_TX (b0 : ∀ a b, compat a b → compat b a) (F : Finset (X × Sym2 (Fin m)))
    (E0 : Finset (Sym2 X)) (h0 : Fin m) :
    ∑ j : Fin m, (TX compat F E0 h0 j).card ≤ (CXI compat F \ E0).card := by
  classical
  rw [← card_biUnion]
  · apply Qb
    intro q hq
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hq
    obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 hj
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_TX b0).1 hj
    exact mem_sdiff.2 ⟨mem_image.2 ⟨(a, b), by simp [h1, h2, h3], rfl⟩, h4⟩
  · intro j _ j' _ a0
    rw [Function.onFun, Qe]
    intro q hq bl
    obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 hq
    exact a0 (((mem_TX b0).1 hq).2.2.2.2.symm.trans ((mem_TX b0).1 bl).2.2.2.2)

lemma sum_TY (F : Finset (X × Sym2 (Fin m))) (h0 : Fin m) :
    ∑ j : Fin m, (TY compat F h0 j).card ≤ (DYs F).card := by
  classical
  rw [← card_biUnion]
  · apply Qb
    intro q hq
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hq
    obtain ⟨⟨c, d⟩, -, rfl⟩ := mem_image.1 hj
    obtain ⟨h1, h2, -⟩ := mem_TY.1 hj
    rcases h2 with h2 | h2
    · exact mem_image.2 ⟨(c, d), by simp [h1, h2], rfl⟩
    · exact mem_image.2 ⟨(d, c), by simp [h1.symm, h2], Sym2.eq_swap⟩
  · intro j _ j' _ a0
    rw [Function.onFun, Qe]
    intro q hq bl
    obtain ⟨⟨c, d⟩, -, rfl⟩ := mem_image.1 hq
    exact a0 ((mem_TY.1 hq).2.2.symm.trans (mem_TY.1 bl).2.2)

end Count

/- ## β-triangles and kernels -/

section Beta

variable {compat : X → X → Prop}

/-- The kernel of a set of `Y`-pairs: the `X`-vertices adjacent to all of them. -/
def Ker (F : Finset (X × Sym2 (Fin m))) (τ : Finset (Sym2 (Fin m))) : Finset X :=
  univ.filter (λ x ↦ ∀ e ∈ τ, (x, e) ∈ F)

@[simp] lemma mem_Ker {F : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))} {x : X} :
    x ∈ Ker F τ ↔ ∀ e ∈ τ, (x, e) ∈ F := by simp [Ker]

lemma Ker_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (τ : Finset (Sym2 (Fin m))) :
    Ker F' τ ⊆ Ker F τ := by
  intro x; simp only [mem_Ker]; exact λ hx e he ↦ h (hx e he)

lemma card_tri {a b c : Fin m} (h1 : a < b) (h2 : b < c) : (tri a b c).card = 3 := by
  rw [tri, card_insert_of_notMem, QM]
  · intro h; rw [Sym2.eq_iff] at h; omega
  · simp only [mem_insert, mem_singleton, Sym2.eq_iff]; omega

lemma IsTri.card_eq {S : Finset (Sym2 (Fin m))} (h : IsTri S) : S.card = 3 := by
  obtain ⟨a, b, c, h1, h2, rfl⟩ := h
  exact card_tri h1 h2

lemma IsTri.not_star {S : Finset (Sym2 (Fin m))} (h : IsTri S) : ¬ IsStarE S := by
  obtain ⟨a, b, c, h1, h2, rfl⟩ := h
  exact not_star_tri h1 h2

lemma star_mono' {S T : Finset (Sym2 (Fin m))} (h : T ⊆ S) (hs : IsStarE S) : IsStarE T := by
  obtain ⟨c, hc⟩ := hs
  exact ⟨c, λ e he ↦ hc e (h he)⟩

/-- Goodness (1). -/
def Good1 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Prop :=
  ∀ x x', x ≠ x' → ¬ compat x x' → IsStarE (CNX F x x') ∨ IsTri (CNX F x x')

omit [Fintype X] in
lemma Good1.mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (hg : Good1 compat F) :
    Good1 compat F' := by
  intro x x' d6 b6
  rcases hg x x' d6 b6 with hs | ht
  · exact Or.inl (star_mono' (CNX_mono h x x') hs)
  · by_cases hs : IsStarE (CNX F' x x')
    · exact Or.inl hs
    · rcases (show IsStarE (CNX F' x x') ∨ IsTri (CNX F' x x') from by
        obtain ⟨a, b, c, h1, h2, hS⟩ := ht
        by_cases a4 : CNX F' x x' = CNX F x x'
        · exact Or.inr ⟨a, b, c, h1, h2, a4.trans hS⟩
        · 
          left
          have a7 := CNX_mono h x x'
          rw [hS] at a7 a4
          obtain ⟨e, he, a0⟩ : ∃ e ∈ tri a b c, e ∉ CNX F' x x' := by
            by_contra t5
            push Not at t5
            exact a4 (Ql a7 (Qb t5))
          simp only [mem_tri] at he
          rcases he with rfl | rfl | rfl
          · refine ⟨c, λ f hf ↦ ?_⟩
            have := a7 hf
            simp only [mem_tri] at this
            rcases this with rfl | rfl | rfl
            · exact absurd hf a0
            · simp
            · simp
          · refine ⟨a, λ f hf ↦ ?_⟩
            have := a7 hf
            simp only [mem_tri] at this
            rcases this with rfl | rfl | rfl
            · simp
            · exact absurd hf a0
            · simp
          · refine ⟨b, λ f hf ↦ ?_⟩
            have := a7 hf
            simp only [mem_tri] at this
            rcases this with rfl | rfl | rfl
            · simp
            · simp
            · exact absurd hf a0) with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'

/-- Two incompatible kernel vertices have exactly the triangle as common neighbourhood. -/
lemma CNX_eq_of_ker {F : Finset (X × Sym2 (Fin m))} (hg : Good1 compat F)
    {τ : Finset (Sym2 (Fin m))} (hτ : IsTri τ) {x x' : X} (hx : x ∈ Ker F τ) (v4 : x' ∈ Ker F τ)
    (d6 : x ≠ x') (b6 : ¬ compat x x') : CNX F x x' = τ := by
  have a7 : τ ⊆ CNX F x x' := by
    intro e he
    rw [mem_CNX]
    exact ⟨mem_Ker.1 hx e he, mem_Ker.1 v4 e he⟩
  rcases hg x x' d6 b6 with hs | ht
  · exact absurd (star_mono' a7 hs) hτ.not_star
  · symm
    exact Ql a7 (by rw [ht.card_eq, hτ.card_eq])

/-- A `β`-pair: incompatible with a triangle as common neighbourhood. -/
def BetaPair (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) (x x' : X) : Prop :=
  x ≠ x' ∧ ¬ compat x x' ∧ IsTri (CNX F x x')

/-- `β`-pairs of a subgraph are `β`-pairs of the graph, with the same triangle. -/
lemma BetaPair.of_sub {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (hg : Good1 compat F)
    {x x' : X} (hb : BetaPair compat F' x x') : CNX F x x' = CNX F' x x' := by
  obtain ⟨d6, b6, ht⟩ := hb
  refine (CNX_eq_of_ker hg ht ?_ ?_ d6 b6)
  · rw [mem_Ker]; intro e he; exact h ((mem_CNX F').1 he).1
  · rw [mem_Ker]; intro e he; exact h ((mem_CNX F').1 he).2

/-- Goodness (2): `β`-triangles are edge-disjoint. -/
def Good2 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Prop :=
  ∀ x₁ x₁' x₂ x₂', BetaPair compat F x₁ x₁' → BetaPair compat F x₂ x₂' →
    (CNX F x₁ x₁' ∩ CNX F x₂ x₂').Nonempty → CNX F x₁ x₁' = CNX F x₂ x₂'

lemma BetaPair.mono_of_sub {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F)
    (hg : Good1 compat F) {x x' : X} (hb : BetaPair compat F' x x') : BetaPair compat F x x' :=
  ⟨hb.1, hb.2.1, (hb.of_sub h hg) ▸ hb.2.2⟩

lemma Good2.mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) (b7 : Good1 compat F)
    (hg : Good2 compat F) : Good2 compat F' := by
  intro x₁ x₁' x₂ x₂' h1 h2 a0
  rw [← h1.of_sub h b7, ← h2.of_sub h b7] at a0 ⊢
  exact hg _ _ _ _ (h1.mono_of_sub h b7) (h2.mono_of_sub h b7) a0

open scoped Classical in
/-- The `β`-triangles of a graph. -/
noncomputable def BT (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) :
    Finset (Finset (Sym2 (Fin m))) :=
  univ.filter (λ τ ↦ ∃ p q, BetaPair compat F p q ∧ CNX F p q = τ)

lemma mem_BT {F : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))} :
    τ ∈ BT compat F ↔ ∃ p q, BetaPair compat F p q ∧ CNX F p q = τ := by
  classical
  simp [BT]

/-- Every vertex of a `β`-pair lies in the kernel of its triangle. -/
lemma BetaPair.mem_ker {F : Finset (X × Sym2 (Fin m))} {x x' : X}
    (_hb : BetaPair compat F x x') : x ∈ Ker F (CNX F x x') ∧ x' ∈ Ker F (CNX F x x') := by
  constructor <;> (rw [mem_Ker]; intro e he; rw [mem_CNX] at he)
  · exact he.1
  · exact he.2

end Beta

/- ## Preparing the β-triangles, stage 1: mixed kernels -/

section Stage1

variable {compat : X → X → Prop}

open scoped Classical in
noncomputable def Mix (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) : Finset (X × X × X) :=
  univ.filter (λ t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ ¬ compat t.1 t.2.1 ∧
    compat t.2.1 t.2.2 ∧ IsTri (CNX F t.1 t.2.1) ∧ t.2.2 ∈ Ker F (CNX F t.1 t.2.1))

open scoped Classical in
noncomputable def stage1 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) :
    Finset (X × Sym2 (Fin m)) :=
  F \ (Mix compat F).biUnion (λ t ↦ ({t.1, t.2.1, t.2.2} : Finset X) ×ˢ CNX F t.1 t.2.1)

lemma stage1_sub (F : Finset (X × Sym2 (Fin m))) : stage1 compat F ⊆ F := sdiff_subset

lemma stage1_cost (F : Finset (X × Sym2 (Fin m))) :
    F.card ≤ (stage1 compat F).card + 9 * (Fintype.card X * (alphaO compat F).card) := by
  set D := (Mix compat F).biUnion (λ t ↦ ({t.1, t.2.1, t.2.2} : Finset X) ×ˢ CNX F t.1 t.2.1)
  have h1 : F.card ≤ (stage1 compat F).card + D.card := by
    have := Qu F D
    have h2 : (F ∩ D).card ≤ D.card := Qb inter_subset_right
    have h3 : (stage1 compat F).card = (F \ D).card := by unfold stage1; convert rfl
    omega
  have h2 : D.card ≤ 9 * (Mix compat F).card := by
    calc D.card ≤ ∑ t ∈ Mix compat F, (({t.1, t.2.1, t.2.2} : Finset X) ×ˢ CNX F t.1 t.2.1).card :=
          card_biUnion_le
      _ ≤ ∑ _t ∈ Mix compat F, 9 := by
          apply Qf
          intro t ht
          simp only [Mix, mem_filter, mem_univ, true_and] at ht
          rw [QF, ht.2.2.2.2.2.1.card_eq]
          have : ({t.1, t.2.1, t.2.2} : Finset X).card ≤ 3 := card_le_three
          omega
      _ = 9 * (Mix compat F).card := by rw [sum_const, smul_eq_mul, QB]
  have h3 : (Mix compat F).card ≤ Fintype.card X * (alphaO compat F).card := by
    calc (Mix compat F).card ≤ ((univ : Finset X) ×ˢ alphaO compat F).card := by
          apply card_le_card_of_injOn (λ t ↦ (t.1, (t.2.1, t.2.2)))
          · intro t ht
            simp only [Mix, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht
            simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe,
              alphaO, mem_filter, mem_offDiag]
            refine ⟨⟨mem_univ _, mem_univ _, ht.2.1⟩, ht.2.2.2.2.1, λ hs ↦ ?_⟩
            apply ht.2.2.2.2.2.1.not_star
            refine star_mono' (λ e he ↦ ?_) hs
            rw [mem_CNX]
            exact ⟨((mem_CNX F).1 he).2, mem_Ker.1 ht.2.2.2.2.2.2 e he⟩
          · intro t _ t' _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      _ = _ := by rw [QF, card_univ]
  omega

/-- After stage 1, every `β`-triangle has a pairwise incompatible kernel. -/
lemma stage1_ker (b0 : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    (hg : Good1 compat F) {p q : X} (hb : BetaPair compat (stage1 compat F) p q)
    {a b : X} (ha : a ∈ Ker (stage1 compat F) (CNX (stage1 compat F) p q))
    (e6 : b ∈ Ker (stage1 compat F) (CNX (stage1 compat F) p q)) (a8 : a ≠ b) :
    ¬ compat a b := by
  classical
  set F1 := stage1 compat F
  set τ := CNX F1 p q with hτ
  have im : IsTri τ := hb.2.2
  have hτF : CNX F p q = τ := hb.of_sub (stage1_sub F) hg
  obtain ⟨hp, hq⟩ := hb.mem_ker
  have kt : ∀ z, z ∈ Ker F1 τ → z ∈ Ker F τ := λ z hz ↦ Ker_mono (stage1_sub F) τ hz
  
  have kill : ∀ t ∈ Mix compat F, CNX F t.1 t.2.1 = τ →
      ∀ z ∈ ({t.1, t.2.1, t.2.2} : Finset X), z ∉ Ker F1 τ := by
    intro t ht n7 z hz hzK
    obtain ⟨e, he⟩ : τ.Nonempty := by rw [← Qm, im.card_eq]; norm_num
    have h1 := mem_Ker.1 hzK e he
    simp only [F1, stage1, mem_sdiff, mem_biUnion, mem_product, not_exists, not_and] at h1
    exact h1.2 t ht hz (by rw [n7]; exact he)
  have mk : ∀ x x' x'', x ∈ Ker F1 τ → x' ∈ Ker F1 τ → x'' ∈ Ker F1 τ → x ≠ x' → x' ≠ x'' →
      x ≠ x'' → ¬ compat x x' → compat x' x'' → False := by
    intro x x' x'' hx v4 dv h1 h2 h3 b6 hc
    have n7 : CNX F x x' = τ := CNX_eq_of_ker hg im (kt x hx) (kt x' v4) h1 b6
    have ht : (x, x', x'') ∈ Mix compat F := by
      simp only [Mix, mem_filter, mem_univ, true_and]
      exact ⟨h1, h2, h3, b6, hc, n7 ▸ im, n7 ▸ kt x'' dv⟩
    exact kill _ ht n7 x (by simp) hx
  intro hc
  have b8 : p ≠ q := hb.1
  have gv : ¬ compat p q := hb.2.1
  by_cases tf : p = a
  · subst tf
    have hqb : q ≠ b := λ h ↦ gv (h ▸ hc)
    exact mk q p b hq hp e6 b8.symm a8 hqb (λ h ↦ gv (b0 _ _ h)) hc
  · by_cases ic : compat p a
    · have hqa : q ≠ a := λ h ↦ gv (h ▸ ic)
      exact mk q p a hq hp ha b8.symm tf hqa (λ h ↦ gv (b0 _ _ h)) ic
    · have hpb : p ≠ b := λ h ↦ ic (h ▸ b0 _ _ hc)
      exact mk p a b hp ha e6 tf a8 hpb ic hc

end Stage1

/- ## Stage 2: truncating large kernels -/

section Stage2

variable {compat : X → X → Prop}

open scoped Classical in
noncomputable def keep3 (K : Finset X) : Finset X :=
  if h : 3 ≤ K.card then (QU h).choose else K

omit [Fintype X] [DecidableEq X] in
lemma keep3_sub (K : Finset X) : keep3 K ⊆ K := by
  classical
  unfold keep3; split_ifs with h
  · exact (QU h).choose_spec.1
  · exact subset_refl _

omit [Fintype X] [DecidableEq X] in
lemma keep3_card_le (K : Finset X) : (keep3 K).card ≤ 3 := by
  classical
  unfold keep3; split_ifs with h
  · exact (QU h).choose_spec.2.le
  · omega

omit [Fintype X] [DecidableEq X] in
lemma keep3_card (K : Finset X) (h : 3 ≤ K.card) : (keep3 K).card = 3 := by
  classical
  unfold keep3; rw [dif_pos h]; exact (QU h).choose_spec.2

lemma sdiff_keep3_empty (K : Finset X) (h : K.card < 3) : K \ keep3 K = ∅ := by
  classical
  unfold keep3; rw [dif_neg (by omega)]; simp

open scoped Classical in
noncomputable def stage2 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) :
    Finset (X × Sym2 (Fin m)) :=
  F \ (BT compat F).biUnion (λ τ ↦ (Ker F τ \ keep3 (Ker F τ)) ×ˢ τ)

lemma stage2_sub (F : Finset (X × Sym2 (Fin m))) : stage2 compat F ⊆ F := sdiff_subset

lemma mem_CXI (b0 : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))} {a b : X} :
    s(a, b) ∈ CXI compat F ↔ a ≠ b ∧ ¬ compat a b ∧ (CNX F a b).Nonempty := by
  classical
  constructor
  · intro h
    obtain ⟨⟨p1, p2⟩, hp, he⟩ := mem_image.1 h
    simp only [mem_filter, mem_offDiag, mem_univ, true_and] at hp
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · exact ⟨hp.1.symm, λ h ↦ hp.2.1 (b0 _ _ h), by rw [CNX_comm]; exact hp.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact mem_image.2 ⟨(a, b), by simp [h1, h2, h3], rfl⟩

lemma CXI_mono (b0 : ∀ a b, compat a b → compat b a) {F F' : Finset (X × Sym2 (Fin m))}
    (h : F' ⊆ F) : CXI compat F' ⊆ CXI compat F := by
  intro q hq
  obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 hq
  obtain ⟨h1, h2, ⟨e, he⟩⟩ := (mem_CXI b0).1 hq
  exact (mem_CXI b0).2 ⟨h1, h2, ⟨e, CNX_mono h a b he⟩⟩

lemma stage2_cost (b0 : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    (hg : Good1 compat F) :
    (stage1 compat F).card + (CXI compat (stage2 compat (stage1 compat F))).card ≤
      (stage2 compat (stage1 compat F)).card + (CXI compat (stage1 compat F)).card := by
  classical
  set F1 := stage1 compat F
  set F2 := stage2 compat F1
  have b7 : Good1 compat F1 := hg.mono (stage1_sub F)
  set D := (BT compat F1).biUnion (λ τ ↦ (Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ τ)
  have hF2 : F2.card = (F1 \ D).card := by unfold F2 stage2; convert rfl
  have h1 : F1.card ≤ F2.card + D.card := by
    have := Qu F1 D
    have h2 : (F1 ∩ D).card ≤ D.card := Qb inter_subset_right
    omega
  set P := (BT compat F1).biUnion (λ τ ↦
    ((Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ keep3 (Ker F1 τ)).image (λ p ↦ s(p.1, p.2)))
  
  have x7 : ∀ τ ∈ BT compat F1, IsTri τ ∧ ∀ z ∈ Ker F1 τ, ∀ w ∈ Ker F1 τ, z ≠ w →
      ¬ compat z w ∧ CNX F1 z w = τ := by
    intro τ hτ
    obtain ⟨p, q, b8, rfl⟩ := mem_BT.1 hτ
    refine ⟨b8.2.2, λ z hz w hw m6 ↦ ?_⟩
    have b6 := stage1_ker b0 hg b8 hz hw m6
    exact ⟨b6, CNX_eq_of_ker b7 b8.2.2 hz hw m6 b6⟩
  have hD : D.card ≤ P.card := by
    calc D.card ≤ ∑ τ ∈ BT compat F1, ((Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ τ).card := card_biUnion_le
      _ ≤ ∑ τ ∈ BT compat F1, (((Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ keep3 (Ker F1 τ)).image
            (λ p ↦ s(p.1, p.2))).card := by
          apply Qf
          intro τ hτ
          rw [card_image_of_injOn]
          · rw [QF, QF]
            by_cases h3 : 3 ≤ (Ker F1 τ).card
            · rw [keep3_card _ h3, (x7 τ hτ).1.card_eq]
            · rw [sdiff_keep3_empty _ (by omega)]; simp
          · intro p hp p' q9 h
            simp only [coe_product, Set.mem_prod, mem_coe, mem_sdiff] at hp q9
            rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Prod.ext h1 h2
            · exact absurd (h1 ▸ q9.2) hp.1.2
      _ = P.card := by
          rw [card_biUnion]
          intro τ hτ τ' d7 a0
          rw [Function.onFun, Qe]
          intro q hq bl
          obtain ⟨⟨z, w⟩, m6, rfl⟩ := mem_image.1 hq
          obtain ⟨⟨z', w'⟩, dt, he⟩ := mem_image.1 bl
          simp only [mem_product, mem_sdiff] at m6 dt
          have be : z ≠ w := λ h ↦ m6.1.2 (h ▸ m6.2)
          have qd : z' ≠ w' := λ h ↦ dt.1.2 (h ▸ dt.2)
          have e1 := ((x7 τ hτ).2 z m6.1.1 w (keep3_sub _ m6.2) be).2
          have e2 := ((x7 τ' d7).2 z' dt.1.1 w' (keep3_sub _ dt.2) qd).2
          apply a0
          rw [← e1, ← e2]
          rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact CNX_comm _ _ _
  have zc : P ⊆ CXI compat F1 \ CXI compat F2 := by
    intro q hq
    obtain ⟨τ, hτ, hq⟩ := mem_biUnion.1 hq
    obtain ⟨⟨z, w⟩, m6, rfl⟩ := mem_image.1 hq
    simp only [mem_product, mem_sdiff] at m6
    have be : z ≠ w := λ h ↦ m6.1.2 (h ▸ m6.2)
    obtain ⟨b6, n7⟩ := (x7 τ hτ).2 z m6.1.1 w (keep3_sub _ m6.2) be
    have a48 : τ.Nonempty := by rw [← Qm, (x7 τ hτ).1.card_eq]; norm_num
    refine mem_sdiff.2 ⟨(mem_CXI b0).2 ⟨be, b6, n7 ▸ a48⟩, λ h ↦ ?_⟩
    obtain ⟨-, -, ⟨e, he⟩⟩ := (mem_CXI b0).1 h
    have al : e ∈ τ := n7 ▸ CNX_mono (stage2_sub F1) z w he
    have rq : (z, e) ∈ F2 := ((mem_CNX F2).1 he).1
    have : (z, e) ∈ D := mem_biUnion.2 ⟨τ, hτ, mem_product.2 ⟨mem_sdiff.2 m6.1, al⟩⟩
    have t6 : (z, e) ∈ F1 \ D := by
      unfold F2 stage2 at rq; convert rq using 2
    exact (mem_sdiff.1 t6).2 this
  have hP := Qb zc
  have dm : CXI compat F2 ⊆ CXI compat F1 := CXI_mono b0 (stage2_sub F1)
  rw [Qq dm] at hP
  have := Qb dm
  omega

/-- After stages 1 and 2: kernels of `β`-triangles are pairwise incompatible of size at most 3. -/
lemma stage2_ker (b0 : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    (hg : Good1 compat F) {p q : X}
    (hb : BetaPair compat (stage2 compat (stage1 compat F)) p q) :
    (∀ a ∈ Ker (stage2 compat (stage1 compat F)) (CNX (stage2 compat (stage1 compat F)) p q),
      ∀ b ∈ Ker (stage2 compat (stage1 compat F)) (CNX (stage2 compat (stage1 compat F)) p q),
        a ≠ b → ¬ compat a b) ∧
    (Ker (stage2 compat (stage1 compat F)) (CNX (stage2 compat (stage1 compat F)) p q)).card ≤ 3 := by
  classical
  set F1 := stage1 compat F
  set F2 := stage2 compat F1
  have b7 : Good1 compat F1 := hg.mono (stage1_sub F)
  have y3 : BetaPair compat F1 p q := hb.mono_of_sub (stage2_sub F1) b7
  have hτ : CNX F1 p q = CNX F2 p q := hb.of_sub (stage2_sub F1) b7
  have p3 : Ker F2 (CNX F2 p q) ⊆ Ker F1 (CNX F1 p q) := by
    rw [hτ]; exact Ker_mono (stage2_sub F1) _
  refine ⟨λ a ha b e6 a8 ↦ stage1_ker b0 hg y3 (p3 ha) (p3 e6) a8, ?_⟩
  have kx : CNX F1 p q ∈ BT compat F1 := mem_BT.2 ⟨p, q, y3, rfl⟩
  have a7 : Ker F2 (CNX F2 p q) ⊆ keep3 (Ker F1 (CNX F1 p q)) := by
    intro z hz
    by_contra hzk
    obtain ⟨e, he⟩ : (CNX F1 p q).Nonempty := by rw [← Qm, y3.2.2.card_eq]; norm_num
    have h1 : (z, e) ∈ F2 := mem_Ker.1 hz e (hτ ▸ he)
    have h2 : (z, e) ∈ (BT compat F1).biUnion (λ τ ↦ (Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ τ) :=
      mem_biUnion.2 ⟨_, kx, mem_product.2 ⟨mem_sdiff.2 ⟨p3 hz, hzk⟩, he⟩⟩
    have h3 : (z, e) ∈ F1 \ (BT compat F1).biUnion (λ τ ↦ (Ker F1 τ \ keep3 (Ker F1 τ)) ×ˢ τ) := by
      unfold F2 stage2 at h1; convert h1 using 2
    exact (mem_sdiff.1 h3).2 h2
  exact (Qb a7).trans (keep3_card_le _)

end Stage2

/- ## Stage 3: compatible bridges -/

section Stage3

variable {compat : X → X → Prop}

/-- A compatible chain between two kernel vertices. -/
def Chainy (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) (τ : Finset (Sym2 (Fin m))) :
    Prop :=
  ∃ x ∈ Ker F τ, ∃ x'' ∈ Ker F τ, ∃ x', x ≠ x'' ∧ x ≠ x' ∧ x' ≠ x'' ∧ compat x x' ∧ compat x' x''

open scoped Classical in
noncomputable def stage3 (compat : X → X → Prop) (F : Finset (X × Sym2 (Fin m))) :
    Finset (X × Sym2 (Fin m)) :=
  F \ ((BT compat F).filter (Chainy compat F)).biUnion (λ τ ↦ Ker F τ ×ˢ τ)

lemma stage3_sub (F : Finset (X × Sym2 (Fin m))) : stage3 compat F ⊆ F := sdiff_subset

open scoped Classical in
lemma chains_card {D : ℕ} (hD : ∀ x, (cnb compat x).card ≤ D) :
    ((univ : Finset (X × X × X)).filter (λ p ↦ p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧
      compat p.1 p.2.1 ∧ compat p.2.1 p.2.2)).card ≤ Fintype.card X * D * D := by
  calc _ ≤ ((univ : Finset X).biUnion (λ x₁ ↦ (cnb compat x₁).biUnion
        (λ x₂ ↦ (cnb compat x₂).image (λ x₃ ↦ (x₁, x₂, x₃))))).card := by
        apply Qb
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        simp only [mem_biUnion, mem_univ, true_and, mem_image, cnb, mem_filter]
        exact ⟨p.1, p.2.1, ⟨hp.1.symm, hp.2.2.1⟩, p.2.2, ⟨hp.2.1.symm, hp.2.2.2⟩, rfl⟩
    _ ≤ ∑ x₁ : X, ((cnb compat x₁).biUnion
        (λ x₂ ↦ (cnb compat x₂).image (λ x₃ ↦ (x₁, x₂, x₃)))).card := card_biUnion_le
    _ ≤ ∑ _x₁ : X, D * D := by
        apply Qf
        intro x₁ _
        calc _ ≤ ∑ x₂ ∈ cnb compat x₁, ((cnb compat x₂).image (λ x₃ ↦ (x₁, x₂, x₃))).card :=
              card_biUnion_le
          _ ≤ ∑ _x₂ ∈ cnb compat x₁, D :=
              Qf (λ x₂ _ ↦ Q3.trans (hD x₂))
          _ ≤ D * D := by rw [sum_const, smul_eq_mul]; exact Qc _ (hD x₁)
    _ = Fintype.card X * D * D := by rw [sum_const, card_univ, smul_eq_mul, mul_assoc]

lemma stage3_cost (b0 : ∀ a b, compat a b → compat b a) {D : ℕ}
    (hD : ∀ x, (cnb compat x).card ≤ D) {F : Finset (X × Sym2 (Fin m))} (hg : Good1 compat F) :
    (stage2 compat (stage1 compat F)).card ≤
      (stage3 compat (stage2 compat (stage1 compat F))).card + 9 * (Fintype.card X * D * D) := by
  classical
  set F2 := stage2 compat (stage1 compat F)
  have b5 : Good1 compat F2 := (hg.mono (stage1_sub F)).mono (stage2_sub _)
  set Bad := (BT compat F2).filter (Chainy compat F2)
  set Dl := Bad.biUnion (λ τ ↦ Ker F2 τ ×ˢ τ)
  have hF3 : (stage3 compat F2).card = (F2 \ Dl).card := by unfold stage3; convert rfl
  have h1 : F2.card ≤ (stage3 compat F2).card + Dl.card := by
    have := Qu F2 Dl
    have h2 : (F2 ∩ Dl).card ≤ Dl.card := Qb inter_subset_right
    omega
  have mx : ∀ τ ∈ BT compat F2, IsTri τ ∧ (Ker F2 τ).card ≤ 3 ∧
      ∀ z ∈ Ker F2 τ, ∀ w ∈ Ker F2 τ, z ≠ w → CNX F2 z w = τ := by
    intro τ hτ
    obtain ⟨p, q, b8, rfl⟩ := mem_BT.1 hτ
    obtain ⟨i8, uq⟩ := stage2_ker b0 hg b8
    exact ⟨b8.2.2, uq, λ z hz w hw m6 ↦
      CNX_eq_of_ker b5 b8.2.2 hz hw m6 (i8 z hz w hw m6)⟩
  have h2 : Dl.card ≤ 9 * Bad.card := by
    calc Dl.card ≤ ∑ τ ∈ Bad, (Ker F2 τ ×ˢ τ).card := card_biUnion_le
      _ ≤ ∑ _τ ∈ Bad, 9 := by
          apply Qf
          intro τ hτ
          have := mx τ (mem_filter.1 hτ).1
          rw [QF, this.1.card_eq]
          omega
      _ = 9 * Bad.card := by rw [sum_const, smul_eq_mul, QB]
  have h3 : Bad.card ≤ Fintype.card X * D * D := by
    have pc : ∀ τ ∈ Bad, ∃ t : X × X × X, t.1 ∈ Ker F2 τ ∧ t.2.2 ∈ Ker F2 τ ∧ t.1 ≠ t.2.2 ∧
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ compat t.1 t.2.1 ∧ compat t.2.1 t.2.2 := by
      intro τ hτ
      obtain ⟨x, hx, x'', dv, x', h1, h2, h3, h4, h5⟩ := (mem_filter.1 hτ).2
      exact ⟨(x, x', x''), hx, dv, h1, h2, h3, h4, h5⟩
    rcases Bad.eq_empty_or_nonempty with b77 | ⟨τ0, hτ0⟩
    · rw [b77]; simp
    obtain ⟨t0, -⟩ := pc τ0 hτ0
    have : Nonempty (X × X × X) := ⟨t0⟩
    choose! f hf using pc
    refine QP ?_ (chains_card hD)
    apply card_le_card_of_injOn f
    · intro τ hτ
      obtain ⟨-, -, -, h1, h2, h3, h4⟩ := hf τ hτ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨h1, h2, h3, h4⟩
    · intro τ hτ τ' d7 h
      obtain ⟨a1, a2, a3, -⟩ := hf τ hτ
      obtain ⟨b1, b2, -⟩ := hf τ' d7
      have e1 := (mx τ (mem_filter.1 hτ).1).2.2 _ a1 _ a2 a3
      have e2 := (mx τ' (mem_filter.1 d7).1).2.2 _ b1 _ b2 (h ▸ a3)
      rw [← e1, ← e2, h]
  omega

/-- After the three stages: kernels of `β`-triangles have size 2 or 3, are pairwise
incompatible, and have no compatible bridge. -/
lemma stage3_ker (b0 : ∀ a b, compat a b → compat b a) {F : Finset (X × Sym2 (Fin m))}
    (hg : Good1 compat F) {p q : X}
    (hb : BetaPair compat (stage3 compat (stage2 compat (stage1 compat F))) p q) :
    let F3 := stage3 compat (stage2 compat (stage1 compat F))
    (∀ a ∈ Ker F3 (CNX F3 p q), ∀ b ∈ Ker F3 (CNX F3 p q), a ≠ b → ¬ compat a b) ∧
    (Ker F3 (CNX F3 p q)).card ≤ 3 ∧ ¬ Chainy compat F3 (CNX F3 p q) := by
  classical
  intro F3
  set F2 := stage2 compat (stage1 compat F)
  have b5 : Good1 compat F2 := (hg.mono (stage1_sub F)).mono (stage2_sub _)
  have an : BetaPair compat F2 p q := hb.mono_of_sub (stage3_sub F2) b5
  have hτ : CNX F2 p q = CNX F3 p q := hb.of_sub (stage3_sub F2) b5
  have p3 : Ker F3 (CNX F3 p q) ⊆ Ker F2 (CNX F2 p q) := by
    rw [hτ]; exact Ker_mono (stage3_sub F2) _
  obtain ⟨i8, uq⟩ := stage2_ker b0 hg an
  refine ⟨λ a ha b e6 a8 ↦ i8 a (p3 ha) b (p3 e6) a8,
    (Qb p3).trans uq, ?_⟩
  rintro ⟨x, hx, x'', dv, x', h1, h2, h3, h4, h5⟩
  have n4 : CNX F2 p q ∈ (BT compat F2).filter (Chainy compat F2) :=
    mem_filter.2 ⟨mem_BT.2 ⟨p, q, an, rfl⟩, x, p3 hx, x'', p3 dv, x', h1, h2, h3, h4, h5⟩
  obtain ⟨e, he⟩ : (CNX F2 p q).Nonempty := by rw [← Qm, an.2.2.card_eq]; norm_num
  have hp3 : (p, e) ∈ F3 := ((mem_CNX F3).1 (hτ ▸ he)).1
  have a85 : (p, e) ∈ F2 \ ((BT compat F2).filter (Chainy compat F2)).biUnion
      (λ τ ↦ Ker F2 τ ×ˢ τ) := by
    unfold F3 stage3 at hp3; convert hp3 using 2
  apply (mem_sdiff.1 a85).2
  exact mem_biUnion.2 ⟨_, n4, mem_product.2 ⟨an.mem_ker.1, he⟩⟩

end Stage3

/- ## DL3: normalising the three-vertex kernels -/

section DL3

variable {compat : X → X → Prop}

lemma BT_disj {G : Finset (X × Sym2 (Fin m))} (b5 : Good2 compat G)
    {τ τ' : Finset (Sym2 (Fin m))} (hτ : τ ∈ BT compat G) (d7 : τ' ∈ BT compat G)
    (a0 : (τ ∩ τ').Nonempty) : τ = τ' := by
  obtain ⟨p, q, b8, rfl⟩ := mem_BT.1 hτ
  obtain ⟨p', q', mn, rfl⟩ := mem_BT.1 d7
  exact b5 _ _ _ _ b8 mn a0

lemma BT_tri {G : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))}
    (hτ : τ ∈ BT compat G) : IsTri τ := by
  obtain ⟨p, q, b8, rfl⟩ := mem_BT.1 hτ
  exact b8.2.2

open scoped Classical in
/-- Ordered vertices of a triangle. -/
noncomputable def triV (h0 : Fin m) (τ : Finset (Sym2 (Fin m))) : Fin m × Fin m × Fin m :=
  if h : IsTri τ then (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  else (h0, h0, h0)

lemma triV_spec (h0 : Fin m) {τ : Finset (Sym2 (Fin m))} (h : IsTri τ) :
    (triV h0 τ).1 < (triV h0 τ).2.1 ∧ (triV h0 τ).2.1 < (triV h0 τ).2.2 ∧
      τ = tri (triV h0 τ).1 (triV h0 τ).2.1 (triV h0 τ).2.2 := by
  classical
  rw [triV, QX h]
  exact h.choose_spec.choose_spec.choose_spec

/-- A compatible pair inside a set. -/
def HasCompatPair (compat : X → X → Prop) (A : Finset X) : Prop :=
  ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ compat u v

open scoped Classical in
noncomputable def keepE (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) (h0 : Fin m)
    (τ : Finset (Sym2 (Fin m))) : Sym2 (Fin m) :=
  if HasCompatPair compat (Nb G s((triV h0 τ).1, (triV h0 τ).2.1)) then
    s((triV h0 τ).1, (triV h0 τ).2.1) else s((triV h0 τ).1, (triV h0 τ).2.2)

open scoped Classical in
noncomputable def xpp (G : Finset (X × Sym2 (Fin m))) (x0 : X) (τ : Finset (Sym2 (Fin m))) : X :=
  if h : (Ker G τ).Nonempty then h.choose else x0

lemma xpp_mem {G : Finset (X × Sym2 (Fin m))} (x0 : X) {τ : Finset (Sym2 (Fin m))}
    (h : (Ker G τ).Nonempty) : xpp G x0 τ ∈ Ker G τ := by
  classical
  rw [xpp, QX h]; exact h.choose_spec

open scoped Classical in
noncomputable def BT3 (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) :
    Finset (Finset (Sym2 (Fin m))) :=
  (BT compat G).filter (λ τ ↦ (Ker G τ).card = 3)

open scoped Classical in
noncomputable def Del3 (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) (h0 : Fin m)
    (x0 : X) : Finset (X × Sym2 (Fin m)) :=
  (BT3 compat G).biUnion (λ τ ↦ {xpp G x0 τ} ×ˢ (τ.erase (keepE compat G h0 τ)))

open scoped Classical in
noncomputable def E0s (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) (x0 : X) :
    Finset (Sym2 X) :=
  (BT3 compat G).biUnion (λ τ ↦ ((Ker G τ).erase (xpp G x0 τ)).image
    (λ w ↦ s(w, xpp G x0 τ)))

lemma keepE_mem (h0 : Fin m) {G : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))}
    (h : IsTri τ) : keepE compat G h0 τ ∈ τ := by
  classical
  obtain ⟨h1, h2, h3⟩ := triV_spec h0 h
  unfold keepE
  rcases hT : triV h0 τ with ⟨a, b, c⟩
  rw [hT] at h1 h2 h3
  simp only at h1 h2 h3 ⊢
  split_ifs
  · rw [h3]; simp [tri]
  · rw [h3]; simp [tri]

lemma keepE_ne_bc (h0 : Fin m) {G : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))}
    (h : IsTri τ) : keepE compat G h0 τ ≠ s((triV h0 τ).2.1, (triV h0 τ).2.2) := by
  classical
  obtain ⟨h1, h2, -⟩ := triV_spec h0 h
  unfold keepE
  rcases hT : triV h0 τ with ⟨a, b, c⟩
  rw [hT] at h1 h2
  simp only at h1 h2 ⊢
  split_ifs
  · intro he; rw [Sym2.eq_iff] at he; omega
  · intro he; rw [Sym2.eq_iff] at he; omega

/-- Membership in `G \ Del3` for an edge of a `β`-triangle. -/
lemma mem_F0_tri {G : Finset (X × Sym2 (Fin m))} (b5 : Good2 compat G) (h0 : Fin m) (x0 : X)
    {τ : Finset (Sym2 (Fin m))} (hτ : τ ∈ BT compat G) {z : X} {e : Sym2 (Fin m)}
    (he : e ∈ τ) :
    (z, e) ∈ G \ Del3 compat G h0 x0 ↔ (z, e) ∈ G ∧
      ¬ (τ ∈ BT3 compat G ∧ z = xpp G x0 τ ∧ e ≠ keepE compat G h0 τ) := by
  classical
  rw [mem_sdiff]
  apply and_congr_right
  intro _
  constructor
  · intro e5 ⟨h3, hz, tu⟩
    apply e5
    exact mem_biUnion.2 ⟨τ, h3, mem_product.2 ⟨by simp [hz], Qs.2 ⟨tu, he⟩⟩⟩
  · intro e5 hD
    obtain ⟨τ', d7, hm⟩ := mem_biUnion.1 hD
    rw [mem_product, mem_singleton, Qs] at hm
    have wz : τ' ∈ BT compat G := (mem_filter.1 d7).1
    have a4 : τ' = τ := BT_disj b5 wz hτ ⟨e, mem_inter.2 ⟨hm.2.2, he⟩⟩
    subst a4
    exact e5 ⟨d7, hm.1, hm.2.1⟩

lemma mem_F0_off {G : Finset (X × Sym2 (Fin m))} (h0 : Fin m) (x0 : X) {z : X}
    {e : Sym2 (Fin m)} (he : ∀ τ ∈ BT compat G, e ∉ τ) :
    (z, e) ∈ G \ Del3 compat G h0 x0 ↔ (z, e) ∈ G := by
  classical
  rw [mem_sdiff]
  refine ⟨λ h ↦ h.1, λ h ↦ ⟨h, λ hD ↦ ?_⟩⟩
  obtain ⟨τ', d7, hm⟩ := mem_biUnion.1 hD
  rw [mem_product, mem_singleton, Qs] at hm
  exact he τ' (mem_filter.1 d7).1 hm.2.2

/-- Kernel property after the three stages. -/
def KerProp (compat : X → X → Prop) (G : Finset (X × Sym2 (Fin m))) : Prop :=
  ∀ σ ∈ BT compat G, (∀ a ∈ Ker G σ, ∀ b ∈ Ker G σ, a ≠ b → ¬ compat a b) ∧
    (Ker G σ).card ≤ 3 ∧ ¬ Chainy compat G σ

lemma dl3_cost {G : Finset (X × Sym2 (Fin m))} (b7 : Good1 compat G) (_hg2 : Good2 compat G)
    (d8 : KerProp compat G) (h0 : Fin m) (x0 : X) :
    G.card ≤ (G \ Del3 compat G h0 x0).card + (E0s compat G x0).card := by
  classical
  have h1 : G.card ≤ (G \ Del3 compat G h0 x0).card + (Del3 compat G h0 x0).card := by
    have := Qu G (Del3 compat G h0 x0)
    have h2 := Qb (inter_subset_right (s₁ := G) (s₂ := Del3 compat G h0 x0))
    omega
  have h2 : (Del3 compat G h0 x0).card ≤ ∑ _τ ∈ BT3 compat G, 2 := by
    calc _ ≤ ∑ τ ∈ BT3 compat G, ({xpp G x0 τ} ×ˢ (τ.erase (keepE compat G h0 τ))).card :=
          card_biUnion_le
      _ ≤ _ := by
          apply Qf
          intro τ hτ
          have ht := BT_tri (mem_filter.1 hτ).1
          rw [QF, card_singleton, Qj (keepE_mem h0 ht), ht.card_eq]
  have h3 : (E0s compat G x0).card = ∑ _τ ∈ BT3 compat G, 2 := by
    rw [E0s, card_biUnion]
    · apply Qo rfl
      intro τ hτ
      have hK := (mem_filter.1 hτ).2
      have a0 : (Ker G τ).Nonempty := by rw [← Qm, hK]; norm_num
      rw [card_image_of_injOn, Qj (xpp_mem x0 a0), hK]
      intro w _ w' _ h
      simpa using QJ.1 (by simpa [Sym2.eq_swap] using h)
    · intro τ hτ τ' d7 a0
      rw [Function.onFun, Qe]
      intro q hq bl
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
      obtain ⟨w', j7, he⟩ := mem_image.1 bl
      have hb : ∀ σ ∈ BT3 compat G, ∀ v ∈ (Ker G σ).erase (xpp G x0 σ),
          CNX G v (xpp G x0 σ) = σ := by
        intro σ hσ v hv
        have rl := (mem_filter.1 hσ).1
        have a0 : (Ker G σ).Nonempty := by
          rw [← Qm, (mem_filter.1 hσ).2]; norm_num
        exact CNX_eq_of_ker b7 (BT_tri rl) (Qw hv) (xpp_mem x0 a0)
          (QS              hv) ((d8 σ rl).1 _ (Qw               hv) _ (xpp_mem x0 a0)
            (QS hv))
      apply a0
      rw [← hb τ hτ w hw, ← hb τ' d7 w' j7]
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, CNX_comm]
  omega

/-- Facts about `E0s`: each member comes from a three-kernel triangle and its extra vertex. -/
lemma mem_E0s {G : Finset (X × Sym2 (Fin m))} (x0 : X) {q : Sym2 X} :
    q ∈ E0s compat G x0 ↔ ∃ τ ∈ BT3 compat G, ∃ w ∈ (Ker G τ).erase (xpp G x0 τ),
      q = s(w, xpp G x0 τ) := by
  classical
  simp only [E0s, mem_biUnion, mem_image]
  constructor
  · rintro ⟨τ, hτ, w, hw, rfl⟩; exact ⟨τ, hτ, w, hw, rfl⟩
  · rintro ⟨τ, hτ, w, hw, rfl⟩; exact ⟨τ, hτ, w, hw, rfl⟩

lemma ker_nonempty_of_BT3 {G : Finset (X × Sym2 (Fin m))} {τ : Finset (Sym2 (Fin m))}
    (hτ : τ ∈ BT3 compat G) : (Ker G τ).Nonempty := by
  rw [← Qm, (mem_filter.1 hτ).2]; norm_num

/-- The common neighbourhood of an `E0` pair in `F0` lies in the kept edge. -/
lemma E0_CNX {G : Finset (X × Sym2 (Fin m))} (b7 : Good1 compat G) (b5 : Good2 compat G)
    (d8 : KerProp compat G) (h0 : Fin m) (x0 : X) {τ : Finset (Sym2 (Fin m))}
    (hτ : τ ∈ BT3 compat G) {w : X} (hw : w ∈ (Ker G τ).erase (xpp G x0 τ)) :
    CNX G w (xpp G x0 τ) = τ ∧
    CNX (G \ Del3 compat G h0 x0) w (xpp G x0 τ) ⊆ {keepE compat G h0 τ} ∧
    keepE compat G h0 τ ∈ CNX (G \ Del3 compat G h0 x0) w (xpp G x0 τ) := by
  classical
  have g4 := (mem_filter.1 hτ).1
  have ht := BT_tri g4
  have a0 := ker_nonempty_of_BT3 hτ
  have cu := xpp_mem x0 a0
  have ir := Qw hw
  have sh := QS hw
  have n7 : CNX G w (xpp G x0 τ) = τ := CNX_eq_of_ker b7 ht ir cu sh
    ((d8 τ g4).1 _ ir _ cu sh)
  refine ⟨n7, ?_, ?_⟩
  · intro e he
    rw [mem_singleton]
    have h9 : e ∈ τ := n7 ▸ CNX_mono sdiff_subset _ _ he
    rw [mem_CNX] at he
    by_contra hk
    have := (mem_F0_tri b5 h0 x0 g4 h9).1 he.2
    exact this.2 ⟨hτ, rfl, hk⟩
  · have hk := keepE_mem (compat := compat) (G := G) h0 ht
    rw [mem_CNX, mem_F0_tri b5 h0 x0 g4 hk, mem_F0_tri b5 h0 x0 g4 hk]
    refine ⟨⟨mem_Ker.1 ir _ hk, λ h ↦ sh h.2.1⟩, ⟨mem_Ker.1 cu _ hk, λ h ↦ h.2.2 rfl⟩⟩

/-- `β`-pairs not in `E0s` keep their triangle. -/
lemma beta_F0 {G : Finset (X × Sym2 (Fin m))} (_hg1 : Good1 compat G) (b5 : Good2 compat G)
    (_hKP : KerProp compat G) (_hcs : ∀ a b, compat a b → compat b a) (h0 : Fin m) (x0 : X)
    {x x' : X} (hb : BetaPair compat G x x') (hE : s(x, x') ∉ E0s compat G x0) :
    CNX (G \ Del3 compat G h0 x0) x x' = CNX G x x' := by
  classical
  have g4 : CNX G x x' ∈ BT compat G := mem_BT.2 ⟨x, x', hb, rfl⟩
  obtain ⟨cu, gm⟩ := hb.mem_ker
  apply Subset.antisymm (CNX_mono sdiff_subset x x')
  intro e he
  rw [mem_CNX, mem_F0_tri b5 h0 x0 g4 he, mem_F0_tri b5 h0 x0 g4 he]
  rw [mem_CNX] at he
  refine ⟨⟨he.1, λ ⟨h3, hx, _⟩ ↦ ?_⟩, ⟨he.2, λ ⟨h3, hx, _⟩ ↦ ?_⟩⟩
  · apply hE; rw [mem_E0s]
    refine ⟨_, h3, x', Qs.2 ⟨λ h ↦ hb.1 (hx.trans h.symm), gm⟩, ?_⟩
    rw [Sym2.eq_swap, ← hx]
  · apply hE; rw [mem_E0s]
    exact ⟨_, h3, x, Qs.2 ⟨λ h ↦ hb.1 (h.trans hx.symm), cu⟩, by rw [← hx]⟩

end DL3

/- ## DL5: the structure after the pass -/

section DL5

variable {compat : X → X → Prop} (b0 : ∀ a b, compat a b → compat b a)
  {G : Finset (X × Sym2 (Fin m))} (b7 : Good1 compat G) (b5 : Good2 compat G)
  (d8 : KerProp compat G) (h0 : Fin m) (x0 : X) {Fn : Finset (X × Sym2 (Fin m))}
  (g0 : Fn ⊆ G \ Del3 compat G h0 x0)
  (k0  : ∀ x x', x ≠ x' → ¬ compat x x' → (CNX (G \ Del3 compat G h0 x0) x x').Nonempty →
    s(x, x') ∉ E0s compat G x0 → ∀ e ∈ CNX Fn x x', gS (CNX (G \ Del3 compat G h0 x0) x x') h0 ∉ e)

include b7 b5 d8 g0 k0 in
/-- Every surviving incompatible pair is a `β`-pair of `G`, surviving on `bc` or the kept edge. -/
lemma cn_Fn {x x' : X} (d6 : x ≠ x') (b6 : ¬ compat x x') {e : Sym2 (Fin m)}
    (he : e ∈ CNX Fn x x') :
    BetaPair compat G x x' ∧ e ∈ CNX G x x' ∧
      (s(x, x') ∈ E0s compat G x0 → e = keepE compat G h0 (CNX G x x')) ∧
      (s(x, x') ∉ E0s compat G x0 →
        e = s((triV h0 (CNX G x x')).2.1, (triV h0 (CNX G x x')).2.2)) := by
  classical
  set F0 := G \ Del3 compat G h0 x0
  have ep : e ∈ CNX F0 x x' := CNX_mono g0 x x' he
  have ak : e ∈ CNX G x x' := CNX_mono sdiff_subset x x' ep
  by_cases hE : s(x, x') ∈ E0s compat G x0
  · obtain ⟨τ, hτ, w, hw, hq⟩ := (mem_E0s x0).1 hE
    obtain ⟨n7, a7, -⟩ := E0_CNX b7 b5 d8 h0 x0 hτ hw
    have tj : CNX G x x' = CNX G w (xpp G x0 τ) ∧
        CNX F0 x x' = CNX F0 w (xpp G x0 τ) := by
      rcases Sym2.eq_iff.1 hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨CNX_comm _ _ _, CNX_comm _ _ _⟩
    have im := BT_tri (mem_filter.1 hτ).1
    have hτx : IsTri (CNX G x x') := by rw [tj.1, n7]; exact im
    refine ⟨⟨d6, b6, hτx⟩, ak, λ _ ↦ ?_, λ h ↦ absurd hE h⟩
    have := a7 (tj.2 ▸ ep)
    rw [mem_singleton] at this
    rw [tj.1, n7]; exact this
  · have a0 : (CNX F0 x x').Nonempty := ⟨e, ep⟩
    have ao := k0 x x' d6 b6 a0 hE e he
    by_cases ht : IsTri (CNX F0 x x')
    · obtain ⟨a, b, c, h1, h2, hS⟩ := ht
      have y4 : BetaPair compat F0 x x' := ⟨d6, b6, ⟨a, b, c, h1, h2, hS⟩⟩
      have wi : CNX G x x' = CNX F0 x x' := y4.of_sub sdiff_subset b7
      have jp := gS_tri h1 h2 hS h0
      rw [jp] at ao
      have gq := triV_spec h0 (show IsTri (CNX G x x') from wi ▸ ⟨a, b, c, h1, h2, hS⟩)
      obtain ⟨g1, g2, g3⟩ := gq
      have hv := verts_of_tri g1 g2 h1 h2 (g3.symm.trans (wi.trans hS))
      refine ⟨y4.mono_of_sub sdiff_subset b7, ak, λ h ↦ absurd h hE, λ _ ↦ ?_⟩
      rw [hv.2.1, hv.2.2]
      have hm := hS ▸ ep
      simp only [mem_tri] at hm
      rcases hm with rfl | rfl | rfl
      · exact absurd (ZH a b) ao
      · rfl
      · exact absurd (ZH a c) ao
    · exfalso
      have hg0 : Good1 compat F0 := b7.mono sdiff_subset
      rcases hg0 x x' d6 b6 with hs | ht'
      · exact ao (gS_star hs ht h0 e ep)
      · exact ht ht'

include b0 b7 b5 d8 g0 k0 in
/-- A non-compatible neighbourhood lies in the kernel of the `β`-triangle through `e`. -/
lemma yn_structure {e : Sym2 (Fin m)} (b6 : ¬ CompatSet compat (Nb Fn e)) :
    ∃ x x', x ∈ Nb Fn e ∧ x' ∈ Nb Fn e ∧ x ≠ x' ∧ ¬ compat x x' ∧
      BetaPair compat G x x' ∧ e ∈ CNX G x x' ∧ Nb Fn e ⊆ Ker G (CNX G x x') := by
  classical
  simp only [CompatSet, not_forall] at b6
  obtain ⟨x, hx, x', v4, d6, p9⟩ := b6
  have he : e ∈ CNX Fn x x' := by rw [mem_CNX]; exact ⟨(mem_Nb Fn).1 hx, (mem_Nb Fn).1 v4⟩
  obtain ⟨hb, ak, -, -⟩ := cn_Fn b7 b5 d8 h0 x0 g0 k0 d6 p9 he
  have g4 : CNX G x x' ∈ BT compat G := mem_BT.2 ⟨x, x', hb, rfl⟩
  obtain ⟨cu, gm⟩ := hb.mem_ker
  refine ⟨x, x', hx, v4, d6, p9, hb, ak, λ v hv ↦ ?_⟩
  by_cases sk : v = x
  · rw [sk]; exact cu
  by_cases md : v = x'
  · rw [md]; exact gm
  have z7 : ∀ w, w ∈ Nb Fn e → v ≠ w → ¬ compat v w → v ∈ Ker G (CNX G x x') := by
    intro w hw it a91
    have h9 : e ∈ CNX Fn v w := by rw [mem_CNX]; exact ⟨(mem_Nb Fn).1 hv, (mem_Nb Fn).1 hw⟩
    obtain ⟨e6, b22, -, -⟩ := cn_Fn b7 b5 d8 h0 x0 g0 k0 it a91 h9
    have d7 : CNX G v w ∈ BT compat G := mem_BT.2 ⟨v, w, e6, rfl⟩
    have a4 := BT_disj b5 d7 g4 ⟨e, mem_inter.2 ⟨b22, ak⟩⟩
    rw [← a4]; exact e6.mem_ker.1
  by_cases da : compat v x
  · by_cases am : compat v x'
    · exfalso
      exact (d8 _ g4).2.2 ⟨x, cu, x', gm, v, d6, Ne.symm sk, md, b0 _ _ da, am⟩
    · exact z7 x' v4 md am
  · exact z7 x hx sk da

include b0 b7 b5 d8 g0 k0 in
/-- A non-compatible neighbourhood is exactly a `β`-pair. -/
lemma yn_pair {e : Sym2 (Fin m)} (b6 : ¬ CompatSet compat (Nb Fn e)) :
    ∃ x x', Nb Fn e = {x, x'} ∧ BetaPair compat G x x' ∧ e ∈ CNX G x x' := by
  classical
  obtain ⟨x, x', hx, v4, d6, p9, hb, ak, a7⟩ :=
    yn_structure b0 b7 b5 d8 h0 x0 g0 k0 b6
  refine ⟨x, x', ?_, hb, ak⟩
  set τ := CNX G x x' with wy
  have g4 : τ ∈ BT compat G := mem_BT.2 ⟨x, x', hb, rfl⟩
  have hK3 := (d8 τ g4).2.1
  have d3 : ({x, x'} : Finset X) ⊆ Nb Fn e := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  by_contra a88
  have i6 : ({x, x'} : Finset X).card < (Nb Fn e).card :=
    card_lt_card (Xc d3 (Ne.symm a88))
  rw [QM d6] at i6
  have hN3 : (Nb Fn e).card = 3 := by have := Qb a7; omega
  have kq : Nb Fn e = Ker G τ := Ql a7 (by omega)
  have zo : τ ∈ BT3 compat G := mem_filter.2 ⟨g4, by rw [← kq, hN3]⟩
  have b63 := ker_nonempty_of_BT3 zo
  set z := xpp G x0 τ
  have hz : z ∈ Ker G τ := xpp_mem x0 b63
  
  have b82 : 1 < ((Ker G τ).erase z).card := by
    rw [Qj hz, ← kq, hN3]; norm_num
  obtain ⟨y₁, zw, y₂, zv, hy⟩ := Zj.1 b82
  have mc := Qw zw
  have mb := Qw zv
  have i8 := (d8 τ g4).1 _ mc _ mb hy
  have n7 : CNX G y₁ y₂ = τ := CNX_eq_of_ker b7 (BT_tri g4) mc mb hy i8
  have hE : s(y₁, y₂) ∉ E0s compat G x0 := by
    intro hE
    obtain ⟨σ, hσ, w, hw, hq⟩ := (mem_E0s x0).1 hE
    obtain ⟨uh, -, -⟩ := E0_CNX b7 b5 d8 h0 x0 hσ hw
    have zp : σ = τ := by
      rw [← uh, ← n7]
      rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, CNX_comm]
    rcases Sym2.eq_iff.1 hq with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact QS zv (by rw [h2, zp])
    · exact QS zw (by rw [h1, zp])
  have hey : e ∈ CNX Fn y₁ y₂ := by
    rw [mem_CNX]
    exact ⟨(mem_Nb Fn).1 (kq ▸ mc), (mem_Nb Fn).1 (kq ▸ mb)⟩
  obtain ⟨-, -, -, g7⟩ := cn_Fn b7 b5 d8 h0 x0 g0 k0 hy i8 hey
  have ut := g7 hE
  rw [n7] at ut
  have hzF : (z, e) ∈ G \ Del3 compat G h0 x0 := g0 ((mem_Nb Fn).1 (kq ▸ hz))
  have heτ : e ∈ τ := wy ▸ ak
  have := ((mem_F0_tri b5 h0 x0 g4 heτ).1 hzF).2
  apply this
  refine ⟨zo, rfl, ?_⟩
  rw [ut]
  exact (keepE_ne_bc h0 (BT_tri g4)).symm

include b0 b7 b5 d8 g0 k0 in
/-- Which edges of a `β`-triangle can carry a non-compatible neighbourhood. -/
lemma tri_status {τ : Finset (Sym2 (Fin m))} (hτ : τ ∈ BT compat G) {e : Sym2 (Fin m)}
    (he : e ∈ τ) (b6 : ¬ CompatSet compat (Nb Fn e)) :
    e = s((triV h0 τ).2.1, (triV h0 τ).2.2) ∨
      (τ ∈ BT3 compat G ∧ e = keepE compat G h0 τ) := by
  classical
  obtain ⟨x, x', hx, v4, d6, p9, hb, ak, -⟩ :=
    yn_structure b0 b7 b5 d8 h0 x0 g0 k0 b6
  have d7 : CNX G x x' ∈ BT compat G := mem_BT.2 ⟨x, x', hb, rfl⟩
  have a4 : CNX G x x' = τ := BT_disj b5 d7 hτ ⟨e, mem_inter.2 ⟨ak, he⟩⟩
  have h9 : e ∈ CNX Fn x x' := by rw [mem_CNX]; exact ⟨(mem_Nb Fn).1 hx, (mem_Nb Fn).1 v4⟩
  obtain ⟨-, -, hk, g7⟩ := cn_Fn b7 b5 d8 h0 x0 g0 k0 d6 p9 h9
  rw [a4] at hk g7
  by_cases hE : s(x, x') ∈ E0s compat G x0
  · right
    refine ⟨?_, hk hE⟩
    obtain ⟨σ, hσ, w, hw, hq⟩ := (mem_E0s x0).1 hE
    obtain ⟨uh, -, -⟩ := E0_CNX b7 b5 d8 h0 x0 hσ hw
    have : σ = τ := by
      rw [← uh, ← a4]
      rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, CNX_comm]
    rw [← this]; exact hσ
  · exact Or.inl (g7 hE)

/-- The "moreover" alternative for a triangle. -/
def Moreover (compat : X → X → Prop) (N : Sym2 (Fin m) → Finset X) (a b c : Fin m) : Prop :=
  (N s(a, b)).card ≤ 1 ∨ (N s(b, c)).card ≤ 1 ∨ (N s(a, c)).card ≤ 1 ∨
    (CompatSet compat (N s(a, b)) ∧ CompatSet compat (N s(b, c))) ∨
    (CompatSet compat (N s(a, b)) ∧ CompatSet compat (N s(a, c))) ∨
    (CompatSet compat (N s(b, c)) ∧ CompatSet compat (N s(a, c)))

omit [Fintype X] in
lemma card_le_one_of_compat {A B : Finset X} (hA : CompatSet compat A)
    (hB : ¬ HasCompatPair compat B) (h : A ⊆ B) : A.card ≤ 1 := by
  rw [Z3]
  intro u hu v hv
  by_contra f4
  exact hB ⟨u, h hu, v, h hv, f4, hA u hu v hv f4⟩

open scoped Classical in
lemma keepE_eq (h0 : Fin m) (G : Finset (X × Sym2 (Fin m))) (τ : Finset (Sym2 (Fin m))) :
    keepE compat G h0 τ = if HasCompatPair compat (Nb G s((triV h0 τ).1, (triV h0 τ).2.1)) then
      s((triV h0 τ).1, (triV h0 τ).2.1) else s((triV h0 τ).1, (triV h0 τ).2.2) := by
  classical
  unfold keepE; congr 1

include b0 b7 b5 d8 g0 k0 in
lemma moreover_Fn {τ : Finset (Sym2 (Fin m))} (hτ : τ ∈ BT compat G)
    (hU : ¬ (τ ∈ BT3 compat G ∧
      HasCompatPair compat (Nb G s((triV h0 τ).1, (triV h0 τ).2.1)) ∧
      ¬ CompatSet compat (Nb Fn s((triV h0 τ).1, (triV h0 τ).2.1)))) :
    Moreover compat (Nb Fn) (triV h0 τ).1 (triV h0 τ).2.1 (triV h0 τ).2.2 := by
  classical
  obtain ⟨h1, h2, h3⟩ := triV_spec h0 (BT_tri hτ)
  set a := (triV h0 τ).1
  set b := (triV h0 τ).2.1
  set c := (triV h0 τ).2.2
  have a8 : s(a, b) ∈ τ := by rw [h3]; simp [tri]
  have i0 : s(a, c) ∈ τ := by rw [h3]; simp [tri]
  have n1 : s(a, b) ≠ s(b, c) := by intro h; rw [Sym2.eq_iff] at h; omega
  have n2 : s(a, c) ≠ s(b, c) := by intro h; rw [Sym2.eq_iff] at h; omega
  have n3 : s(a, b) ≠ s(a, c) := by intro h; rw [Sym2.eq_iff] at h; omega
  have hk := keepE_eq (compat := compat) h0 G τ
  have st := λ {e} (he : e ∈ τ) (b6 : ¬ CompatSet compat (Nb Fn e)) ↦
    tri_status b0 b7 b5 d8 h0 x0 g0 k0 hτ he b6
  unfold Moreover
  by_cases ww : τ ∈ BT3 compat G
  · by_cases pb : HasCompatPair compat (Nb G s(a, b))
    · rw [if_pos pb] at hk
      have cac : CompatSet compat (Nb Fn s(a, c)) := by
        by_contra hn
        rcases st i0 hn with h | ⟨-, h⟩
        · exact n2 h
        · exact n3 (hk ▸ h).symm
      have cab : CompatSet compat (Nb Fn s(a, b)) := by
        by_contra hn
        exact hU ⟨ww, pb, hn⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cab, cac⟩))))
    · rw [if_neg pb] at hk
      have cab : CompatSet compat (Nb Fn s(a, b)) := by
        by_contra hn
        rcases st a8 hn with h | ⟨-, h⟩
        · exact n1 h
        · exact n3 (hk ▸ h)
      left
      exact card_le_one_of_compat cab pb (Nb_mono (g0.trans sdiff_subset) _)
  · have cab : CompatSet compat (Nb Fn s(a, b)) := by
      by_contra hn
      rcases st a8 hn with h | ⟨h, -⟩
      · exact n1 h
      · exact ww h
    have cac : CompatSet compat (Nb Fn s(a, c)) := by
      by_contra hn
      rcases st i0 hn with h | ⟨h, -⟩
      · exact n2 h
      · exact ww h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cab, cac⟩))))

omit [Fintype X] [DecidableEq X] in
lemma triV_edges (h0 : Fin m) {τ : Finset (Sym2 (Fin m))} (h : IsTri τ) :
    s((triV h0 τ).1, (triV h0 τ).2.1) ∈ τ ∧ s((triV h0 τ).2.1, (triV h0 τ).2.2) ∈ τ ∧
      s((triV h0 τ).1, (triV h0 τ).2.2) ∈ τ := by
  obtain ⟨h1, h2, h3⟩ := triV_spec h0 h
  rcases hT : triV h0 τ with ⟨a, b, c⟩
  rw [hT] at h1 h2 h3
  simp only at h1 h2 h3 ⊢
  rw [h3]; simp [tri]

include b0 b7 b5 d8 g0 k0 in
/-- The final edge exchange. -/
theorem exchange : ∃ Fs ⊆ G, Fn.card ≤ Fs.card ∧
    (∀ e, CompatSet compat (Nb Fs e) ∨
      ∃ x x', Nb Fs e = {x, x'} ∧ BetaPair compat G x x' ∧ e ∈ CNX G x x') ∧
    (∀ τ ∈ BT compat G, Moreover compat (Nb Fs) (triV h0 τ).1 (triV h0 τ).2.1 (triV h0 τ).2.2) ∧
    (∀ e, (∀ τ ∈ BT compat G, e ∉ τ) → Nb Fs e = Nb Fn e) := by
  classical
  have : Nonempty X := ⟨x0⟩
  set abE : Finset (Sym2 (Fin m)) → Sym2 (Fin m) := λ τ ↦ s((triV h0 τ).1, (triV h0 τ).2.1)
    with b36
  set Unres := (BT3 compat G).filter (λ τ ↦ HasCompatPair compat (Nb G (abE τ)) ∧
    ¬ CompatSet compat (Nb Fn (abE τ))) with d47
  have y6 : ∀ τ ∈ Unres, τ ∈ BT compat G := λ τ h ↦ (mem_filter.1 (mem_filter.1 h).1).1
  have ah : ∀ τ ∈ BT compat G, abE τ ∈ τ := by
    intro τ hτ
    exact (triV_edges h0 (BT_tri hτ)).1
  have cl : ∀ τ ∈ Unres, ∀ τ' ∈ BT compat G, abE τ ∈ τ' → τ = τ' := λ τ h τ' h' hm ↦
    BT_disj b5 (y6 τ h) h' ⟨abE τ, mem_inter.2 ⟨ah τ (y6 τ h), hm⟩⟩
  have d3 : ∀ τ ∈ Unres, ∃ uv : X × X, uv.1 ∈ Nb G (abE τ) ∧ uv.2 ∈ Nb G (abE τ) ∧
      uv.1 ≠ uv.2 ∧ compat uv.1 uv.2 := by
    intro τ h
    obtain ⟨u, hu, v, hv, f4, hc⟩ := (mem_filter.1 h).2.1
    exact ⟨(u, v), hu, hv, f4, hc⟩
  choose! UV vi using d3
  set U : Finset (Sym2 (Fin m)) → Finset X := λ τ ↦ {(UV τ).1, (UV τ).2} with ig
  set Rem := Unres.biUnion (λ τ ↦ Nb Fn (abE τ) ×ˢ {abE τ}) with vw
  set Add := Unres.biUnion (λ τ ↦ U τ ×ˢ {abE τ}) with nx
  set Fs := (Fn \ Rem) ∪ Add with d0
  have b71 : Fn ⊆ G := g0.trans sdiff_subset
  
  have hNU : ∀ τ ∈ Unres, Nb Fs (abE τ) = U τ := by
    intro τ hτ
    ext z
    simp only [mem_Nb, d0, mem_union, mem_sdiff, vw, nx, mem_biUnion, mem_product,
      mem_singleton]
    constructor
    · rintro (⟨hz, e5⟩ | ⟨τ', d7, hz, he⟩)
      · exact absurd ⟨τ, hτ, hz, rfl⟩ e5
      · have := cl τ' d7 τ (y6 τ hτ) (he ▸ ah τ (y6 τ hτ))
        rw [this] at hz; exact hz
    · intro hz; exact Or.inr ⟨τ, hτ, hz, rfl⟩
  have dr : ∀ e, (∀ τ ∈ Unres, e ≠ abE τ) → Nb Fs e = Nb Fn e := by
    intro e he
    ext z
    simp only [mem_Nb, d0, mem_union, mem_sdiff, vw, nx, mem_biUnion, mem_product,
      mem_singleton]
    constructor
    · rintro (⟨hz, -⟩ | ⟨τ', d7, -, h9⟩)
      · exact hz
      · exact absurd h9 (he τ' d7)
    · intro hz; exact Or.inl ⟨hz, λ ⟨τ', d7, _, h9⟩ ↦ he τ' d7 h9⟩
  have pk : ∀ τ ∈ Unres, CompatSet compat (U τ) := by
    intro τ hτ a ha b hb a8
    obtain ⟨-, -, a0, hc⟩ := vi τ hτ
    simp only [ig, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl a8
    · exact hc
    · exact b0 _ _ hc
    · exact absurd rfl a8
  refine ⟨Fs, ?_, ?_, ?_, ?_, ?_⟩
  · apply Zw (ZB.trans b71)
    rintro ⟨z, e⟩ hp
    obtain ⟨τ, hτ, hp⟩ := mem_biUnion.1 hp
    rw [mem_product, mem_singleton] at hp
    obtain ⟨hz, he⟩ := hp
    simp only at hz he
    subst he
    obtain ⟨h1, h2, -, -⟩ := vi τ hτ
    simp only [ig, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_Nb G).1 h1
    · exact (mem_Nb G).1 h2
  · 
    have s3 : Disjoint (Fn \ Rem) Add := by
      rw [Qe]
      intro p hp je
      obtain ⟨τ, hτ, je⟩ := mem_biUnion.1 je
      rw [mem_product, mem_singleton] at je
      apply (mem_sdiff.1 hp).2
      refine mem_biUnion.2 ⟨τ, hτ, mem_product.2 ⟨?_, mem_singleton.2 je.2⟩⟩
      rw [mem_Nb, ← je.2]
      exact (mem_sdiff.1 hp).1
    have a6 : Fs.card = (Fn \ Rem).card + Add.card := Q2 s3
    have h1 : Fn.card ≤ (Fn \ Rem).card + Rem.card := by
      have := Qu Fn Rem
      have h2 := Qb (inter_subset_right (s₁ := Fn) (s₂ := Rem))
      omega
    have h2 : Rem.card ≤ ∑ _τ ∈ Unres, 2 := by
      calc Rem.card ≤ ∑ τ ∈ Unres, (Nb Fn (abE τ) ×ˢ {abE τ}).card := card_biUnion_le
        _ ≤ _ := by
            apply Qf
            intro τ hτ
            rw [QF, card_singleton, mul_one]
            obtain ⟨x, x', cs, hb, -⟩ :=
              yn_pair b0 b7 b5 d8 h0 x0 g0 k0 (mem_filter.1 hτ).2.2
            rw [cs]; exact card_le_two
    have h3 : Add.card = ∑ _τ ∈ Unres, 2 := by
      rw [nx, card_biUnion]
      · apply Qo rfl
        intro τ hτ
        rw [QF, card_singleton, mul_one, ig]
        exact QM (vi τ hτ).2.2.1
      · intro τ hτ τ' d7 a0
        rw [Function.onFun, Qe]
        intro p hp q9
        rw [mem_product, mem_singleton] at hp q9
        apply a0
        exact cl τ hτ τ' (y6 τ' d7) (hp.2 ▸ q9.2 ▸ ah τ' (y6 τ' d7))
    omega
  · intro e
    by_cases he : ∃ τ ∈ Unres, e = abE τ
    · obtain ⟨τ, hτ, rfl⟩ := he
      left; rw [hNU τ hτ]; exact pk τ hτ
    · push Not at he
      rw [dr e he]
      by_cases hc : CompatSet compat (Nb Fn e)
      · exact Or.inl hc
      · exact Or.inr (yn_pair b0 b7 b5 d8 h0 x0 g0 k0 hc)
  · intro τ hτ
    obtain ⟨t1, t2, t3⟩ := triV_spec h0 (BT_tri hτ)
    have bp : ∀ e ∈ τ, (∀ τ' ∈ Unres, e ≠ abE τ') ∨ τ ∈ Unres ∧ e = abE τ := by
      intro e he
      by_cases g9 : ∃ τ' ∈ Unres, e = abE τ'
      · obtain ⟨τ', d7, rfl⟩ := g9
        have := cl τ' d7 τ hτ he
        subst this
        exact Or.inr ⟨d7, rfl⟩
      · push Not at g9; exact Or.inl g9
    by_cases hU : τ ∈ Unres
    · 
      set a := (triV h0 τ).1
      set b := (triV h0 τ).2.1
      set c := (triV h0 τ).2.2
      have i0 : s(a, c) ∈ τ := by rw [t3]; simp [tri]
      have n3 : s(a, b) ≠ s(a, c) := by intro h; rw [Sym2.eq_iff] at h; omega
      have n2 : s(a, c) ≠ s(b, c) := by intro h; rw [Sym2.eq_iff] at h; omega
      have ux : ∀ τ' ∈ Unres, s(a, c) ≠ abE τ' := by
        rcases bp _ i0 with h | ⟨-, h⟩
        · exact h
        · exact absurd h n3.symm
      have cab : CompatSet compat (Nb Fs s(a, b)) := by
        have := hNU τ hU; simp only [b36] at this; rw [this]; exact pk τ hU
      have cac : CompatSet compat (Nb Fs s(a, c)) := by
        rw [dr _ ux]
        by_contra hn
        rcases tri_status b0 b7 b5 d8 h0 x0 g0 k0 hτ i0 hn with h | ⟨-, h⟩
        · exact n2 h
        · have hk := keepE_eq (compat := compat) h0 G τ
          rw [if_pos (mem_filter.1 hU).2.1] at hk
          exact n3 (hk ▸ h).symm
      unfold Moreover
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cab, cac⟩))))
    · have t5 : ∀ e ∈ τ, Nb Fs e = Nb Fn e := by
        intro e he
        rcases bp e he with h | ⟨h, -⟩
        · exact dr e h
        · exact absurd h hU
      have jh := moreover_Fn b0 b7 b5 d8 h0 x0 g0 k0 hτ (by
        intro ⟨h1, h2, h3⟩
        exact hU (mem_filter.2 ⟨h1, h2, h3⟩))
      obtain ⟨e1, e2, e3⟩ := triV_edges h0 (BT_tri hτ)
      unfold Moreover at jh ⊢
      rw [t5 _ e1, t5 _ e2, t5 _ e3]
      exact jh
  · intro e he
    exact dr e (λ τ' d7 h ↦ he τ' (y6 τ' d7) (h ▸ ah τ' (y6 τ' d7)))

end DL5

/- ## The deletion lemma -/

section Main

variable {compat : X → X → Prop}

lemma G3_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) {q : Sym2 (Fin m)} {w : Fin m}
    (hw : G3 compat F q w) : G3 compat F' q w := by
  intro u v y hq h1 h2 h3 a ha b hb a8
  exact hw u v y hq h1 h2 h3 a (QG (Nb_mono h _) (Nb_mono h _) ha) b
    (QG (Nb_mono h _) (Nb_mono h _) hb) a8

lemma YDiag_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) {u v : Fin m}
    (hd : YDiag F' u v) : YDiag F u v := by
  obtain ⟨y, hy⟩ := hd
  exact ⟨y, hy.trans (Qb (QG (Nb_mono h _) (Nb_mono h _)))⟩

lemma alphaO_mono {F F' : Finset (X × Sym2 (Fin m))} (h : F' ⊆ F) :
    alphaO compat F' ⊆ alphaO compat F := by
  classical
  intro p hp
  simp only [alphaO, mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, λ hs ↦ hp.2.2 (star_mono' (CNX_mono h _ _) hs)⟩

lemma card_sym2_image_le {α : Type*} [Fintype α] [DecidableEq α] (P : α × α → Prop)
    [DecidablePred P] :
    (((univ : Finset α).offDiag.filter P).image (λ p ↦ s(p.1, p.2))).card ≤
      (Fintype.card α).choose 2 := by
  calc _ ≤ ((univ : Finset α).offDiag.image (λ p ↦ s(p.1, p.2))).card :=
        Qb (image_subset_image (Q6 _ _))
    _ = (Fintype.card α).choose 2 := by
        rw [← card_univ]
        convert Sym2.card_image_offDiag (univ : Finset α) using 3
        rfl

/-- **The deletion lemma** (HMY Lemma 3.1 / `lem:3-graph-deletion`), with explicit constants. -/
theorem deletion_lemma (b0 : ∀ a b, compat a b → compat b a) {D : ℕ}
    (hD : ∀ x, (cnb compat x).card ≤ D) (F : Finset (X × Sym2 (Fin m)))
    (j9 : ∀ p ∈ F, ¬ p.2.IsDiag) (b7 : Good1 compat F) (b5 : Good2 compat F)
    (el : ∀ u v, u ≠ v → YDiag F u v → ∃ w, G3 compat F s(u, v) w) (h0 : Fin m) (x0 : X) :
    ∃ Fs ⊆ F, F.card ≤ Fs.card + (Fintype.card X).choose 2 + m.choose 2 +
        9 * (Fintype.card X * (alphaO compat F).card) + 10 * (Fintype.card X * D * D) +
        m * (D * (alphaO compat F).card) ∧
      (∀ e, CompatSet compat (Nb Fs e) ∨
        ∃ x x', Nb Fs e = {x, x'} ∧ BetaPair compat F x x' ∧ e ∈ CNX F x x') ∧
      (∀ x x' a b c, BetaPair compat F x x' → a < b → b < c → CNX F x x' = tri a b c →
        Moreover compat (Nb Fs) a b c) := by
  classical
  set F1 := stage1 compat F
  set F2 := stage2 compat F1
  set G := stage3 compat F2 with e32
  have f9 : G ⊆ F := (stage3_sub _).trans ((stage2_sub _).trans (stage1_sub _))
  have cf : Good1 compat G := b7.mono f9
  have en : Good2 compat G := b5.mono f9 b7
  have d8 : KerProp compat G := by
    intro σ hσ
    obtain ⟨p, q, b8, rfl⟩ := mem_BT.1 hσ
    exact stage3_ker b0 b7 b8
  set F0 := G \ Del3 compat G h0 x0 with hF0
  set E0 := E0s compat G x0 with kw
  have cr : F0 ⊆ G := sdiff_subset
  have a90 : ∀ p ∈ F0, ¬ p.2.IsDiag := λ p hp ↦ j9 p (f9 (cr hp))
  have b13 : Good1 compat F0 := cf.mono cr
  have b09 : ∀ u v, u ≠ v → YDiag F0 u v → ∃ w, G3 compat F0 s(u, v) w := by
    intro u v f4 hd
    obtain ⟨w, hw⟩ := el u v f4 (YDiag_mono (cr.trans f9) hd)
    exact ⟨w, G3_mono (cr.trans f9) hw⟩
  have wo : ∀ x x', s(x, x') ∈ E0 → (CNX F0 x x').card ≤ 1 := by
    intro x x' hq
    obtain ⟨τ, hτ, w, hw, he⟩ := (mem_E0s x0).1 hq
    obtain ⟨-, a7, -⟩ := E0_CNX cf en d8 h0 x0 hτ hw
    have : CNX F0 x x' = CNX F0 w (xpp G x0 τ) := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact CNX_comm _ _ _
    rw [this]
    exact (Qb a7).trans (by simp)
  have kv : E0 ⊆ CXI compat F0 := by
    intro q hq
    obtain ⟨τ, hτ, w, hw, rfl⟩ := (mem_E0s x0).1 hq
    obtain ⟨-, -, hk⟩ := E0_CNX cf en d8 h0 x0 hτ hw
    have g4 := (mem_filter.1 hτ).1
    have a0 := ker_nonempty_of_BT3 hτ
    exact (mem_CXI b0).2 ⟨QS hw, (d8 _ g4).1 _ (Qw hw) _
      (xpp_mem x0 a0) (QS hw), ⟨_, hk⟩⟩
  obtain ⟨Fn, px, j4, b70⟩ := pass b0 F0 E0 h0 a90
    (λ x x' h1 h2 ↦ b13 x x' h1 h2) b09 wo m Xi
  have k0 : ∀ x x', x ≠ x' → ¬ compat x x' → (CNX F0 x x').Nonempty →
      s(x, x') ∉ E0 → ∀ e ∈ CNX Fn x x', gS (CNX F0 x x') h0 ∉ e :=
    λ x x' h1 h2 h3 h4 ↦ b70 x x' h1 h2 h3 h4 (gS _ h0).isLt
  obtain ⟨Fs, b69, wl, hS, hM, k8⟩ := exchange b0 cf en d8 h0 x0 px k0
  refine ⟨Fs, b69.trans f9, ?_, ?_, ?_⟩
  · 
    have c1 := stage1_cost (compat := compat) F
    have c2 := stage2_cost b0 b7
    have c3 := stage3_cost b0 hD b7
    have c4 := dl3_cost cf en d8 h0 x0
    have mz : (univ : Finset (Fin m)).filter (·.val < m) = univ := by
      ext j; simp
    rw [mz, sum_add_distrib, sum_add_distrib] at j4
    have c6 := sum_TX b0 F0 E0 h0
    have c7 := sum_TY (compat := compat) F0 h0
    have c8 := T_sum hD F0
    have c9 : (CXI compat F0 \ E0).card + E0.card = (CXI compat F0).card := by
      rw [Qq kv]; have := Qb kv; omega
    have c10 : (CXI compat F0).card ≤ (CXI compat F2).card :=
      Qb ((CXI_mono b0 cr).trans (CXI_mono b0 (stage3_sub _)))
    have c11 : (CXI compat F1).card ≤ (Fintype.card X).choose 2 :=
      (Qb (CXI_mono b0 (stage1_sub F))).trans (card_sym2_image_le _)
    have c12 : (DYs F0).card ≤ m.choose 2 := by
      have := card_sym2_image_le (α := Fin m) (λ p ↦ YDiag F0 p.1 p.2)
      simpa [DYs, Fintype.card_fin] using this
    have c13 : (alphaO compat F0).card ≤ (alphaO compat F).card :=
      Qb (alphaO_mono (cr.trans f9))
    have c14 : m * (D * (alphaO compat F0).card) ≤ m * (D * (alphaO compat F).card) :=
      Qd _ (Qd _ c13)
    have s1 : F.card + (CXI compat F2).card ≤ G.card + (CXI compat F1).card +
        9 * (Fintype.card X * (alphaO compat F).card) + 9 * (Fintype.card X * D * D) := by
      have a1 : F.card ≤ F1.card + 9 * (Fintype.card X * (alphaO compat F).card) := c1
      have a2 : F1.card + (CXI compat F2).card ≤ F2.card + (CXI compat F1).card := c2
      have a3 : F2.card ≤ G.card + 9 * (Fintype.card X * D * D) := c3
      omega
    have pd : F0.card ≤ Fn.card + (∑ j : Fin m, (TX compat F0 E0 h0 j).card +
        ∑ j : Fin m, (TY compat F0 h0 j).card + ∑ j : Fin m, (Tset (Lk F0 j) compat).card) := j4
    have s2 : F0.card ≤ Fn.card + (CXI compat F0 \ E0).card + (DYs F0).card +
        (Fintype.card X * D * D + m * (D * (alphaO compat F0).card)) := by
      calc F0.card ≤ _ := pd
        _ ≤ Fn.card + ((CXI compat F0 \ E0).card + (DYs F0).card +
            (Fintype.card X * D * D + m * (D * (alphaO compat F0).card))) := by
          gcongr
        _ = _ := by ring
    have b4 : G.card ≤ F0.card + E0.card := c4
    have b9 : (CXI compat F0 \ E0).card + E0.card = (CXI compat F0).card := c9
    have b10 : (CXI compat F0).card ≤ (CXI compat F2).card := c10
    have b11 : (CXI compat F1).card ≤ (Fintype.card X).choose 2 := c11
    have b12 : (DYs F0).card ≤ m.choose 2 := c12
    have b14 : m * (D * (alphaO compat F0).card) ≤ m * (D * (alphaO compat F).card) := c14
    have b15 : Fn.card ≤ Fs.card := wl
    omega
  · intro e
    rcases hS e with h | ⟨x, x', cs, hb, he⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, x', cs, hb.mono_of_sub f9 b7, ?_⟩
      exact CNX_mono f9 x x' he
  · intro x x' a b c hb h1 h2 hτ
    by_cases kx : tri a b c ∈ BT compat G
    · have hM' := hM _ kx
      obtain ⟨t1, t2, t3⟩ := triV_spec h0 (BT_tri kx)
      have hv := verts_of_tri t1 t2 h1 h2 t3.symm
      rw [hv.1, hv.2.1, hv.2.2] at hM'
      exact hM'
    · 
      have e5 : ∀ e ∈ tri a b c, ∀ τ' ∈ BT compat G, e ∉ τ' := by
        intro e he τ' d7 h9
        obtain ⟨p, q, b8, rfl⟩ := mem_BT.1 d7
        have hF : CNX F p q = CNX G p q := b8.of_sub f9 b7
        have := b5 x x' p q hb (b8.mono_of_sub f9 b7)
          ⟨e, mem_inter.2 ⟨hτ ▸ he, hF ▸ h9⟩⟩
        apply kx
        rw [← hτ, this, hF]
        exact mem_BT.2 ⟨p, q, b8, rfl⟩
      have af : ∀ e ∈ tri a b c, CompatSet compat (Nb Fs e) := by
        intro e he
        rw [k8 e (e5 e he)]
        by_contra hn
        obtain ⟨y, y', -, -, -, -, e6, h9, -⟩ :=
          yn_structure b0 cf en d8 h0 x0 px k0 hn
        exact e5 e he _ (mem_BT.2 ⟨y, y', e6, rfl⟩) h9
      unfold Moreover
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨af _ (by simp [tri]), af _ (by simp [tri])⟩)))

end Main

end OMA_DL

/-
# Erdős 643, CN-stability: the projection to a bipartite 3-graph (HMY §5.2)
-/

namespace OMA_H2

open Finset OMA_DL

variable {n : ℕ}

/- ## Intersecting graphs are stars or triangles -/

lemma tri_perm_ab (a b c : Fin n) : tri a b c = tri b a c := by
  ext e; simp only [tri, mem_insert, mem_singleton]
  constructor <;> rintro (h | h | h) <;> simp_all [Sym2.eq_swap]

lemma tri_perm_bc (a b c : Fin n) : tri a b c = tri a c b := by
  ext e; simp only [tri, mem_insert, mem_singleton]
  constructor <;> rintro (h | h | h) <;> simp_all [Sym2.eq_swap]

lemma isTri_of_distinct {a b c : Fin n} (a8 : a ≠ b) (g7 : b ≠ c) (i0 : a ≠ c) :
    IsTri (tri a b c) := by
  rcases Zy a8 with h1 | h1 <;> rcases Zy g7 with h2 | h2 <;>
    rcases Zy i0 with h3 | h3
  · exact ⟨a, b, c, h1, h2, rfl⟩
  · exact absurd (h1.trans h2) (not_lt.2 h3.le)
  · exact ⟨a, c, b, h3, h2, tri_perm_bc a b c⟩
  · exact ⟨c, a, b, h3, h1, by rw [tri_perm_bc, tri_perm_ab, tri_perm_bc]⟩
  · exact ⟨b, a, c, h1, h3, tri_perm_ab a b c⟩
  · exact ⟨b, c, a, h2, h3, by rw [tri_perm_ab, tri_perm_bc]⟩
  · exact absurd (h2.trans h1) (not_lt.2 h3.le)
  · exact ⟨c, b, a, h2, h1, by rw [tri_perm_ab, tri_perm_bc, tri_perm_ab]⟩

lemma exists_other {e : Sym2 (Fin n)} {a : Fin n} (h : a ∈ e) : ∃ b, e = s(a, b) := by
  obtain ⟨b, hb⟩ := Xx.1 h
  exact ⟨b, hb⟩

/-- An intersecting family of edges is a star or a triangle. -/
lemma star_or_tri (h0 : Fin n) (S : Finset (Sym2 (Fin n))) (j9 : ∀ e ∈ S, ¬ e.IsDiag)
    (hint : ∀ e ∈ S, ∀ e' ∈ S, ∃ z, z ∈ e ∧ z ∈ e') : IsStarE S ∨ IsTri S := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨e0, v6⟩
  · left; exact ⟨h0, by simp [hS]⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := ZO e0
  change s(a, b) ∈ S at v6
  have a8 : a ≠ b := λ h ↦ j9 _ v6 (by simp [h])
  by_cases ha : ∀ e ∈ S, a ∈ e
  · exact Or.inl ⟨a, ha⟩
  by_cases hb : ∀ e ∈ S, b ∈ e
  · exact Or.inl ⟨b, hb⟩
  push Not at ha hb
  obtain ⟨e1, al, nl⟩ := ha
  obtain ⟨e2, oz, nh⟩ := hb
  obtain ⟨z1, k7, rt⟩ := hint e1 al _ v6
  have a54 : z1 = b := by
    rw [QT] at rt
    rcases rt with rfl | rfl
    · exact absurd k7 nl
    · rfl
  subst a54
  obtain ⟨c, rfl⟩ := exists_other k7
  obtain ⟨z2, m7, rs⟩ := hint e2 oz _ v6
  have a53 : z2 = a := by
    rw [QT] at rs
    rcases rs with rfl | rfl
    · rfl
    · exact absurd m7 nh
  subst a53
  obtain ⟨d, rfl⟩ := exists_other m7
  have x9 : c ≠ z2 := λ h ↦ nl (by simp [h])
  have bt : c ≠ z1 := λ h ↦ j9 _ al (by simp [h])
  have hdb : d ≠ z1 := λ h ↦ nh (by simp [h])
  obtain ⟨z3, zu, rr⟩ := hint _ al _ oz
  simp only [QT] at zu rr nl nh
  have v7 : c = d := by
    rcases zu with rfl | rfl <;> rcases rr with h | h
    · exact absurd h a8.symm
    · exact absurd h hdb.symm
    · exact absurd h x9
    · exact h
  subst v7
  set a := z2
  set b := z1
  have a7 : S ⊆ tri a b c := by
    intro f hf
    obtain ⟨⟨p, q⟩, rfl⟩ := ZO f
    change s(p, q) ∈ S at hf
    obtain ⟨y0, iq, av⟩ := hint _ hf _ v6
    obtain ⟨y1, og, rz⟩ := hint _ hf _ al
    obtain ⟨y2, of, ry⟩ := hint _ hf _ oz
    have b8 : p ≠ q := λ h ↦ j9 _ hf (by simp [h])
    simp only [QT] at iq av og rz of ry
    simp only [tri, mem_insert, mem_singleton, Sym2.eq_iff]
    rcases av with rfl | rfl <;> rcases rz with rfl | rfl <;> rcases ry with rfl | rfl <;>
      rcases iq with h0 | h0 <;> rcases og with h1 | h1 <;> rcases of with h2 | h2 <;>
      subst_vars <;> omega
  have a73 : tri a b c ⊆ S := by
    intro f hf
    simp only [tri, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact v6
    · exact al
    · exact oz
  right
  rw [Subset.antisymm a7 a73]
  exact isTri_of_distinct a8 bt.symm x9.symm

/- ## The projection -/

/-- The local-star hypothesis, in the form of the target statement. -/
def LocStar (t : ℕ) (G : Finset (Finset (Fin n))) : Prop :=
  ∀ x y : Fin n, x ≠ y → ∃ v : Fin n, ∀ S : Finset (Fin n), S.card = t - 1 → x ∉ S → y ∉ S →
    insert x S ∈ G → insert y S ∈ G → v ∈ S

/-- `A ∪ {u, v} ∈ G` with `u, v ∉ A`. -/
def PEdge (G : Finset (Finset (Fin n))) (A : Finset (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ u v, e = s(u, v) ∧ u ≠ v ∧ u ∉ A ∧ v ∉ A ∧ insert u (insert v A) ∈ G

lemma PEdge_mk {G : Finset (Finset (Fin n))} {A : Finset (Fin n)} {u v : Fin n} :
    PEdge G A s(u, v) ↔ u ≠ v ∧ u ∉ A ∧ v ∉ A ∧ insert u (insert v A) ∈ G := by
  constructor
  · rintro ⟨u', v', he, h1, h2, h3, h4⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1.symm, h3, h2, by rw [QY]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨u, v, rfl, h1, h2, h3, h4⟩

open scoped Classical in
/-- The bipartite 3-graph of a block: triples `A u v` with `A ∪ {u, v} ∈ G`. -/
noncomputable def proj (G : Finset (Finset (Fin n))) (B : Finset (Finset (Fin n))) :
    Finset (↥B × Sym2 (Fin n)) :=
  univ.filter (λ p ↦ PEdge G p.1.1 p.2)

lemma mem_proj {G : Finset (Finset (Fin n))} {B : Finset (Finset (Fin n))} {A : ↥B}
    {e : Sym2 (Fin n)} : (A, e) ∈ proj G B ↔ PEdge G A.1 e := by
  classical
  simp [proj]

/-- Compatibility of block members: they intersect. -/
def cmp (B : Finset (Finset (Fin n))) (A A' : ↥B) : Prop := (A.1 ∩ A'.1).Nonempty

lemma cmp_symm (B : Finset (Finset (Fin n))) : ∀ A A' : ↥B, cmp B A A' → cmp B A' A := by
  intro A A' h; rw [cmp, Zl]; exact h

lemma ne_of_mem_not_mem {α : Type*} {X Y : Finset α} {a : α} (h1 : a ∈ X) (h2 : a ∉ Y) :
    X ≠ Y := λ h ↦ h2 (h ▸ h1)

section Good

variable {t : ℕ} {G : Finset (Finset (Fin n))} {B : Finset (Finset (Fin n))}
  (ht : 4 ≤ t) (hB : ∀ A ∈ B, A.card = t - 2)
  (hR : ¬ G.HasRepeatedDisjointUnion) (hL : LocStar t G)

lemma proj_nd : ∀ p ∈ proj G B, ¬ p.2.IsDiag := by
  rintro ⟨A, e⟩ hp
  rw [mem_proj] at hp
  obtain ⟨u, v, rfl, f4, -⟩ := hp
  simpa using f4

include ht hB hR in
lemma proj_good1 (h0 : Fin n) : Good1 (cmp B) (proj G B) := by
  classical
  intro x x' d6 b6
  have s3 : x.1 ∩ x'.1 = ∅ := by
    rw [← Qi]; exact b6
  have sb : x.1.Nonempty := by rw [← Qm, hB _ x.2]; omega
  have xh : x'.1.Nonempty := by rw [← Qm, hB _ x'.2]; omega
  apply star_or_tri h0
  · intro e he
    rw [mem_CNX, mem_proj] at he
    obtain ⟨u, v, rfl, f4, -⟩ := he.1
    simpa using f4
  · intro e he e' h9
    rw [mem_CNX, mem_proj, mem_proj] at he h9
    obtain ⟨u, v, rfl, f4, hu, hv, hP⟩ := he.1
    obtain ⟨-, d9, j8, hQ'⟩ := PEdge_mk.1 he.2
    obtain ⟨w, z, rfl, hwz, hw, hz, hC⟩ := h9.1
    obtain ⟨-, j7, t6, hQ⟩ := PEdge_mk.1 h9.2
    by_contra r0
    push Not at r0
    simp only [QT] at r0
    have nuw : u ≠ w := λ h ↦ r0 u (Or.inl rfl) (Or.inl h)
    have nuz : u ≠ z := λ h ↦ r0 u (Or.inl rfl) (Or.inr h)
    have nvw : v ≠ w := λ h ↦ r0 v (Or.inr rfl) (Or.inl h)
    have nvz : v ≠ z := λ h ↦ r0 v (Or.inr rfl) (Or.inr h)
    have cs : x.1 ≠ x'.1 := by
      intro h; obtain ⟨a, ha⟩ := sb
      have : a ∈ x.1 ∩ x'.1 := mem_inter.2 ⟨ha, h ▸ ha⟩
      rw [s3] at this; exact absurd this (notMem_empty _)
    have f6 : ∀ a, a ∈ x.1 → a ∉ x'.1 := by
      intro a ha m4
      have : a ∈ x.1 ∩ x'.1 := mem_inter.2 ⟨ha, m4⟩
      rw [s3] at this; exact absurd this (notMem_empty _)
    apply hR
    refine ⟨insert u (insert v x.1), hP, insert w (insert z x'.1), hQ,
      insert w (insert z x.1), hC, insert u (insert v x'.1), hQ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Qe]; intro a ha hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with h | h | hb <;> simp_all
    · rw [Qe]; intro a ha hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with h | h | hb <;> simp_all
    · ext a; simp only [mem_union, mem_insert]; tauto
    · exact ne_of_mem_not_mem (Qn u _) (by simp [nuw, nuz, d9])
    · exact ne_of_mem_not_mem (Qn w _) (by simp [nuw.symm, nvw.symm, j7])
    · exact ne_of_mem_not_mem (Qn u _) (by simp [nuw, nuz, hu])
    · obtain ⟨a, ha⟩ := sb
      refine ne_of_mem_not_mem (a := a) (by simp [ha]) ?_
      simp only [mem_insert, not_or]
      exact ⟨λ h ↦ hu (h ▸ ha), λ h ↦ hv (h ▸ ha), f6 a ha⟩
    · obtain ⟨a, ha⟩ := xh
      refine ne_of_mem_not_mem (a := a) (by simp [ha]) ?_
      simp only [mem_insert, not_or]
      exact ⟨λ h ↦ j7 (h ▸ ha), λ h ↦ t6 (h ▸ ha), λ h ↦ f6 a h ha⟩
    · exact ne_of_mem_not_mem (Qn w _) (by simp [nuw.symm, nvw.symm, j7])

lemma tri_edge {T : Finset (Sym2 (Fin n))} (hT : IsTri T) {e : Sym2 (Fin n)} (he : e ∈ T) :
    ∃ p q r, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ e = s(p, q) ∧ T = tri p q r := by
  obtain ⟨a, b, c, h1, h2, rfl⟩ := hT
  simp only [mem_tri] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨a, b, c, h1.ne, h2.ne, (h1.trans h2).ne, rfl, rfl⟩
  · refine ⟨b, c, a, h2.ne, (h1.trans h2).ne', h1.ne', rfl, ?_⟩
    rw [tri_perm_bc, tri_perm_ab, tri_perm_bc, tri_perm_ab]
  · exact ⟨a, c, b, (h1.trans h2).ne, h2.ne', h1.ne, rfl, tri_perm_bc a b c⟩

include ht hB in
/-- The third vertex of a `β`-triangle through `pq` is every centre of `CN(p, q)`. -/
lemma center_eq_third {x x' : ↥B} (b6 : ¬ cmp B x x') {p q r : Fin n} (_hpq : p ≠ q)
    (t9 : q ≠ r) (m8 : p ≠ r) (hT : CNX (proj G B) x x' = tri p q r) {v : Fin n}
    (hv : ∀ S : Finset (Fin n), S.card = t - 1 → p ∉ S → q ∉ S → insert p S ∈ G →
      insert q S ∈ G → v ∈ S) : v = r := by
  classical
  have hm : ∀ e ∈ tri p q r, (x, e) ∈ proj G B ∧ (x', e) ∈ proj G B := by
    intro e he; rw [← hT, mem_CNX] at he; exact he
  have key : ∀ y : ↥B, (y, s(p, r)) ∈ proj G B → (y, s(q, r)) ∈ proj G B → v ∈ insert r y.1 := by
    intro y h1 h2
    rw [mem_proj, PEdge_mk] at h1 h2
    obtain ⟨-, hp, hr, h1⟩ := h1
    obtain ⟨-, hq, -, h2⟩ := h2
    apply hv
    · rw [card_insert_of_notMem hr, hB _ y.2]; omega
    · simp [m8, hp]
    · simp [t9, hq]
    · exact h1
    · exact h2
  have e1 : s(p, r) ∈ tri p q r := by simp [tri]
  have e2 : s(q, r) ∈ tri p q r := by simp [tri]
  have k1 := key x (hm _ e1).1 (hm _ e2).1
  have k2 := key x' (hm _ e1).2 (hm _ e2).2
  rw [mem_insert] at k1 k2
  rcases k1 with h | h
  · exact h
  rcases k2 with h' | h'
  · exact h'
  exact absurd ⟨v, mem_inter.2 ⟨h, h'⟩⟩ b6

include ht hB hL in
lemma proj_good2 : Good2 (cmp B) (proj G B) := by
  intro x₁ x₁' x₂ x₂' h1 h2 a0
  obtain ⟨e, he⟩ := a0
  rw [mem_inter] at he
  obtain ⟨p, q, r, b8, t9, m8, rfl, n8⟩ := tri_edge h1.2.2 he.1
  obtain ⟨p', q', r', mn, sy, tc, h9, u6⟩ := tri_edge h2.2.2 he.2
  obtain ⟨v, hv⟩ := hL p q b8
  have hr := center_eq_third ht hB h1.2.1 b8 t9 m8 n8 hv
  rcases Sym2.eq_iff.1 h9 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have eb := center_eq_third ht hB h2.2.1 b8 sy tc u6 hv
    rw [n8, u6, ← hr, ← eb]
  · have j8 : ∀ S : Finset (Fin n), S.card = t - 1 → q ∉ S → p ∉ S → insert q S ∈ G →
        insert p S ∈ G → v ∈ S := λ S h1 h2 h3 h4 h5 ↦ hv S h1 h3 h2 h5 h4
    have eb := center_eq_third ht hB h2.2.1 mn sy tc u6 j8
    rw [n8, u6, ← hr, ← eb, tri_perm_ab]

include ht hB hL in
lemma proj_G3 {u v : Fin n} (f4 : u ≠ v) : ∃ w, G3 (cmp B) (proj G B) s(u, v) w := by
  obtain ⟨w, hw⟩ := hL u v f4
  refine ⟨w, ?_⟩
  intro u' v' y he hyu od ru A hA A' j1 b79
  rw [mem_inter, mem_Nb, mem_Nb, mem_proj, mem_proj, PEdge_mk, PEdge_mk] at hA j1
  obtain ⟨⟨-, dw, og, qc⟩, ⟨-, iv, -, kz⟩⟩ := hA
  obtain ⟨⟨-, hu2, of, gi⟩, ⟨-, hv2, -, hA4⟩⟩ := j1
  have mem : ∀ X : ↥B, u' ∉ X.1 → v' ∉ X.1 → y ∉ X.1 → insert u' (insert y X.1) ∈ G →
      insert v' (insert y X.1) ∈ G → w ∈ X.1 := by
    intro X h1 h2 h3 h4 h5
    have a6 : (insert y X.1).card = t - 1 := by
      rw [card_insert_of_notMem h3, hB _ X.2]; omega
    have d9 : u' ∉ insert y X.1 := by simp [Ne.symm hyu, h1]
    have j8 : v' ∉ insert y X.1 := by simp [Ne.symm od, h2]
    have : w ∈ insert y X.1 := by
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw _ a6 d9 j8 h4 h5
      · exact hw _ a6 j8 d9 h5 h4
    rw [mem_insert] at this
    rcases this with h | h
    · exact absurd h.symm ru
    · exact h
  exact ⟨w, mem_inter.2 ⟨mem A dw iv og qc kz, mem A' hu2 hv2 of gi hA4⟩⟩

end Good

/- ## The cluster lemma: block basics and forbidden rainbow configurations -/

/-- `c` is a centre of the common link of `v` and `v'`. -/
def Ctr (t : ℕ) (G : Finset (Finset (Fin n))) (v v' c : Fin n) : Prop :=
  ∀ S : Finset (Fin n), S.card = t - 1 → v ∉ S → v' ∉ S → insert v S ∈ G → insert v' S ∈ G → c ∈ S

section Cluster

variable {t : ℕ} {G : Finset (Finset (Fin n))} {B : Finset (Finset (Fin n))}
  (ht : 4 ≤ t) (hB : ∀ A ∈ B, A.card = t - 2)
  (col : ↥B → Fin (t - 2)) (a9 : ∀ A A' : ↥B, col A = col A' → A = A' ∨ Disjoint A.1 A'.1)
  {Fs : Finset (↥B × Sym2 (Fin n))} (d0 : ∀ p ∈ Fs, PEdge G p.1.1 p.2)

include a9 in
/-- A compatible family in a block has at most `t - 2` members. -/
lemma compat_card_le {S : Finset ↥B} (hS : CompatSet (cmp B) S) : S.card ≤ t - 2 := by
  classical
  calc S.card ≤ (univ : Finset (Fin (t - 2))).card := by
        apply card_le_card_of_injOn col (λ _ _ ↦ mem_coe.2 (mem_univ _))
        intro A hA A' j1 h
        rcases a9 A A' h with h' | h'
        · exact h'
        · by_contra a0
          have := hS A hA A' j1 a0
          exact absurd (QA.1 h') (nonempty_iff_ne_empty.1 this)
    _ = t - 2 := by simp

include a9 in
/-- Members of a block through a common vertex: at most `t - 2`. -/
lemma vertex_deg_le {S : Finset ↥B} {z : Fin n} (hz : ∀ T ∈ S, z ∈ T.1) : S.card ≤ t - 2 :=
  compat_card_le col a9 (λ A hA A' j1 _ ↦ ⟨z, mem_inter.2 ⟨hz A hA, hz A' j1⟩⟩)

include a9 in
/-- Two distinct `(t-2)`-families cannot share a common vertex in all their members. -/
lemma two_families {S₁ S₂ : Finset ↥B} (h1 : S₁.card = t - 2) (h2 : S₂.card = t - 2)
    (a0 : S₁ ≠ S₂) {c : Fin n} (da : ∀ T ∈ S₁, c ∈ T.1) (am : ∀ T ∈ S₂, c ∈ T.1) : False := by
  classical
  have g6 := vertex_deg_le col a9 (S := S₁ ∪ S₂) (z := c) (by
    intro T hT; rcases mem_union.1 hT with h | h
    · exact da T h
    · exact am T h)
  have a7 : S₁ ⊆ S₁ ∪ S₂ := subset_union_left
  have a4 : S₁ = S₁ ∪ S₂ := Ql a7 (by omega)
  have h21 : S₂ ⊆ S₁ := a4 ▸ subset_union_right
  exact a0 (Ql h21 (by omega)).symm

include ht hB d0 in
/-- The common link of `v`, `v'` contains `T ∪ {w}`. -/
lemma ctr_mem {v v' w c : Fin n} (hc : Ctr t G v v' c) (_hvv' : v ≠ v') {T : ↥B}
    (h1 : (T, s(v, w)) ∈ Fs) (h2 : (T, s(v', w)) ∈ Fs) : c ∈ insert w T.1 := by
  obtain ⟨it, hv, hw, pv⟩ := PEdge_mk.1 (d0 _ h1)
  obtain ⟨a68, j8, -, wj⟩ := PEdge_mk.1 (d0 _ h2)
  apply hc
  · rw [card_insert_of_notMem hw, hB _ T.2]; omega
  · simp [it, hv]
  · simp [a68, j8]
  · exact pv
  · exact wj

include ht hB d0 in
lemma ctr_family {v v' w c : Fin n} (hc : Ctr t G v v' c) (o0 : v ≠ v') {S : Finset ↥B}
    (hS : ∀ T ∈ S, (T, s(v, w)) ∈ Fs ∧ (T, s(v', w)) ∈ Fs) : c = w ∨ ∀ T ∈ S, c ∈ T.1 := by
  by_cases hcw : c = w
  · exact Or.inl hcw
  · right
    intro T hT
    have := ctr_mem ht hB d0 hc o0 (hS T hT).1 (hS T hT).2
    rw [mem_insert] at this
    exact this.resolve_left hcw

include ht hB a9 d0 in
/-- No rainbow `K_{2,3}`. -/
lemma rainbow3 {v₁ v₂ c : Fin n} (hc : Ctr t G v₁ v₂ c) (hv : v₁ ≠ v₂) {w₁ w₂ w₃ : Fin n}
    (dh : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) {S₁ S₂ S₃ : Finset ↥B}
    (c1 : S₁.card = t - 2) (c2 : S₂.card = t - 2) (c3 : S₃.card = t - 2)
    (n12 : S₁ ≠ S₂) (n13 : S₁ ≠ S₃) (n23 : S₂ ≠ S₃)
    (e1 : ∀ T ∈ S₁, (T, s(v₁, w₁)) ∈ Fs ∧ (T, s(v₂, w₁)) ∈ Fs)
    (e2 : ∀ T ∈ S₂, (T, s(v₁, w₂)) ∈ Fs ∧ (T, s(v₂, w₂)) ∈ Fs)
    (e3 : ∀ T ∈ S₃, (T, s(v₁, w₃)) ∈ Fs ∧ (T, s(v₂, w₃)) ∈ Fs) : False := by
  rcases ctr_family ht hB d0 hc hv e1 with h1 | h1 <;>
  rcases ctr_family ht hB d0 hc hv e2 with h2 | h2 <;>
  rcases ctr_family ht hB d0 hc hv e3 with h3 | h3
  · exact dh (h1.symm.trans h2)
  · exact dh (h1.symm.trans h2)
  · exact h13 (h1.symm.trans h3)
  · exact two_families col a9 c2 c3 n23 h2 h3
  · exact h23 (h2.symm.trans h3)
  · exact two_families col a9 c1 c3 n13 h1 h3
  · exact two_families col a9 c1 c2 n12 h1 h2
  · exact two_families col a9 c1 c2 n12 h1 h2

include ht hB a9 d0 in
/-- No rainbow `C_4` whose right vertices avoid the other family's intersection. -/
lemma rainbow2 {v₁ v₂ c : Fin n} (hc : Ctr t G v₁ v₂ c) (hv : v₁ ≠ v₂) {w₁ w₂ : Fin n}
    (dh : w₁ ≠ w₂) {S₁ S₂ : Finset ↥B} (c1 : S₁.card = t - 2) (c2 : S₂.card = t - 2)
    (n12 : S₁ ≠ S₂) (o1 : ¬ ∀ T ∈ S₂, w₁ ∈ T.1) (o2 : ¬ ∀ T ∈ S₁, w₂ ∈ T.1)
    (e1 : ∀ T ∈ S₁, (T, s(v₁, w₁)) ∈ Fs ∧ (T, s(v₂, w₁)) ∈ Fs)
    (e2 : ∀ T ∈ S₂, (T, s(v₁, w₂)) ∈ Fs ∧ (T, s(v₂, w₂)) ∈ Fs) : False := by
  rcases ctr_family ht hB d0 hc hv e1 with h1 | h1 <;>
  rcases ctr_family ht hB d0 hc hv e2 with h2 | h2
  · exact dh (h1.symm.trans h2)
  · exact o1 (h1 ▸ h2)
  · exact o2 (h2 ▸ h1)
  · exact two_families col a9 c1 c2 n12 h1 h2

include ht hB a9 d0 in
/-- **Monochromatic `K_{2,t}`.** All but `|Fam|²` common neighbours see one colour. -/
lemma mono_K2t (hL : LocStar t G) {v v' : Fin n} (o0 : v ≠ v') (W0 : Finset (Fin n))
    (_hvW : v ∉ W0) (_hv'W : v' ∉ W0) (Fam : Finset (Finset ↥B))
    (cq : ∀ S ∈ Fam, S.card = t - 2)
    (p0 : ∀ w ∈ W0, Nb Fs s(v, w) ∈ Fam ∧ Nb Fs s(v', w) ∈ Fam)
    (ed : ∀ S ∈ Fam, ∀ z, (z = v ∨ z = v' ∨ z ∈ W0) → ¬ ∀ T ∈ S, z ∈ T.1) :
    ∃ S, W0.card ≤ (W0.filter (λ w ↦ Nb Fs s(v, w) = S ∧ Nb Fs s(v', w) = S)).card +
      Fam.card * Fam.card := by
  classical
  set Woff := W0.filter (λ w ↦ Nb Fs s(v, w) ≠ Nb Fs s(v', w))
  set Wd := W0.filter (λ w ↦ Nb Fs s(v, w) = Nb Fs s(v', w))
  have i2 : W0.card = Woff.card + Wd.card := by
    rw [add_comm]; exact (Qy _).symm
  
  have bp : ∀ w ∈ W0, ∀ T ∈ Nb Fs s(v, w), (T, s(w, v)) ∈ Fs := by
    intro w _ T hT; rw [Sym2.eq_swap]; exact (mem_Nb Fs).1 hT
  have jt : ∀ w ∈ W0, ∀ T ∈ Nb Fs s(v', w), (T, s(w, v')) ∈ Fs := by
    intro w _ T hT; rw [Sym2.eq_swap]; exact (mem_Nb Fs).1 hT
  have k8   : Woff.card ≤ Fam.card * Fam.card := by
    rw [← QF]
    apply card_le_card_of_injOn (λ w ↦ (Nb Fs s(v, w), Nb Fs s(v', w)))
    · intro w hw
      have j7 := (mem_filter.1 hw).1
      exact mem_coe.2 (mem_product.2 (p0 w j7))
    · intro a ha b hb a8
      by_contra a0
      simp only [Prod.mk.injEq] at a8
      have m4 := mem_filter.1 ha
      have e6 := mem_filter.1 hb
      obtain ⟨c, hc⟩ := hL a b a0
      exact rainbow2 ht hB col a9 d0 hc a0 o0 (cq _ (p0 a m4.1).1)
        (cq _ (p0 a m4.1).2) m4.2
        (ed _ (p0 a m4.1).2 v (Or.inl rfl)) (ed _ (p0 a m4.1).1 v' (Or.inr (Or.inl rfl)))
        (λ T hT ↦ ⟨bp a m4.1 T hT, bp b e6.1 T (by rw [← a8.1]; exact hT)⟩)
        (λ T hT ↦ ⟨jt a m4.1 T hT, jt b e6.1 T (by rw [← a8.2]; exact hT)⟩)
  rcases Wd.eq_empty_or_nonempty with he | ⟨w0, hw0⟩
  · refine ⟨∅, ?_⟩
    rw [i2, he, card_empty]; omega
  · refine ⟨Nb Fs s(v, w0), ?_⟩
    have go := mem_filter.1 hw0
    have a7   : Wd ⊆ W0.filter (λ w ↦ Nb Fs s(v, w) = Nb Fs s(v, w0) ∧
        Nb Fs s(v', w) = Nb Fs s(v, w0)) := by
      intro w hw
      have j7 := mem_filter.1 hw
      by_cases a4 : Nb Fs s(v, w) = Nb Fs s(v, w0)
      · exact mem_filter.2 ⟨j7.1, a4, j7.2 ▸ a4⟩
      · exfalso
        have a61 : w ≠ w0 := λ h ↦ a4 (by rw [h])
        obtain ⟨c, hc⟩ := hL v v' o0
        exact rainbow2 ht hB col a9 d0 hc o0 a61 (cq _ (p0 w j7.1).1)
          (cq _ (p0 w0 go.1).1) a4
          (ed _ (p0 w0 go.1).1 w (Or.inr (Or.inr j7.1)))
          (ed _ (p0 w j7.1).1 w0 (Or.inr (Or.inr go.1)))
          (λ T hT ↦ ⟨(mem_Nb Fs).1 hT, (mem_Nb Fs).1 (j7.2 ▸ hT)⟩)
          (λ T hT ↦ ⟨(mem_Nb Fs).1 hT, (mem_Nb Fs).1 (go.2 ▸ hT)⟩)
    have := Qb a7
    omega

include ht hB d0 in
/-- The translation back to `G`: every centre of `CN(w, w')` lies in every member of `S`. -/
lemma ctr_in_family {v v' w w' c : Fin n} (hc : Ctr t G w w' c) (gn : w ≠ w') (o0 : v ≠ v')
    {S : Finset ↥B}
    (hS : ∀ T ∈ S, (T, s(v, w)) ∈ Fs ∧ (T, s(v', w)) ∈ Fs ∧ (T, s(v, w')) ∈ Fs ∧
      (T, s(v', w')) ∈ Fs) : ∀ T ∈ S, c ∈ T.1 := by
  intro T hT
  obtain ⟨h1, h2, h3, h4⟩ := hS T hT
  have m1 := ctr_mem ht hB d0 hc gn (by rw [Sym2.eq_swap]; exact h1)
    (by rw [Sym2.eq_swap]; exact h3)
  have m2 := ctr_mem ht hB d0 hc gn (by rw [Sym2.eq_swap]; exact h2)
    (by rw [Sym2.eq_swap]; exact h4)
  rw [mem_insert] at m1 m2
  rcases m1 with rfl | m1
  · rcases m2 with h | m2
    · exact absurd h o0
    · exact m2
  · exact m1

include a9 in
/-- Compatibility degree in a block is at most `(t-2)²`. -/
lemma cnb_card_le (A : ↥B) (hA : A.1.card = t - 2) :
    (cnb (cmp B) A).card ≤ (t - 2) * (t - 2) := by
  classical
  calc (cnb (cmp B) A).card ≤ (A.1.attach.biUnion (λ z ↦
        (univ : Finset ↥B).filter (λ A' ↦ z.1 ∈ A'.1))).card := by
        apply Qb
        intro A' j1
        simp only [cnb, mem_filter, mem_univ, true_and] at j1
        obtain ⟨z, hz⟩ := j1.2
        rw [mem_inter] at hz
        exact mem_biUnion.2 ⟨⟨z, hz.1⟩, mem_attach _ _, mem_filter.2 ⟨mem_univ _, hz.2⟩⟩
    _ ≤ ∑ z ∈ A.1.attach, ((univ : Finset ↥B).filter (λ A' ↦ z.1 ∈ A'.1)).card :=
        card_biUnion_le
    _ ≤ ∑ _z ∈ A.1.attach, (t - 2) := by
        apply Qf
        intro z _
        exact vertex_deg_le col a9 (λ T hT ↦ (mem_filter.1 hT).2)
    _ = (t - 2) * (t - 2) := by rw [sum_const, card_attach, hA, smul_eq_mul]

include ht a9 in
/-- Every `Y`-pair neighbourhood has at most `t - 2` members. -/
lemma Nb_card_le (hS : ∀ e, CompatSet (cmp B) (Nb Fs e) ∨ (Nb Fs e).card ≤ 2) (e : Sym2 (Fin n)) :
    (Nb Fs e).card ≤ t - 2 := by
  rcases hS e with h | h
  · exact compat_card_le col a9 h
  · omega

lemma card_nondiag : ((univ : Finset (Sym2 (Fin n))).filter (λ e ↦ ¬ e.IsDiag)).card =
    n.choose 2 := by
  classical
  rw [← Fintype.card_subtype, Sym2.card_subtype_not_diag, Fintype.card_fin]

/-- `|Fs| + #(non-maximum pairs) ≤ (t-2) C(n,2)`. -/
lemma notmax_card (j9 : ∀ p ∈ Fs, ¬ p.2.IsDiag) (g6 : ∀ e, (Nb Fs e).card ≤ t - 2) :
    Fs.card + ((univ : Finset (Sym2 (Fin n))).filter (λ e ↦ ¬ e.IsDiag ∧
      (Nb Fs e).card < t - 2)).card ≤ (t - 2) * n.choose 2 := by
  classical
  have k6 : Fs.card = ∑ e : Sym2 (Fin n), (Nb Fs e).card := by
    rw [QC (f := Prod.snd) (t := univ) (λ _ _ ↦ mem_univ _)]
    apply Qo rfl
    intro e _
    rw [Nb]
    apply X2 (λ p _ ↦ p.1)
    · intro p hp; simp only [mem_filter] at hp ⊢; rw [← hp.2]; exact ⟨mem_univ _, hp.1⟩
    · intro p hp p' q9 h
      simp only [mem_filter] at hp q9
      exact Prod.ext h (hp.2.trans q9.2.symm)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨(x, e), mem_filter.2 ⟨hx, rfl⟩, rfl⟩
  have s4 : ∀ e : Sym2 (Fin n), e.IsDiag → (Nb Fs e).card = 0 := by
    intro e he
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    exact j9 _ ((mem_Nb Fs).1 hx) he
  rw [k6, Qz]
  have tb : ∀ e : Sym2 (Fin n), (Nb Fs e).card +
      (if ¬ e.IsDiag ∧ (Nb Fs e).card < t - 2 then 1 else 0) ≤
      (t - 2) * (if ¬ e.IsDiag then 1 else 0) := by
    intro e
    by_cases hd : e.IsDiag
    · simp [hd, s4 e hd]
    · have := g6 e
      split_ifs with h <;> simp_all
  calc ∑ e : Sym2 (Fin n), (Nb Fs e).card +
        ∑ e : Sym2 (Fin n), (if ¬ e.IsDiag ∧ (Nb Fs e).card < t - 2 then 1 else 0)
      = ∑ e : Sym2 (Fin n), ((Nb Fs e).card +
          (if ¬ e.IsDiag ∧ (Nb Fs e).card < t - 2 then 1 else 0)) := by rw [sum_add_distrib]
    _ ≤ ∑ e : Sym2 (Fin n), (t - 2) * (if ¬ e.IsDiag then 1 else 0) := Qf (λ e _ ↦ tb e)
    _ = (t - 2) * n.choose 2 := by
        rw [← mul_sum, ← Qz, card_nondiag]

include hB a9 in
/-- A block has at most `n` members. -/
lemma block_card_le : (univ : Finset ↥B).card * (t - 2) ≤ n * (t - 2) := by
  classical
  have h1 : ∑ A : ↥B, A.1.card = (univ : Finset ↥B).card * (t - 2) := by
    rw [Qo rfl (λ A _ ↦ hB A.1 A.2), sum_const, smul_eq_mul]
  have h2 : ∑ A : ↥B, A.1.card = ∑ z : Fin n, ((univ : Finset ↥B).filter (λ A ↦ z ∈ A.1)).card := by
    simp_rw [Qz]
    rw [QI]
    apply Qo rfl
    intro A _
    rw [← Qz]
    simp
  rw [← h1, h2]
  calc _ ≤ ∑ _z : Fin n, (t - 2) := Qf (λ z _ ↦
        vertex_deg_le col a9 (λ T hT ↦ (mem_filter.1 hT).2))
    _ = n * (t - 2) := by simp

open scoped Classical in
/-- Compatible `(t-2)`-families of a block. -/
noncomputable def FamC (B : Finset (Finset (Fin n))) (t : ℕ) : Finset (Finset ↥B) :=
  univ.filter (λ S ↦ S.card = t - 2 ∧ CompatSet (cmp B) S)


lemma famC_sub_powerset {S : Finset ↥B} (hS : S ∈ FamC B t) {A : ↥B} (hA : A ∈ S) :
    S ⊆ insert A (cnb (cmp B) A) := by
  classical
  intro A' j1
  by_cases h : A' = A
  · rw [h]; exact Qn _ _
  · simp only [FamC, mem_filter, mem_univ, true_and] at hS
    exact QE (by simp [cnb, h, hS.2 A hA A' j1 (Ne.symm h)])

open scoped Classical in
/-- The colour class of a family: the pairs whose neighbourhood is exactly that family. -/
noncomputable def cls (Fs : Finset (↥B × Sym2 (Fin n))) (S : Finset ↥B) : Finset (Sym2 (Fin n)) :=
  univ.filter (λ e ↦ Nb Fs e = S)

open scoped Classical in
noncomputable def J1 (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Finset ↥B) :=
  (FamC B t).filter (λ S ↦ IsStarE (cls Fs S))

open scoped Classical in
noncomputable def ctrS (Fs : Finset (↥B × Sym2 (Fin n))) (h0 : Fin n) (S : Finset ↥B) : Fin n :=
  if h : IsStarE (cls Fs S) then h.choose else h0

open scoped Classical in
/-- Leaves of a star colour class. -/
noncomputable def leaves (Fs : Finset (↥B × Sym2 (Fin n))) (h0 : Fin n) (S : Finset ↥B) :
    Finset (Fin n) :=
  univ.filter (λ v ↦ s(ctrS Fs h0 S, v) ∈ cls Fs S)

lemma mem_cls {S : Finset ↥B} {e : Sym2 (Fin n)} : e ∈ cls Fs S ↔ Nb Fs e = S := by
  classical
  simp [cls]

lemma cls_card_le_leaves (h0 : Fin n) {S : Finset ↥B} (hS : IsStarE (cls Fs S)) :
    (cls Fs S).card ≤ (leaves Fs h0 S).card := by
  classical
  have hc : ∀ e ∈ cls Fs S, ctrS Fs h0 S ∈ e := by
    rw [ctrS, QX hS]; exact hS.choose_spec
  calc (cls Fs S).card ≤ ((leaves Fs h0 S).image (λ v ↦ s(ctrS Fs h0 S, v))).card := by
        apply Qb
        intro e he
        obtain ⟨v, rfl⟩ := exists_other (hc e he)
        exact mem_image.2 ⟨v, by simp [leaves, he], rfl⟩
    _ ≤ _ := Q3

include ht hB a9 d0 in
/-- Two vertices are common leaves of at most two star colours. -/
lemma common_leaves_le (hL : LocStar t G) (h0 : Fin n) {v₁ v₂ : Fin n} (hv : v₁ ≠ v₂) :
    ((J1 Fs t).filter (λ S ↦ v₁ ∈ leaves Fs h0 S ∧ v₂ ∈ leaves Fs h0 S)).card ≤ 2 := by
  classical
  by_contra i6
  push Not at i6
  obtain ⟨S₁, h1, S₂, h2, S₃, h3, n12, n13, n23⟩ := two_lt_card.1 i6
  have info : ∀ S ∈ (J1 Fs t).filter (λ S ↦ v₁ ∈ leaves Fs h0 S ∧ v₂ ∈ leaves Fs h0 S),
      S.card = t - 2 ∧ (∀ T ∈ S, (T, s(v₁, ctrS Fs h0 S)) ∈ Fs ∧ (T, s(v₂, ctrS Fs h0 S)) ∈ Fs) ∧
      s(ctrS Fs h0 S, v₁) ∈ cls Fs S := by
    intro S hS
    simp only [J1, FamC, leaves, mem_filter, mem_univ, true_and] at hS
    refine ⟨hS.1.1.1, λ T hT ↦ ⟨?_, ?_⟩, hS.2.1⟩
    · rw [Sym2.eq_swap]; exact (mem_Nb Fs).1 ((mem_cls.1 hS.2.1).symm ▸ hT)
    · rw [Sym2.eq_swap]; exact (mem_Nb Fs).1 ((mem_cls.1 hS.2.2).symm ▸ hT)
  obtain ⟨c1, e1, m1⟩ := info S₁ h1
  obtain ⟨c2, e2, m2⟩ := info S₂ h2
  obtain ⟨c3, e3, m3⟩ := info S₃ h3
  have hz : ∀ {S S'}, s(ctrS Fs h0 S, v₁) ∈ cls Fs S → s(ctrS Fs h0 S', v₁) ∈ cls Fs S' → S ≠ S' →
      ctrS Fs h0 S ≠ ctrS Fs h0 S' := by
    intro S S' hS hS' a0 a4
    rw [a4] at hS
    exact a0 ((mem_cls.1 hS).symm.trans (mem_cls.1 hS'))
  obtain ⟨c, hc⟩ := hL v₁ v₂ hv
  exact rainbow3 ht hB col a9 d0 hc hv (hz m1 m2 n12) (hz m1 m3 n13) (hz m2 m3 n23)
    c1 c2 c3 n12 n13 n23 e1 e2 e3

include a9 in
/-- Number of compatible `(t-2)`-families: at most `|B| · 2^(D+1)`. -/
lemma famC_card_le (ht : 4 ≤ t) (hB : ∀ A ∈ B, A.card = t - 2) :
    (FamC B t).card ≤ (univ : Finset ↥B).card * 2 ^ ((t - 2) * (t - 2) + 1) := by
  classical
  calc (FamC B t).card ≤ ((univ : Finset ↥B).biUnion
        (λ A ↦ (insert A (cnb (cmp B) A)).powerset)).card := by
        apply Qb
        intro S hS
        have a0 : S.Nonempty := by
          rw [← Qm, (mem_filter.1 hS).2.1]; omega
        obtain ⟨A, hA⟩ := a0
        exact mem_biUnion.2 ⟨A, mem_univ _, Xa.2 (famC_sub_powerset hS hA)⟩
    _ ≤ ∑ A : ↥B, (insert A (cnb (cmp B) A)).powerset.card := card_biUnion_le
    _ ≤ ∑ _A : ↥B, 2 ^ ((t - 2) * (t - 2) + 1) := by
        apply Qf
        intro A _
        rw [card_powerset]
        apply Q8 (by norm_num)
        exact (ZX _ _).trans (by
          have := cnb_card_le col a9 A (hB A.1 A.2); omega)
    _ = _ := by rw [sum_const, smul_eq_mul]

include ht hB a9 d0 in
/-- **Star colours are sparse**: `(∑ |L_S|)² ≤ |J1| (2 n² + |J1| n)`. -/
lemma leaves_sq (hL : LocStar t G) (h0 : Fin n) :
    (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) ^ 2 ≤
      (J1 Fs t).card * (2 * (n * n) + (J1 Fs t).card * n) := by
  classical
  set J := J1 Fs t
  have wq := ZY (s := J) (f := λ S ↦ (leaves Fs h0 S).card)
  have dz : ∀ S, (leaves Fs h0 S).card ^ 2 = ((leaves Fs h0 S).offDiag).card +
      (leaves Fs h0 S).card := by
    intro S; rw [offDiag_card, sq]; have := Nat.le_mul_self (leaves Fs h0 S).card; omega
  have k8   : ∑ S ∈ J, ((leaves Fs h0 S).offDiag).card ≤ 2 * (n * n) := by
    have h1 : ∑ S ∈ J, ((leaves Fs h0 S).offDiag).card =
        ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          (J.filter (λ S ↦ p.1 ∈ leaves Fs h0 S ∧ p.2 ∈ leaves Fs h0 S)).card := by
      have : ∀ S ∈ J, ((leaves Fs h0 S).offDiag).card = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
          if p.1 ∈ leaves Fs h0 S ∧ p.2 ∈ leaves Fs h0 S then 1 else 0 := by
        intro S _
        rw [← Qz]
        congr 1
        ext p
        simp only [mem_offDiag, mem_filter, mem_univ, true_and]
        tauto
      rw [Qo rfl this, QI]
      apply Qo rfl
      intro p _
      rw [Qz]
    rw [h1]
    calc _ ≤ ∑ _p ∈ (univ : Finset (Fin n)).offDiag, 2 := by
          apply Qf
          intro p hp
          exact common_leaves_le ht hB col a9 d0 hL h0 (mem_offDiag.1 hp).2.2
      _ ≤ 2 * (n * n) := by
          rw [sum_const, smul_eq_mul, offDiag_card, card_univ, Fintype.card_fin, QB]
          exact Qd _ (QO _ _)
  have k6   : ∑ S ∈ J, (leaves Fs h0 S).card ≤ J.card * n := by
    calc _ ≤ ∑ _S ∈ J, n := Qf (λ S _ ↦
          (Qb (subset_univ _)).trans (by simp))
      _ = J.card * n := by rw [sum_const, smul_eq_mul]
  calc _ ≤ J.card * ∑ S ∈ J, (leaves Fs h0 S).card ^ 2 := wq
    _ = J.card * (∑ S ∈ J, ((leaves Fs h0 S).offDiag).card + ∑ S ∈ J, (leaves Fs h0 S).card) := by
        rw [Qo rfl (λ S _ ↦ dz S), sum_add_distrib]
    _ ≤ _ := Qd _ (Ze k8 k6)

open scoped Classical in
noncomputable def J2 (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Finset ↥B) :=
  (FamC B t).filter (λ S ↦ ¬ IsStarE (cls Fs S))

open scoped Classical in
/-- The bad vertices: common vertices of the non-star colours. -/
noncomputable def Bst (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Fin n) :=
  univ.filter (λ z ↦ ∃ S ∈ J2 Fs t, ∀ T ∈ S, z ∈ T.1)

include ht hB a9 in
/-- Non-star colours are few. -/
lemma J2_card_le {H : Finset (↥B × Sym2 (Fin n))} (wm : Fs ⊆ H) :
    (J2 Fs t).card ≤ (alphaO (cmp B) H).card * 2 ^ ((t - 2) * (t - 2) + 1) := by
  classical
  have key : ∀ S ∈ J2 Fs t, ∃ p ∈ alphaO (cmp B) H, S ∈ (insert p.1 (cnb (cmp B) p.1)).powerset := by
    intro S hS
    simp only [J2, mem_filter] at hS
    have h2 : 1 < S.card := by rw [(mem_filter.1 hS.1).2.1]; omega
    obtain ⟨A, hA, A', j1, a0⟩ := Zj.1 h2
    refine ⟨(A, A'), ?_, Xa.2 (famC_sub_powerset hS.1 hA)⟩
    simp only [alphaO, mem_filter, mem_offDiag, mem_univ, true_and]
    refine ⟨a0, (mem_filter.1 hS.1).2.2 A hA A' j1 a0, λ cw ↦ hS.2 ?_⟩
    refine star_mono' (λ e he ↦ ?_) cw
    rw [mem_cls] at he
    rw [mem_CNX]
    exact ⟨wm ((mem_Nb Fs).1 (he ▸ hA)), wm ((mem_Nb Fs).1 (he ▸ j1))⟩
  calc (J2 Fs t).card ≤ ((alphaO (cmp B) H).biUnion
        (λ p ↦ (insert p.1 (cnb (cmp B) p.1)).powerset)).card := by
        apply Qb
        intro S hS
        obtain ⟨p, hp, hS'⟩ := key S hS
        exact mem_biUnion.2 ⟨p, hp, hS'⟩
    _ ≤ ∑ p ∈ alphaO (cmp B) H, (insert p.1 (cnb (cmp B) p.1)).powerset.card := card_biUnion_le
    _ ≤ ∑ _p ∈ alphaO (cmp B) H, 2 ^ ((t - 2) * (t - 2) + 1) := by
        apply Qf
        intro p _
        rw [card_powerset]
        apply Q8 (by norm_num)
        exact (ZX _ _).trans (by
          have := cnb_card_le col a9 p.1 (hB p.1.1 p.1.2); omega)
    _ = _ := by rw [sum_const, smul_eq_mul]

include ht hB in
lemma Bst_card_le : (Bst Fs t).card ≤ (J2 Fs t).card * (t - 2) := by
  classical
  calc (Bst Fs t).card ≤ ((J2 Fs t).biUnion (λ S ↦
        if h : S.Nonempty then h.choose.1 else ∅)).card := by
        apply Qb
        intro z hz
        simp only [Bst, mem_filter, mem_univ, true_and] at hz
        obtain ⟨S, hS, hz⟩ := hz
        have a0 : S.Nonempty := by
          rw [← Qm]
          have := (mem_filter.1 (mem_filter.1 hS).1).2.1
          omega
        exact mem_biUnion.2 ⟨S, hS, by rw [QX a0]; exact hz _ a0.choose_spec⟩
    _ ≤ ∑ S ∈ J2 Fs t, (if h : S.Nonempty then h.choose.1 else ∅).card := card_biUnion_le
    _ ≤ ∑ _S ∈ J2 Fs t, (t - 2) := by
        apply Qf
        intro S _
        split_ifs with h
        · exact (hB _ h.choose.2).le
        · simp
    _ = _ := by rw [sum_const, smul_eq_mul]

/- ### The pairs with an incompatible neighbourhood (only for `t = 4`) -/

open scoped Classical in
noncomputable def Gmax (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Sym2 (Fin n)) :=
  univ.filter (λ e ↦ (Nb Fs e).card = t - 2)

open scoped Classical in
noncomputable def G0 (Fs : Finset (↥B × Sym2 (Fin n))) (t : ℕ) : Finset (Sym2 (Fin n)) :=
  (Gmax Fs t).filter (λ e ↦ ¬ CompatSet (cmp B) (Nb Fs e))

open scoped Classical in
/-- Incompatible pairs that are the only incompatible edge of their `β`-triangle. -/
noncomputable def G0b (Fs : Finset (↥B × Sym2 (Fin n))) (H : Finset (↥B × Sym2 (Fin n))) (t : ℕ) :
    Finset (Sym2 (Fin n)) :=
  (G0 Fs t).filter (λ e ↦ ∀ x x', BetaPair (cmp B) H x x' → e ∈ CNX H x x' →
    ∀ f ∈ CNX H x x', f ≠ e → CompatSet (cmp B) (Nb Fs f))

open scoped Classical in
noncomputable def Low (Fs : Finset (↥B × Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  univ.filter (λ e ↦ ¬ e.IsDiag ∧ (Nb Fs e).card ≤ 1)

open scoped Classical in
noncomputable def TriEdges (H : Finset (↥B × Sym2 (Fin n))) (f : Sym2 (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  univ.filter (λ e ↦ ∃ x x', BetaPair (cmp B) H x x' ∧ f ∈ CNX H x x' ∧ e ∈ CNX H x x')

lemma TriEdges_card {H : Finset (↥B × Sym2 (Fin n))} (b5 : Good2 (cmp B) H) (f : Sym2 (Fin n)) :
    (TriEdges H f).card ≤ 3 := by
  classical
  rcases (TriEdges H f).eq_empty_or_nonempty with he | ⟨e0, v6⟩
  · rw [he]; simp
  simp only [TriEdges, mem_filter, mem_univ, true_and] at v6
  obtain ⟨x0, x0', y4, hf0, -⟩ := v6
  calc (TriEdges H f).card ≤ (CNX H x0 x0').card := by
        apply Qb
        intro e he
        simp only [TriEdges, mem_filter, mem_univ, true_and] at he
        obtain ⟨x, x', hb, hf, he⟩ := he
        rw [b5 _ _ _ _ hb y4 ⟨f, mem_inter.2 ⟨hf, hf0⟩⟩] at he
        exact he
    _ = 3 := y4.2.2.card_eq

/-- The structural input from the deletion lemma. -/
def DLStruct (Fs H : Finset (↥B × Sym2 (Fin n))) : Prop :=
  ∀ e, CompatSet (cmp B) (Nb Fs e) ∨
    ∃ x x', Nb Fs e = {x, x'} ∧ BetaPair (cmp B) H x x' ∧ e ∈ CNX H x x'

def DLMore (Fs H : Finset (↥B × Sym2 (Fin n))) : Prop :=
  ∀ x x' a b c, BetaPair (cmp B) H x x' → a < b → b < c → CNX H x x' = tri a b c →
    Moreover (cmp B) (Nb Fs) a b c

lemma G0_beta {H : Finset (↥B × Sym2 (Fin n))} (hS : DLStruct Fs H) {e : Sym2 (Fin n)}
    (he : e ∈ G0 Fs t) : ∃ x x', BetaPair (cmp B) H x x' ∧ e ∈ CNX H x x' := by
  classical
  have b6 := (mem_filter.1 he).2
  rcases hS e with h | ⟨x, x', -, hb, g9⟩
  · exact absurd h b6
  · exact ⟨x, x', hb, g9⟩

/-- Few incompatible pairs share their triangle with a low pair. -/
lemma G0a_card {H : Finset (↥B × Sym2 (Fin n))} (b5 : Good2 (cmp B) H) (_hS : DLStruct Fs H)
    (hM : DLMore Fs H) : (G0 Fs t \ G0b Fs H t).card ≤ 3 * (Low Fs).card := by
  classical
  have a7   : G0 Fs t \ G0b Fs H t ⊆ (Low Fs).biUnion (TriEdges H) := by
    intro e he
    rw [mem_sdiff] at he
    obtain ⟨v6, al⟩ := he
    simp only [G0b, mem_filter, not_and, not_forall, exists_prop] at al
    obtain ⟨x, x', hb, g9, f, hf, ug, ue⟩ := al v6
    have oy := (mem_filter.1 v6).2
    obtain ⟨a, b, c, h1, h2, hτ⟩ := hb.2.2
    have jh := hM x x' a b c hb h1 h2 hτ
    rw [hτ] at g9 hf
    simp only [mem_tri] at g9 hf
    have ce : ∃ g ∈ tri a b c, (Nb Fs g).card ≤ 1 := by
      unfold Moreover at jh
      rcases jh with h | h | h | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · exact ⟨_, by simp [tri], h⟩
      · exact ⟨_, by simp [tri], h⟩
      · exact ⟨_, by simp [tri], h⟩
      all_goals exfalso
      all_goals rcases g9 with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl <;>
        first | exact ug rfl | exact oy c1 | exact oy c2 | exact ue c1 | exact ue c2
    obtain ⟨g, hg, hgl⟩ := ce
    have b08 : ¬ g.IsDiag := by
      simp only [mem_tri] at hg
      rcases hg with rfl | rfl | rfl <;> simp <;> omega
    refine mem_biUnion.2 ⟨g, by simp [Low, b08, hgl], ?_⟩
    simp only [TriEdges, mem_filter, mem_univ, true_and]
    refine ⟨x, x', hb, hτ ▸ hg, ?_⟩
    rw [hτ]; simp only [mem_tri]; exact g9
  calc _ ≤ ((Low Fs).biUnion (TriEdges H)).card := Qb a7
    _ ≤ ∑ f ∈ Low Fs, (TriEdges H f).card := card_biUnion_le
    _ ≤ ∑ _f ∈ Low Fs, 3 := Qf (λ f _ ↦ TriEdges_card b5 f)
    _ = 3 * (Low Fs).card := by rw [sum_const, smul_eq_mul, QB]

/-- The third vertex of the `β`-triangle through an edge. -/
lemma third_vertex {H : Finset (↥B × Sym2 (Fin n))} {x x' : ↥B} (hb : BetaPair (cmp B) H x x')
    {v u : Fin n} (he : s(v, u) ∈ CNX H x x') :
    ∃ w, w ≠ v ∧ w ≠ u ∧ CNX H x x' = tri v u w := by
  obtain ⟨p, q, r, b8, t9, m8, hpe, hT⟩ := tri_edge hb.2.2 he
  rcases Sym2.eq_iff.1 hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨r, m8.symm, t9.symm, hT⟩
  · exact ⟨r, t9.symm, m8.symm, by rw [hT, tri_perm_ab]⟩

lemma tri_mem_edges {v u w : Fin n} : s(v, u) ∈ tri v u w ∧ s(v, w) ∈ tri v u w ∧
    s(u, w) ∈ tri v u w := by
  simp [tri]

include ht d0 in
/-- Every vertex meets at most `n / 2` pairs of `G0b`. -/
lemma G0b_half {H : Finset (↥B × Sym2 (Fin n))} (b5 : Good2 (cmp B) H) (hS : DLStruct Fs H)
    (v : Fin n) : 2 * ((univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ G0b Fs H t)).card ≤ n := by
  classical
  set E := (univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ G0b Fs H t)
  have hw : ∀ u ∈ E, ∃ w, w ∉ E ∧ w ≠ v ∧ ∃ x x', BetaPair (cmp B) H x x' ∧
      CNX H x x' = tri v u w := by
    intro u hu
    have d9 := (mem_filter.1 hu).2
    have wk := (mem_filter.1 d9).1
    obtain ⟨x, x', hb, g9⟩ := G0_beta hS wk
    obtain ⟨w, hwv, hwu, hT⟩ := third_vertex hb g9
    refine ⟨w, λ hwE ↦ ?_, hwv, x, x', hb, hT⟩
    have af := (mem_filter.1 d9).2 x x' hb g9 (s(v, w)) (hT ▸ tri_mem_edges.2.1)
      (λ h ↦ hwu (QJ.1 h))
    have := (mem_filter.1 (mem_filter.1 (mem_filter.1 hwE).2).1).2
    exact this af
  rcases E.eq_empty_or_nonempty with hE | ⟨u0, hu0⟩
  · rw [hE]; simp
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hw
  have f5 : Set.InjOn f E := by
    intro u1 h1 u2 h2 a4
    obtain ⟨-, -, x1, x1', y3, n8⟩ := hf u1 h1
    obtain ⟨-, -, x2, x2', an, u6⟩ := hf u2 h2
    have z7 : CNX H x1 x1' = CNX H x2 x2' := b5 _ _ _ _ y3 an
      ⟨s(v, f u1), mem_inter.2 ⟨n8 ▸ tri_mem_edges.2.1, a4 ▸ u6 ▸ tri_mem_edges.2.1⟩⟩
    have dw := (mem_filter.1 h1).2
    by_contra a0
    have s8 : s(v, u2) ∈ CNX H x1 x1' := z7 ▸ u6 ▸ tri_mem_edges.1
    have := (mem_filter.1 dw).2 x1 x1' y3 (n8 ▸ tri_mem_edges.1) _ s8
      (λ h ↦ a0 (QJ.1 h).symm)
    exact (mem_filter.1 (mem_filter.1 (mem_filter.1 h2).2).1).2 this
  have s3 : Disjoint E (E.image f) := by
    rw [Qe]
    intro u hu d9
    obtain ⟨u', mf, rfl⟩ := mem_image.1 d9
    exact (hf u' mf).1 hu
  have iv  : v ∉ E ∪ E.image f := by
    rw [mem_union, not_or]
    refine ⟨λ h ↦ ?_, λ h ↦ ?_⟩
    · have hc : (Nb Fs s(v, v)).card = t - 2 :=
        (mem_filter.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 h).2).1).1).2
      have j9 : (Nb Fs s(v, v)).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx
        exact (PEdge_mk.1 (d0 _ ((mem_Nb Fs).1 hx))).1 rfl
      omega
    · obtain ⟨u', mf, hfu⟩ := mem_image.1 h
      exact (hf u' mf).2.1 hfu
  have a6 : (E ∪ E.image f).card + 1 ≤ n := by
    have := Qb (subset_univ (insert v (E ∪ E.image f)))
    rw [card_insert_of_notMem iv, card_univ, Fintype.card_fin] at this
    exact this
  rw [Q2 s3, card_image_of_injOn f5] at a6
  omega

lemma incl_excl3 (A B' C : Finset (Fin n)) :
    A.card + B'.card + C.card ≤ (A ∩ B').card + (A ∩ C).card + (B' ∩ C).card + n := by
  classical
  have h1 := Q7 A B'
  have h2 := Q7 (A ∪ B') C
  have h3 : ((A ∪ B') ∩ C).card ≤ (A ∩ C).card + (B' ∩ C).card := by
    rw [union_inter_distrib_right]; exact Q1 _ _
  have h4 : ((A ∪ B') ∪ C).card ≤ n := (Qb (subset_univ _)).trans (by simp)
  omega

include ht hB a9 d0 in
/-- A `β`-triangle has no pair with many common good neighbours of a single colour family. -/
lemma beta_pair_contra (hL : LocStar t G) (h0 : Fin n) (hR : ¬ G.HasRepeatedDisjointUnion)
    {H : Finset (↥B × Sym2 (Fin n))} (de : H ⊆ proj G B) {x x' : ↥B}
    (hb : BetaPair (cmp B) H x x') {p q r : Fin n} (b8 : p ≠ q) (t9 : q ≠ r) (m8 : p ≠ r)
    (hT : CNX H x x' = tri p q r) (hp : p ∉ Bst Fs t) (hq : q ∉ Bst Fs t) (hr : r ∉ Bst Fs t)
    (N2 : Fin n → Finset (Fin n))
    (m9 : ∀ v w, w ∈ N2 v → Nb Fs s(v, w) ∈ J2 Fs t ∧ w ∉ Bst Fs t ∧ w ≠ v)
    (us : (J2 Fs t).card * (J2 Fs t).card + 2 ≤ (N2 p ∩ N2 q).card) : False := by
  classical
  have w3 : ∀ S ∈ J2 Fs t, S.card = t - 2 := λ S hS ↦ (mem_filter.1 (mem_filter.1 hS).1).2.1
  have nw : ∀ z, z ∉ Bst Fs t → ∀ S ∈ J2 Fs t, ¬ ∀ T ∈ S, z ∈ T.1 := by
    intro z hz S hS t5
    exact hz (mem_filter.2 ⟨mem_univ _, S, hS, t5⟩)
  have hpW : p ∉ N2 p ∩ N2 q := λ h ↦ (m9 p p (mem_inter.1 h).1).2.2 rfl
  have hqW : q ∉ N2 p ∩ N2 q := λ h ↦ (m9 q q (mem_inter.1 h).2).2.2 rfl
  obtain ⟨S, ey⟩ := mono_K2t ht hB col a9 d0 hL b8 (N2 p ∩ N2 q) hpW hqW (J2 Fs t) w3
    (λ w hw ↦ ⟨(m9 p w (mem_inter.1 hw).1).1, (m9 q w (mem_inter.1 hw).2).1⟩)
    (λ   S hS z hz ↦  by
      rcases hz with rfl | rfl | hz
      · exact nw _ hp S hS
      · exact nw _ hq S hS
      · exact nw _ (m9 p z (mem_inter.1 hz).1).2.1 S hS)
  set Wm := (N2 p ∩ N2 q).filter (λ w ↦ Nb Fs s(p, w) = S ∧ Nb Fs s(q, w) = S)
  obtain ⟨w1, hw1, w2, hw2, a64⟩ := Zj.1 (show 1 < Wm.card by omega)
  have ts := (mem_filter.1 hw1).2
  have hm2 := (mem_filter.1 hw2).2
  have o6 : S ∈ J2 Fs t := ts.1 ▸ (m9 p w1 (mem_inter.1 (mem_filter.1 hw1).1).1).1
  have js : ∀ w, Nb Fs s(p, w) = S → Nb Fs s(q, w) = S →
      ∀ T ∈ S, (T, s(p, w)) ∈ Fs ∧ (T, s(q, w)) ∈ Fs := by
    intro w h1 h2 T hT
    exact ⟨(mem_Nb Fs).1 (h1 ▸ hT), (mem_Nb Fs).1 (h2 ▸ hT)⟩
  obtain ⟨c0, jy⟩ := hL p q b8
  have ej : ∀ T ∈ S, c0 ∈ T.1 := by
    rcases ctr_family ht hB d0 jy b8 (js w1 ts.1 ts.2) with h | h
    · rcases ctr_family ht hB d0 jy b8 (js w2 hm2.1 hm2.2) with h' | h'
      · exact absurd (h.symm.trans h') a64
      · exact h'
    · exact h
  have b31 : c0 ∈ Bst Fs t := mem_filter.2 ⟨mem_univ _, S, o6, ej⟩
  have hTp : CNX (proj G B) x x' = tri p q r := by
    rw [hb.of_sub de (proj_good1 ht hB hR h0)]; exact hT
  have := center_eq_third ht hB hb.2.1 b8 t9 m8 hTp jy
  exact hr (this ▸ b31)

include ht hB a9 d0 in
/-- No `β`-triangle has all three vertices of large good degree. -/
lemma no_beta_in_V (hL : LocStar t G) (h0 : Fin n) (hR : ¬ G.HasRepeatedDisjointUnion)
    {H : Finset (↥B × Sym2 (Fin n))} (de : H ⊆ proj G B) {x x' : ↥B}
    (hb : BetaPair (cmp B) H x x') {a b c : Fin n} (a8 : a ≠ b) (g7 : b ≠ c) (i0 : a ≠ c)
    (hT : CNX H x x' = tri a b c) (ha : a ∉ Bst Fs t) (e6 : b ∉ Bst Fs t) (hc : c ∉ Bst Fs t)
    (N2 : Fin n → Finset (Fin n))
    (m9 : ∀ v w, w ∈ N2 v → Nb Fs s(v, w) ∈ J2 Fs t ∧ w ∉ Bst Fs t ∧ w ≠ v)
    (ib : 9 * n ≤ 8 * ((N2 a).card + (N2 b).card + (N2 c).card))
    (hn : 24 * ((J2 Fs t).card * (J2 Fs t).card + 2) ≤ n) : False := by
  have hie := incl_excl3 (N2 a) (N2 b) (N2 c)
  have key : 24 * ((J2 Fs t).card * (J2 Fs t).card + 2) ≤
      24 * max (N2 a ∩ N2 b).card (max (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card) := by
    have := le_max_left (N2 a ∩ N2 b).card (max (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card)
    have := le_max_left (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card
    have := le_max_right (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card
    have := le_max_right (N2 a ∩ N2 b).card (max (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card)
    omega
  rcases le_total (max (N2 a ∩ N2 c).card (N2 b ∩ N2 c).card) (N2 a ∩ N2 b).card with h | h
  · rw [max_eq_left h] at key
    exact beta_pair_contra ht hB col a9 d0 hL h0 hR de hb a8 g7 i0 hT ha e6 hc N2 m9
      (by omega)
  · rw [max_eq_right h] at key
    rcases le_total (N2 b ∩ N2 c).card (N2 a ∩ N2 c).card with h' | h'
    · rw [max_eq_left h'] at key
      exact beta_pair_contra ht hB col a9 d0 hL h0 hR de hb i0 g7.symm a8 dd ha hc e6
        N2 m9 (by omega)
    · rw [max_eq_right h'] at key
      exact beta_pair_contra ht hB col a9 d0 hL h0 hR de hb g7 i0.symm a8.symm hT'' e6 hc ha
        N2 m9 (by omega)
  where
    dd : CNX H x x' = tri a c b := by rw [hT, tri_perm_bc]
    hT'' : CNX H x x' = tri b c a := by rw [hT, tri_perm_ab, tri_perm_bc]

/-- Inside a set `V` containing no `β`-triangle, `G0b`-degrees are bounded by `|Vᶜ|`. -/
lemma G0b_deg_V {H : Finset (↥B × Sym2 (Fin n))} (b5 : Good2 (cmp B) H) (hS : DLStruct Fs H)
    (V : Finset (Fin n))
    (hV : ∀ x x' a b c, BetaPair (cmp B) H x x' → CNX H x x' = tri a b c → a ∈ V → b ∈ V →
      c ∈ V → False)
    {v : Fin n} (hv : v ∈ V) :
    ((univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ G0b Fs H t)).card ≤ (univ \ V).card := by
  classical
  set E := (univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ G0b Fs H t)
  have hw : ∀ u ∈ E, ∃ z, z ∉ V ∧ ∃ x x' w, BetaPair (cmp B) H x x' ∧
      CNX H x x' = tri v u w ∧ (z = u ∨ z = w) := by
    intro u hu
    have d9 := (mem_filter.1 hu).2
    obtain ⟨x, x', hb, g9⟩ := G0_beta hS (mem_filter.1 d9).1
    obtain ⟨w, -, -, hT⟩ := third_vertex hb g9
    by_cases huV : u ∈ V
    · by_cases hwV : w ∈ V
      · exact absurd (hV x x' v u w hb hT hv huV hwV) id
      · exact ⟨w, hwV, x, x', w, hb, hT, Or.inr rfl⟩
    · exact ⟨u, huV, x, x', w, hb, hT, Or.inl rfl⟩
  rcases E.eq_empty_or_nonempty with hE | ⟨u0, -⟩
  · rw [hE]; simp
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hw
  calc E.card ≤ (univ \ V).card := by
        apply card_le_card_of_injOn f
        · intro u hu
          exact mem_coe.2 (mem_sdiff.2 ⟨mem_univ _, (hf u hu).1⟩)
        · intro u1 h1 u2 h2 a4
          obtain ⟨k7, x1, x1', w1, y3, n8, a51⟩ := hf u1 h1
          obtain ⟨-, x2, x2', w2, an, u6, a50⟩ := hf u2 h2
          have ob : f u1 ≠ v := λ h ↦ k7 (h ▸ hv)
          have m1 : s(v, f u1) ∈ CNX H x1 x1' := by
            rw [n8]; rcases a51 with h | h <;> rw [h] <;> simp [tri]
          have m2 : s(v, f u1) ∈ CNX H x2 x2' := by
            rw [u6, a4]; rcases a50 with h | h <;> rw [h] <;> simp [tri]
          have z7 := b5 _ _ _ _ y3 an ⟨_, mem_inter.2 ⟨m1, m2⟩⟩
          by_contra a0
          have dw := (mem_filter.1 h1).2
          have e2 : s(v, u2) ∈ CNX H x1 x1' := by rw [z7, u6]; simp [tri]
          have := (mem_filter.1 dw).2 x1 x1' y3 (by rw [n8]; simp [tri]) _ e2
            (λ h ↦ a0 (QJ.1 h).symm)
          exact (mem_filter.1 (mem_filter.1 (mem_filter.1 h2).2).1).2 this
    _ = _ := rfl

/-- Handshake lemma for a set of non-diagonal pairs. -/
lemma handshake (Q : Finset (Sym2 (Fin n))) (hQ : ∀ e ∈ Q, ¬ e.IsDiag) :
    ∑ v : Fin n, ((univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ Q)).card = 2 * Q.card := by
  classical
  have h1 : ∑ v : Fin n, ((univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ Q)).card =
      ((univ : Finset (Fin n × Fin n)).filter (λ p ↦ s(p.1, p.2) ∈ Q)).card := by
    rw [QC (f := Prod.fst) (t := univ) (λ _ _ ↦ mem_univ _)]
    apply Qo rfl
    intro v _
    apply X2 (λ u _ ↦ (v, u))
    · intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; simp_all
    · intro u _ u' _ h; simpa using h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨p.2, by simp only [mem_filter, mem_univ, true_and]; rw [← hp.2]; exact hp.1,
        by rw [← hp.2]⟩
  rw [h1, QC
    (s := (univ : Finset (Fin n × Fin n)).filter (λ p ↦ s(p.1, p.2) ∈ Q))
    (f := λ p : Fin n × Fin n ↦ s(p.1, p.2)) (t := Q) (λ p hp ↦ (mem_filter.1 hp).2)]
  rw [QB, ← smul_eq_mul, ← sum_const]
  apply Qo rfl
  intro e he
  obtain ⟨⟨a, b⟩, rfl⟩ := ZO e
  have a8 : a ≠ b := λ h ↦ hQ _ he (by simp [h])
  have : ((univ : Finset (Fin n × Fin n)).filter (λ p ↦ s(p.1, p.2) ∈ Q)).filter
      (λ p ↦ s(p.1, p.2) = Quot.mk _ (a, b)) = {(a, b), (b, a)} := by
    ext ⟨p, q⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      have h' : s(p, q) = s(a, b) := h
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨he, rfl⟩
      · exact ⟨by rw [Sym2.eq_swap]; exact he, Sym2.eq_swap⟩
  rw [this, QM (by simp [a8])]

include ht hB a9 d0 in
/-- **The cluster lemma** for a single block, with explicit error terms. -/
theorem cluster (hL : LocStar t G) (h0 : Fin n) (hR : ¬ G.HasRepeatedDisjointUnion)
    {H : Finset (↥B × Sym2 (Fin n))} (_hFsH : Fs ⊆ H) (de : H ⊆ proj G B)
    (b5 : Good2 (cmp B) H) (hS : DLStruct Fs H) (hM : DLMore Fs H) (δN : ℕ)
    (pa : (t - 2) * n.choose 2 ≤ Fs.card + δN)
    (ei : 24 * ((J2 Fs t).card * (J2 Fs t).card + 2) ≤ n)
    (pj  : 16 * (4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n) +
      (n - 8) * (Bst Fs t).card + 3 * (n - 8) ≤ (n - 8) * n) :
    ∃ S : Finset ↥B, ∃ v v' : Fin n, ∃ W : Finset (Fin n), ∃ x m : ℕ,
      v ≠ v' ∧ v ∉ W ∧ v' ∉ W ∧ (∀ w ∈ W, Nb Fs s(v, w) = S ∧ Nb Fs s(v', w) = S) ∧
      (W.Nonempty → S ∈ FamC B t) ∧
      n ≤ W.card + (J2 Fs t).card * (J2 Fs t).card + 2 + 2 * m + 2 * x ∧
      (n - x - 1) * m ≤
        2 * (4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n) ∧
      (n - 8) * x ≤
        16 * (4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n) +
          (n - 8) * (Bst Fs t).card := by
  classical
  set Λ := ∑ S ∈ J1 Fs t, (leaves Fs h0 S).card with hΛ
  set b := (Bst Fs t).card with hb
  set j2 := (J2 Fs t).card with aj
  set Mis := 4 * δN + Λ + b * n with y9
  
  have j9 : ∀ p ∈ Fs, ¬ p.2.IsDiag := by
    rintro ⟨A, e⟩ hp
    obtain ⟨u, v, rfl, f4, -⟩ := d0 _ hp
    simpa using f4
  have hS' : ∀ e, CompatSet (cmp B) (Nb Fs e) ∨ (Nb Fs e).card ≤ 2 := by
    intro e
    rcases hS e with h | ⟨x, x', cs, -, -⟩
    · exact Or.inl h
    · right; rw [cs]; exact card_le_two
  have g6 := Nb_card_le ht col a9 hS'
  have hNM := notmax_card j9 g6
  set NotMax := (univ : Finset (Sym2 (Fin n))).filter
    (λ e ↦ ¬ e.IsDiag ∧ (Nb Fs e).card < t - 2) with gc
  have e44 : NotMax.card ≤ δN := by omega
  have b60 : Low Fs ⊆ NotMax := by
    intro e he
    simp only [Low, mem_filter, mem_univ, true_and] at he
    simp only [gc, mem_filter, mem_univ, true_and]
    exact ⟨he.1, by omega⟩
  have e46 := G0a_card b5 hS hM (t := t)
  have e30 := Qb b60
  have il : ∀ e ∈ Gmax Fs t, ¬ e.IsDiag := by
    intro e he hd
    have hc := (mem_filter.1 he).2
    have ma : (Nb Fs e).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx; exact j9 _ ((mem_Nb Fs).1 hx) hd
    omega
  
  set G2s := (Gmax Fs t).filter (λ e ↦ Nb Fs e ∈ J2 Fs t ∧ ∀ z ∈ e, z ∉ Bst Fs t) with b66
  set G0s := (G0b Fs H t).filter (λ e ↦ ∀ z ∈ e, z ∉ Bst Fs t) with b67
  set Q := G2s ∪ G0s with hQ
  have vy : ∀ e ∈ Q, ¬ e.IsDiag := by
    intro e he
    rcases mem_union.1 he with h | h
    · exact il e (mem_filter.1 h).1
    · exact il e (mem_filter.1 (mem_filter.1 (mem_filter.1 h).1).1).1
  
  set ND := (univ : Finset (Sym2 (Fin n))).filter (λ e ↦ ¬ e.IsDiag) with hND
  set G1 := (Gmax Fs t).filter (λ e ↦ Nb Fs e ∈ J1 Fs t) with pv
  set Touch := (Bst Fs t).biUnion (λ z ↦ (univ : Finset (Fin n)).image (λ u ↦ s(z, u)))
    with d50
  have d5     : ND ⊆ NotMax ∪ G1 ∪ (G0 Fs t \ G0b Fs H t) ∪ Touch ∪ Q := by
    intro e he
    have b20 := (mem_filter.1 he).2
    by_cases i6 : (Nb Fs e).card < t - 2
    · simp [gc, b20, i6]
    have ps : e ∈ Gmax Fs t := mem_filter.2 ⟨mem_univ _, by have := g6 e; omega⟩
    by_cases oo : ∃ z ∈ e, z ∈ Bst Fs t
    · obtain ⟨z, hz, hzB⟩ := oo
      obtain ⟨u, rfl⟩ := exists_other hz
      simp only [mem_union]
      exact Or.inl (Or.inr (mem_biUnion.2 ⟨z, hzB, mem_image.2 ⟨u, mem_univ _, rfl⟩⟩))
    push Not at oo
    by_cases hc : CompatSet (cmp B) (Nb Fs e)
    · have hF : Nb Fs e ∈ FamC B t := by
        simp only [FamC, mem_filter, mem_univ, true_and]
        exact ⟨(mem_filter.1 ps).2, hc⟩
      by_cases cw : IsStarE (cls Fs (Nb Fs e))
      · have : e ∈ G1 := mem_filter.2 ⟨ps, mem_filter.2 ⟨hF, cw⟩⟩
        simp [this]
      · have : e ∈ Q := Qt _ (mem_filter.2 ⟨ps, mem_filter.2 ⟨hF, cw⟩, oo⟩)
        simp [this]
    · have wk : e ∈ G0 Fs t := mem_filter.2 ⟨ps, hc⟩
      by_cases y4 : e ∈ G0b Fs H t
      · have : e ∈ Q := Qr _ (mem_filter.2 ⟨y4, oo⟩)
        simp [this]
      · have : e ∈ G0 Fs t \ G0b Fs H t := mem_sdiff.2 ⟨wk, y4⟩
        simp [this]
  have e45  : G1.card ≤ Λ := by
    calc G1.card ≤ ((J1 Fs t).biUnion (cls Fs)).card := by
          apply Qb
          intro e he
          exact mem_biUnion.2 ⟨_, (mem_filter.1 he).2, mem_cls.2 rfl⟩
      _ ≤ ∑ S ∈ J1 Fs t, (cls Fs S).card := card_biUnion_le
      _ ≤ Λ := Qf (λ S hS ↦ cls_card_le_leaves h0 (mem_filter.1 hS).2)
  have v9  : Touch.card ≤ b * n := by
    calc Touch.card ≤ ∑ z ∈ Bst Fs t, ((univ : Finset (Fin n)).image (λ u ↦ s(z, u))).card :=
          card_biUnion_le
      _ ≤ ∑ _z ∈ Bst Fs t, n := Qf (λ z _ ↦ Q3.trans (by simp))
      _ = b * n := by rw [sum_const, smul_eq_mul]
  have b59 : ND.card = n.choose 2 := card_nondiag
  have e27 : n.choose 2 ≤ Mis + Q.card := by
    have := Qb d5
    have h1 := Q1 (NotMax ∪ G1 ∪ (G0 Fs t \ G0b Fs H t) ∪ Touch) Q
    have h2 := Q1 (NotMax ∪ G1 ∪ (G0 Fs t \ G0b Fs H t)) Touch
    have h3 := Q1 (NotMax ∪ G1) (G0 Fs t \ G0b Fs H t)
    have h4 := Q1 NotMax G1
    omega
  
  set dQ : Fin n → ℕ := λ v ↦ ((univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ Q)).card
    with hdQ
  have hhs := handshake Q vy
  have yj := handshake ND (λ e he ↦ (mem_filter.1 he).2)
  have kr : ∀ v : Fin n, ((univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ ND)).card =
      n - 1 := by
    intro v
    have : (univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ ND) = univ.erase v := by
      ext u; simp [hND, eq_comm]
    rw [this, Qj (mem_univ _), card_univ, Fintype.card_fin]
  rw [Qo rfl (λ v _ ↦ kr v), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, b59] at yj
  have bq : ∀ v, dQ v ≤ n - 1 := by
    intro v
    rw [← kr v]
    apply Qb
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact mem_filter.2 ⟨mem_univ _, vy _ hu⟩
  set mm : Fin n → ℕ := λ v ↦ n - 1 - dQ v with fw
  have sw : ∑ v : Fin n, mm v ≤ 2 * Mis := by
    have h1 : ∑ v : Fin n, mm v + ∑ v : Fin n, dQ v = ∑ _v : Fin n, (n - 1) := by
      rw [← sum_add_distrib]
      apply Qo rfl
      intro v _
      simp only [fw]; have := bq v; omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : ∑ v : Fin n, dQ v = 2 * Q.card := hhs
    omega
  
  set N2 : Fin n → Finset (Fin n) := λ v ↦ (univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ G2s)
    with ks
  have m9 : ∀ v w, w ∈ N2 v → Nb Fs s(v, w) ∈ J2 Fs t ∧ w ∉ Bst Fs t ∧ w ≠ v := by
    intro v w hw
    simp only [ks, mem_filter, mem_univ, true_and, b66] at hw
    refine ⟨hw.2.1, hw.2.2 w (by simp), λ h ↦ il _ hw.1 (by simp [h])⟩
  set E0 : Fin n → Finset (Fin n) := λ v ↦
    (univ : Finset (Fin n)).filter (λ u ↦ s(v, u) ∈ G0b Fs H t) with kw
  have cz        : ∀ v, dQ v ≤ (N2 v).card + (E0 v).card := by
    intro v
    calc dQ v ≤ (N2 v ∪ E0 v).card := by
          apply Qb
          intro u hu
          simp only [mem_filter, mem_univ, true_and, hQ, mem_union, b67] at hu
          rcases hu with h | h
          · exact Qt _ (by simp [ks, h])
          · exact Qr _ (by simp [kw, h.1])
      _ ≤ _ := Q1 _ _
  have ri : ∀ v, 2 * (E0 v).card ≤ n := λ v ↦ G0b_half ht d0 b5 hS v
  
  set V := (univ : Finset (Fin n)).filter (λ v ↦ v ∉ Bst Fs t ∧ 7 * n ≤ 8 * dQ v) with yv
  have vf : ∀ v ∈ V, 3 * n ≤ 8 * (N2 v).card := by
    intro v hv
    have h1 := (mem_filter.1 hv).2.2
    have h2 := cz v
    have h3 := ri v
    omega
  have a86 : ∀ x x' a b' c, BetaPair (cmp B) H x x' → CNX H x x' = tri a b' c → a ∈ V →
      b' ∈ V → c ∈ V → False := by
    intro x x' a b' c hbt hT ha e6 hc
    have hd : ∀ {p q : Fin n}, s(p, q) ∈ CNX H x x' → p ≠ q := by
      intro p q h b8
      rw [mem_CNX] at h
      exact (PEdge_mk.1 ((mem_proj).1 (de h.1))).1 b8
    have a8 : a ≠ b' := hd (hT ▸ (by simp [tri]))
    have g7 : b' ≠ c := hd (hT ▸ (by simp [tri]))
    have i0 : a ≠ c := hd (hT ▸ (by simp [tri]))
    exact no_beta_in_V ht hB col a9 d0 hL h0 hR de hbt a8 g7 i0 hT
      (mem_filter.1 ha).2.1 (mem_filter.1 e6).2.1 (mem_filter.1 hc).2.1 N2 m9
      (by have := vf a ha; have := vf b' e6; have := vf c hc; omega) ei
  have b75 : ∀ v ∈ V, (E0 v).card ≤ (univ \ V).card := λ v hv ↦ G0b_deg_V b5 hS V a86 hv
  set x := (univ \ V).card with hx
  
  have sc  : (n - 8) * x ≤ 16 * Mis + (n - 8) * b := by
    set Lo := (univ : Finset (Fin n)).filter (λ v ↦ 8 * dQ v < 7 * n)
    have a7 : univ \ V ⊆ Bst Fs t ∪ Lo := by
      intro v hv
      simp only [mem_sdiff, mem_univ, true_and, yv, mem_filter, not_and_or, not_not,
        not_le] at hv
      rcases hv with h | h
      · exact Qt _ h
      · exact Qr _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have hLo : (n - 8) * Lo.card ≤ 16 * Mis := by
      calc (n - 8) * Lo.card = ∑ _v ∈ Lo, (n - 8) := by rw [sum_const, smul_eq_mul, QB]
        _ ≤ ∑ v ∈ Lo, 8 * mm v := by
            apply Qf
            intro v hv
            have := (mem_filter.1 hv).2
            have := bq v
            simp only [fw]; omega
        _ ≤ ∑ v : Fin n, 8 * mm v := ZD (subset_univ _)
        _ = 8 * ∑ v : Fin n, mm v := by rw [mul_sum]
        _ ≤ 16 * Mis := by omega
    have := Qb a7
    have := Q1 (Bst Fs t) Lo
    have : (n - 8) * x ≤ (n - 8) * (b + Lo.card) := Qd _ (by omega)
    rw [Xh] at this
    omega
  have hVc : V.card + x = n := by
    rw [hx, Qq (subset_univ _), card_univ, Fintype.card_fin]
    have := Qb (subset_univ V); simp at this; omega
  have ve : 3 ≤ V.card := by
    have h1 : (n - 8) * (x + 3) ≤ (n - 8) * n := by rw [Xh]; omega
    rcases Z9 (n - 8) with h | h
    · omega
    · have := Nat.le_of_mul_le_mul_left h1 h; omega
  
  obtain ⟨v, hv, xi⟩ := Xe V mm (Qm.1 (by omega))
  obtain ⟨v', j8, sp⟩ := Xe (V.erase v) mm
    (Qm.1 (by rw [Qj hv]; omega))
  have o0 : v ≠ v' := λ h ↦ (Qs.1 j8).1 h.symm
  have me := (Qs.1 j8).2
  have hmv : mm v ≤ mm v' := xi v' me
  have ho2 : (n - x - 1) * mm v' ≤ 2 * Mis := by
    calc (n - x - 1) * mm v' = ∑ _u ∈ V.erase v, mm v' := by
          rw [sum_const, smul_eq_mul, Qj hv]; congr 1; omega
      _ ≤ ∑ u ∈ V.erase v, mm u := Qf (λ u hu ↦ sp u hu)
      _ ≤ ∑ u : Fin n, mm u := ZD (subset_univ _)
      _ ≤ 2 * Mis := sw
  
  have wc : ∀ u ∈ V, n - 1 - mm u ≤ (N2 u).card + x := by
    intro u hu
    have h1 := cz u
    have h2 := b75 u hu
    have h3 := bq u
    simp only [fw]; omega
  have b41 : (N2 v).card + (N2 v').card ≤ (N2 v ∩ N2 v').card + n := by
    have e1 := Q7 (N2 v) (N2 v')
    have e2 : (N2 v ∪ N2 v').card ≤ n := (Qb (subset_univ _)).trans (by simp)
    omega
  set W0 := N2 v ∩ N2 v' with hW0
  have sm : v ∉ W0 := λ h ↦ (m9 v v (mem_inter.1 h).1).2.2 rfl
  have ol : v' ∉ W0 := λ h ↦ (m9 v' v' (mem_inter.1 h).2).2.2 rfl
  have bd : ∀ z, z ∉ Bst Fs t → ∀ S ∈ J2 Fs t, ¬ ∀ T ∈ S, z ∈ T.1 := by
    intro z hz S hS t5
    exact hz (mem_filter.2 ⟨mem_univ _, S, hS, t5⟩)
  obtain ⟨S, ey⟩ := mono_K2t ht hB col a9 d0 hL o0 W0 sm ol (J2 Fs t)
    (λ S hS ↦ (mem_filter.1 (mem_filter.1 hS).1).2.1)
    (λ w hw ↦ ⟨(m9 v w (mem_inter.1 hw).1).1, (m9 v' w (mem_inter.1 hw).2).1⟩)
    (λ   S hS z hz ↦  by
      rcases hz with rfl | rfl | hz
      · exact bd _ (mem_filter.1 hv).2.1 S hS
      · exact bd _ (mem_filter.1 me).2.1 S hS
      · exact bd _ (m9 v z (mem_inter.1 hz).1).2.1 S hS)
  set W := W0.filter (λ w ↦ Nb Fs s(v, w) = S ∧ Nb Fs s(v', w) = S) with hW
  refine ⟨S, v, v', W, x, mm v', o0, λ h ↦ sm (mem_filter.1 h).1,
    λ h ↦ ol (mem_filter.1 h).1, λ w hw ↦ (mem_filter.1 hw).2, ?_, ?_, ho2, sc⟩
  · rintro ⟨w, hw⟩
    have j7 := mem_filter.1 hw
    rw [← j7.2.1]
    exact (mem_filter.1 (m9 v w (mem_inter.1 j7.1).1).1).1
  · have h1 := wc v hv
    have h2 := wc v' me
    have h3 := bq v
    have h4 := bq v'
    have k1 : (N2 v).card + (N2 v').card ≤ W.card + j2 * j2 + n := by
      have e1 := ey; rw [← aj] at e1; have := b41; omega
    have k2 : dQ v ≤ (N2 v).card + x := by simp only [fw] at h1; omega
    have k3 : dQ v' ≤ (N2 v').card + x := by simp only [fw] at h2; omega
    have k4 : dQ v' ≤ dQ v := by simp only [fw] at hmv; omega
    show n ≤ W.card + j2 * j2 + 2 + 2 * (n - 1 - dQ v') + 2 * x
    omega

end Cluster

end OMA_H2

/-
# Erdős 643, CN-stability: averaging over permutations (replacing the random permutation)
-/

namespace OMA_H2

open Finset OMA_DL

variable {n : ℕ}

/-- Two colourings with the same fibre sizes differ by a permutation. -/
lemma exists_perm_of_fibres {C : Type*} [Fintype C] [DecidableEq C] (p ψ : Fin n → C)
    (h : ∀ c, (univ.filter (λ v ↦ p v = c)).card = (univ.filter (λ v ↦ ψ v = c)).card) :
    ∃ τ : Equiv.Perm (Fin n), ∀ v, ψ (τ v) = p v := by
  classical
  have e : ∀ c, {v // p v = c} ≃ {v // ψ v = c} := λ c ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h c])
  let τ : Equiv.Perm (Fin n) := (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv ψ))
  exact ⟨τ, λ v ↦ (e (p v) ⟨v, rfl⟩).2⟩

/-- The image of a set under a permutation. -/
def img (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Finset (Fin n) := A.map σ.toEmbedding

@[simp] lemma mem_img {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {v : Fin n} :
    v ∈ img σ A ↔ σ.symm v ∈ A := by
  simp only [img, mem_map_equiv]

lemma img_mul (σ τ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    img (τ * σ) A = img τ (img σ A) := by
  ext v; simp [Equiv.Perm.mul_def]

lemma img_one (A : Finset (Fin n)) : img (1 : Equiv.Perm (Fin n)) A = A := by
  ext v; rw [mem_img]; exact Iff.rfl

lemma card_img (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : (img σ A).card = A.card := by
  simp [img]

lemma img_inter (σ : Equiv.Perm (Fin n)) (A A' : Finset (Fin n)) :
    img σ (A ∩ A') = img σ A ∩ img σ A' := by
  ext v; simp

/-- The colouring recording a pair of sets. -/
def pcol (A A' : Finset (Fin n)) (v : Fin n) : Fin 4 :=
  if v ∈ A then (if v ∈ A' then 2 else 0) else (if v ∈ A' then 1 else 3)

lemma pcol_card (A A' : Finset (Fin n)) (c : Fin 4) :
    ((univ : Finset (Fin n)).filter (λ v ↦ pcol A A' v = c)).card =
      if c = 0 then (A \ A').card else if c = 1 then (A' \ A).card else
      if c = 2 then (A ∩ A').card else (univ \ (A ∪ A')).card := by
  classical
  fin_cases c <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
    Fin.reduceEq] <;> congr 1 <;> ext v <;> rw [mem_filter] <;> by_cases h1 : v ∈ A <;>
    by_cases h2 : v ∈ A' <;> simp [pcol, h1, h2]

/-- The ordered pairs of sets with the same sizes and intersection size as `(A, A')`. -/
noncomputable def Pj (A A' : Finset (Fin n)) : Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical
  exact univ.filter (λ P ↦ P.1.card = A.card ∧ P.2.card = A'.card ∧
    (P.1 ∩ P.2).card = (A ∩ A').card)

lemma mem_Pj {A A' : Finset (Fin n)} {P : Finset (Fin n) × Finset (Fin n)} :
    P ∈ Pj A A' ↔ P.1.card = A.card ∧ P.2.card = A'.card ∧ (P.1 ∩ P.2).card = (A ∩ A').card := by
  classical
  simp [Pj]

lemma img_mem_Pj (σ : Equiv.Perm (Fin n)) (A A' : Finset (Fin n)) :
    (img σ A, img σ A') ∈ Pj A A' := by
  rw [mem_Pj]
  refine ⟨card_img _ _, card_img _ _, ?_⟩
  simp only; rw [← img_inter, card_img]

/-- For a pair in `Pj A A'` there is a permutation carrying `(A, A')` to it. -/
lemma exists_perm_pair {A A' : Finset (Fin n)} {P : Finset (Fin n) × Finset (Fin n)}
    (hP : P ∈ Pj A A') : ∃ τ : Equiv.Perm (Fin n), img τ A = P.1 ∧ img τ A' = P.2 := by
  classical
  rw [mem_Pj] at hP
  obtain ⟨h1, h2, h3⟩ := hP
  have hc : ∀ c, ((univ : Finset (Fin n)).filter (λ v ↦ pcol A A' v = c)).card =
      ((univ : Finset (Fin n)).filter (λ v ↦ pcol P.1 P.2 v = c)).card := by
    intro c
    rw [pcol_card, pcol_card]
    have e1 : (A \ A').card = A.card - (A ∩ A').card := by
      rw [Z7]; congr 1; rw [Zl]
    have e2 : (A' \ A).card = A'.card - (A ∩ A').card := by
      rw [Z7]
    have f1 : (P.1 \ P.2).card = P.1.card - (P.1 ∩ P.2).card := by
      rw [Z7]; congr 1; rw [Zl]
    have f2 : (P.2 \ P.1).card = P.2.card - (P.1 ∩ P.2).card := by
      rw [Z7]
    have g1 : (univ \ (A ∪ A')).card = n - (A.card + A'.card - (A ∩ A').card) := by
      rw [Qq (subset_univ _), card_univ, Fintype.card_fin]
      have := Q7 A A'; congr 1; omega
    have g2 : (univ \ (P.1 ∪ P.2)).card = n - (P.1.card + P.2.card - (P.1 ∩ P.2).card) := by
      rw [Qq (subset_univ _), card_univ, Fintype.card_fin]
      have := Q7 P.1 P.2; congr 1; omega
    split_ifs
    · rw [e1, f1, h1, h3]
    · rw [e2, f2, h2, h3]
    · exact h3.symm
    · rw [g1, g2, h1, h2, h3]
  obtain ⟨τ, hτ⟩ := exists_perm_of_fibres (pcol A A') (pcol P.1 P.2) hc
  refine ⟨τ, ?_, ?_⟩
  · ext v
    rw [mem_img]
    have := hτ (τ.symm v)
    simp only [Xp, pcol] at this
    by_contra a0
    split_ifs at this <;> simp_all
  · ext v
    rw [mem_img]
    have := hτ (τ.symm v)
    simp only [Xp, pcol] at this
    by_contra a0
    split_ifs at this <;> simp_all

lemma img_symm_of {τ : Equiv.Perm (Fin n)} {A B : Finset (Fin n)} (h : img τ A = B) :
    img τ⁻¹ B = A := by
  rw [← h, ← img_mul]; simp [img_one]

/-- **Averaging over permutations.** -/
theorem perm_avg (A A' : Finset (Fin n)) (g : Finset (Fin n) × Finset (Fin n) → ℕ) :
    (∑ σ : Equiv.Perm (Fin n), g (img σ A, img σ A')) * (Pj A A').card =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ P ∈ Pj A A', g P := by
  classical
  set fib : Finset (Fin n) × Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    λ P ↦ univ.filter (λ σ ↦ (img σ A, img σ A') = P) with na
  set K := (fib (A, A')).card with hK
  have br : ∀ P ∈ Pj A A', (fib P).card = K := by
    intro P hP
    obtain ⟨τ, h1, h2⟩ := exists_perm_pair hP
    symm
    apply X2 (λ σ _ ↦ τ * σ)
    · intro σ hσ
      simp only [na, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hσ ⊢
      rw [img_mul, img_mul, hσ.1, hσ.2]
      exact Prod.ext h1 h2
    · intro σ _ σ' _ h; exact mul_left_cancel h
    · intro σ' nz
      refine ⟨τ⁻¹ * σ', ?_, by simp⟩
      simp only [na, mem_filter, mem_univ, true_and, Prod.mk.injEq] at nz ⊢
      rw [img_mul, img_mul]
      have e1 : img σ' A = P.1 := by rw [← nz]
      have e2 : img σ' A' = P.2 := by rw [← nz]
      rw [e1, e2]
      exact ⟨img_symm_of h1, img_symm_of h2⟩
  have ov : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))), (img σ A, img σ A') ∈ Pj A A' :=
    λ σ _ ↦ img_mem_Pj σ A A'
  have k6 : ∑ σ : Equiv.Perm (Fin n), g (img σ A, img σ A') = K * ∑ P ∈ Pj A A', g P := by
    rw [← X8 ov, mul_sum]
    apply Qo rfl
    intro P hP
    rw [← br P hP, card_eq_sum_ones, sum_mul, one_mul]
    apply Qo rfl
    intro σ hσ
    rw [(mem_filter.1 hσ).2]
  have a6 : Fintype.card (Equiv.Perm (Fin n)) = K * (Pj A A').card := by
    have := k6.symm.trans rfl
    have h1 := X8 ov (λ _ ↦ (1 : ℕ))
    rw [← card_univ, card_eq_sum_ones, ← h1]
    rw [QB, card_eq_sum_ones, sum_mul, one_mul]
    apply Qo rfl
    intro P hP
    rw [← card_eq_sum_ones]
    exact br P hP
  rw [k6, a6]; ring

/- ## Common links of disjoint sets and the cleaning function -/

open scoped Classical in
/-- `CN_G(S, S')`: sets `T` disjoint from `S ∪ S'` with `S ∪ T, S' ∪ T ∈ G`. -/
noncomputable def CNG (G : Finset (Finset (Fin n))) (S S' : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  univ.filter (λ T ↦ Disjoint T S ∧ Disjoint T S' ∧ S ∪ T ∈ G ∧ S' ∪ T ∈ G)

lemma mem_CNG {G : Finset (Finset (Fin n))} {S S' T : Finset (Fin n)} :
    T ∈ CNG G S S' ↔ Disjoint T S ∧ Disjoint T S' ∧ S ∪ T ∈ G ∧ S' ∪ T ∈ G := by
  classical
  simp [CNG]

/-- A family of sets with a common vertex. -/
def StarF (F : Finset (Finset (Fin n))) : Prop := ∃ c, ∀ T ∈ F, c ∈ T

open scoped Classical in
/-- The chosen centre of `CN_G(S, S')` (arbitrary if it is not a star). -/
noncomputable def frc (G : Finset (Finset (Fin n))) (h0 : Fin n) (S S' : Finset (Fin n)) : Fin n :=
  if h : StarF (CNG G S S') then h.choose else h0

lemma frc_spec {G : Finset (Finset (Fin n))} (h0 : Fin n) {S S' : Finset (Fin n)}
    (h : StarF (CNG G S S')) : ∀ T ∈ CNG G S S', frc G h0 S S' ∈ T := by
  classical
  rw [frc, QX h]; exact h.choose_spec

/-- Common links of disjoint nonempty sets are intersecting. -/
lemma CNG_intersecting {G : Finset (Finset (Fin n))} (hR : ¬ G.HasRepeatedDisjointUnion)
    {S S' : Finset (Fin n)} (bb : Disjoint S S') (hS : S.Nonempty) (hS' : S'.Nonempty)
    {T T' : Finset (Fin n)} (hT : T ∈ CNG G S S') (dd : T' ∈ CNG G S S') (nq : T.Nonempty) :
    (T ∩ T').Nonempty := by
  classical
  rw [mem_CNG] at hT dd
  obtain ⟨d1, d2, g1, g2⟩ := hT
  obtain ⟨d1', d2', g1', g2'⟩ := dd
  by_contra f6
  rw [Qi, ← QA] at f6
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hS'
  obtain ⟨c, hc⟩ := nq
  have a8 : a ∉ S' := Qe.1 bb ha
  have uu : b ∉ S := ZE.1 bb hb
  have un : c ∉ S := Qe.1 d1 hc
  have b29 : c ∉ S' := Qe.1 d2 hc
  have um : c ∉ T' := Qe.1 f6 hc
  have es : a ∉ T := ZE.1 d1 ha
  have no : a ∉ T' := ZE.1 d1' ha
  have b33 : b ∉ T' := ZE.1 d2' hb
  apply hR
  refine ⟨S ∪ T, g1, S' ∪ T', g2', S ∪ T', g1', S' ∪ T, g2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨bb, d1'.symm⟩, ⟨d2, f6⟩⟩
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨bb, d1.symm⟩, ⟨d2', f6.symm⟩⟩
  · ext v; simp only [mem_union]; tauto
  · exact ne_of_mem_not_mem (Qt _ ha) (by simp [a8, no])
  · exact ne_of_mem_not_mem (Qt _ ha) (by simp [a8, es])
  · exact ne_of_mem_not_mem (Qr _ hc) (by simp [un, um])
  · exact ne_of_mem_not_mem (Qt _ ha) (by simp [a8, es])
  · exact ne_of_mem_not_mem (Qt _ hb) (by simp [uu, b33])
  · exact (ne_of_mem_not_mem (Qr _ hc) (by simp [b29, um])).symm

/- ## Crude counting -/

lemma card_supersets_le' (k : ℕ) (T : Finset (Fin n)) :
    ((univ.powersetCard k).filter (λ S : Finset (Fin n) ↦ T ⊆ S)).card ≤
      n ^ (k - T.card) := by
  classical
  calc ((univ.powersetCard k).filter (λ S : Finset (Fin n) ↦ T ⊆ S)).card
      ≤ (univ.powersetCard (k - T.card) : Finset (Finset (Fin n))).card := by
        apply card_le_card_of_injOn (λ S ↦ S \ T)
        · intro S hS
          rw [mem_coe, mem_filter, mem_powersetCard] at hS
          rw [mem_coe, mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          rw [Qq hS.2, hS.1.2]
        · intro S hS S' hS' h
          rw [mem_coe, mem_filter, mem_powersetCard] at hS hS'
          have h' : S \ T = S' \ T := h
          rw [← Q9 hS.2, ← Q9 hS'.2, h']
    _ = n.choose (k - T.card) := by simp
    _ ≤ n ^ (k - T.card) := Za _ _

/-- A nonstar intersecting family of `q`-sets has at most `q² n^(q-2)` members. -/
lemma nonstar_card {q : ℕ} (F : Finset (Finset (Fin n))) (a6 : ∀ T ∈ F, T.card = q)
    (hint : ∀ T ∈ F, ∀ T' ∈ F, (T ∩ T').Nonempty) (k9 : ¬ StarF F) :
    F.card ≤ q * q * n ^ (q - 2) := by
  classical
  rcases F.eq_empty_or_nonempty with he | ⟨T1, n8⟩
  · rw [he]; simp
  simp only [StarF, not_exists, not_forall, exists_prop] at k9
  choose! T2 u6 b43 using k9
  have a7 : F ⊆ T1.biUnion (λ a ↦ (T2 a).biUnion (λ b ↦
      (univ.powersetCard q).filter (λ T : Finset (Fin n) ↦ ({a, b} : Finset (Fin n)) ⊆ T))) := by
    intro T hT
    obtain ⟨a, ha⟩ := hint T hT T1 n8
    obtain ⟨b, hb⟩ := hint T hT (T2 a) (u6 a)
    rw [mem_inter] at ha hb
    refine mem_biUnion.2 ⟨a, ha.2, mem_biUnion.2 ⟨b, hb.2, mem_filter.2 ⟨?_, ?_⟩⟩⟩
    · exact mem_powersetCard.2 ⟨subset_univ _, a6 T hT⟩
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ha.1, hb.1]
  calc F.card ≤ _ := Qb a7
    _ ≤ ∑ a ∈ T1, ((T2 a).biUnion (λ b ↦ (univ.powersetCard q).filter
          (λ T : Finset (Fin n) ↦ ({a, b} : Finset (Fin n)) ⊆ T))).card := card_biUnion_le
    _ ≤ ∑ _a ∈ T1, q * n ^ (q - 2) := by
        apply Qf
        intro a _
        calc _ ≤ ∑ b ∈ T2 a, ((univ.powersetCard q).filter
              (λ T : Finset (Fin n) ↦ ({a, b} : Finset (Fin n)) ⊆ T)).card := card_biUnion_le
          _ ≤ ∑ _b ∈ T2 a, n ^ (q - 2) := by
              apply Qf
              intro b hb
              have a8 : a ≠ b := λ h ↦ b43 a (h ▸ hb)
              have := card_supersets_le' q ({a, b} : Finset (Fin n))
              rwa [QM a8] at this
          _ = q * n ^ (q - 2) := by rw [sum_const, smul_eq_mul, a6 _ (u6 a)]
    _ = q * q * n ^ (q - 2) := by rw [sum_const, smul_eq_mul, a6 _ n8, mul_assoc]

/- ## The cleaning cost of a pair -/

open scoped Classical in
/-- Vertex set of a `Y`-pair. -/
noncomputable def vset (e : Sym2 (Fin n)) : Finset (Fin n) := univ.filter (· ∈ e)

lemma vset_mk (u v : Fin n) : vset s(u, v) = {u, v} := by
  classical
  ext z; simp [vset]

open scoped Classical in
/-- The edges deleted for the pair `(B₁, B₂)`. -/
noncomputable def gam (G : Finset (Finset (Fin n))) (h0 : Fin n) (B₁ B₂ : Finset (Fin n)) : ℕ :=
  (univ.filter (λ e : Sym2 (Fin n) ↦ PEdge G B₁ e ∧ PEdge G B₂ e ∧
    frc G h0 (B₁ \ B₂) (B₂ \ B₁) ∉ e ∧ frc G h0 (B₁ \ B₂) (B₂ \ B₁) ∉ B₁ ∩ B₂)).card

open scoped Classical in
/-- The cleaning cost of a pair is at most the number of non-star common links through `B₁ ∩ B₂`. -/
lemma gam_le (G : Finset (Finset (Fin n))) (h0 : Fin n) (B₁ B₂ : Finset (Fin n)) :
    gam G h0 B₁ B₂ ≤ ((if StarF (CNG G (B₁ \ B₂) (B₂ \ B₁)) then ∅ else
      CNG G (B₁ \ B₂) (B₂ \ B₁)).filter (λ R ↦ B₁ ∩ B₂ ⊆ R)).card := by
  set f := frc G h0 (B₁ \ B₂) (B₂ \ B₁)
  apply card_le_card_of_injOn (λ e ↦ (B₁ ∩ B₂) ∪ vset e)
  · intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    obtain ⟨h1, h2, hf1, hf2⟩ := he
    obtain ⟨u, v, rfl, f4, dw, iv, pv⟩ := h1
    obtain ⟨-, hu2, hv2, wj⟩ := PEdge_mk.1 h2
    show B₁ ∩ B₂ ∪ vset s(u, v) ∈ _
    rw [vset_mk]
    have e7   : (B₁ ∩ B₂) ∪ {u, v} ∈ CNG G (B₁ \ B₂) (B₂ \ B₁) := by
      rw [mem_CNG]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Qe]; intro z hz t6
        simp only [mem_union, mem_inter, mem_insert, mem_singleton, mem_sdiff] at hz t6
        rcases hz with h | rfl | rfl <;> simp_all
      · rw [Qe]; intro z hz t6
        simp only [mem_union, mem_inter, mem_insert, mem_singleton, mem_sdiff] at hz t6
        rcases hz with h | rfl | rfl <;> simp_all
      · convert pv using 1; ext z; simp only [mem_union, mem_sdiff, mem_inter, mem_insert,
          mem_singleton]; tauto
      · convert wj using 1; ext z; simp only [mem_union, mem_sdiff, mem_inter, mem_insert,
          mem_singleton]; tauto
    rw [mem_coe, mem_filter]
    refine ⟨?_, subset_union_left⟩
    split_ifs with cw
    · exfalso
      have := frc_spec h0 cw _ e7
      simp only [mem_union, mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact hf2 h
      · exact hf1 (h ▸ ZH _ _)
      · exact hf1 (h ▸ Sym2.mem_mk_right _ _)
    · exact e7
  · intro e he e' h9 h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he h9
    obtain ⟨u, v, rfl, -, dw, iv, -⟩ := he.1
    obtain ⟨u', v', rfl, -, e38, e36, -⟩ := h9.1
    simp only [vset_mk] at h
    have key : ∀ z, z ∈ ({u, v} : Finset (Fin n)) ↔ z ∈ ({u', v'} : Finset (Fin n)) := by
      intro z
      have hz := congrArg (z ∈ ·) h
      simp only [mem_union, mem_inter, eq_iff_iff] at hz
      constructor
      · intro hm
        have : z ∉ B₁ := by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl
                                <;> assumption
        rcases hz.1 (Or.inr hm) with h | h
        · exact absurd h.1 this
        · exact h
      · intro hm
        have : z ∉ B₁ := by simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl
                                <;> assumption
        rcases hz.2 (Or.inr hm) with h | h
        · exact absurd h.1 this
        · exact h
    have hu := (key u).1 (by simp)
    have hv := (key v).1 (by simp)
    have d9 := (key u').2 (by simp)
    simp only [mem_insert, mem_singleton] at hu hv d9
    rw [Sym2.eq_iff]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all

/- ## Reindexing pairs by `(S, S', J)` -/

open scoped Classical in
/-- Ordered pairs of disjoint `k'`-sets. -/
noncomputable def Dk (k' : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter (λ SS ↦ SS.1.card = k' ∧ SS.2.card = k' ∧ Disjoint SS.1 SS.2)

lemma un_sdiff {S S' J : Finset (Fin n)} (hd : Disjoint S S') (q6 : Disjoint J S)
    (_hJ2 : Disjoint J S') : (S ∪ J) \ (S' ∪ J) = S := by
  ext z; simp only [mem_sdiff, mem_union, not_or]
  constructor
  · rintro ⟨h | h, -, hn⟩
    · exact h
    · exact absurd h hn
  · intro h
    exact ⟨Or.inl h, λ h' ↦ Qe.1 hd h h', λ h' ↦ Qe.1 q6 h' h⟩

lemma un_inter {S S' J : Finset (Fin n)} (hd : Disjoint S S') :
    (S ∪ J) ∩ (S' ∪ J) = J := by
  ext z; simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, h' | h'⟩
    · exact absurd h' (Qe.1 hd h)
    · exact h'
    · exact h
    · exact h
  · intro h; exact ⟨Or.inr h, Or.inr h⟩

lemma disj_of_sub_compl {S S' J : Finset (Fin n)} (h : J ⊆ univ \ (S ∪ S')) :
    Disjoint J S ∧ Disjoint J S' := by
  have key : ∀ z ∈ J, z ∉ S ∧ z ∉ S' := by
    intro z hz
    have := h hz
    simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at this
    exact this
  exact ⟨Qe.2 (λ z hz ↦ (key z hz).1), Qe.2 (λ z hz ↦ (key z hz).2)⟩

lemma sum_Pj_eq {A A' : Finset (Fin n)} (b79 : A.card = A'.card)
    (f : Finset (Fin n) × Finset (Fin n) → ℕ) :
    ∑ P ∈ Pj A A', f P = ∑ SS ∈ Dk (A \ A').card, ∑ J ∈ (univ \ (SS.1 ∪ SS.2)).powersetCard
      (A ∩ A').card, f (SS.1 ∪ J, SS.2 ∪ J) := by
  classical
  have hk1 : (A \ A').card + (A ∩ A').card = A.card := Qu A A'
  have jm : (A' \ A).card + (A ∩ A').card = A'.card := by
    rw [Zl]; exact Qu A' A
  rw [sum_sigma']
  symm
  refine sum_bij' (λ x _ ↦ (x.1.1 ∪ x.2, x.1.2 ∪ x.2))
    (λ P _ ↦ ⟨(P.1 \ P.2, P.2 \ P.1), P.1 ∩ P.2⟩) (λ x hx ↦ ?_) (λ P hP ↦ ?_)
    (λ x hx ↦ ?_) (λ P hP ↦ ?_) (λ x _ ↦ rfl)
  · rw [QL] at hx
    obtain ⟨y8, hJ⟩ := hx
    rw [Dk, mem_filter] at y8
    obtain ⟨-, h1, h2, hd⟩ := y8
    rw [mem_powersetCard] at hJ
    obtain ⟨hJs, wf⟩ := hJ
    obtain ⟨q6, w3⟩ := disj_of_sub_compl hJs
    rw [mem_Pj]
    refine ⟨?_, ?_, ?_⟩
    · show (x.1.1 ∪ x.2).card = A.card
      rw [Q2 q6.symm, h1, wf]; omega
    · show (x.1.2 ∪ x.2).card = A'.card
      rw [Q2 w3.symm, h2, wf]; omega
    · show ((x.1.1 ∪ x.2) ∩ (x.1.2 ∪ x.2)).card = _
      rw [un_inter hd, wf]
  · rw [mem_Pj] at hP
    obtain ⟨h1, h2, h3⟩ := hP
    have c1 : (P.1 \ P.2).card = P.1.card - (P.1 ∩ P.2).card := by
      rw [Z7]; congr 1; rw [Zl]
    have c2 : (P.2 \ P.1).card = P.2.card - (P.1 ∩ P.2).card := by rw [Z7]
    rw [QL]
    refine ⟨?_, ?_⟩
    · rw [Dk, mem_filter]
      refine ⟨mem_univ _, ?_, ?_, ?_⟩
      · show (P.1 \ P.2).card = _; rw [c1, h1, h3]; omega
      · show (P.2 \ P.1).card = _; rw [c2, h2, h3]; omega
      · show Disjoint (P.1 \ P.2) (P.2 \ P.1)
        rw [Qe]; intro z hz t6; rw [mem_sdiff] at hz t6; exact hz.2 t6.1
    · rw [mem_powersetCard]
      refine ⟨?_, h3⟩
      intro z hz
      rw [mem_inter] at hz
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
      exact ⟨λ h ↦ h.2 hz.2, λ h ↦ h.2 hz.1⟩
  · rw [QL] at hx
    obtain ⟨y8, hJ⟩ := hx
    rw [Dk, mem_filter] at y8
    obtain ⟨-, -, -, hd⟩ := y8
    obtain ⟨q6, w3⟩ := disj_of_sub_compl (mem_powersetCard.1 hJ).1
    have e1 := un_sdiff hd q6 w3
    have e2 := un_sdiff hd.symm w3 q6
    have e3 := un_inter (J := x.2) hd
    simp only [e1, e2, e3]
  · ext1
    · show P.1 \ P.2 ∪ P.1 ∩ P.2 = P.1
      exact sdiff_union_inter P.1 P.2
    · show P.2 \ P.1 ∪ P.1 ∩ P.2 = P.2
      rw [Zl]; exact sdiff_union_inter P.2 P.1

/- ## Expected cleaning cost -/

lemma power_le_binomial' {n k : ℕ} (hn : 0 < n) (f7 : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * k.factorial * (n - 1).choose k := by
  have f8 : n ≤ 2 * (n - k) := by omega
  have s9 : (n - k) ^ k ≤ (n - 1).descFactorial k := by
    simpa only [Zn (show 1 ≤ n by omega)] using
      (n - 1).pow_sub_le_descFactorial k
  calc
    n ^ k ≤ (2 * (n - k)) ^ k := Q4 f8 k
    _ = 2 ^ k * (n - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (n - 1).descFactorial k := Qd _ s9
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

/-- `n^j ≤ 4^j j! C(m, j)` when `m` is at least half of `n` and `2j ≤ m`. -/
lemma pow_le_choose_of_half {n m j : ℕ} (hm : n ≤ 2 * m) (hj : 2 * j ≤ m) (hm0 : 0 < m) :
    n ^ j ≤ 4 ^ j * j.factorial * m.choose j := by
  have h1 := power_le_binomial' hm0 hj
  have h2 : (m - 1).choose j ≤ m.choose j := Zi j (QO m 1)
  calc n ^ j ≤ (2 * m) ^ j := Q4 hm j
    _ = 2 ^ j * m ^ j := mul_pow _ _ _
    _ ≤ 2 ^ j * (2 ^ j * j.factorial * m.choose j) := by
        apply Qd
        calc m ^ j ≤ 2 ^ j * j.factorial * (m - 1).choose j := h1
          _ ≤ _ := Qd _ h2
    _ = 4 ^ j * j.factorial * m.choose j := by
        rw [show (4 : ℕ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]; ring

open scoped Classical in
lemma card_CNG_mem {G : Finset (Finset (Fin n))} {t : ℕ} (j0 : ∀ E ∈ G, E.card = t)
    {S S' T : Finset (Fin n)} (hT : T ∈ CNG G S S') : T.card = t - S.card := by
  rw [mem_CNG] at hT
  have := j0 _ hT.2.2.1
  rw [Q2 hT.1.symm] at this
  omega

/-- The constant in the expected cleaning cost. -/
def cG (t : ℕ) : ℕ := t * t * 2 ^ t * (4 ^ t * t.factorial)

open scoped Classical in
lemma Gamma_card {G : Finset (Finset (Fin n))} {t : ℕ} (j0 : ∀ E ∈ G, E.card = t)
    (hR : ¬ G.HasRepeatedDisjointUnion) {S S' : Finset (Fin n)} (hd : Disjoint S S')
    (hS : S.Nonempty) (hS' : S'.Nonempty) (hq : S.card < t) :
    (if StarF (CNG G S S') then ∅ else CNG G S S').card ≤
      (t - S.card) * (t - S.card) * n ^ (t - S.card - 2) := by
  split_ifs with cw
  · simp
  · apply nonstar_card _ (λ T hT ↦ card_CNG_mem j0 hT) _ cw
    intro T hT T' dd
    have v9 := card_CNG_mem j0 hT
    exact CNG_intersecting hR hd hS hS' hT dd (by rw [← Qm, v9]; omega)

open scoped Classical in
/-- **Expected cleaning cost** of a compatible pair: `O(1)` on average over its pattern class. -/
theorem gam_sum {G : Finset (Finset (Fin n))} {t : ℕ} (ht : 4 ≤ t)
    (j0 : ∀ E ∈ G, E.card = t) (hR : ¬ G.HasRepeatedDisjointUnion) (h0 : Fin n)
    {A A' : Finset (Fin n)} (hA : A.card = t - 2) (j1 : A'.card = t - 2) (a0 : A ≠ A')
    (hint : (A ∩ A').Nonempty) (hn : 4 * t ≤ n) :
    ∑ P ∈ Pj A A', gam G h0 P.1 P.2 ≤ cG t * (Pj A A').card := by
  have fe : A.card = A'.card := by rw [hA, j1]
  have hk1 : (A \ A').card + (A ∩ A').card = A.card := Qu A A'
  have jn : 0 < (A \ A').card := by
    rw [Qm]
    by_contra h
    rw [Qi, sdiff_eq_empty_iff_subset] at h
    exact a0 (Ql h (by omega))
  have ox : 0 < (A ∩ A').card := Qm.2 hint
  set k' := (A \ A').card with hk'
  set j := (A ∩ A').card with hj
  rw [sum_Pj_eq fe, show (Pj A A').card = ∑ P ∈ Pj A A', 1 from card_eq_sum_ones _,
    sum_Pj_eq fe (λ _ ↦ 1), mul_sum]
  apply Qf
  intro SS y8
  rw [Dk, mem_filter] at y8
  obtain ⟨-, h1, h2, hd⟩ := y8
  have hS : SS.1.Nonempty := by rw [← Qm, h1]; exact jn
  have hS' : SS.2.Nonempty := by rw [← Qm, h2]; exact jn
  set PC := (univ \ (SS.1 ∪ SS.2)).powersetCard j with hPC
  set Γs := if StarF (CNG G SS.1 SS.2) then ∅ else CNG G SS.1 SS.2 with hΓs
  have step1 : ∀ J ∈ PC, gam G h0 (SS.1 ∪ J) (SS.2 ∪ J) ≤ (Γs.filter (λ R ↦ J ⊆ R)).card := by
    intro J hJ
    obtain ⟨q6, w3⟩ := disj_of_sub_compl (mem_powersetCard.1 hJ).1
    have := gam_le G h0 (SS.1 ∪ J) (SS.2 ∪ J)
    rwa [un_sdiff hd q6 w3, un_sdiff hd.symm w3 q6, un_inter hd] at this
  have step2 : ∑ J ∈ PC, (Γs.filter (λ R ↦ J ⊆ R)).card =
      ∑ R ∈ Γs, (PC.filter (λ J ↦ J ⊆ R)).card := by
    simp_rw [Qz]
    exact QI
  have step3 : ∀ R ∈ Γs, (PC.filter (λ J ↦ J ⊆ R)).card ≤ 2 ^ t := by
    intro R pp
    have km : R.card = t - k' := by
      have hRm : R ∈ CNG G SS.1 SS.2 := by
        rw [hΓs] at pp; split_ifs at pp with h
        · simp at pp
        · exact pp
      rw [card_CNG_mem j0 hRm, h1]
    calc (PC.filter (λ J ↦ J ⊆ R)).card ≤ (R.powersetCard j).card := by
          apply Qb
          intro J hJ
          rw [mem_filter, mem_powersetCard] at hJ
          exact mem_powersetCard.2 ⟨hJ.2, hJ.1.2⟩
      _ = R.card.choose j := card_powersetCard _ _
      _ ≤ 2 ^ R.card := Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ t := Q8 (by norm_num) (by omega)
  have hΓc : Γs.card ≤ t * t * n ^ j := by
    have := Gamma_card j0 hR hd hS hS' (by rw [h1]; omega)
    rw [h1] at this
    have e1 : t - k' - 2 = j := by omega
    rw [e1] at this
    calc Γs.card ≤ (t - k') * (t - k') * n ^ j := this
      _ ≤ t * t * n ^ j := by gcongr <;> omega
  have b56 : PC.card = (n - 2 * k').choose j := by
    rw [hPC, card_powersetCard, Qq (subset_univ _), card_univ, Fintype.card_fin,
      Q2 hd, h1, h2]
    congr 1; omega
  have t4   : n ^ j ≤ 4 ^ t * t.factorial * PC.card := by
    rw [b56]
    have := pow_le_choose_of_half (n := n) (m := n - 2 * k') (j := j) (by omega) (by omega)
      (by omega)
    calc n ^ j ≤ 4 ^ j * j.factorial * (n - 2 * k').choose j := this
      _ ≤ 4 ^ t * t.factorial * (n - 2 * k').choose j := by
          apply Qc
          apply QK
          · exact Q8 (by norm_num) (by omega)
          · exact Nat.factorial_le (by omega)
  calc ∑ J ∈ PC, gam G h0 (SS.1 ∪ J) (SS.2 ∪ J) ≤ ∑ J ∈ PC, (Γs.filter (λ R ↦ J ⊆ R)).card :=
        Qf step1
    _ = ∑ R ∈ Γs, (PC.filter (λ J ↦ J ⊆ R)).card := step2
    _ ≤ ∑ _R ∈ Γs, 2 ^ t := Qf step3
    _ = Γs.card * 2 ^ t := by rw [sum_const, smul_eq_mul]
    _ ≤ t * t * n ^ j * 2 ^ t := Qc _ hΓc
    _ ≤ t * t * (4 ^ t * t.factorial * PC.card) * 2 ^ t := by gcongr
    _ = cG t * ∑ _J ∈ PC, 1 := by rw [cG, ← card_eq_sum_ones]; ring

/- ## Expected exceptional pairs -/

lemma card_powersetCard_mem {U : Finset (Fin n)} {f : Fin n} (hf : f ∈ U) {j : ℕ} (hj : 1 ≤ j) :
    ((U.powersetCard j).filter (λ J ↦ f ∈ J)).card * U.card = j * (U.powersetCard j).card := by
  classical
  have hc : ((U.powersetCard j).filter (λ J ↦ f ∈ J)).card =
      ((U.erase f).powersetCard (j - 1)).card := by
    symm
    apply X2 (λ J _ ↦ insert f J)
    · intro J hJ
      rw [mem_powersetCard] at hJ
      rw [mem_filter, mem_powersetCard]
      have jq : f ∉ J := λ h ↦ by have := hJ.1 h; simp at this
      refine ⟨⟨insert_subset hf (hJ.1.trans (Zq _ _)), ?_⟩, Qn _ _⟩
      rw [card_insert_of_notMem jq, hJ.2]; omega
    · intro J hJ J' hJ' h
      have jq : f ∉ J := λ h' ↦ by have := (mem_powersetCard.1 hJ).1 h'; simp at this
      have b19 : f ∉ J' := λ h' ↦ by have := (mem_powersetCard.1 hJ').1 h'; simp at this
      rw [← Zd jq, ← Zd b19, h]
    · intro J hJ
      rw [mem_filter, mem_powersetCard] at hJ
      refine ⟨J.erase f, ?_, Qv hJ.2⟩
      rw [mem_powersetCard]
      exact ⟨erase_subset_erase _ hJ.1.1, by rw [Qj hJ.2, hJ.1.2]⟩
  rw [hc, card_powersetCard, card_powersetCard, Qj hf]
  obtain ⟨m, hm⟩ : ∃ m, U.card = m + 1 := ⟨U.card - 1, by
    have := Qm.2 ⟨f, hf⟩; omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [hm]
  simp only [QZ]
  have := ZZ m j'; linarith

open scoped Classical in
/-- **Expected exceptional pairs**: the centre lands in the intersection with probability
`≤ j/(n - 2k')`. -/
theorem alph_sum {G : Finset (Finset (Fin n))} (h0 : Fin n) {A A' : Finset (Fin n)}
    (fe : A.card = A'.card) (hint : (A ∩ A').Nonempty) :
    (∑ P ∈ Pj A A', if frc G h0 (P.1 \ P.2) (P.2 \ P.1) ∈ P.1 ∩ P.2 then 1 else 0) *
      (n - 2 * (A \ A').card) ≤ (A ∩ A').card * (Pj A A').card := by
  have ox : 1 ≤ (A ∩ A').card := Qm.2 hint
  rw [sum_Pj_eq fe, show (Pj A A').card = ∑ P ∈ Pj A A', 1 from card_eq_sum_ones _,
    sum_Pj_eq fe (λ _ ↦ 1), mul_sum, sum_mul]
  apply Qf
  intro SS y8
  rw [Dk, mem_filter] at y8
  obtain ⟨-, h1, h2, hd⟩ := y8
  set U := univ \ (SS.1 ∪ SS.2)
  have hU : U.card = n - 2 * (A \ A').card := by
    rw [Qq (subset_univ _), card_univ, Fintype.card_fin,
      Q2 hd, h1, h2]; ring_nf
  set f := frc G h0 SS.1 SS.2
  have hrw : ∀ J ∈ U.powersetCard (A ∩ A').card,
      (if frc G h0 ((SS.1 ∪ J, SS.2 ∪ J).1 \ (SS.1 ∪ J, SS.2 ∪ J).2)
        ((SS.1 ∪ J, SS.2 ∪ J).2 \ (SS.1 ∪ J, SS.2 ∪ J).1) ∈
        (SS.1 ∪ J, SS.2 ∪ J).1 ∩ (SS.1 ∪ J, SS.2 ∪ J).2 then 1 else 0) =
      if f ∈ J then 1 else 0 := by
    intro J hJ
    obtain ⟨q6, w3⟩ := disj_of_sub_compl (mem_powersetCard.1 hJ).1
    simp only [un_sdiff hd q6 w3, un_sdiff hd.symm w3 q6, un_inter hd, f]
  rw [Qo rfl hrw, ← Qz, ← hU, ← card_eq_sum_ones]
  by_cases hf : f ∈ U
  · rw [card_powersetCard_mem hf ox]
  · have : (U.powersetCard (A ∩ A').card).filter (λ J ↦ f ∈ J) = ∅ := by
      rw [filter_eq_empty_iff]
      intro J hJ jq
      exact hf ((mem_powersetCard.1 hJ).1 jq)
    rw [this]; simp

/- ## Expected degrees -/

open scoped Classical in
noncomputable def pdeg (G : Finset (Finset (Fin n))) (B : Finset (Fin n)) : ℕ :=
  (univ.filter (λ e ↦ PEdge G B e)).card

open scoped Classical in
lemma sum_pdeg {G : Finset (Finset (Fin n))} {t : ℕ} (_ht : 2 ≤ t) (j0 : ∀ E ∈ G, E.card = t) :
    G.card * t.choose 2 ≤ ∑ B ∈ (univ : Finset (Fin n)).powersetCard (t - 2), pdeg G B := by
  have b23  : (G.sigma (λ E ↦ E.offDiag.image (λ p ↦ s(p.1, p.2)))).card =
      G.card * t.choose 2 := by
    rw [Zh, Qo rfl (λ E hE ↦ by
      rw [show (E.offDiag.image (λ p ↦ s(p.1, p.2))) = E.offDiag.image Sym2.mk.uncurry from rfl,
        Sym2.card_image_offDiag, j0 E hE]), sum_const, smul_eq_mul]
  rw [← b23]
  simp only [pdeg]
  rw [← Zh]
  apply card_le_card_of_injOn (λ x ↦ ⟨x.1 \ vset x.2, x.2⟩)
  · intro x hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_image, mem_offDiag] at hx
    obtain ⟨hE, ⟨u, v⟩, ⟨hu, hv, f4⟩, he⟩ := hx
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powersetCard, subset_univ, true_and,
      mem_filter, mem_univ]
    rw [← he, vset_mk]
    have a7 : ({u, v} : Finset (Fin n)) ⊆ x.1 := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    refine ⟨?_, ?_⟩
    · rw [Qq a7, QM f4, j0 _ hE]
    · rw [PEdge_mk]
      refine ⟨f4, by simp, by simp, ?_⟩
      convert hE using 1
      ext z; simp only [mem_insert, mem_sdiff, mem_singleton]
      constructor
      · rintro (rfl | rfl | ⟨h, -⟩) <;> assumption
      · intro h; by_cases h1 : z = u
        · exact Or.inl h1
        · by_cases h2 : z = v
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h, by tauto⟩)
  · intro x hx y hy h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have s8 : x.2 = y.2 := eq_of_heq h2
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_image, mem_offDiag] at hx hy
    obtain ⟨-, ⟨u, v⟩, ⟨hu, hv, -⟩, he⟩ := hx
    obtain ⟨-, ⟨u', v'⟩, ⟨d9, j8, -⟩, h9⟩ := hy
    have a7 : vset x.2 ⊆ x.1 := by
      rw [← he, vset_mk]; intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have xm : vset y.2 ⊆ y.1 := by
      rw [← h9, vset_mk]; intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have : x.1 = y.1 := by
      rw [← Q9 a7, ← Q9 xm, h1, s8]
    exact Sigma.ext this (heq_of_eq s8)

/- ## Transversal blocks (replacing Baranyai's theorem) -/

section Blocks

variable {k q : ℕ}

/-- The point in row `i` and column `a`. -/
def pt (hkq : k * q ≤ n) (i : Fin k) (a : Fin q) : Fin n :=
  ⟨i.val * q + a.val, by
    have h1 : i.val * q + a.val < (i.val + 1) * q := by rw [ZA, one_mul]; omega
    have h2 : (i.val + 1) * q ≤ k * q := Qc _ (by omega)
    omega⟩

lemma pt_inj (hkq : k * q ≤ n) {i i' : Fin k} {a a' : Fin q} (h : pt hkq i a = pt hkq i' a') : i = i' ∧ a = a' := by
  simp only [pt, Fin.mk.injEq] at h
  have ha : a.val < q := a.isLt
  have m4 : a'.val < q := a'.isLt
  have hq : 0 < q := Zz (Xu _) ha
  have h1 : (i.val * q + a.val) / q = i.val := by
    rw [Nat.add_comm, Zc _ _ hq, Zs ha, Xt]
  have h2 : (i'.val * q + a'.val) / q = i'.val := by
    rw [Nat.add_comm, Zc _ _ hq, Zs m4, Xt]
  have hi : i.val = i'.val := by rw [← h1, ← h2, h]
  refine ⟨Fin.ext hi, Fin.ext ?_⟩
  rw [hi] at h; omega

/-- The transversal of `x : Fin k → Fin q`. -/
def trv (hkq : k * q ≤ n) (x : Fin k → Fin q) : Finset (Fin n) := univ.image (λ i ↦ pt hkq i (x i))

lemma mem_trv (hkq : k * q ≤ n) {x : Fin k → Fin q} {v : Fin n} : v ∈ trv hkq x ↔ ∃ i, pt hkq i (x i) = v := by
  simp [trv]

lemma trv_card (hkq : k * q ≤ n) (x : Fin k → Fin q) : (trv hkq x).card = k := by
  rw [trv, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i i' h
  exact (pt_inj hkq h).1

lemma trv_meet (hkq : k * q ≤ n) {x y : Fin k → Fin q} (h : (trv hkq x ∩ trv hkq y).Nonempty) : ∃ i, x i = y i := by
  obtain ⟨v, hv⟩ := h
  rw [mem_inter, mem_trv, mem_trv] at hv
  obtain ⟨⟨i, hi⟩, ⟨i', ub⟩⟩ := hv
  obtain ⟨h1, h2⟩ := pt_inj hkq (hi.trans ub.symm)
  subst h1
  exact ⟨i, h2⟩

lemma trv_eq (hkq : k * q ≤ n) {x y : Fin k → Fin q} (h : trv hkq x = trv hkq y) : x = y := by
  funext i
  have : pt hkq i (x i) ∈ trv hkq y := h ▸ (mem_trv hkq).2 ⟨i, rfl⟩
  obtain ⟨i', ub⟩ := (mem_trv hkq).1 this
  obtain ⟨h1, h2⟩ := pt_inj hkq ub
  subst h1
  exact h2.symm

/-- The cyclic shift of a transversal pattern. -/
def shift (c : Fin k → Fin q) (s : Fin q) : Fin k → Fin q := λ i ↦ c i + s

/-- Shifts of one pattern are pairwise disjoint transversals (a perfect matching). -/
lemma shift_disjoint (hkq : k * q ≤ n) {c : Fin k → Fin q} {s s' : Fin q} (a0 : s ≠ s') :
    Disjoint (trv hkq (shift c s)) (trv hkq (shift c s')) := by
  rw [QA, ← Qi]
  intro h
  obtain ⟨i, hi⟩ := trv_meet hkq h
  simp only [shift] at hi
  exact a0 (ZN hi)

/-- The matching generated by a pattern. -/
def mat (hkq : k * q ≤ n) (c : Fin k → Fin q) : Finset (Finset (Fin n)) :=
  univ.image (λ s ↦ trv hkq (shift c s))

lemma mat_card (hkq : k * q ≤ n) (c : Fin k → Fin q) (hk : 0 < k) : (mat hkq c).card = q := by
  rw [mat, card_image_of_injective, card_univ, Fintype.card_fin]
  intro s s' h
  have := congrFun (trv_eq hkq h) ⟨0, hk⟩
  simpa [shift] using this

/-- Patterns normalised to vanish in row `0`. -/
def Reps (hk : 0 < k) (hq : 0 < q) : Finset (Fin k → Fin q) :=
  univ.filter (λ c ↦ c ⟨0, hk⟩ = ⟨0, hq⟩)

/-- Each member of a block determines its pattern. -/
lemma rep_unique (hkq : k * q ≤ n) (hk : 0 < k) (hq : 0 < q) {c c' : Fin k → Fin q}
    (hc : c ∈ Reps hk hq) (pd : c' ∈ Reps hk hq) {A : Finset (Fin n)} (h1 : A ∈ mat hkq c)
    (h2 : A ∈ mat hkq c') : c = c' := by
  simp only [mat, mem_image, mem_univ, true_and] at h1 h2
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨s', bk⟩ := h2
  have h := trv_eq hkq bk
  have h0 := congrFun h ⟨0, hk⟩
  simp only [Reps, mem_filter, mem_univ, true_and] at hc pd
  simp only [shift, hc, pd] at h0
  have hss : s' = s := ZN h0
  subst hss
  funext i
  have := congrFun h i
  simp only [shift] at this
  exact (X9 this).symm

lemma mat_compat (hkq : k * q ≤ n) {c : Fin k → Fin q} {A A' : Finset (Fin n)}
    (hA : A ∈ mat hkq c) (j1 : A' ∈ mat hkq c) : A = A' ∨ Disjoint A A' := by
  simp only [mat, mem_image, mem_univ, true_and] at hA j1
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨s', rfl⟩ := j1
  by_cases h : s = s'
  · left; rw [h]
  · right; exact shift_disjoint hkq h

lemma reps_card_ge (hk : 0 < k) (hq : 0 < q) : q ^ (k - 1) ≤ (Reps hk hq).card := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  calc q ^ (k' + 1 - 1) = (univ : Finset (Fin k' → Fin q)).card := by simp
    _ ≤ (Reps hk hq).card := by
        apply card_le_card_of_injOn
          (λ y : Fin k' → Fin q ↦ (Fin.cons ⟨0, hq⟩ y : Fin (k' + 1) → Fin q))
        · intro y _
          simp only [Reps, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
          rfl
        · intro y _ y' _ h
          exact Fin.cons_right_injective _ h

/-- The `β`-th block: the matchings of `k` consecutive patterns. -/
noncomputable def blk (hkq : k * q ≤ n) (hk : 0 < k) (hq : 0 < q)
    (β : Fin ((Reps hk hq).card / k)) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin k)).biUnion (λ l ↦ mat hkq ((Reps hk hq).equivFin.symm
    ⟨β.val * k + l.val, by
      have h1 : β.val * k + l.val < (β.val + 1) * k := by rw [ZA, one_mul]; omega
      have h2 : (β.val + 1) * k ≤ (Reps hk hq).card / k * k := Qc _ (by omega)
      have h3 := Zk (Reps hk hq).card k
      omega⟩).1)

lemma idx_inj {k N : ℕ} {β β' : Fin (N / k)} {l l' : Fin k} (h : β.val * k + l.val = β'.val * k + l'.val) :
    β = β' ∧ l = l' := by
  have hk : 0 < k := Zz (Xu _) l.isLt
  have h1 : (β.val * k + l.val) / k = β.val := by
    rw [Nat.add_comm, Zc _ _ hk, Zs l.isLt, Xt]
  have h2 : (β'.val * k + l'.val) / k = β'.val := by
    rw [Nat.add_comm, Zc _ _ hk, Zs l'.isLt, Xt]
  have hb : β.val = β'.val := by rw [← h1, ← h2, h]
  refine ⟨Fin.ext hb, Fin.ext ?_⟩
  rw [hb] at h; omega

lemma mem_blk {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} {β : Fin ((Reps hk hq).card / k)}
    {A : Finset (Fin n)} : A ∈ blk hkq hk hq β ↔ ∃ l : Fin k, A ∈ mat hkq ((Reps hk hq).equivFin.symm
      ⟨β.val * k + l.val, by
        have h1 : β.val * k + l.val < (β.val + 1) * k := by rw [ZA, one_mul]; omega
        have h2 : (β.val + 1) * k ≤ (Reps hk hq).card / k * k := Qc _ (by omega)
        have h3 := Zk (Reps hk hq).card k
        omega⟩).1 := by
  simp [blk]

lemma blk_mem_card {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} {β : Fin ((Reps hk hq).card / k)}
    {A : Finset (Fin n)} (hA : A ∈ blk hkq hk hq β) : A.card = k := by
  obtain ⟨l, hl⟩ := mem_blk.1 hA
  simp only [mat, mem_image, mem_univ, true_and] at hl
  obtain ⟨s, rfl⟩ := hl
  exact trv_card hkq _

lemma blk_rep_eq {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} {β β' : Fin ((Reps hk hq).card / k)}
    {l l' : Fin k} {A : Finset (Fin n)}
    (h1 : A ∈ mat hkq ((Reps hk hq).equivFin.symm ⟨β.val * k + l.val, by
        have h1 : β.val * k + l.val < (β.val + 1) * k := by rw [ZA, one_mul]; omega
        have h2 : (β.val + 1) * k ≤ (Reps hk hq).card / k * k := Qc _ (by omega)
        have h3 := Zk (Reps hk hq).card k
        omega⟩).1)
    (h2 : A ∈ mat hkq ((Reps hk hq).equivFin.symm ⟨β'.val * k + l'.val, by
        have h1 : β'.val * k + l'.val < (β'.val + 1) * k := by rw [ZA, one_mul]; omega
        have h2 : (β'.val + 1) * k ≤ (Reps hk hq).card / k * k := Qc _ (by omega)
        have h3 := Zk (Reps hk hq).card k
        omega⟩).1) : β = β' ∧ l = l' := by
  have := rep_unique hkq hk hq (Subtype.mem _) (Subtype.mem _) h1 h2
  have h' := (Reps hk hq).equivFin.symm.injective (Subtype.ext this)
  simp only [Fin.mk.injEq] at h'
  exact idx_inj h'

lemma blk_disjoint {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} {β β' : Fin ((Reps hk hq).card / k)}
    (a0 : β ≠ β') : Disjoint (blk hkq hk hq β) (blk hkq hk hq β') := by
  rw [Qe]
  intro A hA j1
  obtain ⟨l, hl⟩ := mem_blk.1 hA
  obtain ⟨l', hl'⟩ := mem_blk.1 j1
  exact a0 (blk_rep_eq hl hl').1

lemma blk_card {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} (β : Fin ((Reps hk hq).card / k)) :
    (blk hkq hk hq β).card = k * q := by
  rw [blk, card_biUnion]
  · rw [Qo rfl (λ l _ ↦ mat_card hkq _ hk), sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro l _ l' _ a0
    rw [Function.onFun, Qe]
    intro A h1 h2
    exact a0 (blk_rep_eq h1 h2).2

/-- The matching colouring of a block. -/
lemma blk_col {hkq : k * q ≤ n} {hk : 0 < k} {hq : 0 < q} (β : Fin ((Reps hk hq).card / k)) :
    ∃ col : ↥(blk hkq hk hq β) → Fin k,
      ∀ A A' : ↥(blk hkq hk hq β), col A = col A' → A = A' ∨ Disjoint A.1 A'.1 := by
  choose col a9 using λ A : ↥(blk hkq hk hq β) ↦ mem_blk.1 A.2
  refine ⟨col, λ A A' h ↦ ?_⟩
  have h1 := a9 A
  have h2 := a9 A'
  rw [h] at h1
  rcases mat_compat hkq h1 h2 with h' | h'
  · exact Or.inl (Subtype.ext h')
  · exact Or.inr h'

end Blocks

/- ## Images of blocks -/

lemma img_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (img σ) := by
  intro A B h
  rw [← img_symm_of (rfl : img σ A = img σ A), h, img_symm_of rfl]

lemma img_disjoint (σ : Equiv.Perm (Fin n)) {A A' : Finset (Fin n)} (h : Disjoint A A') :
    Disjoint (img σ A) (img σ A') := by
  rw [Qe]; intro v hv j8; rw [mem_img] at hv j8; exact Qe.1 h hv j8

noncomputable def imgB (σ : Equiv.Perm (Fin n)) (B : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := B.image (img σ)

lemma imgB_card (σ : Equiv.Perm (Fin n)) (B : Finset (Finset (Fin n))) :
    (imgB σ B).card = B.card := card_image_of_injective _ (img_injective σ)

lemma imgB_disjoint (σ : Equiv.Perm (Fin n)) {B B' : Finset (Finset (Fin n))} (h : Disjoint B B') :
    Disjoint (imgB σ B) (imgB σ B') := by
  rw [Qe]
  intro A hA j1
  obtain ⟨A1, h1, rfl⟩ := mem_image.1 hA
  obtain ⟨A2, h2, he⟩ := mem_image.1 j1
  rw [img_injective σ he] at h2
  exact Qe.1 h h1 h2

lemma imgB_mem_card (σ : Equiv.Perm (Fin n)) {B : Finset (Finset (Fin n))} {k : ℕ}
    (hB : ∀ A ∈ B, A.card = k) : ∀ A ∈ imgB σ B, A.card = k := by
  intro A hA
  obtain ⟨A1, h1, rfl⟩ := mem_image.1 hA
  rw [card_img]; exact hB A1 h1

lemma imgB_col (σ : Equiv.Perm (Fin n)) {B : Finset (Finset (Fin n))} {k : ℕ}
    (h : ∃ col : ↥B → Fin k, ∀ A A' : ↥B, col A = col A' → A = A' ∨ Disjoint A.1 A'.1) :
    ∃ col : ↥(imgB σ B) → Fin k,
      ∀ A A' : ↥(imgB σ B), col A = col A' → A = A' ∨ Disjoint A.1 A'.1 := by
  obtain ⟨col, a9⟩ := h
  have a81 : ∀ A : ↥(imgB σ B), img σ⁻¹ A.1 ∈ B := by
    intro A
    obtain ⟨A1, h1, he⟩ := mem_image.1 A.2
    rw [← he, ← img_mul]; simpa [img_one] using h1
  refine ⟨λ A ↦ col ⟨img σ⁻¹ A.1, a81 A⟩, λ A A' hc ↦ ?_⟩
  have gz : ∀ A : ↥(imgB σ B), img σ (img σ⁻¹ A.1) = A.1 := by
    intro A; rw [← img_mul]; simp [img_one]
  rcases a9 _ _ hc with h' | h'
  · left
    apply Subtype.ext
    rw [← gz A, ← gz A']
    exact congrArg (λ X : ↥B ↦ img σ X.1) h'
  · right
    rw [← gz A, ← gz A']
    exact img_disjoint σ h'

/- ## Compatible pairs of a block and the cleaned graph -/

open scoped Classical in
noncomputable def CPs (X : Finset (Finset (Fin n))) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (X ×ˢ X).filter (λ p ↦ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty)

lemma CPs_img (σ : Equiv.Perm (Fin n)) (B : Finset (Finset (Fin n))) (g : Finset (Fin n) × Finset (Fin n) → ℕ) :
    ∑ p ∈ CPs (imgB σ B), g p = ∑ p ∈ CPs B, g (img σ p.1, img σ p.2) := by
  classical
  symm
  apply sum_nbij' (λ p ↦ (img σ p.1, img σ p.2)) (λ p ↦ (img σ⁻¹ p.1, img σ⁻¹ p.2))
  · intro p hp
    simp only [CPs, mem_filter, mem_product, imgB] at hp ⊢
    refine ⟨⟨Z6 _ hp.1.1, Z6 _ hp.1.2⟩,
      λ h ↦ hp.2.1 (img_injective σ h), ?_⟩
    rw [← img_inter]; obtain ⟨v, hv⟩ := hp.2.2; exact ⟨σ v, by simp [hv]⟩
  · intro p hp
    simp only [CPs, mem_filter, mem_product, imgB] at hp ⊢
    have h1 : img σ⁻¹ p.1 ∈ B := by
      obtain ⟨A, hA, he⟩ := mem_image.1 hp.1.1
      rw [← he, ← img_mul]; simpa [img_one] using hA
    have h2 : img σ⁻¹ p.2 ∈ B := by
      obtain ⟨A, hA, he⟩ := mem_image.1 hp.1.2
      rw [← he, ← img_mul]; simpa [img_one] using hA
    refine ⟨⟨h1, h2⟩, λ h ↦ hp.2.1 (img_injective σ⁻¹ h), ?_⟩
    rw [← img_inter]; obtain ⟨v, hv⟩ := hp.2.2
    exact ⟨σ⁻¹ v, by simpa [Equiv.Perm.inv_def] using hv⟩
  · intro p _; simp [← img_mul, img_one]
  · intro p _; simp [← img_mul, img_one]
  · intro p _; rfl

open scoped Classical in
/-- Edges `(A, e)` that obstruct a star for some compatible partner `A'`. -/
noncomputable def badE (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    Finset (↥X × Sym2 (Fin n)) :=
  univ.filter (λ p ↦ ∃ A' ∈ X, A' ≠ p.1.1 ∧ (p.1.1 ∩ A').Nonempty ∧ PEdge G p.1.1 p.2 ∧
    PEdge G A' p.2 ∧ frc G h0 (p.1.1 \ A') (A' \ p.1.1) ∉ p.2 ∧
    frc G h0 (p.1.1 \ A') (A' \ p.1.1) ∉ p.1.1 ∩ A')

/-- The cleaned graph. -/
noncomputable def Hc (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    Finset (↥X × Sym2 (Fin n)) :=
  proj G X \ badE G h0 X

lemma Hc_sub (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    Hc G h0 X ⊆ proj G X := sdiff_subset

lemma Hc_cost (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    (proj G X).card ≤ (Hc G h0 X).card + ∑ p ∈ CPs X, gam G h0 p.1 p.2 := by
  classical
  have h1 : (proj G X).card ≤ (Hc G h0 X).card + (badE G h0 X).card := by
    have := Qu (proj G X) (badE G h0 X)
    have h2 := Qb (inter_subset_right (s₁ := proj G X) (s₂ := badE G h0 X))
    rw [Hc]; omega
  have e7 : ∀ p ∈ CPs X, p.1 ∈ X := λ p hp ↦ (mem_product.1 (mem_filter.1 hp).1).1
  have h2 : (badE G h0 X).card ≤ ∑ p ∈ CPs X, gam G h0 p.1 p.2 := by
    rw [← sum_attach]
    calc (badE G h0 X).card ≤ ((CPs X).attach.biUnion (λ p ↦
          (univ.filter (λ e : Sym2 (Fin n) ↦ PEdge G p.1.1 e ∧ PEdge G p.1.2 e ∧
            frc G h0 (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ e ∧
            frc G h0 (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ p.1.1 ∩ p.1.2)).image
          (λ e ↦ ((⟨p.1.1, e7 p.1 p.2⟩ : ↥X), e)))).card := by
          apply Qb
          rintro ⟨A, e⟩ hAe
          simp only [badE, mem_filter, mem_univ, true_and] at hAe
          obtain ⟨A', b80, a0, hint, h1, h2, h3, h4⟩ := hAe
          have hp : (A.1, A') ∈ CPs X := by
            simp only [CPs, mem_filter, mem_product]
            exact ⟨⟨A.2, b80⟩, Ne.symm a0, hint⟩
          refine mem_biUnion.2 ⟨⟨(A.1, A'), hp⟩, mem_attach _ _, mem_image.2 ⟨e, ?_, rfl⟩⟩
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨h1, h2, h3, h4⟩
      _ ≤ ∑ p ∈ (CPs X).attach, (univ.filter (λ e : Sym2 (Fin n) ↦ PEdge G p.1.1 e ∧
            PEdge G p.1.2 e ∧ frc G h0 (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ e ∧
            frc G h0 (p.1.1 \ p.1.2) (p.1.2 \ p.1.1) ∉ p.1.1 ∩ p.1.2)).card :=
          card_biUnion_le.trans (Qf (λ p _ ↦ Q3))
      _ = _ := by rfl
  omega

lemma Hc_alpha (G : Finset (Finset (Fin n))) (h0 : Fin n) (X : Finset (Finset (Fin n))) :
    (OMA_DL.alphaO (cmp X) (Hc G h0 X)).card ≤
      ((CPs X).filter (λ p ↦ frc G h0 (p.1 \ p.2) (p.2 \ p.1) ∈ p.1 ∩ p.2)).card := by
  classical
  apply card_le_card_of_injOn (λ p ↦ (p.1.1, p.2.1))
  · rintro ⟨A, A'⟩ hp
    simp only [OMA_DL.alphaO, coe_filter, mem_offDiag, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    obtain ⟨a0, hc, k9⟩ := hp
    simp only [coe_filter, CPs, mem_filter, mem_product, Set.mem_ofPred_eq]
    refine ⟨⟨⟨A.2, A'.2⟩, λ h ↦ a0 (Subtype.ext h), hc⟩, ?_⟩
    by_contra hf
    apply k9
    refine ⟨frc G h0 (A.1 \ A'.1) (A'.1 \ A.1), λ e he ↦ ?_⟩
    rw [mem_CNX] at he
    obtain ⟨h1, h2⟩ := he
    by_contra ug
    have w6 := (mem_sdiff.1 h1)
    have h2p : PEdge G A'.1 e := mem_proj.1 (mem_sdiff.1 h2).1
    apply w6.2
    simp only [badE, mem_filter, mem_univ, true_and]
    exact ⟨A'.1, A'.2, λ h ↦ a0 (Subtype.ext h.symm), hc, mem_proj.1 w6.1, h2p, ug, hf⟩
  · intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

end OMA_H2

/-
# Erdős 643, CN-stability: assembly
-/

namespace OMA_H2

open Finset OMA_DL

variable {n : ℕ}

/-- The constant `2^(D+1)` with `D = (t-2)²`. -/
def cJ (t : ℕ) : ℕ := 2 ^ ((t - 2) * (t - 2) + 1)

/-- The bound for the leaves sum. -/
def ΛB (n t : ℕ) : ℕ := Nat.sqrt (n * cJ t * (2 * (n * n) + n * cJ t * n)) + 1

lemma lt_sqrt_succ {a b : ℕ} (h : a * a ≤ b) : a < Nat.sqrt b + 1 := by
  have := Nat.le_sqrt.2 h
  omega

open scoped Classical in
/-- **Per-block theorem**: cleaning, the deletion lemma, and the cluster lemma. -/
theorem block_cluster {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))}
    (hR : ¬ G.HasRepeatedDisjointUnion) (hL : LocStar t G) (h0 : Fin n)
    {X : Finset (Finset (Fin n))} (hX : ∀ A ∈ X, A.card = t - 2)
    (ie : ∃ col : ↥X → Fin (t - 2), ∀ A A' : ↥X, col A = col A' → A = A' ∨ Disjoint A.1 A'.1)
    (kb : X.card ≤ n) (x0 : ↥X) {Kα : ℕ} (hα : (alphaO (cmp X) (Hc G h0 X)).card ≤ Kα)
    (δN : ℕ)
    (hδ : t * n.choose 2 + ∑ p ∈ CPs X, gam G h0 p.1 p.2 +
      (9 * (n * (alphaO (cmp X) (Hc G h0 X)).card) +
        10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2))) +
        n * ((t - 2) * (t - 2) * (alphaO (cmp X) (Hc G h0 X)).card)) ≤ (proj G X).card + δN)
    (ei : 24 * ((Kα * cJ t) * (Kα * cJ t) + 2) ≤ n)
    (pj  : 16 * (4 * δN + ΛB n t + (Kα * cJ t * (t - 2)) * n) + (n - 8) * (Kα * cJ t * (t - 2)) +
      3 * (n - 8) ≤ (n - 8) * n) :
    ∃ S : Finset ↥X, ∃ W : Finset (Fin n), ∃ x m : ℕ,
      (W.Nonempty → S.card = t - 2) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∀ c, Ctr t G w w' c → ∀ T ∈ S, c ∈ T.1) ∧
      n ≤ W.card + (Kα * cJ t) * (Kα * cJ t) + 2 + 2 * m + 2 * x ∧
      (n - x - 1) * m ≤ 2 * (4 * δN + ΛB n t + (Kα * cJ t * (t - 2)) * n) ∧
      (n - 8) * x ≤ 16 * (4 * δN + ΛB n t + (Kα * cJ t * (t - 2)) * n) +
        (n - 8) * (Kα * cJ t * (t - 2)) := by
  obtain ⟨col, a9⟩ := ie
  set D := (t - 2) * (t - 2) with hD
  set F := Hc G h0 X with hF
  have w4 : F ⊆ proj G X := Hc_sub G h0 X
  have eo := proj_good1 ht hX hR h0 (G := G)
  have b7 : Good1 (cmp X) F := eo.mono w4
  have b5 : Good2 (cmp X) F := (proj_good2 ht hX hL).mono w4 eo
  have el : ∀ u v, u ≠ v → YDiag F u v → ∃ w, G3 (cmp X) F s(u, v) w := by
    intro u v f4 _
    obtain ⟨w, hw⟩ := proj_G3 ht hX hL f4 (B := X)
    exact ⟨w, G3_mono w4 hw⟩
  have j9 : ∀ p ∈ F, ¬ p.2.IsDiag := λ p hp ↦ proj_nd p (w4 hp)
  have wp : ∀ A, (cnb (cmp X) A).card ≤ D := λ A ↦ cnb_card_le col a9 A (hX A.1 A.2)
  obtain ⟨Fs, cp, j4, hS, hM⟩ :=
    deletion_lemma (cmp_symm X) wp F j9 b7 b5 el h0 x0
  have d0 : ∀ p ∈ Fs, PEdge G p.1.1 p.2 := λ p hp ↦ mem_proj.1 (w4 (cp hp))
  
  have ap : Fintype.card ↥X ≤ n := by rw [Fintype.card_coe]; exact kb
  have pc : (Fintype.card ↥X).choose 2 ≤ n.choose 2 := Zi 2 ap
  have m8 : (proj G X).card ≤ F.card + ∑ p ∈ CPs X, gam G h0 p.1 p.2 := Hc_cost G h0 X
  have pa : (t - 2) * n.choose 2 ≤ Fs.card + δN := by
    have e1 : 9 * (Fintype.card ↥X * (alphaO (cmp X) F).card) ≤ 9 * (n * (alphaO (cmp X) F).card) :=
      Qd _ (Qc _ ap)
    have e2 : 10 * (Fintype.card ↥X * D * D) ≤ 10 * (n * D * D) :=
      Qd _ (Qc _ (Qc _ ap))
    have ja : t * n.choose 2 = (t - 2) * n.choose 2 + 2 * n.choose 2 := by
      rw [← ZA]; congr 1; omega
    omega
  
  have aj : (J2 Fs t).card ≤ Kα * cJ t :=
    (J2_card_le ht hX col a9 cp).trans (Qc _ hα)
  have hb : (Bst Fs t).card ≤ Kα * cJ t * (t - 2) :=
    (Bst_card_le ht hX).trans (Qc _ aj)
  have q6  : (J1 Fs t).card ≤ n * cJ t := by
    calc (J1 Fs t).card ≤ (FamC X t).card := Qb (Q6 _ _)
      _ ≤ (univ : Finset ↥X).card * cJ t := famC_card_le col a9 ht hX
      _ ≤ n * cJ t := by
          apply Qc; rw [card_univ]; exact ap
  have hΛ : ∑ S ∈ J1 Fs t, (leaves Fs h0 S).card ≤ ΛB n t := by
    have dz := leaves_sq ht hX col a9 d0 hL h0
    have : (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) * (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) ≤
        n * cJ t * (2 * (n * n) + n * cJ t * n) := by
      rw [← sq]
      refine dz.trans ?_
      exact QK q6 (QV (Qc _ q6) _)
    exact (lt_sqrt_succ this).le
  have yg : 24 * ((J2 Fs t).card * (J2 Fs t).card + 2) ≤ n :=
    QP (Qd _ (Xv (QK aj aj) _)) ei
  have y9 : 4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n ≤
      4 * δN + ΛB n t + (Kα * cJ t * (t - 2)) * n := by
    have := Qc n hb
    omega
  have ve : 16 * (4 * δN + (∑ S ∈ J1 Fs t, (leaves Fs h0 S).card) + (Bst Fs t).card * n) +
      (n - 8) * (Bst Fs t).card + 3 * (n - 8) ≤ (n - 8) * n := by
    have := Qd (n - 8) hb
    omega
  obtain ⟨S, v, v', W, x, m, o0, ok, e37, hWS, cq, h1, h2, h3⟩ :=
    cluster ht hX col a9 d0 hL h0 hR cp w4 b5 hS hM δN pa yg ve
  refine ⟨S, W, x, m, λ a0 ↦ (mem_filter.1 (cq a0)).2.1, ?_, ?_, ?_, ?_⟩
  · intro w hw w' j7 gn c hc
    apply ctr_in_family ht hX d0 hc gn o0
    intro T hT
    have e1 := hWS w hw
    have e2 := hWS w' j7
    refine ⟨(mem_Nb Fs).1 (e1.1 ▸ hT), (mem_Nb Fs).1 (e1.2 ▸ hT), (mem_Nb Fs).1 (e2.1 ▸ hT),
      (mem_Nb Fs).1 (e2.2 ▸ hT)⟩
  · have := QK aj aj; omega
  · exact h2.trans (Qd _ y9)
  · have := Qd 16 y9
    have := Qd (n - 8) hb
    omega

open scoped Classical in
/-- On every block, `|proj| ≤ t C(n,2) + cleaning cost + error`. -/
theorem block_proj_le {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))}
    (hR : ¬ G.HasRepeatedDisjointUnion) (hL : LocStar t G) (h0 : Fin n)
    {X : Finset (Finset (Fin n))} (hX : ∀ A ∈ X, A.card = t - 2)
    (ie : ∃ col : ↥X → Fin (t - 2), ∀ A A' : ↥X, col A = col A' → A = A' ∨ Disjoint A.1 A'.1)
    (kb : X.card ≤ n) (x0 : ↥X) :
    (proj G X).card ≤ t * n.choose 2 + ∑ p ∈ CPs X, gam G h0 p.1 p.2 +
      (9 * (n * (alphaO (cmp X) (Hc G h0 X)).card) +
        10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2))) +
        n * ((t - 2) * (t - 2) * (alphaO (cmp X) (Hc G h0 X)).card)) := by
  obtain ⟨col, a9⟩ := ie
  set D := (t - 2) * (t - 2) with hD
  set F := Hc G h0 X with hF
  have w4 : F ⊆ proj G X := Hc_sub G h0 X
  have eo := proj_good1 ht hX hR h0 (G := G)
  have b7 : Good1 (cmp X) F := eo.mono w4
  have b5 : Good2 (cmp X) F := (proj_good2 ht hX hL).mono w4 eo
  have el : ∀ u v, u ≠ v → YDiag F u v → ∃ w, G3 (cmp X) F s(u, v) w := by
    intro u v f4 _
    obtain ⟨w, hw⟩ := proj_G3 ht hX hL f4 (B := X)
    exact ⟨w, G3_mono w4 hw⟩
  have j9 : ∀ p ∈ F, ¬ p.2.IsDiag := λ p hp ↦ proj_nd p (w4 hp)
  have wp : ∀ A, (cnb (cmp X) A).card ≤ D := λ A ↦ cnb_card_le col a9 A (hX A.1 A.2)
  obtain ⟨Fs, cp, j4, hS, -⟩ :=
    deletion_lemma (cmp_symm X) wp F j9 b7 b5 el h0 x0
  have d0 : ∀ p ∈ Fs, PEdge G p.1.1 p.2 := λ p hp ↦ mem_proj.1 (w4 (cp hp))
  have yc : ∀ p ∈ Fs, ¬ p.2.IsDiag := λ p hp ↦ j9 p (cp hp)
  have hS' : ∀ e, CompatSet (cmp X) (Nb Fs e) ∨ (Nb Fs e).card ≤ 2 := by
    intro e
    rcases hS e with h | ⟨x, x', cs, -, -⟩
    · exact Or.inl h
    · right; rw [cs]; exact card_le_two
  have wl := notmax_card yc (Nb_card_le ht col a9 hS')
  have ap : Fintype.card ↥X ≤ n := by rw [Fintype.card_coe]; exact kb
  have pc : (Fintype.card ↥X).choose 2 ≤ n.choose 2 := Zi 2 ap
  have m8 : (proj G X).card ≤ F.card + ∑ p ∈ CPs X, gam G h0 p.1 p.2 := Hc_cost G h0 X
  have e1 : 9 * (Fintype.card ↥X * (alphaO (cmp X) F).card) ≤ 9 * (n * (alphaO (cmp X) F).card) :=
    Qd _ (Qc _ ap)
  have e2 : 10 * (Fintype.card ↥X * D * D) ≤ 10 * (n * D * D) :=
    Qd _ (Qc _ (Qc _ ap))
  have ja : t * n.choose 2 = (t - 2) * n.choose 2 + 2 * n.choose 2 := by
    rw [← ZA]; congr 1; omega
  omega

/- ## Averages over permutations for a base block -/

open scoped Classical in
lemma proj_card_eq (G : Finset (Finset (Fin n))) (X : Finset (Finset (Fin n))) :
    (proj G X).card = ∑ A ∈ X, pdeg G A := by
  rw [QC (f := Prod.fst) (t := univ) (λ _ _ ↦ mem_univ _)]
  rw [← sum_coe_sort X (pdeg G)]
  apply Qo rfl
  intro A _
  rw [pdeg]
  apply X2 (λ p _ ↦ p.2)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [← hp.2]; exact mem_proj.1 hp.1
  · intro p hp p' q9 h
    simp only [mem_filter] at hp q9
    exact Prod.ext (hp.2.trans q9.2.symm) h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    exact ⟨(A, e), mem_filter.2 ⟨mem_proj.2 he, rfl⟩, rfl⟩

lemma sum_imgB (σ : Equiv.Perm (Fin n)) (B : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℕ) :
    ∑ A ∈ imgB σ B, f A = ∑ A ∈ B, f (img σ A) :=
  sum_image (λ _A _ _A' _ h ↦ img_injective σ h)

lemma Pj_self_card (A : Finset (Fin n)) : (Pj A A).card = n.choose A.card := by
  classical
  have : Pj A A = (univ.powersetCard A.card).image (λ B ↦ (B, B)) := by
    ext ⟨B1, B2⟩
    simp only [mem_Pj, mem_image, mem_powersetCard, subset_univ, true_and, Prod.mk.injEq, inter_self]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have e1 : B1 ∩ B2 = B1 := Ql Zx (by omega)
      have e2 : B1 ∩ B2 = B2 := Ql inter_subset_right (by omega)
      exact ⟨B1, h1, rfl, e1.symm.trans e2⟩
    · rintro ⟨B, hB, rfl, rfl⟩; simp [hB]
  rw [this, card_image_of_injective _ (λ B B' h ↦ by simpa using h), card_powersetCard,
    card_univ, Fintype.card_fin]

lemma Pj_self_sum (A : Finset (Fin n)) (f : Finset (Fin n) → ℕ) :
    ∑ P ∈ Pj A A, f P.1 = ∑ B ∈ (univ : Finset (Fin n)).powersetCard A.card, f B := by
  classical
  have : Pj A A = (univ.powersetCard A.card).image (λ B ↦ (B, B)) := by
    ext ⟨B1, B2⟩
    simp only [mem_Pj, mem_image, mem_powersetCard, subset_univ, true_and, Prod.mk.injEq, inter_self]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have e1 : B1 ∩ B2 = B1 := Ql Zx (by omega)
      have e2 : B1 ∩ B2 = B2 := Ql inter_subset_right (by omega)
      exact ⟨B1, h1, rfl, e1.symm.trans e2⟩
    · rintro ⟨B, hB, rfl, rfl⟩; simp [hB]
  rw [this, sum_image (λ B _ B' _ h ↦ by simpa using h)]

/-- `Σ_σ |proj(σ B₀)| · C(n, t-2) ≥ n! · |B₀| · |G| C(t,2)`. -/
theorem avg_proj {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))} (j0 : ∀ E ∈ G, E.card = t)
    {B0 : Finset (Finset (Fin n))} (o7 : ∀ A ∈ B0, A.card = t - 2) :
    Fintype.card (Equiv.Perm (Fin n)) * B0.card * (G.card * t.choose 2) ≤
      (∑ σ : Equiv.Perm (Fin n), (proj G (imgB σ B0)).card) * n.choose (t - 2) := by
  simp_rw [proj_card_eq, sum_imgB]
  rw [QI, sum_mul]
  rw [QB (Fintype.card _) B0.card, mul_assoc, card_eq_sum_ones B0, sum_mul, one_mul]
  apply Qf
  intro A hA
  have h1 := perm_avg A A (λ P ↦ pdeg G P.1)
  simp only at h1
  rw [Pj_self_card, o7 A hA, Pj_self_sum, o7 A hA] at h1
  rw [h1]
  exact Qd _ (sum_pdeg (by omega) j0)

lemma mem_CPs {X : Finset (Finset (Fin n))} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ CPs X ↔ p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty := by
  classical
  simp [CPs, and_assoc]

/-- `Σ_σ Σ_{CP(σB₀)} gam ≤ n! · |CP(B₀)| · cG`. -/
theorem avg_gam {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))} (j0 : ∀ E ∈ G, E.card = t)
    (hR : ¬ G.HasRepeatedDisjointUnion) (h0 : Fin n) (hn : 4 * t ≤ n)
    {B0 : Finset (Finset (Fin n))} (o7 : ∀ A ∈ B0, A.card = t - 2) :
    ∑ σ : Equiv.Perm (Fin n), ∑ p ∈ CPs (imgB σ B0), gam G h0 p.1 p.2 ≤
      Fintype.card (Equiv.Perm (Fin n)) * (CPs B0).card * cG t := by
  rw [Qo rfl (λ σ _ ↦ CPs_img σ B0 (λ p ↦ gam G h0 p.1 p.2))]
  rw [QI, mul_assoc, QB (CPs B0).card, ← mul_assoc, card_eq_sum_ones (CPs B0),
    mul_sum]
  apply Qf
  intro p hp
  rw [mem_CPs] at hp
  obtain ⟨h1, h2, a0, hint⟩ := hp
  have ao := perm_avg p.1 p.2 (λ P ↦ gam G h0 P.1 P.2)
  have hgs := gam_sum ht j0 hR h0 (o7 _ h1) (o7 _ h2) a0 hint hn
  have j6 : 0 < (Pj p.1 p.2).card := Qm.2 ⟨_, img_mem_Pj 1 p.1 p.2⟩
  have : (∑ σ : Equiv.Perm (Fin n), gam G h0 (img σ p.1) (img σ p.2)) * (Pj p.1 p.2).card ≤
      (Fintype.card (Equiv.Perm (Fin n)) * cG t * 1) * (Pj p.1 p.2).card := by
    rw [ao, mul_one, mul_assoc]; exact Qd _ hgs
  exact QR this j6

/-- `Σ_σ |αO(Hc(σB₀))| · (n - 2t) ≤ n! · |CP(B₀)| · t`. -/
theorem avg_alpha {t : ℕ} {G : Finset (Finset (Fin n))} (h0 : Fin n)
    {B0 : Finset (Finset (Fin n))} (o7 : ∀ A ∈ B0, A.card = t - 2) :
    (∑ σ : Equiv.Perm (Fin n), (alphaO (cmp (imgB σ B0)) (Hc G h0 (imgB σ B0))).card) * (n - 2 * t) ≤
      Fintype.card (Equiv.Perm (Fin n)) * (CPs B0).card * t := by
  classical
  set g : Finset (Fin n) × Finset (Fin n) → ℕ :=
    λ P ↦ if frc G h0 (P.1 \ P.2) (P.2 \ P.1) ∈ P.1 ∩ P.2 then 1 else 0 with hg
  have xn : ∀ σ : Equiv.Perm (Fin n), (alphaO (cmp (imgB σ B0)) (Hc G h0 (imgB σ B0))).card ≤
      ∑ p ∈ CPs B0, g (img σ p.1, img σ p.2) := by
    intro σ
    refine (Hc_alpha G h0 (imgB σ B0)).trans ?_
    rw [Qz, ← CPs_img σ B0 g]
  have a84  : ∀ p ∈ CPs B0, (∑ σ : Equiv.Perm (Fin n), g (img σ p.1, img σ p.2)) * (n - 2 * t) ≤
      Fintype.card (Equiv.Perm (Fin n)) * t := by
    intro p hp
    rw [mem_CPs] at hp
    obtain ⟨h1, h2, a0, hint⟩ := hp
    have fe : p.1.card = p.2.card := by rw [o7 _ h1, o7 _ h2]
    have ao := perm_avg p.1 p.2 g
    have hal := alph_sum (G := G) h0 fe hint
    have hk' : (p.1 \ p.2).card ≤ t := (Qb sdiff_subset).trans (by rw [o7 _ h1]; omega)
    have hj : (p.1 ∩ p.2).card ≤ t := (Qb Zx).trans (by rw [o7 _ h1]; omega)
    have j6 : 0 < (Pj p.1 p.2).card := Qm.2 ⟨_, img_mem_Pj 1 p.1 p.2⟩
    have key : (∑ σ : Equiv.Perm (Fin n), g (img σ p.1, img σ p.2)) * (n - 2 * t) *
        (Pj p.1 p.2).card ≤ Fintype.card (Equiv.Perm (Fin n)) * t * (Pj p.1 p.2).card := by
      calc _ = (∑ σ : Equiv.Perm (Fin n), g (img σ p.1, img σ p.2)) * (Pj p.1 p.2).card *
            (n - 2 * t) := by ring
        _ = Fintype.card (Equiv.Perm (Fin n)) * (∑ P ∈ Pj p.1 p.2, g P) * (n - 2 * t) := by
            rw [ao]
        _ ≤ Fintype.card (Equiv.Perm (Fin n)) * (∑ P ∈ Pj p.1 p.2, g P) *
            (n - 2 * (p.1 \ p.2).card) := Qd _ (by omega)
        _ = Fintype.card (Equiv.Perm (Fin n)) * ((∑ P ∈ Pj p.1 p.2, g P) *
            (n - 2 * (p.1 \ p.2).card)) := by ring
        _ ≤ Fintype.card (Equiv.Perm (Fin n)) * ((p.1 ∩ p.2).card * (Pj p.1 p.2).card) :=
            Qd _ hal
        _ ≤ Fintype.card (Equiv.Perm (Fin n)) * (t * (Pj p.1 p.2).card) :=
            Qd _ (Qc _ hj)
        _ = _ := by ring
    exact QR key j6
  calc (∑ σ : Equiv.Perm (Fin n), (alphaO (cmp (imgB σ B0)) (Hc G h0 (imgB σ B0))).card) *
        (n - 2 * t) ≤ (∑ σ : Equiv.Perm (Fin n), ∑ p ∈ CPs B0, g (img σ p.1, img σ p.2)) *
        (n - 2 * t) := Qc _ (Qf (λ σ _ ↦ xn σ))
    _ = ∑ p ∈ CPs B0, (∑ σ : Equiv.Perm (Fin n), g (img σ p.1, img σ p.2)) * (n - 2 * t) := by
        rw [QI, sum_mul]
    _ ≤ ∑ _p ∈ CPs B0, Fintype.card (Equiv.Perm (Fin n)) * t := Qf a84
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

/- ## Helper facts for the assembly -/

lemma binom_identity (n t : ℕ) (ht : 2 ≤ t) (hn : t ≤ n) :
    2 * n * (t.choose 2 * (n - 1).choose (t - 1)) =
      t * (n - t + 2) * (n - t + 1) * n.choose (t - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [QZ, show s + 2 - 1 = s + 1 by omega]
  have e1 := ZZ m (s + 1)
  have e2 := Xb (m + 1) (s + 1)
  have e3 := Xb (m + 1) s
  have am : (s + 2).choose 2 * 2 = (s + 2) * (s + 1) := by
    have := Nat.choose_two_right (s + 2)
    have hev : 2 ∣ (s + 2) * (s + 2 - 1) := (Nat.even_mul_pred_self _).two_dvd
    rw [this, Nat.div_mul_cancel hev]; simp
  have q1 : m + 1 - (s + 1) = m + 1 - (s + 2) + 1 := by omega
  have q2 : m + 1 - s = m + 1 - (s + 2) + 2 := by omega
  rw [q1] at e2
  rw [q2] at e3
  rw [show m + 1 - (s + 2) + 2 = (m + 1 - (s + 2)) + 2 from rfl]
  set a := m + 1 - (s + 2) with ha
  zify at e1 e2 e3 am ⊢
  linear_combination (2 * ((s + 2).choose 2 : ℤ)) * e1 +
    (((m + 1).choose (s + 1 + 1) : ℤ) * (s + 1 + 1)) * am +
    ((s + 2 : ℤ) * (s + 1)) * e2 + ((s + 2 : ℤ) * (a + 1)) * e3

lemma CPs_card_le {t : ℕ} (_ht : 4 ≤ t) {B : Finset (Finset (Fin n))} (hB : ∀ A ∈ B, A.card = t - 2)
    (a9 : ∃ col : ↥B → Fin (t - 2), ∀ A A' : ↥B, col A = col A' → A = A' ∨ Disjoint A.1 A'.1) :
    (CPs B).card ≤ B.card * ((t - 2) * (t - 2)) := by
  classical
  obtain ⟨col, a9⟩ := a9
  calc (CPs B).card ≤ ((univ : Finset ↥B).biUnion (λ A ↦ (cnb (cmp B) A).image
        (λ A' ↦ (A.1, A'.1)))).card := by
        apply Qb
        intro p hp
        rw [mem_CPs] at hp
        obtain ⟨h1, h2, a0, hint⟩ := hp
        refine mem_biUnion.2 ⟨⟨p.1, h1⟩, mem_univ _, mem_image.2 ⟨⟨p.2, h2⟩, ?_, rfl⟩⟩
        simp only [cnb, mem_filter, mem_univ, true_and, ne_eq, Subtype.mk.injEq]
        exact ⟨λ h ↦ a0 h.symm, hint⟩
    _ ≤ ∑ A : ↥B, ((cnb (cmp B) A).image (λ A' ↦ (A.1, A'.1))).card := card_biUnion_le
    _ ≤ ∑ _A : ↥B, (t - 2) * (t - 2) := Qf (λ A _ ↦
        Q3.trans (cnb_card_le col a9 A (hB A.1 A.2)))
    _ = B.card * ((t - 2) * (t - 2)) := by rw [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]

/-- Arithmetic of the cluster output. -/
lemma W_bound {n Wc j2 x m Mis b L : ℕ} (hL : 1000 ≤ L) (hn : 16 ≤ n) (hb : 4 * (b + 1) ≤ n)
    (y9 : L * Mis ≤ 6 * (n * n))
    (h1 : n ≤ Wc + j2 * j2 + 2 + 2 * m + 2 * x) (h2 : (n - x - 1) * m ≤ 2 * Mis)
    (h3 : (n - 8) * x ≤ 16 * Mis + (n - 8) * b) :
    (n : ℝ) - Wc ≤ 432 * n / L + (j2 * j2 + 2 + 2 * b : ℕ) := by
  have s7 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hn8 : (n : ℝ) / 2 ≤ ((n - 8 : ℕ) : ℝ) := by
    rw [QN (by omega)]; push_cast
    have : (16 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have e28 : (L : ℝ) * Mis ≤ 6 * (n * n) := by exact_mod_cast y9
  
  have hx : (x : ℝ) ≤ 192 * n / L + b := by
    have h3R : ((n - 8 : ℕ) : ℝ) * x ≤ 16 * Mis + ((n - 8 : ℕ) : ℝ) * b := by exact_mod_cast h3
    have eg : (0 : ℝ) < ((n - 8 : ℕ) : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) / 2 := by
        have : (16 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      linarith
    have h4 : (x : ℝ) ≤ 16 * Mis / ((n - 8 : ℕ) : ℝ) + b := by
      rw [div_add' _ _ _ eg.ne', le_div_iff₀ eg]; linarith
    have h5 : 16 * (Mis : ℝ) / ((n - 8 : ℕ) : ℝ) ≤ 192 * n / L := by
      rw [div_le_div_iff₀ eg s7]
      have v5 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    linarith
  
  have hbR : 4 * ((b : ℝ) + 1) ≤ n := by exact_mod_cast hb
  have hLR : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have e48 : 192 * (n : ℝ) / L ≤ 192 * n / 1000 := by
    apply Zp (by positivity) (by norm_num) hLR
  have hxn : (x : ℝ) + 1 ≤ n / 2 := by linarith
  have e35 : x + 1 ≤ n := by
    have : ((x + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hnx : (n : ℝ) / 2 ≤ ((n - x - 1 : ℕ) : ℝ) := by
    rw [QN (by omega), QN (by omega)]; push_cast; linarith
  
  have hm : (m : ℝ) ≤ 24 * n / L := by
    have wx : ((n - x - 1 : ℕ) : ℝ) * m ≤ 2 * Mis := by exact_mod_cast h2
    have j6 : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have h6 : (n : ℝ) / 2 * m ≤ 2 * Mis := QP (by nlinarith) wx
    rw [le_div_iff₀ s7]
    have v5 : (0 : ℝ) < n := by linarith
    nlinarith
  have h1R : (n : ℝ) ≤ Wc + (j2 * j2 + 2 + 2 * b : ℕ) + 2 * m + 2 * x - 2 * b := by
    have : (n : ℝ) ≤ Wc + j2 * j2 + 2 + 2 * m + 2 * x := by exact_mod_cast h1
    push_cast; linarith
  have : 432 * (n : ℝ) / L = 2 * (24 * n / L) + 2 * (192 * n / L) := by ring
  linarith

/- ## Markov for one base block -/

/-- The quantities attached to a placed block. -/
noncomputable def aQ (G : Finset (Finset (Fin n))) (h0 : Fin n) (t : ℕ) (X : Finset (Finset (Fin n))) : ℕ :=
  t * n.choose 2 + ∑ p ∈ CPs X, gam G h0 p.1 p.2 +
    (9 * (n * (alphaO (cmp X) (Hc G h0 X)).card) +
      10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2))) +
      n * ((t - 2) * (t - 2) * (alphaO (cmp X) (Hc G h0 X)).card))

noncomputable def dQ (G : Finset (Finset (Fin n))) (h0 : Fin n) (t : ℕ) (X : Finset (Finset (Fin n))) : ℕ :=
  aQ G h0 t X - (proj G X).card

/-- The real arithmetic behind the Markov bound (pure real inequalities). -/
lemma markov_real {n t L Kα N B0c Gc SAl SGm Sa SP cnt c2t cn1 cnk cg : ℝ}
    (ht : 4 ≤ t) (gd : 1 ≤ L) (eh : 4 * t ≤ n) (hN : 0 ≤ N) (_hcg : 0 ≤ cg) (yy : 0 ≤ SAl)
    (ur : 0 ≤ c2t) (b25 : 0 < cnk) (hGc : 0 ≤ Gc) (_hcn1 : 0 ≤ cn1) (_hcnt0 : 0 ≤ cnt)
    (gf : 16 * t * ((t - 2) * (t - 2)) ≤ Kα)
    (ai  : 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cg + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L ≤ n)
    (q7 : n - (t - 2) ≤ B0c)
    (ki  : Sa = N * (t * (n * (n - 1) / 2)) + SGm + (9 * n + n * ((t - 2) * (t - 2))) * SAl +
      N * (10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)))))
    (qa : SAl * (n - 2 * t) ≤ N * (n * ((t - 2) * (t - 2))) * t)
    (pr : SGm ≤ N * (n * ((t - 2) * (t - 2))) * cg)
    (hP : N * B0c * (Gc * c2t) ≤ SP * cnk)
    (t4 : 2 * n * (c2t * cn1) = t * (n - (t - 2)) * (n - (t - 2) - 1) * cnk)
    (hG : (1 - 1 / (64 * t * L)) * cn1 ≤ Gc)
    (uk : cnt * (n * n * Kα) ≤ L * Kα * (Sa - SP) + n * n * SAl) :
    5 * cnt ≤ N := by
  have v5 : 0 < n := by linarith
  set k := t - 2 with hk
  have jm : 2 ≤ k := by linarith
  set ε : ℝ := 1 / (64 * t * L) with hε
  have xb : 0 < ε := by positivity
  have hεt : ε * t * L = 1 / 64 := by rw [hε]; field_simp
  
  have kk : SAl ≤ 2 * N * (k * k) * t := by
    have h2 : n / 2 ≤ n - 2 * t := by linarith
    have h3 : SAl * (n / 2) ≤ N * (n * (k * k)) * t :=
      QP (Qg h2 yy) qa
    have : SAl * n ≤ (2 * N * (k * k) * t) * n := by linarith
    exact Zv this v5
  
  set Q : ℝ := t * (n - k) * (n - k - 1) / (2 * n) with hQ
  have za : c2t * cn1 = Q * cnk := by
    rw [hQ, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linarith
  have cy : 0 ≤ n - k := by linarith
  have vt     : N * (n - k) * ((1 - ε) * Q) ≤ SP := by
    have h1 : N * (n - k) * ((1 - ε) * Q) * cnk ≤ N * B0c * (Gc * c2t) := by
      have e1 : (1 - ε) * Q * cnk = c2t * ((1 - ε) * cn1) := by
        rw [mul_assoc, ← za]; ring
      have e2 : c2t * ((1 - ε) * cn1) ≤ c2t * Gc := Qg hG ur
      calc N * (n - k) * ((1 - ε) * Q) * cnk = N * (n - k) * ((1 - ε) * Q * cnk) := by ring
        _ = N * (n - k) * (c2t * ((1 - ε) * cn1)) := by rw [e1]
        _ ≤ N * (n - k) * (c2t * Gc) := Qg e2 (Zm hN cy)
        _ ≤ N * B0c * (c2t * Gc) :=
            Qh (Qg q7 hN) (Zm ur hGc)
        _ = _ := by ring
    exact Zv (h1.trans hP) b25
  
  have xw    : t * (n * (n - 1) / 2) - (n - k) * Q ≤ 2 * t * k * n + t * k ^ 3 := by
    rw [hQ]
    have e : t * (n * (n - 1) / 2) - (n - k) * (t * (n - k) * (n - k - 1) / (2 * n)) =
        t * (3 * k * n ^ 2 - (3 * k ^ 2 + 2 * k) * n + k ^ 2 * (k + 1)) / (2 * n) := by
      field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    have o5 : 0 ≤ k := by linarith
    have h2 : k ^ 2 * (k + 1) ≤ 2 * k ^ 3 * n := by
      have a1 : k + 1 ≤ 2 * k * n := by nlinarith
      have a2 := Qg a1 (by positivity : (0 : ℝ) ≤ k ^ 2)
      linarith
    have jb : 0 ≤ t := by linarith
    have j6 : 0 ≤ t * (k * n ^ 2 + (3 * k ^ 2 + 2 * k) * n + (2 * k ^ 3 * n - k ^ 2 * (k + 1))) := by
      apply Zm jb
      have : 0 ≤ 2 * k ^ 3 * n - k ^ 2 * (k + 1) := by linarith
      positivity
    have key : (2 * t * k * n + t * k ^ 3) * (2 * n) -
        t * (3 * k * n ^ 2 - (3 * k ^ 2 + 2 * k) * n + k ^ 2 * (k + 1)) =
        t * (k * n ^ 2 + (3 * k ^ 2 + 2 * k) * n + (2 * k ^ 3 * n - k ^ 2 * (k + 1))) := by ring
    linarith
  have hεQ : (n - k) * (ε * Q) ≤ ε * t * (n * n) / 2 := by
    rw [hQ]
    have tk : 0 ≤ n - k - 1 := by linarith
    have h1 : (n - k) * (t * (n - k) * (n - k - 1) / (2 * n)) ≤ t * (n * n) / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have a1 : n - k ≤ n := by linarith
      have a2 : n - k - 1 ≤ n := by linarith
      have hq : (n - k) * (n - k - 1) ≤ n * n := mul_le_mul a1 a2 tk v5.le
      have hr : (n - k) * ((n - k) * (n - k - 1)) ≤ n * (n * n) :=
        mul_le_mul a1 hq (Zm cy tk) v5.le
      have jb : 0 ≤ t := by linarith
      calc (n - k) * (t * (n - k) * (n - k - 1)) = t * ((n - k) * ((n - k) * (n - k - 1))) := by ring
        _ ≤ t * (n * (n * n)) := Qg hr jb
        _ = t * (n * n) / 2 * (2 * n) := by ring
    calc (n - k) * (ε * (t * (n - k) * (n - k - 1) / (2 * n)))
        = ε * ((n - k) * (t * (n - k) * (n - k - 1) / (2 * n))) := by ring
      _ ≤ ε * (t * (n * n) / 2) := Qg h1 xb.le
      _ = _ := by ring
  
  set C1 : ℝ := 2 * t * k + 10 * (k * k) * (k * k) + k * k * cg + (9 + k * k) * (2 * (k * k) * t) +
    t * k ^ 3 with hC1
  have nd : Sa - SP ≤ N * (ε * t * (n * n) / 2 + C1 * n) := by
    have fv : 1 ≤ n := by linarith
    have jb : 0 ≤ t := by linarith
    have o5 : 0 ≤ k := by linarith
    have hk3 : 0 ≤ t * k ^ 3 := by positivity
    have e1 : N * (n - k) * ((1 - ε) * Q) = N * ((n - k) * Q) - N * ((n - k) * (ε * Q)) := by ring
    have hA := Qg xw hN
    have hB := Qg hεQ hN
    have hC : (9 * n + n * (k * k)) * SAl ≤ (9 * n + n * (k * k)) * (2 * N * (k * k) * t) :=
      Qg kk (by positivity)
    have hD3 : N * (t * k ^ 3) ≤ N * (t * k ^ 3 * n) :=
      Qg (le_mul_of_one_le_right hk3 fv) hN
    rw [ki, hC1]
    linarith [vt, pr, e1, hA, hB, hC, hD3]
  
  have e31 : 0 < Kα := by
    have jb : 0 < t := by linarith
    have o5 : 0 < k := by linarith
    have : 0 < 16 * t * (k * k) := by positivity
    linarith
  have hCL : C1 * L ≤ n / 128 := by rw [hC1]; linarith
  have hDK : 2 * (k * k) * t ≤ Kα / 8 := by linarith
  have hnn : 0 < n * n * Kα := by positivity
  have h2 : L * Kα * (N * (ε * t * (n * n) / 2 + C1 * n)) + n * n * (2 * N * (k * k) * t) ≤
      (N / 5) * (n * n * Kα) := by
    have e1 : L * Kα * (N * (ε * t * (n * n) / 2 + C1 * n)) =
        N * Kα * (n * n) * ((ε * t * L) / 2) + N * Kα * n * (C1 * L) := by ring
    rw [e1, hεt]
    have e2 : N * Kα * n * (C1 * L) ≤ N * Kα * n * (n / 128) :=
      Qg hCL (by positivity)
    have e3 : n * n * (2 * N * (k * k) * t) ≤ n * n * N * (Kα / 8) := by
      have := Qg hDK (by positivity : (0 : ℝ) ≤ n * n * N)
      linarith
    have e4 : 0 ≤ N * Kα * (n * n) := by positivity
    linarith
  have h1 : cnt * (n * n * Kα) ≤ L * Kα * (N * (ε * t * (n * n) / 2 + C1 * n)) +
      n * n * (2 * N * (k * k) * t) := by
    have hLK : 0 ≤ L * Kα := by positivity
    have := Ze (Qg nd hLK)
      (Qg kk (by positivity : (0 : ℝ) ≤ n * n))
    linarith
  have h4 := Zv (h1.trans h2) hnn
  linarith

/-- The real arithmetic behind the Markov bound. -/
lemma markov_arith {n t L Kα N k D B0c Gc SAl SGm Sa SP cnt : ℕ} (ht : 4 ≤ t) (gd : 1 ≤ L)
    (gf : 16 * t * D ≤ Kα) (eh : 4 * t ≤ n)
    (ai : 128 * (2 * t * k + 10 * D * D + D * cG t + (9 + D) * (2 * D * t) + t * k ^ 3) * L ≤ n)
    (hD : D = (t - 2) * (t - 2)) (hk : k = t - 2)
    (q7 : n - k ≤ B0c) (nr : SP ≤ Sa)
    (ki : Sa = N * (t * n.choose 2) + SGm + (9 * n + n * D) * SAl + N * (10 * (n * D * D)))
    (qa : SAl * (n - 2 * t) ≤ N * (n * D) * t) (pr : SGm ≤ N * (n * D) * cG t)
    (hP : N * B0c * (Gc * t.choose 2) ≤ SP * n.choose k)
    (t4   : 2 * n * (t.choose 2 * (n - 1).choose (t - 1)) =
      t * (n - k) * (n - k - 1) * n.choose k)
    (nv : 0 < n.choose k)
    (hG : (1 - 1 / (64 * t * L : ℝ)) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (Gc : ℝ))
    (uk : cnt * (n * n * Kα) ≤ L * Kα * (Sa - SP) + n * n * SAl) :
    5 * cnt ≤ N := by
  subst hD hk
  have ja : 2 ≤ t := by omega
  have jm : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [QN ja]; norm_num
  have b03 : ((n - 2 * t : ℕ) : ℝ) = n - 2 * t := by rw [QN (by omega)]; push_cast; ring
  have cy : ((n - (t - 2) : ℕ) : ℝ) = n - ((t : ℝ) - 2) := by rw [QN (by omega), jm]
  have mr : ((n - (t - 2) - 1 : ℕ) : ℝ) = n - ((t : ℝ) - 2) - 1 := by
    rw [QN (by omega), cy]; norm_num
  have a7 : ((Sa - SP : ℕ) : ℝ) = (Sa : ℝ) - SP := QN nr
  have r1 : (cnt : ℝ) * (n * n * Kα) ≤ L * Kα * ((Sa - SP : ℕ) : ℝ) + n * n * SAl := by
    exact_mod_cast uk
  have r2 : ((16 * t * ((t - 2) * (t - 2)) : ℕ) : ℝ) ≤ Kα := by exact_mod_cast gf
  have r3 : ((128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cG t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L : ℕ) : ℝ) ≤ n := by exact_mod_cast ai
  have r4 : (Sa : ℝ) = ((N * (t * n.choose 2) + SGm + (9 * n + n * ((t - 2) * (t - 2))) * SAl +
      N * (10 * (n * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)))) : ℕ) : ℝ) := by
    exact_mod_cast ki
  have r5 : ((SAl * (n - 2 * t) : ℕ) : ℝ) ≤ ((N * (n * ((t - 2) * (t - 2))) * t : ℕ) : ℝ) := by
    exact_mod_cast qa
  have r6 : (SGm : ℝ) ≤ ((N * (n * ((t - 2) * (t - 2))) * cG t : ℕ) : ℝ) := by exact_mod_cast pr
  have r7 : ((N * B0c * (Gc * t.choose 2) : ℕ) : ℝ) ≤ ((SP * n.choose (t - 2) : ℕ) : ℝ) := by
    exact_mod_cast hP
  have r8 : ((2 * n * (t.choose 2 * (n - 1).choose (t - 1)) : ℕ) : ℝ) =
      ((t * (n - (t - 2)) * (n - (t - 2) - 1) * n.choose (t - 2) : ℕ) : ℝ) := by
    exact_mod_cast t4
  have r9 : ((n - (t - 2) : ℕ) : ℝ) ≤ B0c := by exact_mod_cast q7
  have r10 : (0 : ℝ) < (n.choose (t - 2) : ℕ) := by exact_mod_cast nv
  push_cast at r2 r3 r4 r5 r6 r7 r8
  rw [a7] at r1
  rw [jm] at r2 r3 r4 r5 r6
  rw [b03] at r5
  rw [cy, mr] at r8
  rw [cy] at r9
  rw [Nat.cast_choose_two] at r4
  have := markov_real (n := n) (t := t) (L := L) (Kα := Kα) (N := N) (B0c := B0c) (Gc := Gc)
    (SAl := SAl) (SGm := SGm) (Sa := Sa) (SP := SP) (cnt := cnt) (c2t := (t.choose 2 : ℕ))
    (cn1 := ((n - 1).choose (t - 1) : ℕ)) (cnk := (n.choose (t - 2) : ℕ)) (cg := cG t)
    (by exact_mod_cast ht) (by exact_mod_cast gd) (by exact_mod_cast eh) (by positivity)
    (by positivity) (by positivity) (by positivity) r10 (by positivity) (by positivity)
    (by positivity) r2 r3 r9 r4 r5 r6 r7 r8 hG r1
  exact_mod_cast this

open scoped Classical in
theorem bad_count {t : ℕ} (ht : 4 ≤ t) {G : Finset (Finset (Fin n))} (j0 : ∀ E ∈ G, E.card = t)
    (hR : ¬ G.HasRepeatedDisjointUnion) (hL : LocStar t G) (h0 : Fin n) {L Kα : ℕ}
    (gd : 1 ≤ L) (gf : 16 * t * ((t - 2) * (t - 2)) ≤ Kα)
    {B0 : Finset (Finset (Fin n))} (o7 : ∀ A ∈ B0, A.card = t - 2)
    (a9 : ∃ col : ↥B0 → Fin (t - 2), ∀ A A' : ↥B0, col A = col A' → A = A' ∨ Disjoint A.1 A'.1)
    (wr : B0.card ≤ n) (q7 : n - (t - 2) ≤ B0.card) (zl : B0.Nonempty)
    (eh : 4 * t ≤ n)
    (ai  : 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cG t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L ≤ n)
    (hG : (1 - 1 / (64 * t * L : ℝ)) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ)) :
    5 * ((univ : Finset (Equiv.Perm (Fin n))).filter (λ σ ↦
      n * n < L * dQ G h0 t (imgB σ B0) ∨ Kα < (alphaO (cmp (imgB σ B0)) (Hc G h0 (imgB σ B0))).card)).card ≤
      Fintype.card (Equiv.Perm (Fin n)) := by
  set N := Fintype.card (Equiv.Perm (Fin n)) with hN
  set D := (t - 2) * (t - 2) with hD
  set k := t - 2 with hk
  set X : Equiv.Perm (Fin n) → Finset (Finset (Fin n)) := λ σ ↦ imgB σ B0 with hX
  set Al : Equiv.Perm (Fin n) → ℕ := λ σ ↦ (alphaO (cmp (X σ)) (Hc G h0 (X σ))).card with qa
  set Gm : Equiv.Perm (Fin n) → ℕ := λ σ ↦ ∑ p ∈ CPs (X σ), gam G h0 p.1 p.2 with pr
  set P : Equiv.Perm (Fin n) → ℕ := λ σ ↦ (proj G (X σ)).card with hP
  
  have qv : ∀ σ, (∀ A ∈ X σ, A.card = t - 2) ∧
      (∃ col : ↥(X σ) → Fin (t - 2), ∀ A A' : ↥(X σ), col A = col A' → A = A' ∨ Disjoint A.1 A'.1) ∧
      (X σ).card ≤ n ∧ (X σ).Nonempty := by
    intro σ
    refine ⟨imgB_mem_card σ o7, imgB_col σ a9, by rw [imgB_card]; exact wr, ?_⟩
    obtain ⟨A, hA⟩ := zl
    exact ⟨img σ A, Z6 _ hA⟩
  have kn : ∀ σ, P σ ≤ aQ G h0 t (X σ) := by
    intro σ
    obtain ⟨h1, h2, h3, ⟨A, hA⟩⟩ := qv σ
    exact block_proj_le ht hR hL h0 h1 h2 h3 ⟨A, hA⟩
  
  have n4   : ((univ : Finset (Equiv.Perm (Fin n))).filter (λ σ ↦
      n * n < L * dQ G h0 t (X σ) ∨ Kα < Al σ)).card * (n * n * Kα) ≤
      L * Kα * ∑ σ, dQ G h0 t (X σ) + n * n * ∑ σ, Al σ := by
    rw [card_eq_sum_ones, sum_mul, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    apply Qf
    intro σ _
    split_ifs with h
    · rw [one_mul]
      rcases h with h | h
      · have : n * n * Kα ≤ L * dQ G h0 t (X σ) * Kα := Qc _ h.le
        rw [show L * dQ G h0 t (X σ) * Kα = L * Kα * dQ G h0 t (X σ) by ring] at this
        exact QP this (XA _ _)
      · have : n * n * Kα ≤ n * n * Al σ := Qd _ h.le
        exact QP this (Nat.le_add_left _ _)
    · positivity
  
  have hCP : (CPs B0).card ≤ n * D := (CPs_card_le ht o7 a9).trans (Qc _ wr)
  have ws : (∑ σ, Al σ) * (n - 2 * t) ≤ N * (n * D) * t :=
    (avg_alpha h0 o7).trans (Qc _ (Qd _ hCP))
  have wh : ∑ σ, Gm σ ≤ N * (n * D) * cG t :=
    (avg_gam ht j0 hR h0 eh o7).trans (Qc _ (Qd _ hCP))
  have zb := avg_proj ht j0 o7
  
  have kh : ∑ σ, dQ G h0 t (X σ) = ∑ σ, aQ G h0 t (X σ) - ∑ σ, P σ :=
    sum_tsub_distrib _ (λ σ _ ↦ kn σ)
  have tb : ∀ σ, aQ G h0 t (X σ) = t * n.choose 2 + Gm σ +
      (9 * (n * Al σ) + 10 * (n * D * D) + n * (D * Al σ)) := λ σ ↦ rfl
  have ki : ∑ σ, aQ G h0 t (X σ) = N * (t * n.choose 2) + ∑ σ, Gm σ +
      (9 * n + n * D) * ∑ σ, Al σ + N * (10 * (n * D * D)) := by
    rw [Qo rfl (λ σ _ ↦ tb σ)]
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← hN]
    rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    ring
  have nr : ∑ σ, P σ ≤ ∑ σ, aQ G h0 t (X σ) := Qf (λ σ _ ↦ kn σ)
  have t4 := binom_identity n t (by omega) (by omega)
  have cy : n - t + 2 = n - k := by omega
  have mr : n - t + 1 = n - k - 1 := by omega
  rw [cy, mr] at t4
  have nv : 0 < n.choose k := Nat.choose_pos (by omega)
  have z0 : (1 - 1 / (64 * t * L : ℝ)) * (((n - 1).choose (t - 1) : ℕ) : ℝ) ≤ (G.card : ℝ) := hG
  show 5 * ((univ : Finset (Equiv.Perm (Fin n))).filter (λ σ ↦
    n * n < L * dQ G h0 t (X σ) ∨ Kα < Al σ)).card ≤ N
  have hD' : D = (t - 2) * (t - 2) := by rw [hD, hk]
  have vz : N * B0.card * (G.card * t.choose 2) ≤ (∑ σ, P σ) * n.choose k := by
    rw [hk]; exact zb
  have yr : 2 * n * (t.choose 2 * (n - 1).choose (t - 1)) =
      t * (n - k) * (n - k - 1) * n.choose k := by rw [hk]; rw [hk] at t4; exact t4
  clear_value N D k X Al Gm P
  exact markov_arith ht gd gf eh ai hD' hk q7 nr ki ws wh vz yr nv z0
    (kh ▸ n4)

/- ## Final assembly helpers -/

lemma exists_few_bad {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (P : α → β → Prop)
    [∀ a b, Decidable (P a b)]
    (h : ∀ b, 5 * (univ.filter (λ a ↦ P a b)).card ≤ Fintype.card α) :
    ∃ a, 5 * (univ.filter (λ b ↦ P a b)).card ≤ Fintype.card β := by
  classical
  by_contra ba
  push Not at ba
  have h1 : ∑ _a : α, Fintype.card β < ∑ a : α, 5 * (univ.filter (λ b ↦ P a b)).card :=
    Xm univ_nonempty (λ a _ ↦ ba a)
  have h2 : ∑ a : α, (univ.filter (λ b ↦ P a b)).card =
      ∑ b : β, (univ.filter (λ a ↦ P a b)).card := by
    simp only [card_eq_sum_ones, sum_filter]; exact QI
  have h3 : ∑ b : β, 5 * (univ.filter (λ a ↦ P a b)).card ≤ ∑ _b : β, Fintype.card α :=
    Qf (λ b _ ↦ h b)
  rw [← mul_sum, h2, mul_sum] at h1
  simp only [sum_const, card_univ, smul_eq_mul] at h1 h3
  have := lt_of_lt_of_le h1 h3
  rw [QB] at this
  exact lt_irrefl _ this

open scoped Classical in
lemma card_meet_two (T1 : Finset (Fin n)) (k : ℕ) (n8 : T1.card = k) :
    ((univ.powersetCard k).filter (λ T : Finset (Fin n) ↦ 2 ≤ (T1 ∩ T).card)).card ≤
      k * k * n ^ (k - 2) := by
  have a7   : (univ.powersetCard k).filter (λ T : Finset (Fin n) ↦ 2 ≤ (T1 ∩ T).card) ⊆
      T1.offDiag.biUnion (λ p ↦ (univ.powersetCard k).filter
        (λ T : Finset (Fin n) ↦ ({p.1, p.2} : Finset (Fin n)) ⊆ T)) := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨a, ha, b, hb, a8⟩ := Zj.1 (by omega : 1 < (T1 ∩ T).card)
    rw [mem_inter] at ha hb
    rw [mem_biUnion]
    refine ⟨(a, b), mem_offDiag.2 ⟨ha.1, hb.1, a8⟩, mem_filter.2 ⟨hT.1, ?_⟩⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha.2
    · exact hb.2
  calc _ ≤ _ := Qb a7
    _ ≤ ∑ p ∈ T1.offDiag, ((univ.powersetCard k).filter
          (λ T : Finset (Fin n) ↦ ({p.1, p.2} : Finset (Fin n)) ⊆ T)).card := card_biUnion_le
    _ ≤ ∑ p ∈ T1.offDiag, n ^ (k - 2) := by
        apply Qf
        intro p hp
        have h2 : ({p.1, p.2} : Finset (Fin n)).card = 2 := QM (mem_offDiag.1 hp).2.2
        have := card_supersets_le' k ({p.1, p.2} : Finset (Fin n))
        rw [h2] at this
        convert this using 2
    _ ≤ k * k * n ^ (k - 2) := by
        rw [sum_const, smul_eq_mul, offDiag_card, n8]
        exact Qc _ (QO _ _)

lemma many_blocks {n k q : ℕ} (hk : 2 ≤ k) (ta : 5 * k ^ 3 * (2 * k) ^ (k - 2) + 6 * k ≤ q)
    (hn : n ≤ 2 * k * q) : k * (5 * (k * k * n ^ (k - 2)) + 6) ≤ q ^ (k - 1) := by
  have h1 : n ^ (k - 2) ≤ (2 * k) ^ (k - 2) * q ^ (k - 2) := by
    rw [← mul_pow]; exact Q4 hn _
  have h2 : 1 ≤ q ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
  have h3 : q ^ (k - 1) = q * q ^ (k - 2) := by
    rw [← ZG]; congr 1; omega
  rw [h3]
  calc k * (5 * (k * k * n ^ (k - 2)) + 6)
      ≤ k * (5 * (k * k * ((2 * k) ^ (k - 2) * q ^ (k - 2))) + 6 * q ^ (k - 2)) :=
        Qd                  _ (ZW             (Qd                  _ (Qd                  _ h1))
          (by omega))
    _ = (5 * k ^ 3 * (2 * k) ^ (k - 2) + 6 * k) * q ^ (k - 2) := by ring
    _ ≤ q * q ^ (k - 2) := Qc _ ta

lemma sqrt_bound {M P n : ℕ} (h : M * M * P ≤ n) : M * Nat.sqrt (P * n ^ 3) ≤ n * n := by
  have hs := Nat.sqrt_le (P * n ^ 3)
  have : (M * Nat.sqrt (P * n ^ 3)) * (M * Nat.sqrt (P * n ^ 3)) ≤ (n * n) * (n * n) := by
    calc (M * Nat.sqrt (P * n ^ 3)) * (M * Nat.sqrt (P * n ^ 3))
        = M * M * (Nat.sqrt (P * n ^ 3) * Nat.sqrt (P * n ^ 3)) := by ring
      _ ≤ M * M * (P * n ^ 3) := Qd _ hs
      _ = (M * M * P) * n ^ 3 := by ring
      _ ≤ n * n ^ 3 := Qc _ h
      _ = (n * n) * (n * n) := by ring
  exact Nat.mul_self_le_mul_self_iff.1 this

lemma size_conds {n L δ s b : ℕ} (hL : 1000 ≤ L) (hδ : L * δ ≤ n * n) (hs : L * s ≤ n * n)
    (hn : L * (b + 1) + 40 * b + 100 ≤ n) :
    16 * (4 * δ + (s + 1) + b * n) + (n - 8) * b + 3 * (n - 8) ≤ (n - 8) * n ∧
    L * (4 * δ + (s + 1) + b * n) ≤ 6 * (n * n) := by
  have zr : 1000 * δ ≤ n * n := QP (Qc _ hL) hδ
  have bk : 1000 * s ≤ n * n := QP (Qc _ hL) hs
  constructor
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [QZ]
    have hm : 40 * b + 92 ≤ m := by omega
    have e2 : 40 * b * m ≤ m * m := Qc _ (by omega)
    have e3 : 92 * m ≤ m * m := Qc _ (by omega)
    nlinarith
  · have a1 : L * (b + 1) ≤ n := by omega
    have a2 : L * (b + 1) * n ≤ n * n := Qc _ a1
    have fv : 1 ≤ n := by omega
    have a3 : L * 1 ≤ L * n := Qd _ fv
    nlinarith

end OMA_H2

open Finset OMA_DL OMA_H2 in
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem OMA.alignedStars : OMA.Stability.H2 := by
  intro t ht γ hγ
  have ja : 2 ≤ t - 2 := by omega
  have o5 : 0 < t - 2 := by omega
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ⌈1728 / γ⌉₊ + 1000 := ⟨_, rfl⟩
  have ca : 1000 ≤ L := by omega
  have gd : 1 ≤ L := by omega
  have hLγ : 1728 / γ ≤ (L : ℝ) := by
    have := ZM (1728 / γ)
    rw [hLdef]; push_cast; linarith
  obtain ⟨Kα, hKαdef⟩ : ∃ Kα : ℕ, Kα = 16 * t * ((t - 2) * (t - 2)) := ⟨_, rfl⟩
  have gf : 16 * t * ((t - 2) * (t - 2)) ≤ Kα := hKαdef.ge
  obtain ⟨j2, aj⟩ : ∃ j2 : ℕ, j2 = Kα * cJ t := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = Kα * cJ t * (t - 2) := ⟨_, rfl⟩
  obtain ⟨c0, jy⟩ : ∃ c0 : ℕ, c0 = j2 * j2 + 2 + 2 * b := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = cJ t * (2 + cJ t) := ⟨_, rfl⟩
  obtain ⟨Cn, hCn⟩ : ∃ Cn : ℕ, Cn = 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cG t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L := ⟨_, rfl⟩
  obtain ⟨q0, ta⟩ : ∃ q0 : ℕ, q0 = 5 * (t - 2) ^ 3 * (2 * (t - 2)) ^ (t - 2 - 2) + 6 * (t - 2) :=
    ⟨_, rfl⟩
  obtain ⟨N24, hN24⟩ : ∃ N24 : ℕ, N24 = 24 * (j2 * j2 + 2) := ⟨_, rfl⟩
  obtain ⟨NLP, hNLP⟩ : ∃ NLP : ℕ, NLP = L * L * P := ⟨_, rfl⟩
  obtain ⟨NLb, hNLb⟩ : ∃ NLb : ℕ, NLb = L * (b + 1) := ⟨_, rfl⟩
  obtain ⟨Nq, hNq⟩ : ∃ Nq : ℕ, Nq = (t - 2) * (q0 + 1) := ⟨_, rfl⟩
  refine ⟨1 / (64 * t * L : ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨4 * t + Cn + N24 + NLP + NLb + 40 * b + 100 + Nq + ⌈4 * (c0 : ℝ) / γ⌉₊ + 2 * c0 + 1,
    λ n hn ↦ ?_⟩
  intro G hGu hR hG hLS
  have j0 : ∀ E ∈ G, E.card = t := λ E hE ↦ hGu E hE
  have hL : LocStar t G := hLS
  have eh : 4 * t ≤ n := by omega
  have ai : 128 * (2 * t * (t - 2) + 10 * ((t - 2) * (t - 2)) * ((t - 2) * (t - 2)) +
      (t - 2) * (t - 2) * cG t + (9 + (t - 2) * (t - 2)) * (2 * ((t - 2) * (t - 2)) * t) +
      t * (t - 2) ^ 3) * L ≤ n := by rw [← hCn]; omega
  have ei : 24 * ((Kα * cJ t) * (Kα * cJ t) + 2) ≤ n := by rw [← aj, ← hN24]; omega
  have a96 : L * L * P ≤ n := by rw [← hNLP]; omega
  have a95 : L * (b + 1) + 40 * b + 100 ≤ n := by rw [← hNLb]; omega
  have b04 : 16 ≤ n := by omega
  have hb4 : 4 * (b + 1) ≤ n := by
    have : 1000 * (b + 1) ≤ L * (b + 1) := Qc _ ca
    omega
  have a92 : 2 * c0 + 1 ≤ n := by omega
  have hnγ : 4 * (c0 : ℝ) ≤ γ * n := by
    have h1 := ZM (4 * (c0 : ℝ) / γ)
    have h2 : (⌈4 * (c0 : ℝ) / γ⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈4 * (c0 : ℝ) / γ⌉₊ ≤ n)
    rw [div_le_iff₀ hγ] at h1
    nlinarith
  have v5 : 0 < n := by omega
  
  set q := n / (t - 2) with os
  have a78 : q0 ≤ q := by
    rw [os, Xr o5]
    have : (t - 2) * (q0 + 1) ≤ n := by rw [← hNq]; omega
    nlinarith
  have hq : 0 < q := by omega
  have hkq : (t - 2) * q ≤ n := Nat.mul_div_le n (t - 2)
  have gw : n < (t - 2) * (q + 1) := by
    have := Nat.lt_mul_div_succ n o5
    rw [os]; linarith
  have yf : n ≤ 2 * (t - 2) * q := by
    have h1 : t - 2 ≤ (t - 2) * q := Nat.le_mul_of_pos_right _ hq
    have h2 : n < (t - 2) * q + (t - 2) := by rw [Xh, mul_one] at gw; exact gw
    have e : 2 * (t - 2) * q = (t - 2) * q + (t - 2) * q := by ring
    omega
  have q7 : n - (t - 2) ≤ (t - 2) * q := by
    have : n < (t - 2) * q + (t - 2) := by rw [Xh, mul_one] at gw; exact gw
    omega
  set M := (Reps o5 hq).card / (t - 2) with hM
  obtain ⟨Zb, hZb⟩ : ∃ Zb : ℕ, Zb = (t - 2) * (t - 2) * n ^ (t - 2 - 2) := ⟨_, rfl⟩
  have e29 : 5 * Zb + 6 ≤ M := by
    have h1 := many_blocks ja (ta ▸ a78) yf
    have h2 := reps_card_ge o5 hq
    have h3 := Nat.div_add_mod (Reps o5 hq).card (t - 2)
    have h4 := Nat.mod_lt (Reps o5 hq).card o5
    rw [← hZb] at h1
    rw [← hM] at h3
    by_contra ba
    push Not at ba
    have : (t - 2) * M + (t - 2) ≤ (t - 2) * (5 * Zb + 6) := by
      rw [← mul_add_one]; exact Qd _ (by omega)
    omega
  let h0 : Fin n := ⟨0, v5⟩
  let XB : Equiv.Perm (Fin n) → Fin M → Finset (Finset (Fin n)) := λ σ β ↦
    imgB σ (blk hkq o5 hq β)
  let bad : Equiv.Perm (Fin n) → Fin M → Prop := λ σ β ↦
    n * n < L * dQ G h0 t (XB σ β) ∨ Kα < (alphaO (cmp (XB σ β)) (Hc G h0 (XB σ β))).card
  have jz : ∀ β : Fin M, (blk hkq o5 hq β).Nonempty := λ β ↦
    Qm.1 (by rw [blk_card]; positivity)
  have g7 : ∀ β, 5 * (univ.filter (λ σ ↦ bad σ β)).card ≤ Fintype.card (Equiv.Perm (Fin n)) := by
    intro β
    exact bad_count ht j0 hR hL h0 gd gf (B0 := blk hkq o5 hq β) (λ A hA ↦ blk_mem_card hA)
      (blk_col β) (by rw [blk_card]; exact hkq) (by rw [blk_card]; exact q7) (jz β) eh ai hG
  obtain ⟨σ, hσ⟩ := exists_few_bad bad (h := g7)
  rw [Fintype.card_fin] at hσ
  
  have aa : ∀ β, ¬ bad σ β → ∃ S : Finset (Finset (Fin n)), ∃ W : Finset (Fin n),
      S ⊆ XB σ β ∧ (W.Nonempty → S.card = t - 2) ∧
      (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∀ c, Ctr t G w w' c → ∀ T ∈ S, c ∈ T) ∧
      (n : ℝ) - W.card ≤ 432 * n / L + (c0 : ℝ) := by
    intro β hβ
    simp only [bad, not_or, not_lt] at hβ
    obtain ⟨rn, hβ2⟩ := hβ
    have hXm : ∀ A ∈ XB σ β, A.card = t - 2 := imgB_mem_card σ (λ A hA ↦ blk_mem_card hA)
    have ap := imgB_col σ (blk_col (hkq := hkq) (hk := o5) (hq := hq) β)
    have kb : (XB σ β).card ≤ n := by
      show (imgB σ (blk hkq o5 hq β)).card ≤ n
      rw [imgB_card, blk_card]; exact hkq
    obtain ⟨A, hA⟩ := jz β
    have zr : aQ G h0 t (XB σ β) ≤ (proj G (XB σ β)).card + dQ G h0 t (XB σ β) := by
      unfold dQ; omega
    have dz : L * Nat.sqrt (n * cJ t * (2 * (n * n) + n * cJ t * n)) ≤ n * n := by
      have e : n * cJ t * (2 * (n * n) + n * cJ t * n) = P * n ^ 3 := by rw [hP]; ring
      rw [e]; exact sqrt_bound a96
    obtain ⟨pj, y9⟩ := size_conds ca rn dz a95
    rw [hb] at pj y9
    obtain ⟨S, W, x, m, h1, h2, h3, h4, h5⟩ := block_cluster ht hR hL h0 hXm ap kb
      ⟨img σ A, Z6 _ hA⟩ hβ2 (dQ G h0 t (XB σ β)) zr ei pj
    refine ⟨S.map (Function.Embedding.subtype _), W, ?_, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨T', _, rfl⟩ := mem_map.1 hT
      exact T'.2
    · intro hW; rw [card_map]; exact h1 hW
    · intro w hw w' j7 a0 c hc T hT
      obtain ⟨T', dd, rfl⟩ := mem_map.1 hT
      exact h2 w hw w' j7 a0 c hc T' dd
    · have := W_bound ca b04 (hb ▸ hb4) y9 h3 h4 h5
      rw [jy, ← aj, ← hb] at *
      convert this using 3
  choose! Sf Wf pn ey ui vd using aa
  
  set Good := (univ : Finset (Fin M)).filter (λ β ↦ ¬ bad σ β) with cb
  have d91 : 4 * M ≤ 5 * Good.card := by
    have := Qy (s := (univ : Finset (Fin M))) (λ β ↦ bad σ β)
    rw [card_univ, Fintype.card_fin] at this
    have nz : 5 * ((univ : Finset (Fin M)).filter (λ β ↦ bad σ β)).card ≤ M := by
      convert hσ using 4
    rw [cb]
    omega
  have b64 : Good.Nonempty := Qm.1 (by omega)
  obtain ⟨β1, rn⟩ := b64
  have ds : ¬ bad σ β1 := (mem_filter.1 rn).2
  
  have s7 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have e47 : 432 * (n : ℝ) / L ≤ 432 * n / 1000 := by
    apply Zp (by positivity) (by norm_num)
    exact_mod_cast ca
  have yu : (Wf β1).Nonempty := by
    rw [← Qm]
    have h1 := vd β1 ds
    have h2 : (2 * c0 + 1 : ℝ) ≤ n := by exact_mod_cast a92
    have : (0 : ℝ) < (Wf β1).card := by nlinarith
    exact_mod_cast this
  have e43 := ey β1 ds yu
  obtain ⟨T1, n8⟩ : (Sf β1).Nonempty := Qm.1 (by omega)
  have b44 : T1.card = t - 2 := imgB_mem_card σ (λ A hA ↦ blk_mem_card hA) T1 (pn β1 ds n8)
  let I : Fin M → Finset (Fin n) := λ β ↦ univ.filter (λ c ↦ ∀ T ∈ Sf β, c ∈ T)
  set Z := Good.filter (λ β ↦ (Wf β).Nonempty ∧ 2 ≤ (I β1 ∩ I β).card) with hZ
  have hZc : Z.card ≤ Zb := by
    have g9 : ∀ β ∈ Z, ∃ T ∈ Sf β, True := by
      intro β hβ
      rw [mem_filter] at hβ
      have hg : ¬ bad σ β := (mem_filter.1 hβ.1).2
      have := ey β hg hβ.2.1
      obtain ⟨T, hT⟩ := Qm.1 (by omega : 0 < (Sf β).card)
      exact ⟨T, hT, trivial⟩
    choose! Tf pm _ using g9
    rw [hZb]
    refine QP ?_ (card_meet_two T1 (t - 2) b44)
    apply card_le_card_of_injOn Tf
    · intro β hβ
      have fk := hβ
      rw [mem_coe, mem_filter] at fk
      have hg : ¬ bad σ β := (mem_filter.1 fk.1).2
      have hTX := pn β hg (pm β hβ)
      rw [mem_coe, mem_filter, mem_powersetCard]
      refine ⟨⟨subset_univ _, imgB_mem_card σ (λ A hA ↦ blk_mem_card hA) _ hTX⟩, ?_⟩
      refine QP fk.2.2 (Qb ?_)
      intro c hc
      rw [mem_inter] at hc ⊢
      exact ⟨(mem_filter.1 hc.1).2 T1 n8, (mem_filter.1 hc.2).2 _ (pm β hβ)⟩
    · intro β hβ β' fk a4
      by_contra a0
      have hd := imgB_disjoint σ (blk_disjoint (hkq := hkq) (hk := o5) (hq := hq) a0)
      have hg : ¬ bad σ β := (mem_filter.1 (mem_filter.1 hβ).1).2
      have hg' : ¬ bad σ β' := (mem_filter.1 (mem_filter.1 fk).1).2
      have a1 := pn β hg (pm β hβ)
      have a2 := pn β' hg' (pm β' fk)
      rw [a4] at a1
      exact Qe.1 hd a1 a2
  obtain ⟨β2, hβ2G, hβ2Z⟩ : ∃ β2 ∈ Good, β2 ∉ Z := by
    by_contra ba
    push Not at ba
    have : Good ⊆ Z := λ β hβ ↦ ba β hβ
    have := Qb this
    omega
  have rm : ¬ bad σ β2 := (mem_filter.1 hβ2G).2
  
  refine ⟨if h : (I β1 ∩ I β2).Nonempty then h.choose else h0, Wf β1 ∩ Wf β2, ?_, ?_⟩
  · have h1 := vd β1 ds
    have h2 := vd β2 rm
    have hu : (Wf β1 ∪ Wf β2).card ≤ n := by
      have := Zr (Wf β1 ∪ Wf β2); rwa [Fintype.card_fin] at this
    have iw := Q7 (Wf β1) (Wf β2)
    have hR1 : ((Wf β1).card : ℝ) + (Wf β2).card ≤ n + (Wf β1 ∩ Wf β2).card := by
      exact_mod_cast (by omega : (Wf β1).card + (Wf β2).card ≤ n + (Wf β1 ∩ Wf β2).card)
    have hLg : 864 * (n : ℝ) / L ≤ γ * n / 2 := by
      rw [div_le_iff₀ s7]
      rw [div_le_iff₀ hγ] at hLγ
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have e : 432 * (n : ℝ) / L + 432 * n / L = 864 * n / L := by ring
    linarith
  · intro x hx y hy c5
    rw [mem_inter] at hx hy
    obtain ⟨c, hc⟩ := hL x y c5
    have da : c ∈ I β1 := mem_filter.2 ⟨mem_univ _, ui β1 ds x hx.1 y hy.1 c5 c hc⟩
    have am : c ∈ I β2 := mem_filter.2 ⟨mem_univ _, ui β2 rm x hx.2 y hy.2 c5 c hc⟩
    have a0 : (I β1 ∩ I β2).Nonempty := ⟨c, mem_inter.2 ⟨da, am⟩⟩
    have g6 : (I β1 ∩ I β2).card ≤ 1 := by
      by_contra h
      exact hβ2Z (mem_filter.2 ⟨hβ2G, ⟨x, hx.2⟩, by omega⟩)
    rw [QX a0]
    have := Z3.1 g6 c (mem_inter.2 ⟨da, am⟩) _ a0.choose_spec
    rw [← this]
    exact hc

end

section

/-
# Erdős 643: the star deficit bound

The proof follows Huang–Ma–Yang, arXiv:2609.37744, Section 3.2.
The auxiliary crude bound on induced hypergraphs uses a tripartite
specialization of the charge method in arXiv:2610.34038, Section 2,
together with rainbow coloring and coordinate-shift partitioning.

Credit: @justusklocke-cloud
-/

open Finset
open scoped BigOperators

namespace Erdos643CommonFiller

open scoped BigOperators

theorem forbidden_extensions {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (a5 : ¬ F.HasRepeatedDisjointUnion) {v : V} {S T U X : Finset V}
    (o4 : v ∉ S) (n6 : v ∉ T) (bg : v ∉ U) (hT : T.Nonempty)
    (s5 : Disjoint S T) (bw : Disjoint S U) (y7 : Disjoint T U)
    (hXS : Disjoint X S) (kd : Disjoint X T) (hXU : Disjoint X U)
    (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) :
    ¬ (insert v (X ∪ U) ∈ F ∧ insert v (X ∪ T) ∈ F) := by
  rintro ⟨hB,hD⟩
  have fp : v ∉ S ∪ T := by simp [o4, n6]
  have so : v ∉ S ∪ U := by simp [o4, bg]
  have au : Disjoint (S ∪ T) (insert v (X ∪ U)) := by
    simp [ZQ, fp, Finset.disjoint_union_left,
      Finset.disjoint_union_right, hXS.symm, bw, kd.symm, y7]
  have fd : Disjoint (S ∪ U) (insert v (X ∪ T)) := by
    simp [ZQ, so, Finset.disjoint_union_left,
      Finset.disjoint_union_right, hXS.symm, s5, hXU.symm, y7.symm]
  have a4 : (S ∪ T) ∪ insert v (X ∪ U) = (S ∪ U) ∪ insert v (X ∪ T) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  obtain ⟨x, hx⟩ := hT
  have g5 : x ∉ S := λ h ↦ Qe.mp s5 h hx
  have hxX : x ∉ X := λ h ↦ Qe.mp kd h hx
  have o3 : x ∉ U := Qe.mp y7 hx
  have ct : x ≠ v := λ h ↦ n6 (h ▸ hx)
  have gh : S ∪ T ≠ S ∪ U := by
    intro h
    have hj : x ∈ S ∪ U := h ▸ Qr S hx
    exact (Zf.mp hj).elim g5 o3
  have hBD : insert v (X ∪ U) ≠ insert v (X ∪ T) := by
    intro h
    have hj : x ∈ insert v (X ∪ U) := h.symm ▸
      QE (Qr X hx)
    simp [ct, hxX, o3] at hj
  have off_ne_center {A B : Finset V} (hv : v ∉ A) : A ≠ insert v B := by
    intro h
    exact hv (h.symm ▸ Qn v B)
  exact a5 ⟨_, hA, _, hB, _, hC, _, hD, au, fd, a4,
    off_ne_center fp, off_ne_center so, gh, off_ne_center fp,
    (off_ne_center so).symm, hBD⟩

/-- The two sets of missing extensions cover every admissible filler. -/
theorem filler_count_le_missing {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (a5 : ¬ F.HasRepeatedDisjointUnion) {v : V} {S T U Y : Finset V} (k : ℕ)
    (o4 : v ∉ S) (n6 : v ∉ T) (bg : v ∉ U) (hT : T.Nonempty)
    (s5 : Disjoint S T) (bw : Disjoint S U) (y7 : Disjoint T U)
    (uz : Disjoint Y S) (dc : Disjoint Y T) (pg : Disjoint Y U)
    (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) :
    let P := Y.powersetCard k
    P.card ≤ (P.filter (λ X ↦ insert v (X ∪ T) ∉ F)).card +
      (P.filter (λ X ↦ insert v (X ∪ U) ∉ F)).card := by
  dsimp only
  let P := Y.powersetCard k
  let missT := P.filter (λ X ↦ insert v (X ∪ T) ∉ F)
  let missU := P.filter (λ X ↦ insert v (X ∪ U) ∉ F)
  have d5 : P ⊆ missT ∪ missU := by
    intro X hX
    have aq := (Finset.mem_powersetCard.mp hX).1
    have o9 := forbidden_extensions a5 o4 n6 bg hT s5 bw y7
      (uz.mono_left aq) (dc.mono_left aq) (pg.mono_left aq) hA hC
    by_cases kd : insert v (X ∪ T) ∈ F
    · exact Qr _ (Qa.mpr ⟨hX, λ h ↦ o9 ⟨h, kd⟩⟩)
    · exact Qt _ (Qa.mpr ⟨hX, kd⟩)
  exact (Qb d5).trans (Q1 missT missU)

/-- Count incidences between exceptional small sets and missing star links. -/
theorem exceptional_card_bound {V : Type*} [DecidableEq V] {M Q : Finset (Finset V)}
    {r i b : ℕ} (hM : ∀ A ∈ M, A.card = r) (hQ : ∀ T ∈ Q, T.card = i)
    (o9 : ∀ T ∈ Q, b ≤ 2 * (M.filter (λ A ↦ T ⊆ A)).card) :
    Q.card * b ≤ 2 * M.card * r.choose i := by
  have o8 : (∑ T ∈ Q, (M.filter (λ A ↦ T ⊆ A)).card) =
      ∑ A ∈ M, (Q.filter (λ T ↦ T ⊆ A)).card := by
    simp_rw [Qz]
    exact QI
  have i4     (A : Finset V) (hA : A ∈ M) :
      (Q.filter (λ T ↦ T ⊆ A)).card ≤ r.choose i := by
    calc
      (Q.filter (λ T ↦ T ⊆ A)).card ≤ (A.powersetCard i).card := by
        apply Qb
        intro T hT
        obtain ⟨vn, kg⟩ := Qa.mp hT
        exact Finset.mem_powersetCard.mpr ⟨kg, hQ T vn⟩
      _ = r.choose i := by rw [Finset.card_powersetCard, hM A hA]
  calc
    Q.card * b = ∑ _ ∈ Q, b := by simp
    _ ≤ ∑ T ∈ Q, 2 * (M.filter (λ A ↦ T ⊆ A)).card := Qf o9
    _ = 2 * ∑ A ∈ M, (Q.filter (λ T ↦ T ⊆ A)).card := by rw [← Finset.mul_sum, o8]
    _ ≤ 2 * ∑ _ ∈ M, r.choose i := Qd 2 (Qf i4)
    _ = 2 * M.card * r.choose i := by simp [Nat.mul_assoc]

end Erdos643CommonFiller

namespace Erdos643MissingLinkMap

/-- Adjoining the fixed remainder `T` injects missing fillers into missing star
links containing `T`. -/
theorem missing_fillers_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) {Y T : Finset α} {v : α} {k i r : ℕ}
    (dc : Disjoint Y T) (oi : v ∉ Y) (n6 : v ∉ T)
    (hT : T.card = i) (hki : k + i = r - 1) :
    let P := Y.powersetCard k
    let M := ((Finset.univ.erase v).powersetCard (r - 1)).filter λ A ↦ insert v A ∉ F
    (P.filter λ X ↦ insert v (X ∪ T) ∉ F).card ≤ (M.filter λ A ↦ T ⊆ A).card := by
  apply Finset.card_le_card_of_injOn (λ X ↦ X ∪ T)
  · intro X hX
    obtain ⟨hXP, o9⟩ := Qa.mp hX
    obtain ⟨aq, va⟩ := Finset.mem_powersetCard.mp hXP
    have oj : v ∉ X := λ h ↦ oi (aq h)
    have e5 : v ∉ X ∪ T := by simp [oj, n6]
    have a7 : X ∪ T ⊆ Finset.univ.erase v := by
      intro x hx
      refine Qs.mpr ⟨?_, Q5 _⟩
      rintro rfl
      exact e5 hx
    have a6 : (X ∪ T).card = r - 1 := by
      rw [Q2 (Zg aq dc), va, hT, hki]
    exact Qa.mpr
      ⟨Qa.mpr                ⟨Finset.mem_powersetCard.mpr ⟨a7, a6⟩, o9⟩,
        Finset.subset_union_right⟩
  · intro X hX Z hZ a4
    have aq := (Finset.mem_powersetCard.mp (Qa.mp hX).1).1
    have hZY := (Finset.mem_powersetCard.mp (Qa.mp hZ).1).1
    have hx : Disjoint X T := Zg aq dc
    have hz : Disjoint Z T := Zg hZY dc
    exact Finset.disjoint_injOn_union_left T hx.symm hz.symm a4

end Erdos643MissingLinkMap

namespace Erdos643CommonFiller

/-- When two off-star edges have disjoint remainders, at least one remainder
has many missing star completions. -/
theorem disjoint_remainders_force_exceptional
    {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (Finset V)} {v : V}
    {S T U : Finset V} {t i : ℕ} (hi : 1 ≤ i) (s0 : i ≤ t - 1)
    (hS : S.card = t - i) (hT : T.card = i) (hU : U.card = i)
    (o4 : v ∉ S) (n6 : v ∉ T) (bg : v ∉ U)
    (s5 : Disjoint S T) (bw : Disjoint S U) (y7 : Disjoint T U)
    (a5 : ¬ F.HasRepeatedDisjointUnion) (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) :
    let M := ((Finset.univ.erase v).powersetCard (t - 1)).filter (λ E ↦ insert v E ∉ F)
    let B := (Fintype.card V - 2 * t).choose (t - 1 - i)
    B ≤ 2 * (M.filter (λ E ↦ T ⊆ E)).card ∨
    B ≤ 2 * (M.filter (λ E ↦ U ⊆ E)).card := by
  let M := ((Finset.univ.erase v).powersetCard (t - 1)).filter (λ E ↦ insert v E ∉ F)
  let k := t - 1 - i
  let B := (Fintype.card V - 2 * t).choose k
  let D := insert v ((S ∪ T) ∪ U)
  let Y := Finset.univ \ D
  have hD : D.card ≤ 2 * t := by
    have h1 := ZX v ((S ∪ T) ∪ U)
    have h2 := Q1 (S ∪ T) U
    have h3 := Q1 S T
    change (insert v ((S ∪ T) ∪ U)).card ≤ 2 * t
    omega
  have hY : Fintype.card V - 2 * t ≤ Y.card := by
    dsimp [Y]
    rw [Qq (QD _), ZJ]
    exact Xy hD _
  have cj : B ≤ (Y.powersetCard k).card := by
    rw [Finset.card_powersetCard]
    exact Zi k hY
  have yt : Disjoint Y ((S ∪ T) ∪ U) := by
    apply Qe.mpr
    intro x hx hy
    exact (Qx.mp hx).2 (QE hy)
  obtain ⟨b39, pg⟩ := QH.mp yt
  obtain ⟨uz, dc⟩ := QH.mp b39
  have oi : v ∉ Y := by
    intro hv
    exact (Qx.mp hv).2 (Qn v _)
  have nq : T.Nonempty := Qm.mp (by omega)
  have ax := cj.trans (filler_count_le_missing a5 k o4 n6 bg nq s5 bw y7
    uz dc pg hA hC)
  have tq := Erdos643MissingLinkMap.missing_fillers_card_le (r := t) (k := k) F dc oi n6 hT (by dsimp [k]; omega)
  have tp := Erdos643MissingLinkMap.missing_fillers_card_le (r := t) (k := k) F pg oi bg hU (by dsimp [k]; omega)
  have k6 := ax.trans (ZW tq tp)
  change B ≤ (M.filter (λ E ↦ T ⊆ E)).card + (M.filter (λ E ↦ U ⊆ E)).card at k6
  change B ≤ 2 * (M.filter (λ E ↦ T ⊆ E)).card ∨ B ≤ 2 * (M.filter (λ E ↦ U ⊆ E)).card
  omega

end Erdos643CommonFiller

namespace Erdos643ExceptionalBounds

theorem incidence_to_exceptional_bound_sharp {n t i m q : ℕ} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (hi : i ≤ t - 1)
    (i8 : q * (n - 2 * t).choose (t - 1 - i) ≤ 2 * m * (t - 1).choose i) :
    q * n ^ (t - 1 - i) ≤ t ^ (2 * t) * m := by
  let r := t - 1
  let k := r - i
  let b := (n - 2 * t).choose k
  change q * b ≤ 2 * m * r.choose i at i8
  change q * n ^ k ≤ t ^ (2 * t) * m
  have hk : k ≤ r := QO _ _
  have hr : r ≤ t := QO _ _
  have f8 : n ≤ 2 * ((n - 2 * t) + 1 - k) := by omega
  have b18 : ((n - 2 * t) + 1 - k) ^ k ≤ k.factorial * b := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial _ _
  have qm : n ^ k ≤ 2 ^ k * (k.factorial * b) := by
    calc
      n ^ k ≤ (2 * ((n - 2 * t) + 1 - k)) ^ k := Q4 f8 k
      _ = 2 ^ k * ((n - 2 * t) + 1 - k) ^ k := by rw [mul_pow]
      _ ≤ 2 ^ k * (k.factorial * b) := Qd _ b18
  have j3 : 0 < t := by omega
  have dx : 2 * 2 ^ k ≤ t ^ t := by
    calc
      2 * 2 ^ k = 2 ^ (k + 1) := by rw [ZG]
      _ ≤ t ^ (k + 1) := Q4 (by omega) _
      _ ≤ t ^ t := Q8 j3 (by dsimp [r] at hk; omega)
  have ym : k.factorial ≤ t ^ k :=
    (Nat.factorial_le_pow k).trans (Q4 (hk.trans hr) _)
  have cj : r.choose i ≤ t ^ i :=
    (Za r i).trans (Q4 hr _)
  have te : k.factorial * r.choose i ≤ t ^ t := by
    have k6 : k + i = r := Zn hi
    calc
      k.factorial * r.choose i ≤ t ^ k * t ^ i := QK ym cj
      _ = t ^ r := by rw [← Z4, k6]
      _ ≤ t ^ t := Q8 j3 hr
  have uj : (2 * 2 ^ k) * (k.factorial * r.choose i) ≤ t ^ (2 * t) := by
    calc
      _ ≤ t ^ t * t ^ t := QK dx te
      _ = _ := by rw [← Z4, show t + t = 2 * t by omega]
  calc
    q * n ^ k ≤ q * (2 ^ k * (k.factorial * b)) := Qd q qm
    _ = (2 ^ k * k.factorial) * (q * b) := by ring
    _ ≤ (2 ^ k * k.factorial) * (2 * m * r.choose i) := Qd _ i8
    _ = ((2 * 2 ^ k) * (k.factorial * r.choose i)) * m := by ring
    _ ≤ t ^ (2 * t) * m := Qc m uj

theorem incidence_to_exceptional_bound {n t i m q : ℕ} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (hi : i ≤ t - 1)
    (i8 : q * (n - 2 * t).choose (t - 1 - i) ≤ 2 * m * (t - 1).choose i) :
    q * n ^ (t - 1 - i) ≤ (4 * t ^ (2 * t)) * m :=
  (incidence_to_exceptional_bound_sharp ht hn hi i8).trans
    (Qc m (Nat.le_mul_of_pos_left _ (by decide)))

end Erdos643ExceptionalBounds

namespace Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All links of the prescribed size away from the star center. -/
def starLinks (v : V) (r : ℕ) : Finset (Finset V) :=
  (Finset.univ.erase v).powersetCard r

/-- Links whose corresponding edge at the center is absent. -/
def missingLinks (F : Finset (Finset V)) (v : V) (t : ℕ) : Finset (Finset V) :=
  (starLinks v (t - 1)).filter λ E ↦ insert v E ∉ F

/-- Remainders with at least half as many missing completions as the guaranteed filler count. -/
def exceptional (F : Finset (Finset V)) (v : V) (t i : ℕ) : Finset (Finset V) :=
  (starLinks v i).filter λ T ↦
    (Fintype.card V - 2 * t).choose (t - 1 - i) ≤
      2 * ((missingLinks F v t).filter λ E ↦ T ⊆ E).card

theorem missing_uniform (F : Finset (Finset V)) (v : V) (t : ℕ) :
    (missingLinks F v t).IsUniform (t - 1) := by
  intro E hE
  exact (Finset.mem_powersetCard.mp (Qa.mp hE).1).2

theorem exceptional_uniform (F : Finset (Finset V)) (v : V) (t i : ℕ) :
    (exceptional F v t i).IsUniform i := by
  intro E hE
  exact (Finset.mem_powersetCard.mp (Qa.mp hE).1).2

theorem missing_card {F : Finset (Finset V)} {t : ℕ} (v : V) (hF : F.IsUniform t) :
    (missingLinks F v t).card =
      (Fintype.card V - 1).choose (t - 1) - (F.filter (λ E ↦ v ∈ E)).card := by
  let L := starLinks v (t - 1)
  have tt : L.card = (Fintype.card V - 1).choose (t - 1) := by
    simp [L, starLinks, Qj (Q5 v)]
  have ml       : (L.filter (λ E ↦ insert v E ∈ F)).card =
      (F.filter (λ E ↦ v ∈ E)).card := by
    apply Finset.card_nbij' (insert v) (λ E ↦ E.erase v)
    · intro E hE
      exact Qa.mpr ⟨(Qa.mp hE).2, Qn _ _⟩
    · intro E hE
      obtain ⟨ar, hv⟩ := Qa.mp hE
      refine Qa.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, by simpa [Qv hv] using ar⟩
      · intro x hx
        exact Qs.mpr ⟨(Qs.mp hx).1, Q5 _⟩
      · rw [Qj hv, hF E ar]
    · intro E hE
      have hs := (Finset.mem_powersetCard.mp (Qa.mp hE).1).1
      apply Zd
      intro hv
      exact (Qs.mp (hs hv)).1 rfl
    · intro E hE
      exact Qv (Qa.mp hE).2
  have i2 := Qy (s := L) (λ E ↦ insert v E ∈ F)
  rw [ml, tt] at i2
  change (L.filter (λ E ↦ insert v E ∉ F)).card = _
  omega

theorem exceptional_full_eq_missing (F : Finset (Finset V)) (v : V) (t : ℕ) :
    exceptional F v t (t - 1) = missingLinks F v t := by
  ext T
  constructor
  · intro hT
    obtain ⟨f8,d4⟩ := Qa.mp hT
    have j6 : 0 < ((missingLinks F v t).filter (λ E ↦ T ⊆ E)).card := by
      have br : (Fintype.card V - 2 * t).choose (t - 1 - (t - 1)) = 1 := by simp
      rw [br] at d4
      omega
    obtain ⟨E,hE⟩ := Qm.mp j6
    obtain ⟨dg,bv⟩ := Qa.mp hE
    have a4 : T = E := Ql bv (by
      rw [missing_uniform F v t E dg, (Finset.mem_powersetCard.mp f8).2])
    exact a4 ▸ dg
  · intro hT
    have htL := (Qa.mp hT).1
    have j6 : 0 < ((missingLinks F v t).filter (λ E ↦ T ⊆ E)).card :=
      Qm.mpr ⟨T,Qa.mpr ⟨hT,Finset.Subset.refl _⟩⟩
    refine Qa.mpr ⟨htL, ?_⟩
    simp only [Nat.sub_self, Nat.choose_zero_right]
    omega

end Erdos643StarLinks

namespace Erdos643DeficitStructure

open Finset Erdos643StarLinks Erdos643CommonFiller

variable {V : Type*} [Fintype V] [DecidableEq V]

def exceptionalVertices (F : Finset (Finset V)) (v : V) (t : ℕ) : Finset V :=
  (Finset.univ.erase v).filter (λ u ↦ {u} ∈ exceptional F v t 1)

theorem exceptional_vertices_card (F : Finset (Finset V)) (v : V) (t : ℕ) :
    (exceptionalVertices F v t).card = (exceptional F v t 1).card := by
  apply Finset.card_nbij (λ u : V ↦ ({u} : Finset V))
  · intro u hu
    exact (Qa.mp hu).2
  · intro u _ w _ a4
    change ({u} : Finset V) = {w} at a4
    have hu : u ∈ ({w} : Finset V) := a4 ▸ Finset.mem_singleton_self u
    exact Xw.mp hu
  · intro T hT
    obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp (exceptional_uniform F v t 1 T hT)
    have qj := (Finset.mem_powersetCard.mp (Qa.mp hT).1).1
    exact ⟨u, Qa.mpr ⟨qj (Finset.mem_singleton_self u), hT⟩, rfl⟩

theorem neighbor_count_outside_exceptional_le_one
    {F : Finset (Finset V)} {v : V} {t : ℕ} (ht : 2 ≤ t)
    (a5 : ¬ F.HasRepeatedDisjointUnion) {S : Finset V} (hS : S.card = t - 1) :
    let H := F.filter (λ E ↦ v ∉ E)
    let U := exceptionalVertices F v t
    ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1 := by
  let H := F.filter (λ E ↦ v ∉ E)
  let U := exceptionalVertices F v t
  change ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  by_contra c5
  obtain ⟨hx,o3⟩ := Qx.mp hx
  obtain ⟨hy,w7⟩ := Qx.mp hy
  obtain ⟨g5,se⟩ := (Qa.mp hx).2
  obtain ⟨v3,hyH⟩ := (Qa.mp hy).2
  obtain ⟨oh,sj⟩ := Qa.mp se
  obtain ⟨hyF,a65⟩ := Qa.mp hyH
  have o4 : v ∉ S := λ h ↦ sj (QE h)
  have ct : x ≠ v := λ h ↦ sj (h ▸ Qn _ _)
  have od : y ≠ v := λ h ↦ a65 (h ▸ Qn _ _)
  have a60 : S ∪ ({x} : Finset V) ∈ F := by simpa [Finset.union_comm] using oh
  have a57 : S ∪ ({y} : Finset V) ∈ F := by simpa [Finset.union_comm] using hyF
  have hQ := disjoint_remainders_force_exceptional (T := ({x} : Finset V))
    (U := ({y} : Finset V)) (i := 1) (by omega) (by omega) hS (by simp) (by simp)
    o4 (by simp [Ne.symm ct]) (by simp [Ne.symm od])
    (Finset.disjoint_singleton_right.mpr g5) (Finset.disjoint_singleton_right.mpr v3)
    (Finset.disjoint_singleton.mpr c5) a5 a60 a57
  have exceptional_of_count {u : V} (hu : u ≠ v)
      (d4     : (Fintype.card V - 2 * t).choose (t - 1 - 1) ≤
        2 * ((missingLinks F v t).filter (λ E ↦ ({u} : Finset V) ⊆ E)).card) :
      u ∈ U := by
    have d9 : u ∈ (Finset.univ : Finset V).erase v :=
      Qs.mpr ⟨hu, Q5 u⟩
    refine Qa.mpr ⟨d9, Qa.mpr ⟨?_, d4⟩⟩
    exact Finset.mem_powersetCard.mpr ⟨QW.mpr d9, by simp⟩
  exact hQ.elim (λ h ↦ o3 (exceptional_of_count ct h)) (λ h ↦ w7 (exceptional_of_count od h))

end Erdos643DeficitStructure

/- Passing from the numerical star deficit in Huang–Ma–Yang to the finite bound. -/

open Filter
open scoped Topology

namespace Erdos643DeficitBridge

theorem small_deficit_of_log_bound (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) * Real.log n →
      4 * c ^ 2 * m ≤ n ^ 2 := by
  have mw : Tendsto (λ x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [mul_one, one_mul, add_zero, pow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have ef := mw.comp tendsto_natCast_atTop_atTop
  have t8 : Tendsto
      (λ n : ℕ ↦ (4 * (c : ℝ) ^ 2) * (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ef.const_mul (4 * (c : ℝ) ^ 2)
  have i6 : ∀ᶠ n : ℕ in atTop,
      (4 * (c : ℝ) ^ 2) * (Real.log n / (n : ℝ)) < 1 :=
    t8.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [i6, eventually_gt_atTop (0 : ℕ)] with n hn hnp m hm
  have j6 : (0 : ℝ) < n := by exact_mod_cast hnp
  have hnr : (4 * (c : ℝ) ^ 2) * Real.log n ≤ n := by
    rw [← mul_div_assoc] at hn
    simpa only [one_mul] using (div_lt_iff₀ j6).mp hn |>.le
  have xr    : 4 * (c : ℝ) ^ 2 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc
      _ ≤ (4 * (c : ℝ) ^ 2) * ((n : ℝ) * Real.log n) :=
        Qg hm (by positivity)
      _ = (n : ℝ) * ((4 * (c : ℝ) ^ 2) * Real.log n) := by ring
      _ ≤ (n : ℝ) * n := Qg hnr j6.le
      _ = _ := by ring
  exact_mod_cast xr

end Erdos643DeficitBridge

namespace Erdos643SmallDensity

theorem small_density_bounds {r : ℕ} (hr : 4 ≤ r) {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {n q m : ℝ}, 0 < n → 0 ≤ q → 0 ≤ m →
        q * n ^ (r - 2) ≤ C * m → m ≤ δ * n ^ (r - 1) →
        q ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)) ∧ q ^ (r - 1) ≤ m / B := by
  let k := r - 2
  let A : ℝ := 50 * (r : ℝ) ^ (4 * r + 3)
  let δ : ℝ := min 1 (min (1 / (A * C)) (1 / (B * C ^ (k + 1))))
  have e24 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have gh : 0 < A * C := ZS hA hC
  have pz : 0 < B * C ^ (k + 1) := ZS hB (Xf hC _)
  have hδ : 0 < δ := by
    exact lt_min (by norm_num) (lt_min (one_div_pos.mpr gh) (one_div_pos.mpr pz))
  have xd : δ ≤ 1 := ZL _ _
  have hδA : δ ≤ 1 / (A * C) := (Zu _ _).trans (ZL _ _)
  have hδB : δ ≤ 1 / (B * C ^ (k + 1)) := (Zu _ _).trans (Zu _ _)
  refine ⟨δ, hδ, ?_⟩
  intro n q m hn hq hm hqm hmd
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hkr : k + 1 = r - 1 := by dsimp [k]; omega
  have ec : q ≤ C * δ * n := by
    apply (mul_le_mul_iff_left₀ (Xf hn k)).mp
    calc
      q * n ^ k ≤ C * m := hqm
      _ ≤ C * (δ * n ^ (r - 1)) := Qg hmd hC.le
      _ = (C * δ * n) * n ^ k := by rw [← hkr, pow_succ]; ring
  have ql      : q ^ (k + 1) ≤ ((C * δ) ^ k * C) * m := by
    calc
      q ^ (k + 1) = q * q ^ k := ZG _ _
      _ ≤ q * (C * δ * n) ^ k :=
        Qg (pow_le_pow_left₀ hq ec k) hq
      _ = (C * δ) ^ k * (q * n ^ k) := by rw [mul_pow]; ring
      _ ≤ (C * δ) ^ k * (C * m) :=
        Qg hqm (pow_nonneg (Zm hC.le hδ.le) _)
      _ = ((C * δ) ^ k * C) * m := by ring
  have eq           : ((C * δ) ^ k * C) * B ≤ 1 := by
    calc
      ((C * δ) ^ k * C) * B = δ ^ k * (B * C ^ (k + 1)) := by
        rw [mul_pow, pow_succ]
        ring
      _ ≤ δ * (B * C ^ (k + 1)) :=
        Qh (pow_le_of_le_one hδ.le xd hk) pz.le
      _ ≤ 1 := (le_div_iff₀ pz).mp hδB
  change q ≤ n / A ∧ q ^ (r - 1) ≤ m / B
  constructor
  · apply (le_div_iff₀ hA).mpr
    have dk := (le_div_iff₀ gh).mp hδA
    calc
      q * A ≤ (C * δ * n) * A := Qh ec hA.le
      _ = (δ * (A * C)) * n := by ring
      _ ≤ 1 * n := Qh dk hn.le
      _ = n := one_mul _
  · rw [← hkr]
    apply (le_div_iff₀ hB).mpr
    calc
      q ^ (k + 1) * B ≤ (((C * δ) ^ k * C) * m) * B :=
        Qh ql hB.le
      _ = (((C * δ) ^ k * C) * B) * m := by ring
      _ ≤ 1 * m := Qh eq hm
      _ = m := one_mul _

end Erdos643SmallDensity

namespace Erdos643DeficitApplication

open Filter
open Erdos643StarLinks Erdos643DeficitStructure
open Erdos643CommonFiller Erdos643ExceptionalBounds

/-- The specialization of Lemma 3.3 needed for the exact bound. -/
def StarDeficitEstimate (K : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
      ∀ (v : Fin n) (U : Finset (Fin n)), U ⊆ Finset.univ.erase v →
        let H := F.filter (λ E ↦ v ∉ E)
        let m := (n - 1).choose (t - 1) - (F.filter (λ E ↦ v ∈ E)).card
        m ≤ H.card →
        (U.card : ℝ) ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) →
        (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) / ((3 * t * (1 + 2 * K t) : ℕ) : ℝ) →
        (∀ S : Finset (Fin n), S.card = t - 1 →
          ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1) →
        (m : ℝ) ≤ (n : ℝ) * Real.log n

theorem H2_of_starDeficitEstimate {K : ℕ → ℕ} (z4 : StarDeficitEstimate K) :
    OMA.Exact.H2 := by
  intro t ht
  let c := 4 * t ^ (2 * t)
  have hc : 0 < c := by dsimp [c]; positivity
  have uo : 0 < (c : ℝ) := by exact_mod_cast hc
  have uw : (0 : ℝ) < ((3 * t * (1 + 2 * K t) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 3 * t * (1 + 2 * K t) by positivity)
  obtain ⟨δ, hδ, q4⟩ := Erdos643SmallDensity.small_density_bounds ht uo uw
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (6 * t), z4 t ht,
    Erdos643DeficitBridge.small_deficit_of_log_bound c] with n hn z4 b74
  intro F hF a5 ez v
  dsimp only
  intro pq
  let S := (n - 1).choose (t - 1)
  let H := F.filter (λ E ↦ v ∉ E)
  let M := missingLinks F v t
  let U := exceptionalVertices F v t
  let m := S - (F.filter (λ E ↦ v ∈ E)).card
  change (m : ℝ) ≤ δ * (S : ℝ) at pq
  change 4 * c ^ 2 * m ≤ n ^ 2
  have hMS : M.card = m := by simpa [M,m,S] using missing_card v hF
  have i2 : (F.filter (λ E ↦ v ∈ E)).card + H.card = F.card :=
    Qy (s := F) (λ E ↦ v ∈ E)
  have f7 : S + (n - 1) / t ≤ F.card := ez
  have jk : m ≤ H.card := by
    dsimp only [m]
    rw [Nat.sub_le_iff_le_add, Nat.add_comm, i2]
    exact (XA _ _).trans f7
  have b50 : S ≤ n ^ (t - 1) :=
    (Za (n - 1) (t - 1)).trans (Q4 (QO _ _) _)
  have vq : (S : ℝ) ≤ (n : ℝ) ^ (t - 1) := by exact_mod_cast b50
  have wb : (m : ℝ) ≤ δ * (n : ℝ) ^ (t - 1) :=
    pq.trans (Qg vq hδ.le)
  have i8 : (exceptional F v t 1).card * (n - 2 * t).choose (t - 1 - 1) ≤
      2 * M.card * (t - 1).choose 1 := by
    apply exceptional_card_bound (missing_uniform F v t) (exceptional_uniform F v t 1)
    intro T hT
    simpa only [Fintype.card_fin] using (Qa.mp hT).2
  rw [hMS] at i8
  have hq := incidence_to_exceptional_bound ht hn (show 1 ≤ t - 1 by omega) i8
  rw [← exceptional_vertices_card F v t, show t - 1 - 1 = t - 2 by omega] at hq
  have qz : U.card * n ^ (t - 2) ≤ c * m := hq
  have fi : (U.card : ℝ) * (n : ℝ) ^ (t - 2) ≤ (c : ℝ) * (m : ℝ) := by
    exact_mod_cast qz
  have i5 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨vj,ra⟩ := q4 i5 (by positivity) (by positivity) fi wb
  have np : U ⊆ Finset.univ.erase v := Q6 _ _
  have b61 : (m : ℝ) ≤ (n : ℝ) * Real.log n :=
    z4        F hF a5    v U np       jk  vj     ra
      (λ S hS ↦ neighbor_count_outside_exceptional_le_one (by omega) a5 hS)
  exact b74 m b61

end Erdos643DeficitApplication

namespace Erdos643DeficitLinkDegree

open Finset Erdos643StarLinks Erdos643CommonFiller

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Remainders of size `i` that complete the fixed vertices to an off-star edge. -/
def offLinks (F : Finset (Finset V)) (v : V) (S : Finset V) (i : ℕ) :
    Finset (Finset V) :=
  (starLinks v i).filter λ T ↦ Disjoint S T ∧ S ∪ T ∈ F ∧ v ∉ S ∪ T

/-- The largest number of ways to extend a set of size `t - i`. -/
def peak (F : Finset (Finset V)) (v : V) (t i : ℕ) : ℕ :=
  (starLinks v (t - i)).sup λ S ↦ (offLinks F v S i).card

theorem mem_offLinks_iff {F : Finset (Finset V)} {v : V} {S T : Finset V} {i : ℕ} :
    T ∈ offLinks F v S i ↔
      T.card = i ∧ Disjoint S T ∧ S ∪ T ∈ F ∧ v ∉ S ∪ T := by
  simp only [offLinks, starLinks, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, a6⟩, h⟩
    exact ⟨a6, h⟩
  · rintro ⟨a6, hd, he, hv⟩
    have a7 : T ⊆ Finset.univ.erase v := by
      intro x hx
      refine Qs.mpr ⟨?_, Q5 _⟩
      rintro rfl
      exact hv (Qr _ hx)
    exact ⟨⟨a7, a6⟩, hd, he, hv⟩

theorem card_offLinks_le_peak {F : Finset (Finset V)} {v : V} {S : Finset V} {t i : ℕ}
    (hS : S.card = t - i) (hv : v ∉ S) :
    (offLinks F v S i).card ≤ peak F v t i := by
  unfold peak
  apply Finset.le_sup (f := λ T ↦ (offLinks F v T i).card)
  exact Finset.mem_powersetCard.mpr ⟨λ x hx ↦ Qs.mpr
    ⟨λ a4 ↦ hv (a4 ▸ hx), Q5 _⟩, hS⟩

theorem good_remainders_intersect {F : Finset (Finset V)} {v : V} {S T W : Finset V}
    {t i : ℕ} (hi : 1 ≤ i) (s0 : i ≤ t - 1) (hS : S.card = t - i)
    (a5 : ¬ F.HasRepeatedDisjointUnion)
    (hT : T ∈ offLinks F v S i \ exceptional F v t i)
    (hW : W ∈ offLinks F v S i \ exceptional F v t i) :
    ¬ Disjoint T W := by
  intro ga
  obtain ⟨pl, vl⟩ := Qx.mp hT
  obtain ⟨ph, vb⟩ := Qx.mp hW
  obtain ⟨v9, s5, bv, sn⟩ := mem_offLinks_iff.mp pl
  obtain ⟨hWc, vs, hWE, a66⟩ := mem_offLinks_iff.mp ph
  have o4 : v ∉ S := λ hv ↦ sn (Qt _ hv)
  have n6 : v ∉ T := λ hv ↦ sn (Qr _ hv)
  have ok : v ∉ W := λ hv ↦ a66 (Qr _ hv)
  rcases disjoint_remainders_force_exceptional hi s0 hS v9 hWc o4 n6 ok
    s5 vs ga a5 bv hWE with n4 | n4
  · exact vl (Qa.mpr ⟨(Qa.mp pl).1, n4⟩)
  · exact vb (Qa.mpr ⟨(Qa.mp ph).1, n4⟩)

/-- Fixing one vertex of a remainder injects into a link of one lower order. -/
theorem card_remainders_containing_le_peak {F : Finset (Finset V)} {v x : V}
    {S : Finset V} {t i : ℕ}
    (hi : 1 ≤ i) (s0 : i ≤ t) (hS : S.card = t - i) :
    ((offLinks F v S i).filter (λ T ↦ x ∈ T)).card ≤ peak F v t (i - 1) := by
  let K := (offLinks F v S i).filter (λ T ↦ x ∈ T)
  change K.card ≤ _
  by_cases hk : K.Nonempty
  · obtain ⟨T₀, v8⟩ := hk
    obtain ⟨b42, fm⟩ := Qa.mp v8
    obtain ⟨_, hd₀, _, hv₀⟩ := mem_offLinks_iff.mp b42
    have g5 : x ∉ S := λ h ↦ Qe.mp hd₀ h fm
    have hv : v ∉ insert x S := by
      intro hv
      refine hv₀ ?_
      rcases ZC.mp hv with a4 | hvs
      · exact Qr _ (a4.symm ▸ fm)
      · exact Qt _ hvs
    have a6 : (insert x S).card = t - (i - 1) := by
      rw [Finset.card_insert_of_notMem g5, hS]
      omega
    refine (Finset.card_le_card_of_injOn (λ T ↦ T.erase x) ?_ ?_).trans
      (card_offLinks_le_peak (F := F) (v := v) a6 hv)
    · intro T hTk
      obtain ⟨hT, hx⟩ := Qa.mp hTk
      obtain ⟨hc, hd, he, hvE⟩ := mem_offLinks_iff.mp hT
      have hE : insert x S ∪ T.erase x = S ∪ T := by
        rw [X0, ← Xz, Qv hx]
      exact mem_offLinks_iff.mpr ⟨by rw [Qj hx, hc],
        ZV.mpr                          ⟨Finset.notMem_erase x T,
          ZF (Zq _ _) hd⟩,
        hE.symm ▸ he, hE.symm ▸ hvE⟩
    · intro T hT W hW a4
      have w8 := (Qa.mp hT).2
      have bf := (Qa.mp hW).2
      change T.erase x = W.erase x at a4
      rw [← Qv w8, ← Qv bf, a4]
  · simp [Qi.mp hk]

/-- A nonexceptional link can be covered by the vertices in any of its remainders. -/
theorem card_good_remainders_le {F : Finset (Finset V)} {v : V} {S : Finset V}
    {t i : ℕ} (hi : 1 ≤ i) (s0 : i ≤ t - 1) (hS : S.card = t - i)
    (a5 : ¬ F.HasRepeatedDisjointUnion) :
    (offLinks F v S i \ exceptional F v t i).card ≤ i * peak F v t (i - 1) := by
  let K := offLinks F v S i
  let G := K \ exceptional F v t i
  change G.card ≤ _
  by_cases hg : G.Nonempty
  · obtain ⟨T₀, v8⟩ := hg
    let M (x : V) := K.filter (λ T ↦ x ∈ T)
    have hs : G ⊆ T₀.biUnion M := by
      intro T hT
      obtain ⟨x, fm, hx⟩ := Zt.mp
        (good_remainders_intersect hi s0 hS a5 v8 hT)
      exact Finset.mem_biUnion.mpr ⟨x, fm,
        Qa.mpr ⟨(Qx.mp hT).1, hx⟩⟩
    have v9 := (mem_offLinks_iff.mp (Qx.mp v8).1).1
    calc
      G.card ≤ (T₀.biUnion M).card := Qb hs
      _ ≤ ∑ x ∈ T₀, (M x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ T₀, peak F v t (i - 1) :=
        Qf (λ _ _ ↦ card_remainders_containing_le_peak hi (by omega) hS)
      _ = _ := by rw [Z2 (λ _ _ ↦ rfl), v9]
  · simp [Qi.mp hg]

theorem peak_zero_le_one (F : Finset (Finset V)) (v : V) (t : ℕ) :
    peak F v t 0 ≤ 1 := by
  apply Finset.sup_le
  intro S _
  have a7 : offLinks F v S 0 ⊆ {∅} := by
    intro T hT
    simpa using Finset.card_eq_zero.mp (mem_offLinks_iff.mp hT).1
  simpa using Qb a7

theorem peak_succ_bound {F : Finset (Finset V)} {v : V} {t i : ℕ}
    (hi : 1 ≤ i) (s0 : i ≤ t - 1) (a5 : ¬ F.HasRepeatedDisjointUnion) :
    peak F v t i ≤ (exceptional F v t i).card + i * peak F v t (i - 1) := by
  apply Finset.sup_le
  intro S hS
  have aa := card_good_remainders_le (v := v) hi s0 (Finset.mem_powersetCard.mp hS).2 a5
  have a6 := Finset.card_le_card_sdiff_add_card (s := offLinks F v S i)
    (t := exceptional F v t i)
  omega

end Erdos643DeficitLinkDegree

namespace Erdos643DeficitLinkDegree

open Finset Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree recurrence with the baseline power removed before scaling. -/
theorem peak_bound_scaled {F : Finset (Finset V)} {v : V} {t n c m : ℕ}
    (htn : t ≤ n) (a5 : ¬ F.HasRepeatedDisjointUnion)
    (hQ : ∀ j, 1 ≤ j → j ≤ t - 1 →
      (exceptional F v t j).card * n ^ (t - 1 - j) ≤ c * m)
    {i : ℕ} (hi : i ≤ t - 1) :
    peak F v t i * n ^ (t - 1 - i) ≤ i * c * m + t ^ i * n ^ (t - 1 - i) := by
  let A (j : ℕ) := peak F v t j - t ^ j
  have ea (j : ℕ) : peak F v t j ≤ A j + t ^ j := by
    dsimp [A]
    omega
  have t8      (j : ℕ) (hj : j ≤ t - 1) : A j * n ^ (t - 1 - j) ≤ j * c * m := by
    induction j with
    | zero =>
      have oc := peak_zero_le_one F v t
      have hz : A 0 = 0 := by
        simp [A, Nat.sub_eq_zero_of_le oc]
      simp [hz]
    | succ j ih =>
      have hj' : j ≤ t - 1 := by omega
      have ot := ih hj'
      have xl := peak_succ_bound (v := v) (show 1 ≤ j + 1 by omega) hj a5
      simp only [QZ] at xl
      have htj : j + 1 ≤ t := by omega
      have hc : (j + 1) * t ^ j ≤ t ^ (j + 1) := by
        rw [ZG]
        exact Qc _ htj
      have hAj : A (j + 1) ≤ (exceptional F v t (j + 1)).card + (j + 1) * A j := by
        dsimp only [A]
        apply Nat.sub_le_iff_le_add.mpr
        have bm := Qd (j + 1) (ea j)
        rw [Nat.mul_add] at bm
        dsimp only [A] at bm
        omega
      let k := t - 1 - (j + 1)
      have hk : t - 1 - j = k + 1 := by dsimp [k]; omega
      rw [hk, ZG] at ot
      change A (j + 1) * n ^ k ≤ (j + 1) * c * m
      calc
        _ ≤ ((exceptional F v t (j + 1)).card + (j + 1) * A j) * n ^ k :=
          Qc _ hAj
        _ = (exceptional F v t (j + 1)).card * n ^ k + (j + 1) * (A j * n ^ k) := by ring
        _ ≤ c * m + n * (A j * n ^ k) :=
          ZW             (hQ (j + 1) (by omega) hj)
            (Qc _ (htj.trans htn))
        _ = c * m + A j * (n * n ^ k) := by ring
        _ ≤ c * m + j * c * m := QV ot _
        _ = _ := by ring
  calc
    _ ≤ (A i + t ^ i) * n ^ (t - 1 - i) := Qc _ (ea i)
    _ = A i * n ^ (t - 1 - i) + t ^ i * n ^ (t - 1 - i) := by ring
    _ ≤ _ := Xv (t8 i hi) _

end Erdos643DeficitLinkDegree

namespace Erdos643Rectangle

theorem not_all_four_of_disjoint {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (a5 : ¬ F.HasRepeatedDisjointUnion) {S₁ S₂ T U : Finset V}
    (hS : Disjoint S₁ S₂) (hR : Disjoint T U) (dp : S₁ ≠ S₂) (po : T ≠ U)
    (ev : Disjoint S₁ (T ∪ U)) (eu : Disjoint S₂ (T ∪ U))
    (hA : S₁ ∪ T ∈ F) (hB : S₂ ∪ U ∈ F) (hC : S₁ ∪ U ∈ F) :
    S₂ ∪ T ∉ F := by
  intro hD
  have p7 : T ⊆ T ∪ U := Finset.subset_union_left
  have p6 : U ⊆ T ∪ U := Finset.subset_union_right
  have proj₁ {S R : Finset V} (kh : Disjoint S (T ∪ U)) (ii : R ⊆ T ∪ U) :
      (S ∪ R) \ (T ∪ U) = S := by
    ext x
    simp only [Qx, Finset.mem_union]
    constructor
    · rintro ⟨hx, hn⟩
      exact hx.elim id (λ hr ↦ (hn (Zf.mp (ii hr))).elim)
    · intro hx
      exact ⟨Or.inl hx, λ hr ↦ Qe.mp kh hx (Zf.mpr hr)⟩
  have proj₂ {S R : Finset V} (kh : Disjoint S (T ∪ U)) (ii : R ⊆ T ∪ U) :
      (S ∪ R) ∩ (T ∪ U) = R := by
    ext x
    simp only [XC, Finset.mem_union]
    constructor
    · rintro ⟨hx, hr⟩
      exact hx.elim (λ hs ↦ (Qe.mp kh hs (Zf.mpr hr)).elim) id
    · intro hx
      exact ⟨Or.inr hx, Zf.mp (ii hx)⟩
  have left_ne {S₁' S₂' R₁ R₂ : Finset V}
      (h₁ : Disjoint S₁' (T ∪ U)) (h₂ : Disjoint S₂' (T ∪ U))
      (vv : R₁ ⊆ T ∪ U) (vu : R₂ ⊆ T ∪ U) (a0 : S₁' ≠ S₂') :
      S₁' ∪ R₁ ≠ S₂' ∪ R₂ := by
    intro a4
    exact a0 ((proj₁ h₁ vv).symm.trans ((congrArg (λ E ↦ E \ (T ∪ U)) a4).trans (proj₁ h₂ vu)))
  have right_ne {S₁' S₂' R₁ R₂ : Finset V}
      (h₁ : Disjoint S₁' (T ∪ U)) (h₂ : Disjoint S₂' (T ∪ U))
      (vv : R₁ ⊆ T ∪ U) (vu : R₂ ⊆ T ∪ U) (a0 : R₁ ≠ R₂) :
      S₁' ∪ R₁ ≠ S₂' ∪ R₂ := by
    intro a4
    exact a0 ((proj₂ h₁ vv).symm.trans ((congrArg (λ E ↦ E ∩ (T ∪ U)) a4).trans (proj₂ h₂ vu)))
  obtain ⟨b48,b47⟩ := QH.mp ev
  obtain ⟨b46,b45⟩ := QH.mp eu
  have au : Disjoint (S₁ ∪ T) (S₂ ∪ U) := by
    simp [Finset.disjoint_union_left, Finset.disjoint_union_right, hS, b47, b46.symm, hR]
  have fd : Disjoint (S₁ ∪ U) (S₂ ∪ T) := by
    simp [Finset.disjoint_union_left, Finset.disjoint_union_right, hS, b48, b45.symm, hR.symm]
  have vg : (S₁ ∪ T) ∪ (S₂ ∪ U) = (S₁ ∪ U) ∪ (S₂ ∪ T) := by
    ext x
    simp only [Finset.mem_union]
    tauto
  exact a5 ⟨_, hA, _, hB, _, hC, _, hD, au, fd, vg,
    left_ne ev eu p7 p6 dp,
    left_ne ev eu p6 p7 dp,
    right_ne ev ev p7 p6 po,
    left_ne ev eu p7 p7 dp,
    left_ne eu ev p6 p6 dp.symm,
    right_ne eu eu p6 p7 po.symm⟩

end Erdos643Rectangle

namespace Erdos643

theorem card_le_three_or_common_vertex
    {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (f0 : ∀ E ∈ H, E.card = 2)
    (i7 : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).Nonempty) :
    H.card ≤ 3 ∨ ∃ x, ∀ E ∈ H, x ∈ E := by
  classical
  by_cases b3 : H.card ≤ 3
  · exact Or.inl b3
  by_cases p4 : ∃ x, ∀ E ∈ H, x ∈ E
  · exact Or.inr p4
  have z6 {E F : Finset α} (hE : E ∈ H) (hF : F ∈ H) (a0 : E ≠ F) :
      ∃ x, x ∈ E ∧ x ∈ F := by
    obtain ⟨x, hx⟩ := i7 E hE F hF a0
    exact ⟨x, XC.mp hx⟩
  have d3 {E : Finset α} (hE : E ∈ H) {x y : α} (hx : x ∈ E) (hy : y ∈ E)
      (a0 : x ≠ y) : E = {x, y} := by
    apply (Ql ?_ ?_).symm
    · exact Finset.insert_subset hx (QW.mpr hy)
    · rw [f0 E hE, QM a0]
  have fu {E : Finset α} (hE : E ∈ H) {x : α} (hx : x ∈ E) :
      ∃ a, a ≠ x ∧ E = {x, a} := by
    obtain ⟨a, b, a8, rfl⟩ := Finset.card_eq_two.mp (f0 E hE)
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact ⟨b, a8.symm, rfl⟩
    · exact ⟨a, a8, Finset.pair_comm _ _⟩
  obtain ⟨E, hE, F, hF, ar⟩ := Zj.mp (show 1 < H.card by omega)
  obtain ⟨x, x3, oh⟩ := z6 hE hF ar
  obtain ⟨a, hax, py⟩ := fu hE x3
  obtain ⟨b, hbx, hFb⟩ := fu hF oh
  have a8 : a ≠ b := by
    intro a4
    apply ar
    rw [py, hFb, a4]
  have p5 {K : Finset α} (hK : K ∈ H) (w9 : x ∉ K) : K = {a, b} := by
    have hKE : K ≠ E := λ a4 ↦ w9 (a4.symm ▸ x3)
    have kt : K ≠ F := λ a4 ↦ w9 (a4.symm ▸ oh)
    obtain ⟨u, huK, huE⟩ := z6 hK hE hKE
    obtain ⟨v, hvK, hvF⟩ := z6 hK hF kt
    have om : u = a := (show u = x ∨ u = a by simpa [py] using huE).resolve_left
      (λ a4 ↦ w9 (a4 ▸ huK))
    have sl : v = b := (show v = x ∨ v = b by simpa [hFb] using hvF).resolve_left
      (λ a4 ↦ w9 (a4 ▸ hvK))
    exact d3 hK (om ▸ huK) (sl ▸ hvK) a8
  have ax : ∃ G ∈ H, x ∉ G := by
    by_contra hm
    exact p4 ⟨x, λ K hK ↦ not_not.mp (λ w9 ↦ hm ⟨K, hK, w9⟩)⟩
  obtain ⟨G, hG, q8⟩ := ax
  have b65 := p5 hG q8
  have iz : H ⊆ ({{x, a}, {x, b}, {a, b}} : Finset (Finset α)) := by
    intro K hK
    by_cases w9 : x ∈ K
    · have hKG : K ≠ G := λ a4 ↦ q8 (a4 ▸ w9)
      obtain ⟨w, hwK, hwG⟩ := z6 hK hG hKG
      rcases (show w = a ∨ w = b by simpa [b65] using hwG) with rfl | rfl
      · simp [d3 hK w9 hwK hax.symm]
      · simp [d3 hK w9 hwK hbx.symm]
    · simp [p5 hK w9]
  exact Or.inl ((Qb iz).trans Finset.card_le_three)

end Erdos643

namespace Erdos643PathCountUpper

open Finset Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem pair_form_of_mem {S : Finset V} {z : V} (a6 : S.card = 2)
    (hz : z ∈ S) : ∃ x : V, x ≠ z ∧ S = insert z {x} := by
  have fs : (S.erase z).card = 1 := by rw [Qj hz, a6]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp fs
  have gk : x ∈ S.erase z := hx.symm ▸ Finset.mem_singleton_self x
  exact ⟨x, (Qs.mp gk).1,
    (Qv hz).symm.trans (congrArg (insert z) hx)⟩

/-- A pair of disjoint remainders has at most three common two-sets, or those
two-sets share a vertex and the outside-neighbor estimate bounds their number. -/
theorem common_two_sets_bound {F : Finset (Finset V)} {v : V} {t : ℕ}
    {T W U : Finset V} (ht : 4 ≤ t) (hT : T.card = t - 2) (ga : Disjoint T W)
    (a5 : ¬ F.HasRepeatedDisjointUnion)
    (e9       : ∀ S : Finset V, S.card = t - 1 →
      ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ F.filter (λ E ↦ v ∉ E))) \ U).card ≤ 1) :
    let H := F.filter (λ E ↦ v ∉ E)
    ((starLinks v 2).filter (λ S ↦ Disjoint S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H)).card ≤
      U.card + 3 := by
  classical
  let H := F.filter (λ E ↦ v ∉ E)
  let C := (starLinks v 2).filter (λ S ↦ Disjoint S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H)
  have get {S : Finset V} (hS : S ∈ C) :
      S.card = 2 ∧ Disjoint S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H := by
    obtain ⟨gx,yp⟩ := Qa.mp hS
    exact ⟨(Finset.mem_powersetCard.mp gx).2, yp⟩
  have yw : T ≠ W := by
    intro a4
    obtain ⟨x,hx⟩ := Qm.mp (show 0 < T.card by omega)
    exact Qe.mp ga hx (a4 ▸ hx)
  have i7 (S₁ : Finset V) (h₁ : S₁ ∈ C) (S₂ : Finset V) (h₂ : S₂ ∈ C) (a0 : S₁ ≠ S₂) :
      (S₁ ∩ S₂).Nonempty := by
    by_contra r0
    have hd := QA.mpr
      (Qi.mp r0)
    obtain ⟨_,hs₁,h₁T,h₁W⟩ := get h₁
    obtain ⟨_,hs₂,h₂T,h₂W⟩ := get h₂
    exact Erdos643Rectangle.not_all_four_of_disjoint a5 hd ga a0 yw hs₁ hs₂
      (Qa.mp h₁T).1 (Qa.mp h₂W).1
      (Qa.mp h₁W).1 (Qa.mp h₂T).1
  change C.card ≤ U.card + 3
  rcases Erdos643.card_le_three_or_common_vertex C (λ S hS ↦ (get hS).1) i7 with b3 | ⟨z,hz⟩
  · omega
  by_cases hC : C.Nonempty
  · obtain ⟨S₀,hS₀⟩ := hC
    have hzT : z ∉ T := λ h ↦ Qe.mp (get hS₀).2.1
      (hz S₀ hS₀) (Qt W h)
    let S := insert z T
    have hS : S.card = t - 1 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem hzT, hT]
      omega
    let N := Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)
    have hnU : (N \ U).card ≤ 1 := e9 S hS
    have a7 : N ⊆ U ∪ (N \ U) := by
      intro x hx
      by_cases h : x ∈ U
      · exact Qt _ h
      · exact Qr _ (Qx.mpr ⟨hx, h⟩)
    have hN : N.card ≤ U.card + 1 :=
      ((Qb a7).trans (Q1 _ _)).trans (QV hnU _)
    have other (p : {P : Finset V // P ∈ C}) : ∃ x, x ≠ z ∧ p.val = insert z {x} :=
      pair_form_of_mem (get p.property).1 (hz p.val p.property)
    let f (p : {P : Finset V // P ∈ C}) := Classical.choose (other p)
    have hf (p : {P : Finset V // P ∈ C}) : f p ≠ z ∧ p.val = insert z {f p} :=
      Classical.choose_spec (other p)
    have ku        : C.attach.card ≤ N.card := by
      apply Finset.card_le_card_of_injOn f
      · intro p _
        have hxP : f p ∈ p.val := by rw [(hf p).2]; simp
        have w8 : f p ∉ T := λ hx ↦
          Qe.mp (get p.property).2.1 hxP (Qt W hx)
        have g5 : f p ∉ S := by simp [S, (hf p).1, w8]
        have zj : insert (f p) S = p.val ∪ T := by
          rw [(hf p).2]
          ext y
          simp only [S, Finset.mem_insert, Finset.mem_union, Xw]
          tauto
        exact Qa.mpr ⟨Q5 _, g5, zj ▸ (get p.property).2.2.1⟩
      · intro p _ q _ a4
        apply Subtype.ext
        exact (hf p).2.trans ((congrArg (λ x ↦ insert z ({x} : Finset V)) a4).trans (hf q).2.symm)
    rw [X3] at ku
    omega
  · simp [Qi.mp hC]

end Erdos643PathCountUpper

namespace Erdos643PathCountUpper

open Finset Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered disjoint exceptional remainders, together with their common two-set. -/
def orderedPaths (F : Finset (Finset V)) (v : V) (t : ℕ) :
    Finset (Σ _ : Finset V × Finset V, Finset V) :=
  let Q := exceptional F v t (t - 2)
  let H := F.filter (λ E ↦ v ∉ E)
  ((Q ×ˢ Q).filter (λ p ↦ Disjoint p.1 p.2)).sigma λ p ↦
    (starLinks v 2).filter λ S ↦
      Disjoint S (p.1 ∪ p.2) ∧ S ∪ p.1 ∈ H ∧ S ∪ p.2 ∈ H

/-- Summing the common-neighborhood bound over all ordered pairs. -/
theorem ordered_paths_card_le {F : Finset (Finset V)} {v : V} {t : ℕ} {U : Finset V}
    (ht : 4 ≤ t) (a5 : ¬ F.HasRepeatedDisjointUnion)
    (e9       : ∀ S : Finset V, S.card = t - 1 →
      ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ F.filter (λ E ↦ v ∉ E))) \ U).card ≤ 1) :
    (orderedPaths F v t).card ≤ (exceptional F v t (t - 2)).card ^ 2 * (U.card + 3) := by
  classical
  unfold orderedPaths
  dsimp only
  rw [Zh]
  let Q := exceptional F v t (t - 2)
  let pairs := (Q ×ˢ Q).filter (λ p ↦ Disjoint p.1 p.2)
  have d4 : pairs.card ≤ Q.card ^ 2 := by
    simpa [pairs, pow_two] using Xs (s := Q ×ˢ Q) (λ p ↦ Disjoint p.1 p.2)
  have i4     (p : Finset V × Finset V) (hp : p ∈ pairs) :
      ((starLinks v 2).filter (λ S ↦
         Disjoint S (p.1 ∪ p.2) ∧ (S ∪ p.1) ∈ F.filter (λ E ↦ v ∉ E) ∧
           (S ∪ p.2) ∈ F.filter (λ E ↦ v ∉ E))).card ≤ U.card + 3 := by
    obtain ⟨tg, s3⟩ := Qa.mp hp
    exact common_two_sets_bound ht (exceptional_uniform F v t (t - 2) p.1
      (Zo.mp tg).1) s3 a5 e9
  calc
    _ ≤ ∑ _p ∈ pairs, (U.card + 3) := Qf i4
    _ = pairs.card * (U.card + 3) := Z2 (λ _ _ ↦ rfl)
    _ ≤ _ := Qc _ d4

end Erdos643PathCountUpper

/- Disjoint ordered pairs of exceptional remainders in a fixed link. -/

namespace Erdos643DeficitPairs

open Finset Erdos643StarLinks Erdos643DeficitLinkDegree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exceptional remainders in the off-star link of a fixed set. -/
def exceptionalLink (F : Finset (Finset V)) (v : V) (t : ℕ) (S : Finset V) (i : ℕ) :
    Finset (Finset V) :=
  (offLinks F v S i).filter λ T ↦ T ∈ exceptional F v t i

/-- Ordered pairs of disjoint exceptional remainders in the link. -/
def pairedRemainders (F : Finset (Finset V)) (v : V) (t : ℕ) (S : Finset V) (i : ℕ) :
    Finset (Finset V × Finset V) :=
  let K := exceptionalLink F v t S i
  (K ×ˢ K).filter λ p ↦ Disjoint p.1 p.2

/-- Count all ordered pairs, then charge every intersecting pair to a shared
vertex in its first remainder. -/
theorem paired_remainders_card_lower {F : Finset (Finset V)} {v : V} {t i : ℕ}
    {S : Finset V} (hi : 1 ≤ i) (s0 : i ≤ t) (hS : S.card = t - i) :
    let K := exceptionalLink F v t S i
    (K.card : ℝ) ^ 2 - (t : ℝ) * (peak F v t (i - 1) : ℝ) * (K.card : ℝ) ≤
      ((pairedRemainders F v t S i).card : ℝ) := by
  let K := exceptionalLink F v t S i
  let Δ := peak F v t (i - 1)
  let overlaps (T : Finset V) := K.filter λ W ↦ ¬ Disjoint T W
  have hK : K ⊆ offLinks F v S i := Q6 _ _
  have jf        (T : Finset V) (hT : T ∈ K) : (overlaps T).card ≤ i * Δ := by
    let C (x : V) := K.filter λ W ↦ x ∈ W
    have d5 : overlaps T ⊆ T.biUnion C := by
      intro W hW
      obtain ⟨hWK, b58⟩ := Qa.mp hW
      obtain ⟨x, w8, bf⟩ := Zt.mp b58
      exact Finset.mem_biUnion.mpr ⟨x, w8, Qa.mpr ⟨hWK, bf⟩⟩
    have hC (x : V) : (C x).card ≤ Δ :=
      (Qb                  (ZU                          (λ   W ↦  x ∈ W) hK)).trans
        (card_remainders_containing_le_peak hi s0 hS)
    have v9 := (mem_offLinks_iff.mp (hK hT)).1
    calc
      (overlaps T).card ≤ (T.biUnion C).card := Qb d5
      _ ≤ T.card * Δ := Finset.card_biUnion_le_card_mul T C Δ (λ x _ ↦ hC x)
      _ = i * Δ := by rw [v9]
  let bad := (K ×ˢ K).filter λ p ↦ ¬ Disjoint p.1 p.2
  let B (T : Finset V) := (overlaps T).image λ W ↦ (T, W)
  have ka : bad ⊆ K.biUnion B := by
    rintro ⟨T, W⟩ h
    obtain ⟨ga, j9⟩ := Qa.mp h
    obtain ⟨hT, hW⟩ := Zo.mp ga
    exact Finset.mem_biUnion.mpr ⟨T, hT,
      Qp.mpr ⟨W, Qa.mpr ⟨hW, j9⟩, rfl⟩⟩
  have n4   : bad.card ≤ t * Δ * K.card := by
    calc
      bad.card ≤ (K.biUnion B).card := Qb ka
      _ ≤ K.card * (i * Δ) := Finset.card_biUnion_le_card_mul K B (i * Δ)
        (λ T hT ↦ Q3.trans (jf T hT))
      _ ≤ K.card * (t * Δ) := Qd _ (Qc _ s0)
      _ = _ := Nat.mul_comm _ _
  have i2 := Qy (s := K ×ˢ K)
    (λ p ↦ Disjoint p.1 p.2)
  change (pairedRemainders F v t S i).card + bad.card = (K ×ˢ K).card at i2
  rw [QF] at i2
  have ef : K.card ^ 2 ≤ (pairedRemainders F v t S i).card + t * Δ * K.card := by
    rw [pow_two, ← i2]
    exact QV n4 _
  apply (sub_le_iff_le_add).mpr
  exact_mod_cast ef

end Erdos643DeficitPairs

namespace Erdos643DeficitLocalLower

open Finset Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitPairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At a vertex, retain links whose matching star edge is present. -/
def goodLinks (F : Finset (Finset V)) (v : V) (t : ℕ) (u : V) :
    Finset (Finset V) :=
  offLinks F v {u} (t - 1) \ exceptional F v t (t - 1)

/-- A bucket of good links that all contain another given vertex. -/
def goodBucket (F : Finset (Finset V)) (v : V) (t : ℕ) (u x : V) :
    Finset (Finset V) :=
  (goodLinks F v t u).filter (λ T ↦ x ∈ T)

theorem bucket_cover {F : Finset (Finset V)} {v u : V} {t : ℕ} {T₀ : Finset V}
    (ht : 4 ≤ t) (a5 : ¬ F.HasRepeatedDisjointUnion) (v8 : T₀ ∈ goodLinks F v t u) :
    (goodLinks F v t u).card ≤ ∑ x ∈ T₀, (goodBucket F v t u x).card := by
  have a7 : goodLinks F v t u ⊆ T₀.biUnion (goodBucket F v t u) := by
    intro T hT
    have i7 := good_remainders_intersect (show 1 ≤ t - 1 by omega) (X4 (t - 1))
      (show ({u} : Finset V).card = t - (t - 1) by simp; omega) a5 v8 hT
    obtain ⟨x, fm, hx⟩ := Zt.mp i7
    exact Finset.mem_biUnion.mpr ⟨x, fm, Qa.mpr ⟨hT, hx⟩⟩
  exact (Qb a7).trans Finset.card_biUnion_le

theorem good_bucket_le_link {F : Finset (Finset V)} {v u x : V} {t : ℕ} (ht : 4 ≤ t) :
    (goodBucket F v t u x).card ≤ (offLinks F v (insert x {u}) (t - 2)).card := by
  apply Finset.card_le_card_of_injOn (λ T ↦ T.erase x)
  · intro T hT
    obtain ⟨hG, hx⟩ := Qa.mp hT
    obtain ⟨hc, hd, he, hv⟩ := mem_offLinks_iff.mp (Qx.mp hG).1
    have hE : insert x ({u} : Finset V) ∪ T.erase x = {u} ∪ T := by
      rw [X0, ← Xz, Qv hx]
    refine mem_offLinks_iff.mpr ⟨?_, ?_, hE.symm ▸ he, hE.symm ▸ hv⟩
    · rw [Qj hx, hc]
      omega
    · exact ZV.mpr ⟨Finset.notMem_erase x T,
        ZF (Zq _ _) hd⟩
  · intro T hT W hW a4
    change T.erase x = W.erase x at a4
    have w8 := (Qa.mp hT).2
    have bf := (Qa.mp hW).2
    rw [← Qv w8, ← Qv bf, a4]

theorem good_bucket_le_exceptional_plus_peak {F : Finset (Finset V)} {v u x : V} {t : ℕ}
    (ht : 4 ≤ t) (hxu : x ≠ u) (a5 : ¬ F.HasRepeatedDisjointUnion) :
    (goodBucket F v t u x).card ≤
      (exceptionalLink F v t (insert x {u}) (t - 2)).card +
        t * peak F v t (t - 3) := by
  let S : Finset V := insert x {u}
  let L := offLinks F v S (t - 2)
  let Q := exceptional F v t (t - 2)
  have hS : S.card = t - (t - 2) := by
    have hc : S.card = 2 := by simp [S, hxu]
    omega
  have cb := card_good_remainders_le (v := v) (show 1 ≤ t - 2 by omega)
    (show t - 2 ≤ t - 1 by omega) hS a5
  have hN : t - 2 - 1 = t - 3 := by omega
  rw [hN] at cb
  have d57 : (L.filter (λ T ↦ T ∈ Q)).card + (L \ Q).card = L.card := by
    rw [show L \ Q = L.filter (λ T ↦ T ∉ Q) by ext T; simp]
    exact Qy (s := L) _
  change (L \ Q).card ≤ (t - 2) * peak F v t (t - 3) at cb
  have d92 := cb.trans (Qc (peak F v t (t - 3)) (QO t 2))
  have hG := good_bucket_le_link (F := F) (v := v) (u := u) (x := x) ht
  change (goodBucket F v t u x).card ≤ L.card at hG
  change (goodBucket F v t u x).card ≤ (L.filter (λ T ↦ T ∈ Q)).card +
    t * peak F v t (t - 3)
  omega

theorem bucket_pairs_le_paths {F : Finset (Finset V)} {v u : V} {t : ℕ}
    {T₀ : Finset V} (v8 : T₀ ∈ goodLinks F v t u) :
    (∑ x ∈ T₀, (pairedRemainders F v t (insert x {u}) (t - 2)).card) ≤
      ((orderedPaths F v t).filter (λ p ↦ u ∈ p.2)).card := by
  let L (x : V) := pairedRemainders F v t (insert x {u}) (t - 2)
  let Q := exceptional F v t (t - 2)
  let f (a : Σ _ : V, Finset V × Finset V) :
      Σ _ : Finset V × Finset V, Finset V := ⟨a.2, insert a.1 {u}⟩
  have a0 : ∀ x ∈ T₀, x ≠ u := by
    intro x hx a4
    obtain ⟨_, hd, _, _⟩ := mem_offLinks_iff.mp (Qx.mp v8).1
    exact Qe.mp hd (by simp) (a4 ▸ hx)
  change (∑ x ∈ T₀, (L x).card) ≤ _
  rw [← Zh]
  apply Finset.card_le_card_of_injOn f
  · rintro ⟨x, T, W⟩ ha
    obtain ⟨hx, hp⟩ := QL.mp ha
    change (T,W) ∈ ((exceptionalLink F v t (insert x {u}) (t - 2)) ×ˢ
      (exceptionalLink F v t (insert x {u}) (t - 2))).filter (λ p ↦ Disjoint p.1 p.2) at hp
    obtain ⟨ti, hd⟩ := Qa.mp hp
    obtain ⟨hT, hW⟩ := Zo.mp ti
    obtain ⟨hTL, vn⟩ := Qa.mp hT
    obtain ⟨hWL, hWQ⟩ := Qa.mp hW
    obtain ⟨_, s5, heT, n6⟩ := mem_offLinks_iff.mp hTL
    obtain ⟨_, vs, heW, ok⟩ := mem_offLinks_iff.mp hWL
    let S : Finset V := insert x {u}
    have yx : S ⊆ Finset.univ.erase v := by
      intro y hy
      refine Qs.mpr ⟨?_, Q5 _⟩
      rintro rfl
      exact n6 (Qt _ hy)
    have o6 : S.card = 2 := by simp [S, a0 x hx]
    have hSp : S ∈ starLinks v 2 := Finset.mem_powersetCard.mpr ⟨yx, o6⟩
    apply Qa.mpr
    refine ⟨?_, by simp [f]⟩
    change (⟨(T, W), S⟩ : Σ _ : Finset V × Finset V, Finset V) ∈ orderedPaths F v t
    apply QL.mpr
    exact ⟨Qa.mpr ⟨Zo.mpr ⟨vn, hWQ⟩, hd⟩,
      Qa.mpr                ⟨hSp, QH.mpr                          ⟨s5, vs⟩,
        Qa.mpr ⟨heT, n6⟩, Qa.mpr ⟨heW, ok⟩⟩⟩
  · rintro ⟨x,p⟩ hx ⟨y,q⟩ hy a4
    have b8 : p = q := congrArg Sigma.fst a4
    have hm : (insert x {u} : Finset V) = insert y {u} := congrArg
      (λ a : Σ _ : Finset V × Finset V, Finset V ↦ a.2) a4
    have gk : x ∈ (insert y {u} : Finset V) := hm ▸ Qn x {u}
    have c5 : x = y := by
      rcases ZC.mp gk with h | h
      · exact h
      · exact False.elim (a0 x (QL.mp hx).1 (Xw.mp h))
    subst y
    subst q
    rfl

end Erdos643DeficitLocalLower

/- The ordered-pair lower bound from Claim 3.7 of Huang–Ma–Yang. -/

namespace Erdos643DeficitClaim37Algebra

open scoped BigOperators

/-- Removing at most `b` possible remainders and at most `b` partners per
remaining remainder costs at most `3 * b * g` ordered pairs. -/
theorem ordered_pairs_lower {g k a b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (z8 : g ≤ k + b) (x5 : k ^ 2 - b * k ≤ a) :
    g ^ 2 - 3 * b * g ≤ a := by
  by_cases b3 : g ≤ 2 * b
  · have a89 := Zm hg (show 0 ≤ 3 * b - g by linarith)
    nlinarith only [a89, ha]
  · have dm := Zm (show 0 ≤ k - (g - b) by linarith)
      (show 0 ≤ k + (g - b) - b by linarith)
    calc
      g ^ 2 - 3 * b * g ≤ (g - b) ^ 2 - b * (g - b) := by nlinarith [Xd b]
      _ ≤ k ^ 2 - b * k := by nlinarith only [dm]
      _ ≤ a := x5

/-- A covered mass squared, divided by an upper bound on the number of
buckets, is bounded by the sum of squared bucket sizes. -/
theorem covered_square_div_le_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (a6 : (s.card : ℝ) ≤ r)
    (d5 : d ≤ ∑ i ∈ s, g i) :
    d ^ 2 / r ≤ ∑ i ∈ s, (g i) ^ 2 := by
  have qt : (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (λ _ ↦ (1 : ℝ)) g
  apply (div_le_iff₀ hr).mpr
  calc
    d ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := pow_le_pow_left₀ hd d5 _
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := qt
    _ ≤ r * ∑ i ∈ s, (g i) ^ 2 :=
      Qh a6 (X6 λ _ _ ↦ Xd _)
    _ = (∑ i ∈ s, (g i) ^ 2) * r := QB _ _

/-- Combining the ordered-pair bound in each bucket with Cauchy–Schwarz. -/
theorem ordered_bucket_count_lower {ι : Type*} (s : Finset ι) (g k a : ι → ℝ)
    {r d b : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (a6 : (s.card : ℝ) ≤ r) (d5 : d ≤ ∑ i ∈ s, g i)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ d) (ha : ∀ i ∈ s, 0 ≤ a i)
    (z8 : ∀ i ∈ s, g i ≤ k i + b)
    (x5 : ∀ i ∈ s, (k i) ^ 2 - b * k i ≤ a i) :
    d ^ 2 / r - 3 * b * r * d ≤ ∑ i ∈ s, a i := by
  have k6 : (∑ i ∈ s, g i) ≤ r * d := by
    calc
      (∑ i ∈ s, g i) ≤ ∑ _i ∈ s, d := Qf λ i hi ↦ (hg i hi).2
      _ = (s.card : ℝ) * d := by simp
      _ ≤ r * d := Qh a6 hd
  have j4 : 3 * b * (∑ i ∈ s, g i) ≤ 3 * b * (r * d) :=
    Qg k6 (by positivity)
  calc
    d ^ 2 / r - 3 * b * r * d ≤ (∑ i ∈ s, (g i) ^ 2) - 3 * b * (∑ i ∈ s, g i) := by
      rw [mul_assoc (3 * b) r d]
      exact sub_le_sub (covered_square_div_le_sum_sq s g hr hd a6 d5) j4
    _ = ∑ i ∈ s, ((g i) ^ 2 - 3 * b * g i) := by rw [Xl, Finset.mul_sum]
    _ ≤ ∑ i ∈ s, a i := Qf λ i hi ↦
      ordered_pairs_lower (hg i hi).1 hb (ha i hi) (z8 i hi) (x5 i hi)

/-- Summing the local lower bounds and using the two vertices of each path
gives the global lower bound, once the degree error is small relative to the
covered mass. -/
theorem ordered_total_lower {ι : Type*} (s : Finset ι) (d a : ι → ℝ)
    {r n m Δ p : ℝ} (hr : 0 < r) (hn : 0 < n) (hm : 0 ≤ m)
    (a6 : (s.card : ℝ) ≤ n)
    (f3 : m / (3 * r) ≤ ∑ i ∈ s, d i)
    (b3 : 6 * r ^ 3 * n * Δ ≤ ∑ i ∈ s, d i)
    (x6 : ∀ i ∈ s, (d i) ^ 2 / r - 3 * r ^ 2 * Δ * d i ≤ a i)
    (u3 : ∑ i ∈ s, a i ≤ 2 * p) :
    m ^ 2 / (36 * r ^ 3 * n) ≤ p := by
  let D := ∑ i ∈ s, d i
  have hD : 0 ≤ D := (Z8 hm (by positivity)).trans f3
  have b0 := covered_square_div_le_sum_sq s d hn hD a6 (X4 D)
  have gt : D ^ 2 / (r * n) ≤ (∑ i ∈ s, (d i) ^ 2) / r := by
    rw [QB r n, ← div_div]
    exact QQ b0 hr.le
  have t8      : D ^ 2 / (r * n) - 3 * r ^ 2 * Δ * D ≤ 2 * p := by
    calc
      _ ≤ (∑ i ∈ s, (d i) ^ 2) / r - 3 * r ^ 2 * Δ * D :=
        sub_le_sub_right gt _
      _ = ∑ i ∈ s, ((d i) ^ 2 / r - 3 * r ^ 2 * Δ * d i) := by
        rw [Xl, Finset.sum_div, ← Finset.mul_sum]
      _ ≤ ∑ i ∈ s, a i := Qf x6
      _ ≤ 2 * p := u3
  have yh : 3 * r ^ 2 * Δ * D ≤ D ^ 2 / (2 * r * n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (6 * r ^ 3 * n * Δ) * D := by ring
      _ ≤ D * D := Qh b3 hD
      _ = D ^ 2 := (pow_two _).symm
  have mj : D ^ 2 / (4 * r * n) ≤ p := by
    have h1 : D ^ 2 / (r * n) = 2 * (D ^ 2 / (2 * r * n)) := by field_simp
    have h2 : D ^ 2 / (2 * r * n) = 2 * (D ^ 2 / (4 * r * n)) := by field_simp; norm_num
    linarith only [t8, yh, h1, h2]
  calc
    m ^ 2 / (36 * r ^ 3 * n) = (m / (3 * r)) ^ 2 / (4 * r * n) := by field_simp; ring
    _ ≤ D ^ 2 / (4 * r * n) := QQ
      (pow_le_pow_left₀ (Z8 hm (by positivity)) f3 _) (by positivity)
    _ ≤ p := mj

/-- A bound of the form `Δ ≤ C * m / n^2 + B` supplies the error estimate
in `ordered_total_lower` under explicit thresholds on `n` and `log n`. -/
theorem degree_error_small {r n m C B Δ D : ℝ} (hr : 0 < r) (hn : 0 < n)
    (hm : 0 ≤ m) (ai : 36 * r ^ 4 * C ≤ n) (tn : 36 * r ^ 4 * B ≤ Real.log n)
    (ay : n * Real.log n ≤ m) (hΔ : Δ ≤ C * m / n ^ 2 + B)
    (hD : m / (3 * r) ≤ D) :
    6 * r ^ 3 * n * Δ ≤ D := by
  have qo : 36 * r ^ 4 * C * (m / n) ≤ m := by
    calc
      _ ≤ n * (m / n) := Qh ai (Z8 hm hn.le)
      _ = m := by field_simp
  have jw : 36 * r ^ 4 * B * n ≤ m := by
    calc
      _ ≤ Real.log n * n := Qh tn hn.le
      _ = n * Real.log n := QB _ _
      _ ≤ m := ay
  calc
    6 * r ^ 3 * n * Δ ≤ 6 * r ^ 3 * n * (C * m / n ^ 2 + B) :=
      Qg hΔ (by positivity)
    _ = (36 * r ^ 4 * C * (m / n) + 36 * r ^ 4 * B * n) / (6 * r) := by
      field_simp
      ring
    _ ≤ (m + m) / (6 * r) := QQ
      (Ze qo jw) (by positivity)
    _ = m / (3 * r) := by field_simp; ring
    _ ≤ D := hD

open Filter

/-- The degree-error estimate is uniform in every deficit above `n log n`
for all sufficiently large natural orders. -/
theorem eventually_degree_error_small {r : ℝ} (hr : 0 < r) (C B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n ∧
      ∀ {m Δ D : ℝ}, 0 ≤ m → (n : ℝ) * Real.log n ≤ m →
        Δ ≤ C * m / (n : ℝ) ^ 2 + B → m / (3 * r) ≤ D →
        6 * r ^ 3 * (n : ℝ) * Δ ≤ D := by
  have u9 : Tendsto (λ n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ay := Real.tendsto_log_atTop.comp u9
  filter_upwards [u9.eventually_gt_atTop 0, u9.eventually_ge_atTop (36 * r ^ 4 * C),
    ay.eventually_ge_atTop (36 * r ^ 4 * B)] with n hn ai tn
  exact ⟨hn, λ hm f7 hΔ f3 ↦ degree_error_small hr hn hm ai tn f7 hΔ f3⟩

end Erdos643DeficitClaim37Algebra

/- The incidence mass bound in Claim 3.6 of Huang–Ma–Yang. -/

open Finset
open scoped BigOperators

namespace Erdos643DeficitClaim36

/-- If each link has at most one extension outside `U`, every such extension is determined
by its erased link. Edges with two or more outside vertices contribute twice, while edges
with a single outside vertex contribute a link in `U`. -/
theorem clean_edges_incidence_bound {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (U : Finset α) (r : ℕ)
    (f0 : ∀ E ∈ H, E.card = r)
    (p8       : ∀ (S : Finset α), S.card = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y) :
    let B := ∑ E ∈ H, (E.filter (λ x ↦ E.erase x ∉ M)).card
    let HI := H.filter (λ E ↦ E ⊆ U)
    2 * H.card ≤ 2 * B + M.card + U.card.choose (r - 1) + 2 * HI.card := by
  classical
  let clean := H.filter (λ E ↦ ∀ x ∈ E, E.erase x ∈ M)
  let dirty : Finset (Σ _ : Finset α, α) :=
    H.sigma (λ E ↦ E.filter (λ x ↦ E.erase x ∉ M))
  let outside : Finset (Σ _ : Finset α, α) := clean.sigma (λ E ↦ E \ U)
  let single := clean.filter (λ E ↦ (E \ U).card = 1)
  let inside := clean.filter (λ E ↦ E ⊆ U)
  have hH : H.card ≤ clean.card + dirty.card := by
    have d5     : H ⊆ clean ∪ dirty.image Sigma.fst := by
      intro E hE
      by_cases bs : ∀ x ∈ E, E.erase x ∈ M
      · exact Qt _ (Qa.mpr ⟨hE, bs⟩)
      · push Not at bs
        obtain ⟨x, hx, hm⟩ := bs
        have ju : (⟨E, x⟩ : Σ _ : Finset α, α) ∈ dirty :=
          QL.mpr ⟨hE, Qa.mpr ⟨hx, hm⟩⟩
        exact Qr _ (Qp.mpr ⟨_, ju, rfl⟩)
    exact (Qb d5).trans
      ((Q1 _ _).trans (QV Q3 _))
  have jr {E G : Finset α} {x y : α} (hE : E ∈ H) (hG : G ∈ H)
      (hx : x ∈ E \ U) (hy : y ∈ G \ U) (a4 : E.erase x = G.erase y) :
      x = y ∧ E = G := by
    obtain ⟨x3, o3⟩ := mem_sdiff.mp hx
    obtain ⟨ip, w7⟩ := mem_sdiff.mp hy
    have tx : insert x (E.erase x) = E := Qv x3
    have tw : insert y (E.erase x) = G := by rw [a4, Qv ip]
    have hny : y ∉ E.erase x := by rw [a4]; exact notMem_erase _ _
    have a6 : (E.erase x).card = r - 1 := by rw [Qj x3, f0 E hE]
    have c5 := p8 (E.erase x) a6 x y o3 w7 (notMem_erase _ _) hny
      (tx.symm ▸ hE) (tw.symm ▸ hG)
    exact ⟨c5, tx.symm.trans (c5 ▸ tw)⟩
  have ed : outside.card ≤ M.card := by
    apply card_le_card_of_injOn (λ p ↦ p.1.erase p.2)
    · intro p hp
      obtain ⟨hE, hx⟩ := QL.mp hp
      exact (Qa.mp hE).2 _ (mem_sdiff.mp hx).1
    · rintro ⟨E, x⟩ ha ⟨G, y⟩ hb a4
      obtain ⟨hE, hx⟩ := QL.mp ha
      obtain ⟨hG, hy⟩ := QL.mp hb
      obtain ⟨rfl, rfl⟩ := jr (Qa.mp hE).1 (Qa.mp hG).1 hx hy a4
      rfl
  have fs      : single.card ≤ U.card.choose (r - 1) := by
    rw [← card_powersetCard]
    have mi {E : Finset α} (hE : E ∈ single) :
        ∃ x ∈ E \ U, E.erase x = E ∩ U := by
      obtain ⟨x, hx⟩ := card_eq_one.mp (Qa.mp hE).2
      have sg : x ∈ E \ U := by simp [hx]
      refine ⟨x, sg, ?_⟩
      ext y
      simp only [Qs, mem_inter]
      constructor
      · rintro ⟨hyx, oe⟩
        refine ⟨oe, ?_⟩
        by_contra w7
        exact hyx (by simpa [hx] using (mem_sdiff.mpr ⟨oe, w7⟩ : y ∈ E \ U))
      · rintro ⟨oe, w7⟩
        exact ⟨λ a4 ↦ (mem_sdiff.mp sg).2 (a4 ▸ w7), oe⟩
    apply card_le_card_of_injOn (λ E ↦ E ∩ U)
    · intro E hE
      obtain ⟨x, hx, a4⟩ := mi hE
      exact mem_powersetCard.mpr ⟨inter_subset_right, by
        change (E ∩ U).card = r - 1
        rw [← a4, Qj (mem_sdiff.mp hx).1,
          f0 E (Qa.mp (Qa.mp hE).1).1]⟩
    · intro E hE G hG w5
      obtain ⟨x, hx, he⟩ := mi hE
      obtain ⟨y, hy, hg⟩ := mi hG
      exact (jr (Qa.mp (Qa.mp hE).1).1
        (Qa.mp (Qa.mp hG).1).1 hx hy (he.trans (w5.trans hg.symm))).2
  have b85 : inside.card ≤ (H.filter (λ E ↦ E ⊆ U)).card := by
    apply Qb
    intro E hE
    exact Qa.mpr ⟨(Qa.mp (Qa.mp hE).1).1, (Qa.mp hE).2⟩
  have bs     : 2 * clean.card ≤ outside.card + single.card + 2 * inside.card := by
    change _ ≤ (clean.sigma (λ E ↦ E \ U)).card + _ + _
    rw [Zh]
    have gr : single.card = ∑ E ∈ clean, if (E \ U).card = 1 then 1 else 0 := by
      exact Qz _ _
    have gy : inside.card = ∑ E ∈ clean, if E ⊆ U then 1 else 0 := by
      exact Qz _ _
    rw [gr, gy, Finset.mul_sum, ← Xn,
      ← Xn]
    calc
      2 * clean.card = ∑ _ ∈ clean, 2 := by simp [QB]
      _ ≤ _ := by
        apply Qf
        intro E _
        by_cases hs : E ⊆ U
        · simp [hs]
        have j6 : 0 < (E \ U).card := by
          apply Qm.mpr
          exact sdiff_nonempty.mpr hs
        by_cases h1 : (E \ U).card = 1
        · simp [h1]
        · have h2 : 2 ≤ (E \ U).card := by omega
          exact h2.trans (by simp [h1, hs])
  have ju : dirty.card = ∑ E ∈ H, (E.filter (λ x ↦ E.erase x ∉ M)).card :=
    Zh _ _
  dsimp only
  omega

/-- Claim 3.6 with an explicit allowable cost for the edges supported on `U`. -/
theorem claim36_of_induced_cost {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (U : Finset α) (r : ℕ) (hr : 3 ≤ r)
    (f0 : ∀ E ∈ H, E.card = r)
    (p8       : ∀ (S : Finset α), S.card = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y)
    (q4 : (2 * r - 1) * M.card ≤ 2 * r * H.card)
    (b3     : 3 * r * (U.card.choose (r - 1) + 2 * (H.filter (λ E ↦ E ⊆ U)).card) ≤
      M.card) :
    M.card ≤ 3 * r * ∑ E ∈ H, (E.filter (λ x ↦ E.erase x ∉ M)).card := by
  have hc := clean_edges_incidence_bound H M U r f0 p8
  dsimp only at hc
  have jv : 2 * r * M.card ≤ 2 * r * H.card + M.card := by
    rw [Nat.sub_mul, Nat.one_mul] at q4
    omega
  have d4 := Qd (3 * r) hc
  have ch := Qd 3 jv
  have hrm := Qc M.card hr
  nlinarith only [d4, ch, b3, hrm]

/-- The same bound with any uniform estimate of order `U.card ^ (r - 1)`
for the induced family. -/
theorem claim36_of_induced_power_bound {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (U : Finset α) (r C : ℕ) (hr : 3 ≤ r)
    (f0 : ∀ E ∈ H, E.card = r)
    (p8       : ∀ (S : Finset α), S.card = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y)
    (q4 : (2 * r - 1) * M.card ≤ 2 * r * H.card)
    (e8 : (H.filter (λ E ↦ E ⊆ U)).card ≤ C * U.card ^ (r - 1))
    (b3 : 3 * r * (1 + 2 * C) * U.card ^ (r - 1) ≤ M.card) :
    M.card ≤ 3 * r * ∑ E ∈ H, (E.filter (λ x ↦ E.erase x ∉ M)).card := by
  apply claim36_of_induced_cost H M U r hr f0 p8 q4
  have j4 : U.card.choose (r - 1) + 2 * (H.filter (λ E ↦ E ⊆ U)).card ≤
      (1 + 2 * C) * U.card ^ (r - 1) := by
    nlinarith only [e8, Za U.card (r - 1)]
  exact (Qd (3 * r) j4).trans (by simpa [Nat.mul_assoc] using b3)

/-- Count nonmissing one-vertex deletions either by the edge or by the deleted vertex. -/
theorem bad_link_mass_eq_vertex_sum {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (W : Finset α) (hW : ∀ E ∈ H, E ⊆ W) :
    (∑ E ∈ H, (E.filter (λ x ↦ E.erase x ∉ M)).card) =
    ∑ x ∈ W, (((H.filter (λ E ↦ x ∈ E)).image (λ E ↦ E.erase x)) \ M).card := by
  have ek (x : α) : ((H.filter (λ E ↦ x ∈ E)).image (λ E ↦ E.erase x)) \ M =
      (H.filter (λ E ↦ x ∈ E ∧ E.erase x ∉ M)).image (λ E ↦ E.erase x) := by
    ext S
    simp only [Qx, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨E, ⟨hE, hx⟩, rfl⟩, hM⟩
      exact ⟨E, ⟨hE, hx, hM⟩, rfl⟩
    · rintro ⟨E, ⟨hE, hx, hM⟩, rfl⟩
      exact ⟨⟨E, ⟨hE, hx⟩, rfl⟩, hM⟩
  have ia (x : α) :
      (((H.filter (λ E ↦ x ∈ E)).image (λ E ↦ E.erase x)) \ M).card =
      (H.filter (λ E ↦ x ∈ E ∧ E.erase x ∉ M)).card := by
    rw [ek]
    apply card_image_of_injOn
    intro E hE G hG a4
    have hE' := (Qa.mp hE).2.1
    have z0 := (Qa.mp hG).2.1
    change E.erase x = G.erase x at a4
    exact (Qv hE').symm.trans (by rw [a4, Qv z0])
  classical
  calc
    _ = ∑ E ∈ H, ∑ x ∈ W, if x ∈ E ∧ E.erase x ∉ M then 1 else 0 := by
      apply Qo rfl
      intro E hE
      rw [← Qz]
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨λ h ↦ ⟨hW E hE h.1, h⟩, And.right⟩
    _ = ∑ x ∈ W, ∑ E ∈ H, if x ∈ E ∧ E.erase x ∉ M then 1 else 0 := QI
    _ = _ := by
      apply Qo rfl
      intro x _
      rw [ia, Qz]

end Erdos643DeficitClaim36

/- Counting paths by the vertices of their two-element middle sets. -/

open scoped BigOperators

namespace Erdos643DeficitMiddleCounting

/-- Reindex the number of incidences between a finite family and its middle sets. -/
theorem sum_middle_incidence_card {V P : Type*} [DecidableEq V]
    (paths : Finset P) (middle : P → Finset V) (W : Finset V) (k : ℕ)
    (hW : ∀ p ∈ paths, middle p ⊆ W) (a6 : ∀ p ∈ paths, (middle p).card = k) :
    (∑ x ∈ W, (paths.filter (λ p ↦ x ∈ middle p)).card) = k * paths.card := by
  calc
    _ = ∑ x ∈ W, ∑ p ∈ paths, if x ∈ middle p then 1 else 0 := by
      simp only [Qz]
    _ = ∑ p ∈ paths, ∑ x ∈ W, if x ∈ middle p then 1 else 0 := QI
    _ = ∑ _p ∈ paths, k := by
      apply Qo rfl
      intro p hp
      rw [← Qz, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hW p hp), a6 p hp]
    _ = _ := by simp [Nat.mul_comm]

/-- A path with a two-element middle set contributes two to the sum over vertices. -/
theorem sum_middle_incidence_card_two {V P : Type*} [Fintype V] [DecidableEq V]
    (paths : Finset P) (middle : P → Finset V)
    (a6 : ∀ p ∈ paths, (middle p).card = 2) :
    (∑ x ∈ Finset.univ, (paths.filter (λ p ↦ x ∈ middle p)).card) = 2 * paths.card :=
  sum_middle_incidence_card paths middle Finset.univ 2 (λ _ _ ↦ QD _) a6

/-- The incidence identity in the real numbers, for the quadratic estimate. -/
theorem sum_middle_incidence_card_two_real {V P : Type*} [Fintype V] [DecidableEq V]
    (paths : Finset P) (middle : P → Finset V)
    (a6 : ∀ p ∈ paths, (middle p).card = 2) :
    (∑ x ∈ Finset.univ, ((paths.filter (λ p ↦ x ∈ middle p)).card : ℝ)) =
      2 * (paths.card : ℝ) := by
  exact_mod_cast sum_middle_incidence_card_two paths middle a6

end Erdos643DeficitMiddleCounting

/- The numerical conclusion of the star-deficit path count in Lemma 3.3. -/

namespace Erdos643DeficitFinalAlgebra

/-- The upper and lower counts in Lemma 3.3 contradict the assumed size of the
exceptional vertex set once the order of the hypergraph exceeds the indicated
threshold. -/
theorem incompatible_path_counts {r : ℕ} (hr : 0 < r) {n m u o : ℝ}
    (hn : 600 * (r : ℝ) ^ (4 * r + 3) < n) (hm : 0 < m)
    (hu : u ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)))
    (i9 : o ≤ (r : ℝ) ^ (4 * r) * (m ^ 2 / n ^ 2) * (u + 3))
    (q5 : m ^ 2 / (40 * (r : ℝ) ^ 3 * n) ≤ o) : False := by
  let R : ℝ := (r : ℝ) ^ (4 * r)
  let D : ℝ := (r : ℝ) ^ (4 * r + 3)
  let K : ℝ := m ^ 2 / (40 * (r : ℝ) ^ 3 * n ^ 2)
  have eb : (0 : ℝ) < r := by exact_mod_cast hr
  have hD : 0 < D := Xf eb _
  have hn' : 0 < n := (ZS (by norm_num) hD).trans hn
  have hK : 0 < K := by dsimp [K]; positivity
  have xv : D = R * (r : ℝ) ^ 3 := Z4 _ _ _
  have af    : K * n ≤ K * (40 * D * (u + 3)) := by
    calc
      K * n = m ^ 2 / (40 * (r : ℝ) ^ 3 * n) := by
        dsimp [K]
        field_simp
      _ ≤ o := q5
      _ ≤ R * (m ^ 2 / n ^ 2) * (u + 3) := i9
      _ = K * (40 * D * (u + 3)) := by
        rw [xv]
        dsimp [K]
        field_simp
  have d4 : n ≤ 40 * D * (u + 3) := (mul_le_mul_iff_right₀ hK).mp af
  have d9 : u * (50 * D) ≤ n := (le_div_iff₀ (ZS (by norm_num) hD)).mp hu
  have b3 : 40 * D * (u + 3) < n := by
    change 600 * D < n at hn
    nlinarith only [d9, hn]
  exact (Xg d4) b3

/-- Conditional on the two path counts, the star deficit is at most
`n * Real.log n`. -/
theorem deficit_le_n_log_n {r : ℕ} (hr : 0 < r) {n m u : ℝ}
    (hn : 600 * (r : ℝ) ^ (4 * r + 3) < n)
    (hu : u ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)))
    (rj      : n * Real.log n < m → ∃ o : ℝ,
      o ≤ (r : ℝ) ^ (4 * r) * (m ^ 2 / n ^ 2) * (u + 3) ∧
      m ^ 2 / (40 * (r : ℝ) ^ 3 * n) ≤ o) :
    m ≤ n * Real.log n := by
  by_contra! f7
  have eb : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have s9 : (1 : ℝ) ≤ (r : ℝ) ^ (4 * r + 3) := one_le_pow₀ eb
  have hn' : 1 ≤ n := by linarith
  have hm : 0 < m := (Zm (by linarith) (Real.log_nonneg hn')).trans_lt f7
  obtain ⟨o, i9, q5⟩ := rj f7
  exact incompatible_path_counts hr hn hm hu i9 q5

end Erdos643DeficitFinalAlgebra

namespace Erdos643DeficitPaths

open Finset Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitPairs Erdos643DeficitLocalLower Erdos643DeficitClaim37Algebra

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem local_path_count {F : Finset (Finset V)} {v u : V} {t : ℕ} (ht : 4 ≤ t)
    (a5 : ¬ F.HasRepeatedDisjointUnion) :
    let d : ℝ := (goodLinks F v t u).card
    let Δ : ℝ := peak F v t (t - 3)
    d ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * d ≤
      (((orderedPaths F v t).filter (λ p ↦ u ∈ p.2)).card : ℝ) := by
  classical
  let G := goodLinks F v t u
  let Δ : ℝ := peak F v t (t - 3)
  change (G.card : ℝ) ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * G.card ≤ _
  by_cases hG : G.Nonempty
  · obtain ⟨T₀,v8⟩ := hG
    have hTm := mem_offLinks_iff.mp (Qx.mp v8).1
    have hcx : ∀ x ∈ T₀, x ≠ u := by
      intro x hx a4
      exact Qe.mp hTm.2.1 (by simp) (a4 ▸ hx)
    have j3 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have vm : (T₀.card : ℝ) ≤ t := by
      exact_mod_cast (hTm.1.le.trans (QO t 1))
    let g (x : V) : ℝ := (goodBucket F v t u x).card
    let k (x : V) : ℝ := (exceptionalLink F v t (insert x {u}) (t - 2)).card
    let a (x : V) : ℝ := (pairedRemainders F v t (insert x {u}) (t - 2)).card
    have d5 : (G.card : ℝ) ≤ ∑ x ∈ T₀, g x := by
      dsimp only [G, g]
      exact_mod_cast (bucket_cover ht a5 v8)
    have hg : ∀ x ∈ T₀, 0 ≤ g x ∧ g x ≤ (G.card : ℝ) := by
      intro x _
      exact ⟨by dsimp [g]; positivity,
        by dsimp only [g, goodBucket, G]; exact_mod_cast (Xs (s := G) (λ T ↦ x ∈ T))⟩
    have z8 : ∀ x ∈ T₀, g x ≤ k x + (t : ℝ) * Δ := by
      intro x hx
      dsimp only [g, k, Δ]
      exact_mod_cast (good_bucket_le_exceptional_plus_peak (v := v) ht (hcx x hx) a5)
    have x5 : ∀ x ∈ T₀, (k x) ^ 2 - ((t : ℝ) * Δ) * k x ≤ a x := by
      intro x hx
      have k5 : (insert x ({u} : Finset V)).card = t - (t - 2) := by
        rw [Finset.card_insert_of_notMem (by simp [hcx x hx]), Finset.card_singleton]
        omega
      simpa only [show t - 2 - 1 = t - 3 by omega] using paired_remainders_card_lower
        (F := F) (v := v) (show 1 ≤ t - 2 by omega) (QO t 2) k5
    have ce := ordered_bucket_count_lower T₀ g k a j3 (by positivity)
      (show 0 ≤ (t : ℝ) * Δ by dsimp [Δ]; positivity) vm d5 hg
      (λ x _ ↦ by dsimp [a]; positivity) z8 x5
    have xy : (∑ x ∈ T₀, a x) ≤ (((orderedPaths F v t).filter (λ p ↦ u ∈ p.2)).card : ℝ) := by
      dsimp only [a]
      exact_mod_cast (bucket_pairs_le_paths v8)
    rw [show 3 * ((t : ℝ) * Δ) * (t : ℝ) * (G.card : ℝ) =
      3 * (t : ℝ) ^ 2 * Δ * G.card by ring] at ce
    exact ce.trans xy
  · have hz := Qi.mp hG
    simp [hz]

theorem singleton_link_eq_deletions {F : Finset (Finset V)} {v u : V} {t : ℕ}
    (hF : F.IsUniform t) :
    offLinks F v {u} (t - 1) =
      ((F.filter (λ E ↦ v ∉ E)).filter (λ E ↦ u ∈ E)).image (λ E ↦ E.erase u) := by
  ext T
  constructor
  · intro hT
    obtain ⟨_, hd, he, hv⟩ := mem_offLinks_iff.mp hT
    have hu : u ∉ T := λ h ↦ Qe.mp hd (by simp) h
    refine Qp.mpr ⟨insert u T, ?_, Zd hu⟩
    rw [Xo] at he hv
    exact Qa.mpr ⟨Qa.mpr ⟨he, hv⟩, by simp⟩
  · intro hT
    obtain ⟨E,hE,rfl⟩ := Qp.mp hT
    obtain ⟨hIn,hu⟩ := Qa.mp hE
    obtain ⟨ar,hv⟩ := Qa.mp hIn
    have w5 : ({u} : Finset V) ∪ E.erase u = E := by
      rw [Xo, Qv hu]
    apply mem_offLinks_iff.mpr
    refine ⟨by rw [Qj hu, hF E ar], ?_, w5.symm ▸ ar, w5.symm ▸ hv⟩
    simp

theorem good_link_mass_eq {F : Finset (Finset V)} {v : V} {t : ℕ}
    (hF : F.IsUniform t) :
    let H := F.filter (λ E ↦ v ∉ E)
    let M := missingLinks F v t
    (∑ E ∈ H, (E.filter (λ u ↦ E.erase u ∉ M)).card) =
      ∑ u ∈ (Finset.univ : Finset V), (goodLinks F v t u).card := by
  dsimp only
  rw [Erdos643DeficitClaim36.bad_link_mass_eq_vertex_sum _ _ Finset.univ
    (λ E _ ↦ QD E)]
  apply Qo rfl
  intro u _
  simp only [goodLinks, exceptional_full_eq_missing, singleton_link_eq_deletions hF]

end Erdos643DeficitPaths

namespace Erdos643DeficitPaths

open Finset Filter Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitLocalLower Erdos643DeficitClaim37Algebra
open Erdos643CommonFiller Erdos643ExceptionalBounds

/- A coefficient depending only on the uniformity for the induced-family edge bound. -/
def InducedBound (K : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ (n : ℕ) (U : Finset (Fin n)) (G : Finset (Finset (Fin n))),
    G.IsUniform t → ¬ G.HasRepeatedDisjointUnion → (∀ E ∈ G, E ⊆ U) →
      G.card ≤ K t * U.card ^ (t - 1)

private theorem exceptional_scaled {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n}
    (ht : 4 ≤ t) (hn : 6 * t ≤ n) (i : ℕ) (hi : i ≤ t - 1) :
    (exceptional F v t i).card * n ^ (t - 1 - i) ≤ t ^ (2 * t) * (missingLinks F v t).card := by
  apply incidence_to_exceptional_bound_sharp ht hn hi
  apply exceptional_card_bound (missing_uniform F v t) (exceptional_uniform F v t i)
  intro T hT
  simpa only [Fintype.card_fin] using (Qa.mp hT).2

theorem path_count_upper {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n}
    {U : Finset (Fin n)} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (a5 : ¬ F.HasRepeatedDisjointUnion)
    (e9       : ∀ S : Finset (Fin n), S.card = t - 1 →
      ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ F.filter (λ E ↦ v ∉ E))) \ U).card ≤ 1) :
    let m : ℝ := (missingLinks F v t).card
    ((orderedPaths F v t).card : ℝ) ≤
      (t : ℝ) ^ (4 * t) * (m ^ 2 / (n : ℝ) ^ 2) * ((U.card : ℝ) + 3) := by
  dsimp only
  let m : ℝ := (missingLinks F v t).card
  let q : ℝ := (exceptional F v t (t - 2)).card
  have i5 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq := exceptional_scaled (F := F) (v := v) ht hn (t - 2) (by omega)
  rw [show t - 1 - (t - 2) = 1 by omega, pow_one] at hq
  have bl : q * (n : ℝ) ≤ (t : ℝ) ^ (2 * t) * m := by
    dsimp only [q, m]
    exact_mod_cast hq
  have a79 : q ≤ (t : ℝ) ^ (2 * t) * m / (n : ℝ) := (le_div_iff₀ i5).mpr bl
  have d4 : ((orderedPaths F v t).card : ℝ) ≤ q ^ 2 * ((U.card : ℝ) + 3) := by
    dsimp only [q]
    exact_mod_cast (ordered_paths_card_le (v := v) ht a5 e9)
  calc
    _ ≤ q ^ 2 * ((U.card : ℝ) + 3) := d4
    _ ≤ ((t : ℝ) ^ (2 * t) * m / (n : ℝ)) ^ 2 * ((U.card : ℝ) + 3) :=
      Qh (pow_le_pow_left₀ (by dsimp [q]; positivity) a79 _) (by positivity)
    _ = _ := by
      rw [div_pow, mul_pow, ← pow_mul]
      congr 1
      rw [show 2 * t * 2 = 4 * t by omega]
      ring

theorem path_degree_bound {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n}
    (ht : 4 ≤ t) (hn : 6 * t ≤ n) (a5 : ¬ F.HasRepeatedDisjointUnion) :
    (peak F v t (t - 3) : ℝ) ≤
      ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t) * ((missingLinks F v t).card : ℝ) /
      (n : ℝ) ^ 2 + (t : ℝ) ^ (t - 3) := by
  have i4 := peak_bound_scaled (F := F) (v := v) (m := (missingLinks F v t).card)
    (c := t ^ (2 * t)) (show t ≤ n by omega) a5
    (λ j _ hj ↦ exceptional_scaled ht hn j hj) (i := t - 3) (by omega)
  rw [show t - 1 - (t - 3) = 2 by omega] at i4
  have u9    : (peak F v t (t - 3) : ℝ) * (n : ℝ) ^ 2 ≤
      ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t) * ((missingLinks F v t).card : ℝ) +
        (t : ℝ) ^ (t - 3) * (n : ℝ) ^ 2 := by exact_mod_cast i4
  have i5 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nc := (le_div_iff₀ (Xf i5 2)).mpr u9
  calc
    _ ≤ _ := nc
    _ = _ := by field_simp

theorem path_mass_lower' {K : ℕ → ℕ} (e8 : InducedBound K)
    {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n} {U : Finset (Fin n)}
    (ht : 4 ≤ t) (hF : F.IsUniform t) (a5 : ¬ F.HasRepeatedDisjointUnion)
    (e9       : ∀ S : Finset (Fin n), S.card = t - 1 →
      ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ F.filter (λ E ↦ v ∉ E))) \ U).card ≤ 1)
    (az : (2 * t - 1) * (missingLinks F v t).card ≤ 2 * t * (F.filter (λ E ↦ v ∉ E)).card)
    (b3 : 3 * t * (1 + 2 * K t) * U.card ^ (t - 1) ≤ (missingLinks F v t).card) :
    ((missingLinks F v t).card : ℝ) / (3 * (t : ℝ)) ≤
      ∑ u ∈ (Finset.univ : Finset (Fin n)), ((goodLinks F v t u).card : ℝ) := by
  let H := F.filter (λ E ↦ v ∉ E)
  let M := missingLinks F v t
  let I := H.filter (λ E ↦ E ⊆ U)
  have hH : H.IsUniform t := λ E hE ↦ hF E (Qa.mp hE).1
  have m5 : I ⊆ F := λ E hE ↦ (Qa.mp (Qa.mp hE).1).1
  have fa : ¬ I.HasRepeatedDisjointUnion := by
    intro hI
    obtain ⟨A,hA,B,hB,C,hC,D,hD,ij⟩ := hI
    exact a5 ⟨A,m5 hA,B,m5 hB,C,m5 hC,D,m5 hD,ij⟩
  have hI := e8 t ht n U I (λ E hE ↦ hF E (m5 hE)) fa
    (λ E hE ↦ (Qa.mp hE).2)
  have v2 : ∀ (S : Finset (Fin n)), S.card = t - 1 → ∀ x y : Fin n,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S → insert x S ∈ H → insert y S ∈ H → x = y := by
    intro S hS x y o3 w7 g5 v3 hx hy
    have d4 := e9 S hS
    let L := (Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)) \ U
    have sd : x ∈ L := Qx.mpr
      ⟨Qa.mpr ⟨Q5 _, g5, hx⟩, o3⟩
    have rx : y ∈ L := Qx.mpr
      ⟨Qa.mpr ⟨Q5 _, v3, hy⟩, w7⟩
    exact Finset.card_le_one_iff.mp d4 sd rx
  have f3 := Erdos643DeficitClaim36.claim36_of_induced_power_bound H M U t (K t)
    (show 3 ≤ t by omega) hH v2 az hI b3
  rw [good_link_mass_eq hF] at f3
  apply (div_le_iff₀ (show (0 : ℝ) < 3 * (t : ℝ) by exact_mod_cast (show 0 < 3 * t by omega))).mpr
  rw [QB]
  exact_mod_cast f3

theorem path_mass_lower {K : ℕ → ℕ} (e8 : InducedBound K)
    {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n} {U : Finset (Fin n)}
    (ht : 4 ≤ t) (hF : F.IsUniform t) (a5 : ¬ F.HasRepeatedDisjointUnion)
    (e9       : ∀ S : Finset (Fin n), S.card = t - 1 →
      ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ F.filter (λ E ↦ v ∉ E))) \ U).card ≤ 1)
    (hm : (missingLinks F v t).card ≤ (F.filter (λ E ↦ v ∉ E)).card)
    (b3 : 3 * t * (1 + 2 * K t) * U.card ^ (t - 1) ≤ (missingLinks F v t).card) :
    ((missingLinks F v t).card : ℝ) / (3 * (t : ℝ)) ≤
      ∑ u ∈ (Finset.univ : Finset (Fin n)), ((goodLinks F v t u).card : ℝ) := by
  let H := F.filter (λ E ↦ v ∉ E)
  let M := missingLinks F v t
  let I := H.filter (λ E ↦ E ⊆ U)
  have hH : H.IsUniform t := λ E hE ↦ hF E (Qa.mp hE).1
  have m5 : I ⊆ F := λ E hE ↦ (Qa.mp (Qa.mp hE).1).1
  have fa : ¬ I.HasRepeatedDisjointUnion := by
    intro hI
    obtain ⟨A,hA,B,hB,C,hC,D,hD,ij⟩ := hI
    exact a5 ⟨A,m5 hA,B,m5 hB,C,m5 hC,D,m5 hD,ij⟩
  have hI := e8 t ht n U I (λ E hE ↦ hF E (m5 hE)) fa
    (λ E hE ↦ (Qa.mp hE).2)
  have v2 : ∀ (S : Finset (Fin n)), S.card = t - 1 → ∀ x y : Fin n,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S → insert x S ∈ H → insert y S ∈ H → x = y := by
    intro S hS x y o3 w7 g5 v3 hx hy
    have d4 := e9 S hS
    let L := (Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)) \ U
    have sd : x ∈ L := Qx.mpr
      ⟨Qa.mpr ⟨Q5 _, g5, hx⟩, o3⟩
    have rx : y ∈ L := Qx.mpr
      ⟨Qa.mpr ⟨Q5 _, v3, hy⟩, w7⟩
    exact Finset.card_le_one_iff.mp d4 sd rx
  have az : (2 * t - 1) * M.card ≤ 2 * t * H.card :=
    (Qc M.card (QO _ _)).trans (Qd _ hm)
  have f3 := Erdos643DeficitClaim36.claim36_of_induced_power_bound H M U t (K t)
    (show 3 ≤ t by omega) hH v2 az hI b3
  rw [good_link_mass_eq hF] at f3
  apply (div_le_iff₀ (show (0 : ℝ) < 3 * (t : ℝ) by exact_mod_cast (show 0 < 3 * t by omega))).mpr
  rw [QB]
  exact_mod_cast f3

end Erdos643DeficitPaths

namespace Erdos643DeficitPaths

open Finset Filter Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitLocalLower Erdos643DeficitClaim37Algebra Erdos643DeficitFinalAlgebra

/-- The full star-deficit estimate follows from a coarse bound on induced subgraphs. -/
theorem star_deficit_bound {K : ℕ → ℕ} (e8 : InducedBound K) :
    Erdos643DeficitApplication.StarDeficitEstimate K := by
  intro t ht
  have j3 : 0 < t := by omega
  have dy : (0 : ℝ) < t := by exact_mod_cast j3
  let C : ℝ := ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t)
  let B : ℝ := (t : ℝ) ^ (t - 3)
  filter_upwards [eventually_ge_atTop (6 * t), eventually_gt_atTop (600 * t ^ (4 * t + 3)),
    eventually_degree_error_small dy C B] with n hn u7 m0
  intro F hF a5 v U _
  dsimp only
  intro jk hU et v2
  let M := missingLinks F v t
  let m := (n - 1).choose (t - 1) - (F.filter (λ E ↦ v ∈ E)).card
  have hM : M.card = m := by simpa [M, m] using missing_card v hF
  have i9 := path_count_upper (v := v) ht hn a5 v2
  change ((orderedPaths F v t).card : ℝ) ≤
    (t : ℝ) ^ (4 * t) * ((M.card : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((U.card : ℝ) + 3) at i9
  rw [hM] at i9
  change (m : ℝ) ≤ (n : ℝ) * Real.log n
  refine deficit_le_n_log_n j3 (by exact_mod_cast u7) hU ?_
  intro f7
  let P := orderedPaths F v t
  refine ⟨(P.card : ℝ), i9, ?_⟩
  let d (u : Fin n) : ℝ := (goodLinks F v t u).card
  let a (u : Fin n) : ℝ := ((P.filter (λ p ↦ u ∈ p.2)).card : ℝ)
  let Δ : ℝ := peak F v t (t - 3)
  let V : Finset (Fin n) := Finset.univ
  let b : ℕ := 3 * t * (1 + 2 * K t)
  have e6 : 0 < b := by dsimp only [b]; positivity
  have hb : (0 : ℝ) < b := by exact_mod_cast e6
  have x8 : (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) / (b : ℝ) := et
  have b3 : b * U.card ^ (t - 1) ≤ M.card := by
    rw [hM]
    have this := (le_div_iff₀ hb).mp x8
    rw [QB] at this
    exact_mod_cast this
  have f3 : (m : ℝ) / (3 * (t : ℝ)) ≤ ∑ u ∈ V, d u := by
    rw [← hM]
    exact path_mass_lower e8 ht hF a5 v2 (hM ▸ jk) b3
  have ib : Δ ≤ C * (m : ℝ) / (n : ℝ) ^ 2 + B := by
    have hD := path_degree_bound (v := v) ht hn a5
    change Δ ≤ C * (M.card : ℝ) / (n : ℝ) ^ 2 + B at hD
    simpa only [hM] using hD
  have nb := m0.2 (by positivity : 0 ≤ (m : ℝ)) f7.le ib f3
  have x6 : ∀ u ∈ V, (d u) ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * d u ≤ a u :=
    λ u _ ↦ local_path_count (v := v) (u := u) ht a5
  have ms (p) (hp : p ∈ P) : p.2.card = 2 := by
    change p ∈ orderedPaths F v t at hp
    unfold orderedPaths at hp
    exact (Finset.mem_powersetCard.mp (Qa.mp (QL.mp hp).2).1).2
  have u3 : (∑ u ∈ V, a u) ≤ 2 * (P.card : ℝ) :=
    (Erdos643DeficitMiddleCounting.sum_middle_incidence_card_two_real P Sigma.snd ms).le
  have ee : (V.card : ℝ) ≤ n := by simp [V]
  have q5 := ordered_total_lower V d a dy m0.1 (show 0 ≤ (m : ℝ) by positivity)
    ee f3 nb x6 u3
  have az : 36 * (t : ℝ) ^ 3 * (n : ℝ) ≤ 40 * (t : ℝ) ^ 3 * (n : ℝ) :=
    Qh                         (Qh                         (by norm_num) (by positivity))
      m0.1.le
  have ci : 0 < 36 * (t : ℝ) ^ 3 * (n : ℝ) :=
    ZS (ZS (by norm_num) (Xf dy _)) m0.1
  exact (Zp (Xd (m : ℝ)) ci az).trans q5

theorem star_deficit_bound' {K : ℕ → ℕ} (e8 : InducedBound K) :
    ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
        ∀ (v : Fin n) (U : Finset (Fin n)), U ⊆ Finset.univ.erase v →
          let H := F.filter (λ E ↦ v ∉ E)
          let m := (n - 1).choose (t - 1) - (F.filter (λ E ↦ v ∈ E)).card
          (2 * t - 1) * m ≤ 2 * t * H.card →
          (U.card : ℝ) ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) →
          (((3 * t * (1 + 2 * K t) : ℕ) : ℝ)) * (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) →
          (∀ S : Finset (Fin n), S.card = t - 1 →
            ((Finset.univ.filter (λ x ↦ x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1) →
          (m : ℝ) ≤ (n : ℝ) * Real.log n := by
  intro t ht
  have j3 : 0 < t := by omega
  have dy : (0 : ℝ) < t := by exact_mod_cast j3
  let C : ℝ := ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t)
  let B : ℝ := (t : ℝ) ^ (t - 3)
  filter_upwards [eventually_ge_atTop (6 * t), eventually_gt_atTop (600 * t ^ (4 * t + 3)),
    eventually_degree_error_small dy C B] with n hn u7 m0
  intro F hF a5 v U _
  dsimp only
  intro jk hU et v2
  let M := missingLinks F v t
  let m := (n - 1).choose (t - 1) - (F.filter (λ E ↦ v ∈ E)).card
  have hM : M.card = m := by simpa [M, m] using missing_card v hF
  have i9 := path_count_upper (v := v) ht hn a5 v2
  change ((orderedPaths F v t).card : ℝ) ≤
    (t : ℝ) ^ (4 * t) * ((M.card : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((U.card : ℝ) + 3) at i9
  rw [hM] at i9
  change (m : ℝ) ≤ (n : ℝ) * Real.log n
  refine deficit_le_n_log_n j3 (by exact_mod_cast u7) hU ?_
  intro f7
  let P := orderedPaths F v t
  refine ⟨(P.card : ℝ), i9, ?_⟩
  let d (u : Fin n) : ℝ := (goodLinks F v t u).card
  let a (u : Fin n) : ℝ := ((P.filter (λ p ↦ u ∈ p.2)).card : ℝ)
  let Δ : ℝ := peak F v t (t - 3)
  let V : Finset (Fin n) := Finset.univ
  let b : ℕ := 3 * t * (1 + 2 * K t)
  have e6 : 0 < b := by dsimp only [b]; positivity
  have hb : (0 : ℝ) < b := by exact_mod_cast e6
  have x8 : (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ hb, QB]; exact et
  have b3 : b * U.card ^ (t - 1) ≤ M.card := by
    rw [hM]
    have this := (le_div_iff₀ hb).mp x8
    rw [QB] at this
    exact_mod_cast this
  have f3 : (m : ℝ) / (3 * (t : ℝ)) ≤ ∑ u ∈ V, d u := by
    rw [← hM]
    exact path_mass_lower' e8 ht hF a5 v2 (hM ▸ jk) b3
  have ib : Δ ≤ C * (m : ℝ) / (n : ℝ) ^ 2 + B := by
    have hD := path_degree_bound (v := v) ht hn a5
    change Δ ≤ C * (M.card : ℝ) / (n : ℝ) ^ 2 + B at hD
    simpa only [hM] using hD
  have nb := m0.2 (by positivity : 0 ≤ (m : ℝ)) f7.le ib f3
  have x6 : ∀ u ∈ V, (d u) ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * d u ≤ a u :=
    λ u _ ↦ local_path_count (v := v) (u := u) ht a5
  have ms (p) (hp : p ∈ P) : p.2.card = 2 := by
    change p ∈ orderedPaths F v t at hp
    unfold orderedPaths at hp
    exact (Finset.mem_powersetCard.mp (Qa.mp (QL.mp hp).2).1).2
  have u3 : (∑ u ∈ V, a u) ≤ 2 * (P.card : ℝ) :=
    (Erdos643DeficitMiddleCounting.sum_middle_incidence_card_two_real P Sigma.snd ms).le
  have ee : (V.card : ℝ) ≤ n := by simp [V]
  have q5 := ordered_total_lower V d a dy m0.1 (show 0 ≤ (m : ℝ) by positivity)
    ee f3 nb x6 u3
  have az : 36 * (t : ℝ) ^ 3 * (n : ℝ) ≤ 40 * (t : ℝ) ^ 3 * (n : ℝ) :=
    Qh                         (Qh                         (by norm_num) (by positivity))
      m0.1.le
  have ci : 0 < 36 * (t : ℝ) ^ 3 * (n : ℝ) :=
    ZS (ZS (by norm_num) (Xf dy _)) m0.1
  exact (Zp (Xd (m : ℝ)) ci az).trans q5

theorem h2_of_induced_bound {K : ℕ → ℕ} (e8 : InducedBound K) :
    OMA.Exact.H2 :=
  Erdos643DeficitApplication.H2_of_starDeficitEstimate (star_deficit_bound e8)

end Erdos643DeficitPaths

/- Total charge for disjoint-union-free tripartite triples. -/

open scoped BigOperators

namespace Erdos643.CrudeBound

abbrev Triple (α : Type*) := Fin 3 → α
abbrev Alternative (α : Type*) := Fin 3 × α

variable {α : Type*} [DecidableEq α]

def alternatives [Fintype α] (H : Finset (Triple α)) (e : Triple α) : Finset (Alternative α) :=
  Finset.univ.filter λ p ↦ p.2 ≠ e p.1 ∧ Function.update e p.1 p.2 ∈ H

def commonLink (H : Finset (Triple α)) (i : Fin 3) (x y : α) : Finset (Triple α) :=
  H.filter λ u ↦ u i = x ∧ Function.update u i y ∈ H

def localAdj (H : Finset (Triple α)) (e : Triple α) (p q : Alternative α) : Prop :=
  p.1 ≠ q.1 ∧ Function.update (Function.update e p.1 p.2) q.1 q.2 ∈ H

def tupleDisjointUnionFree {ι : Type*} (H : Finset (ι → α)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, ∀ h ∈ H,
    (∀ i, e i ≠ f i) →
    (∀ i, (e i = g i ∧ f i = h i) ∨ (e i = h i ∧ f i = g i)) →
    (e = g ∧ f = h) ∨ (e = h ∧ f = g)

abbrev disjointUnionFree (H : Finset (Triple α)) : Prop := tupleDisjointUnionFree H

variable [Fintype α]

noncomputable def charge (H : Finset (Triple α)) (e : Triple α) : ℝ :=
  ∑ p ∈ alternatives H e, 1 / ((commonLink H p.1 (e p.1) p.2).card : ℝ)

theorem sum_charge_eq (H : Finset (Triple α)) :
    (∑ e ∈ H, charge H e) = ∑ p : Alternative α, ∑ x : α,
      if x ≠ p.2 ∧ (commonLink H p.1 x p.2).Nonempty then (1 : ℝ) else 0 := by
  classical
  simp only [charge, alternatives, X7]
  rw [QI]
  apply Qo rfl
  intro p _
  rw [← Finset.sum_fiberwise H (λ e ↦ e p.1)]
  apply Qo rfl
  intro x _
  have mh       : (∑ e ∈ H.filter (λ e ↦ e p.1 = x),
      if p.2 ≠ e p.1 ∧ Function.update e p.1 p.2 ∈ H then
        1 / ((commonLink H p.1 (e p.1) p.2).card : ℝ) else 0) =
      ∑ e ∈ H.filter (λ e ↦ e p.1 = x),
        if p.2 ≠ x ∧ Function.update e p.1 p.2 ∈ H then
          1 / ((commonLink H p.1 x p.2).card : ℝ) else 0 := by
    apply Qo rfl
    intro e he
    rw [(Qa.mp he).2]
  rw [mh]
  by_cases a0 : x ≠ p.2
  · simp only [ne_eq, a0, Ne.symm a0, not_false_eq_true, true_and]
    rw [← X7]
    change (∑ _ ∈ (H.filter (λ e ↦ e p.1 = x)).filter
        (λ e ↦ Function.update e p.1 p.2 ∈ H),
      1 / ((commonLink H p.1 x p.2).card : ℝ)) = _
    rw [Finset.filter_filter]
    change (∑ _ ∈ commonLink H p.1 x p.2,
      1 / ((commonLink H p.1 x p.2).card : ℝ)) = _
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases x4 : (commonLink H p.1 x p.2).Nonempty
    · have a6 : ((commonLink H p.1 x p.2).card : ℝ) ≠ 0 := by
        exact_mod_cast x4.card_ne_zero
      simp [x4, a6, div_eq_mul_inv]
    · have q3 : commonLink H p.1 x p.2 = ∅ := Qi.mp x4
      simp [q3]
  · have a4 : x = p.2 := not_ne_iff.mp a0
    simp [a4]

theorem sum_charge_le (H : Finset (Triple α)) :
    (∑ e ∈ H, charge H e) ≤ 3 * (Fintype.card α : ℝ) ^ 2 := by
  classical
  rw [sum_charge_eq]
  calc
    _ ≤ ∑ _ : Alternative α, ∑ _ : α, (1 : ℝ) := by
      refine Qf λ p _ ↦ Qf λ x _ ↦ ?_
      split <;> norm_num
    _ = _ := by simp [X5, pow_two, mul_assoc]

theorem card_inactive_le (H : Finset (Triple α)) :
    (H.filter λ e ↦ ¬ (alternatives H e).Nonempty).card ≤ (Fintype.card α) ^ 2 := by
  classical
  have b27  : (H.filter λ e ↦ ¬ (alternatives H e).Nonempty).card ≤
      (Finset.univ : Finset (α × α)).card := by
    apply Finset.card_le_card_of_injOn (λ e : Triple α ↦ (e 0, e 1))
    · intro e _
      exact Q5 _
    · intro e he f hf a4
      by_contra a0
      have h0 : e 0 = f 0 := congrArg Prod.fst a4
      have h1 : e 1 = f 1 := congrArg Prod.snd a4
      have h2 : f 2 ≠ e 2 := by
        intro h
        apply a0
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h.symm
      have fq : Function.update e 2 (f 2) = f := by
        funext i
        fin_cases i
        · simpa using h0
        · simpa using h1
        · simp
      have hfH := (Qa.mp hf).1
      have a72 : ((2 : Fin 3), f 2) ∈ alternatives H e := by
        simp [alternatives, h2, fq, hfH]
      exact (Qa.mp he).2 ⟨_, a72⟩
  simpa [X5, pow_two] using b27

theorem card_le_of_charge_ge_one (H : Finset (Triple α))
    (td : ∀ e ∈ H, (alternatives H e).Nonempty → 1 ≤ charge H e) :
    H.card ≤ 4 * (Fintype.card α) ^ 2 := by
  classical
  let active := H.filter λ e ↦ (alternatives H e).Nonempty
  have qu : (active.card : ℝ) ≤ 3 * (Fintype.card α : ℝ) ^ 2 := calc
    (active.card : ℝ) = ∑ _ ∈ active, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ active, charge H e := by
      apply Qf
      intro e he
      exact td e (Qa.mp he).1 (Qa.mp he).2
    _ ≤ ∑ e ∈ H, charge H e := by
      apply Z5 (Q6 _ _)
      intro e _ _
      exact X6 λ _ _ ↦ by positivity
    _ ≤ _ := sum_charge_le H
  have b34 : active.card ≤ 3 * (Fintype.card α) ^ 2 := by exact_mod_cast qu
  have gu := Qy (s := H)
    (λ e ↦ (alternatives H e).Nonempty)
  have a21 := card_inactive_le H
  change active.card + (H.filter λ e ↦ ¬ (alternatives H e).Nonempty).card = H.card at gu
  omega

theorem card_sum_tuple_le_of_tripartite_bound [AddGroup α] {k C : ℕ}
    (F : Finset (Sum (Fin k) (Fin 3) → α)) (hF : tupleDisjointUnionFree F)
    (f8    : ∀ H : Finset (Triple α), disjointUnionFree H →
      H.card ≤ C * (Fintype.card α) ^ 2) :
    F.card ≤ C * (Fintype.card α) ^ (k + 2) := by
  classical
  let shift (e : Sum (Fin k) (Fin 3) → α) (i : Fin k) := e (.inl i) - e (.inr 0)
  let project (e : Sum (Fin k) (Fin 3) → α) : Triple α := λ i ↦ e (.inr i)
  have uf     (σ : Fin k → α) :
      (F.filter λ e ↦ shift e = σ).card ≤ C * (Fintype.card α) ^ 2 := by
    let fiber := F.filter λ e ↦ shift e = σ
    have i3 {e f : Sum (Fin k) (Fin 3) → α} (he : e ∈ fiber) (hf : f ∈ fiber)
        (i : Fin k) : e (.inl i) = f (.inl i) ↔ project e 0 = project f 0 := by
      have sx := (Qa.mp he).2.trans (Qa.mp hf).2.symm
      have hi := congrFun sx i
      change e (.inl i) - project e 0 = f (.inl i) - project f 0 at hi
      constructor
      · intro h
        rw [h] at hi
        simp only [sub_eq_add_neg] at hi
        exact neg_injective (ZN hi)
      · intro h
        rw [h] at hi
        simp only [sub_eq_add_neg] at hi
        exact X9 hi
    have f5 : Set.InjOn project fiber := by
      intro e he f hf h
      funext i
      rcases i with i | i
      · exact (i3 he hf i).mpr (congrFun h 0)
      · exact congrFun h i
    have a5    : disjointUnionFree (fiber.image project) := by
      intro E hE G hG A hA B hB HD HUnion
      obtain ⟨e, he, rfl⟩ := Qp.mp hE
      obtain ⟨g, hg, rfl⟩ := Qp.mp hG
      obtain ⟨a, ha, rfl⟩ := Qp.mp hA
      obtain ⟨b, hb, rfl⟩ := Qp.mp hB
      have hd : ∀ i, e i ≠ g i := by
        intro i
        rcases i with i | i
        · exact λ hi ↦ HD 0 ((i3 he hg i).mp hi)
        · exact HD i
      have hu : ∀ i, (e i = a i ∧ g i = b i) ∨ (e i = b i ∧ g i = a i) := by
        intro i
        rcases i with i | i
        · rcases HUnion 0 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Or.inl ⟨(i3 he ha i).mpr h₁, (i3 hg hb i).mpr h₂⟩
          · exact Or.inr ⟨(i3 he hb i).mpr h₁, (i3 hg ha i).mpr h₂⟩
        · exact HUnion i
      rcases hF e (Qa.mp he).1 g (Qa.mp hg).1
          a (Qa.mp ha).1 b (Qa.mp hb).1 hd hu with
          ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨congrArg project h₁, congrArg project h₂⟩
      · exact Or.inr ⟨congrArg project h₁, congrArg project h₂⟩
    rw [← Finset.card_image_of_injOn f5]
    exact f8 _ a5
  have d4 := QC (s := F) (t := Finset.univ)
    (f := shift) (λ _ _ ↦ Q5 _)
  calc
    F.card = ∑ σ : Fin k → α, (F.filter λ e ↦ shift e = σ).card := d4
    _ ≤ ∑ _ : Fin k → α, C * (Fintype.card α) ^ 2 := Qf λ σ _ ↦ uf σ
    _ = _ := by simp [Z4, Nat.mul_left_comm]

theorem card_fin_tuple_le_of_tripartite_bound [AddGroup α] {k C : ℕ}
    (F : Finset (Fin (k + 3) → α)) (hF : tupleDisjointUnionFree F)
    (f8    : ∀ H : Finset (Triple α), disjointUnionFree H →
      H.card ≤ C * (Fintype.card α) ^ 2) :
    F.card ≤ C * (Fintype.card α) ^ (k + 2) := by
  classical
  let coord : Sum (Fin k) (Fin 3) ≃ Fin (k + 3) := finSumFinEquiv
  let rearrange (e : Fin (k + 3) → α) : Sum (Fin k) (Fin 3) → α := e ∘ coord
  have f5 : Function.Injective rearrange := by
    intro e f a4
    funext i
    simpa [rearrange] using congrFun a4 (coord.symm i)
  have a5 : tupleDisjointUnionFree (F.image rearrange) := by
    intro E hE G hG A hA B hB HD HUnion
    obtain ⟨e, he, rfl⟩ := Qp.mp hE
    obtain ⟨g, hg, rfl⟩ := Qp.mp hG
    obtain ⟨a, ha, rfl⟩ := Qp.mp hA
    obtain ⟨b, hb, rfl⟩ := Qp.mp hB
    have hd : ∀ i, e i ≠ g i := by
      intro i
      simpa [rearrange] using HD (coord.symm i)
    have hu : ∀ i, (e i = a i ∧ g i = b i) ∨ (e i = b i ∧ g i = a i) := by
      intro i
      simpa [rearrange] using HUnion (coord.symm i)
    rcases hF e he g hg a ha b hb hd hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨congrArg rearrange h₁, congrArg rearrange h₂⟩
    · exact Or.inr ⟨congrArg rearrange h₁, congrArg rearrange h₂⟩
  rw [← ZK F f5]
  exact card_sum_tuple_le_of_tripartite_bound _ a5 f8

end Erdos643.CrudeBound

namespace Erdos643.CrudeBound

variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem reciprocal_degrees_ge_one {P I : Type*} [DecidableEq P] [DecidableEq I]
    (A : Finset P) (tag : P → I) (R : P → P → Prop) (a0 : A.Nonempty)
    (op : ∀ ⦃p q⦄, R p q → R q p) (ae : ∀ p q, R p q → tag p ≠ tag q)
    (dj : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, R p q → R p r → tag q = tag r) :
    letI : DecidableRel R := Classical.decRel _
    1 ≤ ∑ p ∈ A, 1 / (((A.filter (R p)).card : ℝ) + 1) := by
  classical
  let neighbors (p : P) := A.filter (R p)
  let weight (p : P) : ℝ := 1 / ((neighbors p).card + 1)
  change 1 ≤ ∑ p ∈ A, weight p
  by_cases he : ∃ p ∈ A, ∃ q ∈ A, R p q
  · obtain ⟨p, hp, q, hq, b8⟩ := he
    let active (i j : I) := A.filter λ x ↦ tag x = i ∧ ∃ y ∈ A, tag y = j ∧ R x y
    let L := active (tag p) (tag q)
    let K := active (tag q) (tag p)
    have ti : p ∈ L := Qa.mpr ⟨hp, rfl, q, hq, rfl, b8⟩
    have hqK : q ∈ K := Qa.mpr ⟨hq, rfl, p, hp, rfl, op b8⟩
    have a7 (i j : I) {x : P} (hx : x ∈ active i j) : neighbors x ⊆ active j i := by
      intro y hy
      obtain ⟨fn, hxi, z, hzA, hzj, hxz⟩ := Qa.mp hx
      obtain ⟨zy, c5⟩ := Qa.mp hy
      have hyj : tag y = j := (dj x fn y zy z hzA c5 hxz).trans hzj
      exact Qa.mpr ⟨zy, hyj, x, fn, hxi, op c5⟩
    have fx      (i j : I) :
        ((active i j).card : ℝ) / ((active j i).card + 1) ≤
          ∑ x ∈ active i j, weight x := by
      calc
        _ = ∑ _x ∈ active i j, 1 / (((active j i).card : ℝ) + 1) := by
          simp [div_eq_mul_inv]
        _ ≤ _ := by
          apply Qf
          intro x hx
          apply one_div_le_one_div_of_le (by positivity)
          gcongr
          exact a7 i j hx
    have f6 : Disjoint L K := by
      refine Qe.mpr ?_
      intro x hx hy
      exact ae p q b8
        ((Qa.mp hx).2.1.symm.trans (Qa.mp hy).2.1)
    have d5 : L ∪ K ⊆ A :=
      Zw (Q6 _ _) (Q6 _ _)
    have ha : (1 : ℝ) ≤ L.card := by exact_mod_cast Qm.mpr ⟨p, ti⟩
    have hb : (1 : ℝ) ≤ K.card := by exact_mod_cast Qm.mpr ⟨q, hqK⟩
    let a : ℝ := L.card
    let b : ℝ := K.card
    have j6 : 0 < (a + 1) * (b + 1) := by positivity
    have a8 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
    have yl    : 1 ≤ a / (b + 1) + b / (a + 1) := by
      calc
        (1 : ℝ) = ((a + 1) * (b + 1)) / ((a + 1) * (b + 1)) :=
          (div_self (ne_of_gt j6)).symm
        _ ≤ (a * (a + 1) + b * (b + 1)) / ((a + 1) * (b + 1)) := by
          apply QQ _ j6.le
          nlinarith only [a8, Xd (a - b)]
        _ = _ := by
          have m4 : (a + 1) ≠ 0 := by positivity
          have e6 : (b + 1) ≠ 0 := by positivity
          field_simp
    calc
      1 ≤ a / (b + 1) + b / (a + 1) := yl
      _ ≤ (∑ x ∈ L, weight x) + (∑ x ∈ K, weight x) :=
        Ze (fx _ _) (fx _ _)
      _ = ∑ x ∈ L ∪ K, weight x := (Finset.sum_union f6).symm
      _ ≤ _ := Z5 d5 λ _ _ _ ↦ by
        dsimp [weight]
        positivity
  · obtain ⟨p, hp⟩ := a0
    have q3 : neighbors p = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨sz, b8⟩ := Qa.mp hq
      exact he ⟨p, hp, q, sz, b8⟩
    calc
      1 = weight p := by simp [weight, q3]
      _ ≤ _ := Finset.single_le_sum (f := weight) (λ _ _ ↦ by
        dsimp [weight]
        positivity) hp

private theorem mem_alternatives_iff {H : Finset (Triple α)} {e : Triple α}
    {p : Alternative α} :
    p ∈ alternatives H e ↔ p.2 ≠ e p.1 ∧ Function.update e p.1 p.2 ∈ H := by
  simp [alternatives]

omit [DecidableEq α] [Fintype α] in
private theorem local_adj_symm {H : Finset (Triple α)} {e : Triple α}
    {p q : Alternative α} (h : localAdj H e p q) : localAdj H e q p := by
  obtain ⟨a0, e7⟩ := h
  exact ⟨a0.symm, Z1 a0 _ _ _ ▸ e7⟩

private theorem local_adj_concentrated {H : Finset (Triple α)} {e : Triple α}
    (a5 : disjointUnionFree H) {p q r : Alternative α}
    (hp : p ∈ alternatives H e) (hq : q ∈ alternatives H e) (hr : r ∈ alternatives H e)
    (b8 : localAdj H e p q) (m8 : localAdj H e p r) : q.1 = r.1 := by
  obtain ⟨bn, _⟩ := mem_alternatives_iff.mp hp
  obtain ⟨z9, hqH⟩ := mem_alternatives_iff.mp hq
  obtain ⟨xs, hrH⟩ := mem_alternatives_iff.mp hr
  obtain ⟨b8, a83⟩ := b8
  obtain ⟨m8, a82⟩ := m8
  by_contra t9
  have hrq : r.1 ≠ q.1 := λ h ↦ t9 h.symm
  let qe := Function.update e q.1 q.2
  let re := Function.update e r.1 r.2
  let pqe := Function.update (Function.update e p.1 p.2) q.1 q.2
  let pre := Function.update (Function.update e p.1 p.2) r.1 r.2
  have bu (i : Fin 3) : i = p.1 ∨ i = q.1 ∨ i = r.1 := by omega
  have s4 : ∀ i, qe i ≠ pre i := by
    intro i
    rcases bu i with rfl | rfl | rfl
    · simpa [qe, pre, Qk b8, Qk m8] using bn.symm
    · simpa [qe, pre, Qk t9, Qk b8.symm] using z9
    · simpa [qe, pre, Qk hrq] using xs.symm
  have o8    : ∀ i, (qe i = pqe i ∧ pre i = re i) ∨ (qe i = re i ∧ pre i = pqe i) := by
    intro i
    rcases bu i with rfl | rfl | rfl
    · exact Or.inr (by simp [qe, re, pre, pqe, Qk b8,
        Qk m8])
    · exact Or.inl (by simp [qe, re, pre, pqe, Qk t9,
        Qk b8.symm])
    · exact Or.inl (by simp [qe, re, pre, pqe, Qk hrq,
        Qk m8.symm])
  rcases a5 qe hqH pre a82 pqe a83 re hrH s4 o8 with ⟨a4, _⟩ | ⟨a4, _⟩
  · exact bn.symm (by simpa [qe, pqe, Qk b8] using congrFun a4 p.1)
  · exact z9 (by simpa [qe, re, Qk t9] using congrFun a4 q.1)

private theorem one_change_of_common_link {H : Finset (Triple α)} {e u : Triple α}
    (a5 : disjointUnionFree H) (he : e ∈ H) {p : Alternative α}
    (hp : p ∈ alternatives H e)
    (hu : u ∈ commonLink H p.1 (e p.1) p.2) {j k : Fin 3}
    (hj : u j ≠ e j) (hk : u k ≠ e k) : j = k := by
  obtain ⟨bn, hpH⟩ := mem_alternatives_iff.mp hp
  obtain ⟨su, iw, a80⟩ := Qa.mp hu
  change u p.1 = e p.1 at iw
  by_contra hjk
  have hjp : j ≠ p.1 := λ h ↦ hj (h ▸ iw)
  have hkp : k ≠ p.1 := λ h ↦ hk (h ▸ iw)
  let pe := Function.update e p.1 p.2
  let pu := Function.update u p.1 p.2
  have bu (i : Fin 3) : i = p.1 ∨ i = j ∨ i = k := by omega
  have s4 : ∀ i, e i ≠ pu i := by
    intro i
    rcases bu i with rfl | rfl | rfl
    · simpa [pu] using bn.symm
    · simpa [pu, Qk hjp] using hj.symm
    · simpa [pu, Qk hkp] using hk.symm
  have o8 : ∀ i, (e i = u i ∧ pu i = pe i) ∨ (e i = pe i ∧ pu i = u i) := by
    intro i
    by_cases hi : i = p.1
    · subst i
      exact Or.inl (by simpa [pu, pe] using iw.symm)
    · exact Or.inr (by simp [pu, pe, Qk hi])
  rcases a5 e he pu a80 u su pe hpH s4 o8 with ⟨a4, _⟩ | ⟨a4, _⟩
  · exact hj.symm (congrFun a4 j)
  · exact bn.symm (by simpa [pe] using congrFun a4 p.1)

/-- A common link contains the root triple and one triple for each local neighbor. -/
theorem common_link_card_eq_one_add {H : Finset (Triple α)} {e : Triple α}
    (a5 : disjointUnionFree H) (he : e ∈ H) {p : Alternative α}
    (hp : p ∈ alternatives H e) :
    letI : DecidableRel (localAdj H e) := Classical.decRel _
    (commonLink H p.1 (e p.1) p.2).card =
      ((alternatives H e).filter (localAdj H e p)).card + 1 := by
  classical
  let N := (alternatives H e).filter (localAdj H e p)
  let extend (q : Alternative α) := Function.update e q.1 q.2
  change (commonLink H p.1 (e p.1) p.2).card = N.card + 1
  have e5 : e ∉ N.image extend := by
    intro hem
    obtain ⟨q, hq, a4⟩ := Qp.mp hem
    have z9 := (mem_alternatives_iff.mp (Qa.mp hq).1).1
    exact z9 (by simpa [extend] using congrFun a4 q.1)
  have f5 : Set.InjOn extend N := by
    intro q hq r hr a4
    have z9 := (mem_alternatives_iff.mp (Qa.mp hq).1).1
    have i3 : q.1 = r.1 := by
      by_contra hn
      exact z9 (by simpa [extend, Qk hn] using congrFun a4 q.1)
    exact Prod.ext i3 (by simpa [extend, i3] using congrFun a4 q.1)
  have gx    : commonLink H p.1 (e p.1) p.2 = insert e (N.image extend) := by
    ext u
    constructor
    · intro hu
      by_cases ix : u = e
      · simp [ix]
      have su := (Qa.mp hu).1
      have fq := (Qa.mp hu).2
      have g9 : ∃ j, u j ≠ e j := by
        by_contra! w5
        exact ix (funext w5)
      obtain ⟨j, hj⟩ := g9
      let q : Alternative α := (j, u j)
      have i3 : p.1 ≠ q.1 := by
        change p.1 ≠ j
        intro h
        exact hj (by simpa [h] using fq.1)
      have u8 : extend q = u := by
        funext k
        by_cases hk : k = j
        · simp [extend, q, hk]
        · change Function.update e j (u j) k = u k
          rw [Qk hk]
          by_contra n4
          exact hk (one_change_of_common_link a5 he hp hu (Ne.symm n4) hj)
      have hq : q ∈ alternatives H e := by
        refine mem_alternatives_iff.mpr ⟨hj, ?_⟩
        change extend q ∈ H
        rw [u8]
        exact su
      have b78 : localAdj H e p q := by
        refine ⟨i3, ?_⟩
        rw [Z1 i3]
        change Function.update (extend q) p.1 p.2 ∈ H
        rw [u8]
        exact fq.2
      exact QE <|
        Qp.mpr ⟨q, Qa.mpr ⟨hq, b78⟩, u8⟩
    · intro hu
      rcases ZC.mp hu with rfl | ek
      · exact Qa.mpr ⟨he, rfl, (mem_alternatives_iff.mp hp).2⟩
      obtain ⟨q, hq, rfl⟩ := Qp.mp ek
      obtain ⟨sz, gs⟩ := Qa.mp hq
      refine Qa.mpr
        ⟨(mem_alternatives_iff.mp sz).2, Qk gs.1 _ _, ?_⟩
      change Function.update (Function.update e q.1 q.2) p.1 p.2 ∈ H
      rw [← Z1 gs.1]
      exact gs.2
  rw [gx, Finset.card_insert_of_notMem e5, Finset.card_image_of_injOn f5]

/-- Each triple admitting a one-coordinate alternative contributes at least one. -/
theorem one_le_charge_of_alternative {H : Finset (Triple α)} {e : Triple α}
    (a5 : disjointUnionFree H) (he : e ∈ H) (hA : (alternatives H e).Nonempty) :
    1 ≤ charge H e := by
  classical
  have i4 := reciprocal_degrees_ge_one (alternatives H e) Prod.fst (localAdj H e) hA
    (by intro _ _ h; exact local_adj_symm h) (λ _ _ h ↦ h.1)
    (λ _ hp _ hq _ hr b8 m8 ↦ local_adj_concentrated a5 hp hq hr b8 m8)
  refine i4.trans_eq ?_
  unfold charge
  apply Qo rfl
  intro p hp
  rw [common_link_card_eq_one_add a5 he hp, Nat.cast_add, Nat.cast_one]

end Erdos643.CrudeBound

/- Averaging over colorings finds a large multipartite subfamily. -/

namespace Erdos643Rainbow

open Finset
open scoped BigOperators Classical

/-- Some coloring with `r` colors is injective on at least a fraction
`1 / r^r` of the edges of an `r`-uniform family. -/
theorem exists_rainbow_subfamily {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 0 < r) {H : Finset (Finset V)} (hH : H.IsUniform r) :
    ∃ c : V → Fin r, H.card ≤ (H.filter λ (E : Finset V) ↦ Set.InjOn c (↑E : Set V)).card * r ^ r := by
  by_cases wg : H.Nonempty
  · let n := Fintype.card V
    let X : Finset (V → Fin r) := Finset.univ
    let count (c : V → Fin r) := (H.filter λ (E : Finset V) ↦ Set.InjOn c (↑E : Set V)).card
    have hrn : r ≤ n := by
      obtain ⟨E, hE⟩ := wg
      rw [← hH E hE]
      exact Zr _
    have rainbow_count (E : Finset V) (hE : E ∈ H) :
        r ^ (n - r) ≤ (X.filter λ c ↦ Set.InjOn c (↑E : Set V)).card := by
      let encode : E ≃ Fin r := Finset.equivFinOfCardEq (hH E hE)
      let Outside := {x : V // x ∉ E}
      let paint (f : Outside → Fin r) (x : V) : Fin r :=
        if hx : x ∈ E then encode ⟨x, hx⟩ else f ⟨x, hx⟩
      have e9 : Fintype.card Outside = n - r := by
        change Fintype.card {x : V // ¬ x ∈ E} = Fintype.card V - r
        rw [Fintype.card_subtype_compl, ← hH E hE, Fintype.card_coe]
      have a6 : (Finset.univ : Finset (Outside → Fin r)).card = r ^ (n - r) := by
        rw [ZJ, Fintype.card_fun, Fintype.card_fin, e9]
      rw [← a6]
      apply Finset.card_le_card_of_injOn paint
      · intro f _
        apply Qa.mpr
        refine ⟨Q5 _, ?_⟩
        intro x hx y hy a4
        change x ∈ E at hx
        change y ∈ E at hy
        have b21 : encode ⟨x, hx⟩ = encode ⟨y, hy⟩ := by
          simpa only [paint, QX hx, QX hy] using a4
        exact congrArg Subtype.val (encode.injective b21)
      · intro f _ g _ hfg
        funext x
        simpa only [paint, dif_neg x.property] using congrFun hfg (x : V)
    have k6   : H.card * r ^ (n - r) ≤ ∑ c ∈ X, count c := by
      calc
        H.card * r ^ (n - r) = ∑ _E ∈ H, r ^ (n - r) := by simp
        _ ≤ ∑ E ∈ H, (X.filter λ c ↦ Set.InjOn c (↑E : Set V)).card :=
          Qf rainbow_count
        _ = ∑ c ∈ X, count c := by
          simp_rw [count, Qz]
          exact QI
    have hX : X.card = r ^ r * r ^ (n - r) := by
      dsimp [X]
      rw [Fintype.card_fun, Fintype.card_fin, ← Z4, Nat.add_sub_cancel' hrn]
    by_contra! h
    have b40 : X.Nonempty := ⟨λ _ ↦ ⟨0, hr⟩, Q5 _⟩
    have i6 : (∑ c ∈ X, count c * r ^ r) < ∑ _c ∈ X, H.card :=
      Xm b40 λ c _ ↦ h c
    rw [← Finset.sum_mul, Z2 (λ _ _ ↦ rfl)] at i6
    have ce : X.card * H.card ≤ (∑ c ∈ X, count c) * r ^ r := by
      calc
        X.card * H.card = (H.card * r ^ (n - r)) * r ^ r := by rw [hX]; ac_rfl
        _ ≤ _ := Qc _ k6
    exact (Xg ce) i6
  · exact ⟨λ _ ↦ ⟨0, hr⟩, by simp [Qi.mp wg]⟩

end Erdos643Rainbow

/- Encoding each rainbow edge by its unique vertex of each color. -/

namespace Erdos643RainbowTuples

open Erdos643.CrudeBound

/-- On a rainbow edge of size `r`, each of the `r` colors occurs exactly once. -/
noncomputable def colorEquivOnEdge {V : Type*} [DecidableEq V] {r : ℕ}
    (c : V → Fin r) (E : Finset V) (hEc : E.card = r) (hEr : Set.InjOn c (E : Set V)) :
    E ≃ Fin r :=
  Equiv.ofBijective (λ x : E ↦ c x)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨λ   x y h ↦  Subtype.ext (hEr x.property y.property h),
        by rw [Fintype.card_coe, hEc, Fintype.card_fin]⟩)

/-- The tuple encoding preserves the number of edges and the absence of
repeated disjoint unions. The coordinates may be relabeled by an embedding. -/
theorem exists_tuple_family_of_rainbow {V W : Type*} [DecidableEq V] [DecidableEq W]
    {r : ℕ} (hr : 0 < r) (c : V → Fin r) (emb : V ↪ W) {H : Finset (Finset V)}
    (hH : H.IsUniform r) (aw : ∀ E ∈ H, Set.InjOn c (E : Set V))
    (a5 : ¬ H.HasRepeatedDisjointUnion) :
    ∃ F : Finset (Fin r → W), F.card = H.card ∧ tupleDisjointUnionFree F := by
  let colors (E : H) := colorEquivOnEdge c E.1 (hH E.1 E.2) (aw E.1 E.2)
  let atColor (E : H) (i : Fin r) : V := ((colors E).symm i).1
  let tuple (E : H) (i : Fin r) : W := emb (atColor E i)
  have e7 (E : H) (x : V) : x ∈ E.1 ↔ atColor E (c x) = x := by
    constructor
    · intro hx
      exact congrArg Subtype.val ((colors E).symm_apply_apply ⟨x, hx⟩)
    · intro he
      rw [← he]
      exact ((colors E).symm (c x)).property
  have f5 : Function.Injective tuple := by
    intro E D h
    apply Subtype.ext
    ext x
    simp only [e7]
    rw [emb.injective (congrFun h (c x))]
  let F := H.attach.image tuple
  refine ⟨F, by rw [ZK _ f5, X3], ?_⟩
  intro a ha b hb d hd e he a8 tr
  obtain ⟨A, _, rfl⟩ := Qp.mp ha
  obtain ⟨B, _, rfl⟩ := Qp.mp hb
  obtain ⟨D, _, rfl⟩ := Qp.mp hd
  obtain ⟨E, _, rfl⟩ := Qp.mp he
  have matching (i : Fin r) :
      (atColor A i = atColor D i ∧ atColor B i = atColor E i) ∨
      (atColor A i = atColor E i ∧ atColor B i = atColor D i) := by
    rcases tr i with h | h
    · exact Or.inl ⟨emb.injective h.1, emb.injective h.2⟩
    · exact Or.inr ⟨emb.injective h.1, emb.injective h.2⟩
  have er (i : Fin r) : atColor A i ≠ atColor B i :=
    λ a4 ↦ a8 i (congrArg (λ x ↦ emb x) a4)
  have b24 (i : Fin r) : atColor D i ≠ atColor E i := by
    intro a4
    rcases matching i with h | h
    · exact er i (h.1.trans (a4.trans h.2.symm))
    · exact er i (h.1.trans (a4.symm.trans h.2.symm))
  have disjoint_of_coordinate_ne {I J : H} (a0 : ∀ i, atColor I i ≠ atColor J i) :
      Disjoint I.1 J.1 := by
    apply Qe.mpr
    intro x hxI hxJ
    exact a0 (c x) (((e7 I x).mp hxI).trans ((e7 J x).mp hxJ).symm)
  have u5 := disjoint_of_coordinate_ne er
  have u4 := disjoint_of_coordinate_ne b24
  have bi : A.1 ∪ B.1 = D.1 ∪ E.1 := by
    ext x
    simp only [Finset.mem_union, e7]
    rcases matching (c x) with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, or_comm]
  have disjoint_ne {I J : H} (f6 : Disjoint I.1 J.1) : I.1 ≠ J.1 := by
    intro a4
    have hx := ((colors I).symm (⟨0, hr⟩ : Fin r)).property
    exact Qe.mp f6 hx (a4 ▸ hx)
  have ag {I J K L : H} (a4 : I.1 = K.1) (hIJ : Disjoint I.1 J.1)
      (hKL : Disjoint K.1 L.1) (hu : I.1 ∪ J.1 = K.1 ∪ L.1) :
      tuple I = tuple K ∧ tuple J = tuple L := by
    rw [← a4] at hu hKL
    have ae := congrArg (λ S : Finset V ↦ S \ I.1) hu
    rw [ZI hIJ, ZI hKL] at ae
    exact ⟨congrArg tuple (Subtype.ext a4), congrArg tuple (Subtype.ext ae)⟩
  by_contra hn
  have bj : A.1 ∪ B.1 = E.1 ∪ D.1 := bi.trans (Finset.union_comm _ _)
  have jc : B.1 ∪ A.1 = D.1 ∪ E.1 := (Finset.union_comm _ _).trans bi
  have jd : B.1 ∪ A.1 = E.1 ∪ D.1 := (Finset.union_comm _ _).trans bj
  exact a5 ⟨_, A.2, _, B.2, _, D.2, _, E.2, u5, u4, bi,
    disjoint_ne u5, disjoint_ne u4,
    λ h ↦ hn (Or.inl (ag h u5 u4 bi)),
    λ h ↦ hn (Or.inr (ag h u5 u4.symm bj)),
    λ h ↦ hn (Or.inr (ag h u5.symm u4 jc).symm),
    λ h ↦ hn (Or.inl (ag h u5.symm u4.symm jd).symm)⟩

end Erdos643RainbowTuples

/- Transfer the ambient hypergraph bound to an arbitrary finite vertex set. -/

universe u

namespace Erdos643DeficitInducedBound

/-- Restrict the ambient vertex type to `U` before applying the bound. -/
theorem induced_bound_of_ambient_bound {K : ℕ → ℕ}
    (nk       : ∀ (α : Type u) [Fintype α] [DecidableEq α],
      ∀ t : ℕ, 4 ≤ t → ∀ H : Finset (Finset α),
        H.IsUniform t → ¬ H.HasRepeatedDisjointUnion →
          H.card ≤ K t * Fintype.card α ^ (t - 1))
    {V : Type u} [DecidableEq V] {t : ℕ} (ht : 4 ≤ t)
    {U : Finset V} {G : Finset (Finset V)} (f0 : G.IsUniform t)
    (a5 : ¬ G.HasRepeatedDisjointUnion) (hU : ∀ E ∈ G, E ⊆ U) :
    G.card ≤ K t * U.card ^ (t - 1) := by
  let inclusion : U ↪ V := Function.Embedding.subtype _
  let restrictEdge (E : Finset V) : Finset U := E.subtype (· ∈ U)
  let restricted := G.image restrictEdge
  have mv (E : Finset V) (hE : E ∈ G) : (restrictEdge E).map inclusion = E :=
    Finset.subtype_map_of_mem (λ _ hx ↦ hU E hE hx)
  have e7 (A : Finset U) (hA : A ∈ restricted) : A.map inclusion ∈ G := by
    obtain ⟨E, hE, rfl⟩ := Qp.mp hA
    simpa only [mv E hE] using hE
  have a6 : restricted.card = G.card := by
    apply Finset.card_image_of_injOn
    intro E hE F hF a4
    exact (mv E hE).symm.trans ((congrArg (Finset.map inclusion) a4).trans (mv F hF))
  have ss : restricted.IsUniform t := by
    intro A hA
    simpa only [Finset.card_map] using f0 _ (e7 A hA)
  have uc : ¬ restricted.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, C, hC, D, hD, au, fd, w5, b02, a97, b01, b00, a99, a98⟩
    have b73 : A.map inclusion ∪ B.map inclusion = C.map inclusion ∪ D.map inclusion := by
      simpa only [Finset.map_union] using congrArg (Finset.map inclusion) w5
    have f5 := Finset.map_injective inclusion
    exact a5 ⟨_, e7 A hA, _, e7 B hB, _, e7 C hC, _, e7 D hD,
      (X1 inclusion).mpr au, (X1 inclusion).mpr fd,
      b73, f5.ne b02, f5.ne a97, f5.ne b01, f5.ne b00, f5.ne a99, f5.ne a98⟩
  simpa only [a6, Fintype.card_coe] using nk U t ht restricted ss uc

end Erdos643DeficitInducedBound

/- A crude ambient bound on uniform disjoint-union-free families. -/

namespace Erdos643CrudeAmbient

open Erdos643.CrudeBound

theorem card_uniform_le (V : Type*) [Fintype V] [DecidableEq V]
    (t : ℕ) (ht : 4 ≤ t) (H : Finset (Finset V))
    (hH : H.IsUniform t) (a5 : ¬ H.HasRepeatedDisjointUnion) :
    H.card ≤ (4 * t ^ t) * Fintype.card V ^ (t - 1) := by
  classical
  by_cases a0 : H.Nonempty
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
    let n := Fintype.card V
    have hn : n ≠ 0 := by
      obtain ⟨E, hE⟩ := a0
      have g6 := Zr E
      rw [hH E hE] at g6
      change k + 3 ≤ n at g6
      omega
    let _ : NeZero n := ⟨hn⟩
    let emb : V ↪ ZMod n := (Fintype.equivOfCardEq (ZMod.card n).symm).toEmbedding
    obtain ⟨c, d4⟩ := Erdos643Rainbow.exists_rainbow_subfamily (by omega : 0 < k + 3) hH
    let G := H.filter λ (E : Finset V) ↦ Set.InjOn c (E : Set V)
    have hG : G.IsUniform (k + 3) := λ E hE ↦ hH E (Qa.mp hE).1
    have aw : ∀ E ∈ G, Set.InjOn c (E : Set V) := λ _ hE ↦ (Qa.mp hE).2
    have cc : ¬ G.HasRepeatedDisjointUnion := by
      rintro ⟨A, hA, B, hB, C, hC, D, hD, xp⟩
      exact a5 ⟨A, (Qa.mp hA).1, B, (Qa.mp hB).1,
        C, (Qa.mp hC).1, D, (Qa.mp hD).1, xp⟩
    obtain ⟨F, a6, hF⟩ := Erdos643RainbowTuples.exists_tuple_family_of_rainbow
      (by omega : 0 < k + 3) c emb hG aw cc
    have i4 : F.card ≤ 4 * n ^ (k + 2) := by
      have a71 := card_fin_tuple_le_of_tripartite_bound (C := 4) F hF λ L hL ↦
        card_le_of_charge_ge_one L λ _ he hA ↦ one_le_charge_of_alternative hL he hA
      rwa [ZMod.card] at a71
    calc
      H.card ≤ G.card * (k + 3) ^ (k + 3) := d4
      _ = F.card * (k + 3) ^ (k + 3) := by rw [a6]
      _ ≤ (4 * n ^ (k + 2)) * (k + 3) ^ (k + 3) := Qc _ i4
      _ = _ := by change _ = (4 * (k + 3) ^ (k + 3)) * n ^ (k + 2); ac_rfl
  · simp [Qi.mp a0]

end Erdos643CrudeAmbient

theorem OMA.smallDeficit : OMA.Exact.H2 := by
  apply Erdos643DeficitPaths.h2_of_induced_bound (K := λ t ↦ 4 * t ^ t)
  intro t ht _n _U _G f0 a5 hU
  exact Erdos643DeficitInducedBound.induced_bound_of_ambient_bound
    Erdos643CrudeAmbient.card_uniform_le ht f0 a5 hU

theorem OMA.alignedDeficit : OMA.Stability.H3 := by
  refine ⟨λ t ↦ 3 * t * (1 + 2 * (4 * t ^ t)), λ t ht ↦ by positivity, ?_⟩
  apply Erdos643DeficitPaths.star_deficit_bound' (K := λ t ↦ 4 * t ^ t)
  intro t ht _n _U _G f0 a5 hU
  exact Erdos643DeficitInducedBound.induced_bound_of_ambient_bound
    Erdos643CrudeAmbient.card_uniform_le ht f0 a5 hU

end

section

open Finset
open scoped BigOperators

namespace Erdos643ExceptionalBounds

theorem exceptional_card_le_div {n c m q k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hb : q * n ^ k ≤ c * m) : q ≤ c * m / n := by
  have ye : n ≤ n ^ k := by simpa using Q8 hn hk
  exact (Xr hn).mpr ((Qd q ye).trans hb)

theorem exceptional_card_eq_zero {n c m q k : ℕ} (hn : 0 < n) (hc : 0 < c)
    (hk : 2 ≤ k) (b3 : 4 * c ^ 2 * m ≤ n ^ 2)
    (hb : q * n ^ k ≤ c * m) : q = 0 := by
  by_contra! hq
  have hp : n ^ 2 ≤ n ^ k := Q8 hn hk
  have a87 : n ^ 2 ≤ c * m :=
    hp.trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hq)).trans hb)
  have b06 : (4 * c) * n ^ 2 ≤ 1 * n ^ 2 := by
    calc
      _ ≤ (4 * c) * (c * m) := Qd _ a87
      _ = 4 * c ^ 2 * m := by ring
      _ ≤ _ := by simpa using b3
  have := QR b06 (Xf hn 2)
  omega

end Erdos643ExceptionalBounds

namespace Erdos643Intersections

/-- Two distinct edges outside the star can meet in at most two vertices.
For a nonempty intersection, the common-filler rule also supplies an
exceptional remainder of size `t - (A ∩ B).card`. -/
theorem intersection_card_le_two
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {v : V} {t : ℕ}
    {Q : ℕ → Finset (Finset V)}
    (p4      : ∀ {S T U : Finset V} {i : ℕ}, 1 ≤ i → i ≤ t - 1 →
      S.card = t - i → T.card = i → U.card = i →
      v ∉ S → v ∉ T → v ∉ U →
      Disjoint S T → Disjoint S U → Disjoint T U →
      S ∪ T ∈ F → S ∪ U ∈ F → T ∈ Q i ∨ U ∈ Q i)
    (q3 : ∀ i, 1 ≤ i → i ≤ t - 3 → Q i = ∅)
    {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F) (fp : v ∉ A) (hvB : v ∉ B)
    (hAt : A.card = t) (hBt : B.card = t) (au : A ≠ B) :
    (A ∩ B).card ≤ 2 ∧
      ((A ∩ B).Nonempty →
        A \ B ∈ Q (t - (A ∩ B).card) ∨ B \ A ∈ Q (t - (A ∩ B).card)) := by
  let S := A ∩ B
  let T := A \ B
  let U := B \ A
  let i := t - S.card
  change S.card ≤ 2 ∧ (S.Nonempty → T ∈ Q i ∨ U ∈ Q i)
  by_cases hS : S.Nonempty
  · have kk : S ⊆ A := Zx
    have hSB : S ⊆ B := Finset.inter_subset_right
    have b3 : S.card < t := by
      by_contra! h
      exact au ((Ql kk (by omega)).symm.trans
        (Ql hSB (by omega)))
    have e25 := Qm.mpr hS
    have hi : 1 ≤ i := by dsimp [i]; omega
    have s0 : i ≤ t - 1 := by dsimp [i]; omega
    have ex : S.card = t - i := by dsimp [i]; omega
    have v9 : T.card = i := by simp [T, i, S, Finset.card_sdiff, hAt, Zl]
    have pk : U.card = i := by simp [U, i, S, Finset.card_sdiff, hBt]
    have s5 : Disjoint S T := by
      apply Qe.mpr
      intro x g5 w8
      exact (Qx.mp w8).2 (XC.mp g5).2
    have bw : Disjoint S U := by
      apply Qe.mpr
      intro x g5 o3
      exact (Qx.mp o3).2 (XC.mp g5).1
    have y7 : Disjoint T U := by
      apply Qe.mpr
      intro x w8 o3
      exact (Qx.mp o3).2 (Qx.mp w8).1
    have b52 : S ∪ T = A := by
      simpa [S, T, Finset.union_comm] using Finset.sdiff_union_inter A B
    have b51 : S ∪ U = B := by
      simpa [S, U, Finset.union_comm, Zl] using Finset.sdiff_union_inter B A
    have hQ := p4 hi s0 ex v9 pk
      (λ hv ↦ fp (kk hv)) (λ hv ↦ fp (Qx.mp hv).1)
      (λ hv ↦ hvB (Qx.mp hv).1) s5 bw y7
      (b52.symm ▸ hA) (b51.symm ▸ hB)
    refine ⟨?_, λ _ ↦ hQ⟩
    by_contra! f7
    rw [q3 i hi (by dsimp [i]; omega)] at hQ
    simp at hQ
  · have oc : S.card = 0 := Finset.card_eq_zero.mpr (Qi.mp hS)
    exact ⟨by omega, λ h ↦ (hS h).elim⟩

end Erdos643Intersections

namespace Erdos643

theorem card_exceptional_incidences_le
    {α : Type*} [DecidableEq α]
    (H Qbig Qsmall : Finset (Finset α)) (k : ℕ)
    (d3    : ∀ T ∈ Qbig, T.card = k → ∀ E ∈ H, ∀ F ∈ H,
      E ≠ F → T ⊆ E → T ⊆ F → E \ T ∈ Qsmall ∨ F \ T ∈ Qsmall) :
    ((H ×ˢ Qbig).filter λ p ↦ p.2 ⊆ p.1 ∧ p.2.card = k).card ≤
      Qbig.card * (Qsmall.card + 1) := by
  let O := (H ×ˢ Qbig).filter λ p ↦ p.2 ⊆ p.1 ∧ p.2.card = k
  let supported (p : Finset α × Finset α) : Prop := p.1 \ p.2 ∈ Qsmall
  have ho {p : Finset α × Finset α} (hp : p ∈ O) :
      p.1 ∈ H ∧ p.2 ∈ Qbig ∧ p.2 ⊆ p.1 ∧ p.2.card = k := by
    simpa only [O, Finset.mem_filter, Finset.mem_product, and_assoc] using hp
  have aa : (O.filter supported).card ≤ (Qsmall ×ˢ Qbig).card := by
    apply Finset.card_le_card_of_injOn (λ p ↦ (p.1 \ p.2, p.2))
    · intro p hp
      obtain ⟨hp, hs⟩ := Qa.mp hp
      exact Zo.mpr ⟨hs, (ho hp).2.1⟩
    · rintro ⟨E, T⟩ hp ⟨F, S⟩ hq a4
      have hTS : T = S := congrArg Prod.snd a4
      subst S
      have bv := (ho (Qa.mp hp).1).2.2.1
      have vo := (ho (Qa.mp hq).1).2.2.1
      exact Prod.ext (Finset.superset_injOn_sdiff T bv vo (congrArg Prod.fst a4)) rfl
  have n4 : (O.filter λ p ↦ ¬ supported p).card ≤ Qbig.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      exact (ho (Qa.mp hp).1).2.1
    · rintro ⟨E, T⟩ hp ⟨F, S⟩ hq a4
      change T = S at a4
      subst S
      obtain ⟨hp, xx⟩ := Qa.mp hp
      obtain ⟨hq, xu⟩ := Qa.mp hq
      obtain ⟨hE, hT, bv, hk⟩ := ho hp
      obtain ⟨hF, _, vo, _⟩ := ho hq
      refine Prod.ext ?_ rfl
      by_contra ar
      exact (d3 T hT hk E hE F hF ar bv vo).elim xx xu
  calc
    O.card = (O.filter supported).card + (O.filter λ p ↦ ¬ supported p).card :=
      (Qy supported).symm
    _ ≤ (Qsmall ×ˢ Qbig).card + Qbig.card := ZW aa n4
    _ = Qbig.card * (Qsmall.card + 1) := by
      rw [QF, Nat.mul_add, Nat.mul_one, Nat.mul_comm Qsmall.card Qbig.card]

end Erdos643

namespace Erdos643OffStarLower

/-- Count off-star vertex incidences by missing links, vertices, and exceptional remainders. -/
theorem off_star_incidence_lower {α : Type*} [Fintype α] [DecidableEq α]
    (v : α) (H M Q : Finset (Finset α)) (t : ℕ) (ht : 4 ≤ t)
    (k5 : ∀ E ∈ H, E.card = t) (k8 : ∀ E ∈ H, v ∉ E)
    (i7 : ∀ E ∈ H, ∀ G ∈ H, E ≠ G → (E ∩ G).card ≤ 2)
    (mo   : ∀ E ∈ H, ∀ G ∈ H, E ≠ G → ∀ x : α,
      E ∩ G = {x} → E.erase x ∈ M ∨ G.erase x ∈ M)
    (dx   : ∀ E ∈ H, ∀ G ∈ H, E ≠ G → (E ∩ G).card = 2 →
      E \ G ∈ Q ∨ G \ E ∈ Q) :
    let O := (H ×ˢ Q).filter (λ ET ↦ ET.2 ⊆ ET.1 ∧ ET.2.card = t - 2)
    t * H.card ≤ M.card + (Fintype.card α - 1) + 2 * O.card := by
  classical
  let O := (H ×ˢ Q).filter (λ ET ↦ ET.2 ⊆ ET.1 ∧ ET.2.card = t - 2)
  let incidences : Finset (Σ _ : Finset α, α) := H.sigma λ E ↦ E
  let marked := incidences.filter (λ a ↦ a.1.erase a.2 ∈ M)
  let triples : Finset (Σ _ : Finset α × Finset α, α) :=
    O.sigma λ ET ↦ ET.1 \ ET.2
  let assigned : Finset (Σ _ : Finset α, α) :=
    triples.image (λ a ↦ ⟨a.1.1, a.2⟩)
  let remaining := incidences.filter (λ a ↦ a.1.erase a.2 ∉ M ∧ a ∉ assigned)
  have fh : incidences.card = t * H.card := by
    change (H.sigma (λ E ↦ E)).card = _
    rw [Zh]
    calc
      ∑ E ∈ H, E.card = ∑ _E ∈ H, t := Qo rfl k5
      _ = t * H.card := by simp [QB]
  have b84     : marked.card ≤ M.card := by
    apply card_le_card_of_injOn (λ a ↦ a.1.erase a.2)
    · intro a ha
      exact (Qa.mp ha).2
    · rintro ⟨E, x⟩ ha ⟨G, y⟩ hb a4
      obtain ⟨hE, hx⟩ := QL.mp (Qa.mp ha).1
      obtain ⟨hG, hy⟩ := QL.mp (Qa.mp hb).1
      change E.erase x = G.erase y at a4
      have z5 : E = G := by
        by_contra a0
        have a7 : E.erase x ⊆ E ∩ G := by
          intro z hz
          refine XC.mpr ⟨Qw hz, ?_⟩
          rw [a4] at hz
          exact Qw hz
        have g6 := Qb a7
        rw [Qj hx, k5 E hE] at g6
        have := i7 E hE G hG a0
        omega
      subst G
      have c5 : x = y := by
        by_contra a0
        have hs : x ∈ E.erase y := Qs.mpr ⟨a0, hx⟩
        rw [← a4] at hs
        exact notMem_erase x E hs
      subst y
      rfl
  have a26       : assigned.card ≤ 2 * O.card := by
    calc
      assigned.card ≤ triples.card := Q3
      _ = ∑ ET ∈ O, (ET.1 \ ET.2).card := Zh _ _
      _ = ∑ _ET ∈ O, 2 := by
        apply Qo rfl
        intro ET hET
        obtain ⟨d3, a7, hT⟩ := Qa.mp hET
        rw [Qq a7, k5 _ (Zo.mp d3).1, hT]
        omega
      _ = 2 * O.card := by simp [QB]
  have mem_assigned_of_diff {E G : Finset α} {x : α}
      (hE : E ∈ H) (x3 : x ∈ E) (q8 : x ∈ G) (a6 : (E ∩ G).card = 2)
      (hQ : E \ G ∈ Q) : (⟨E, x⟩ : Σ _ : Finset α, α) ∈ assigned := by
    have ae : E \ G = E \ (E ∩ G) := by
      ext z
      simp only [mem_sdiff, mem_inter]
      tauto
    have hT : (E \ G).card = t - 2 := by
      rw [ae, Qq Zx, k5 E hE, a6]
    have d3 : (E, E \ G) ∈ O := by
      exact Qa.mpr ⟨Zo.mpr ⟨hE, hQ⟩, sdiff_subset, hT⟩
    have hx : x ∈ E \ (E \ G) :=
      mem_sdiff.mpr ⟨x3, λ hx ↦ (mem_sdiff.mp hx).2 q8⟩
    have qg : (⟨(E, E \ G), x⟩ : Σ _ : Finset α × Finset α, α) ∈ triples :=
      QL.mpr ⟨d3, hx⟩
    exact Qp.mpr ⟨_, qg, rfl⟩
  have xq         : remaining.card ≤ (Fintype.card α - 1) := by
    rw [← card_univ, ← Qj (mem_univ v)]
    apply card_le_card_of_injOn (λ a ↦ a.2)
    · intro a ha
      obtain ⟨hE, hx⟩ := QL.mp (Qa.mp ha).1
      exact Qs.mpr ⟨λ a4 ↦ k8 _ hE (a4 ▸ hx), mem_univ _⟩
    · rintro ⟨E, x⟩ ha ⟨G, y⟩ hb a4
      change x = y at a4
      subst y
      obtain ⟨ha, py, wv⟩ := Qa.mp ha
      obtain ⟨hb, hEb, wu⟩ := Qa.mp hb
      obtain ⟨hE, x3⟩ := QL.mp ha
      obtain ⟨hG, q8⟩ := QL.mp hb
      suffices E = G by subst G; rfl
      by_contra a0
      have hx : x ∈ E ∩ G := XC.mpr ⟨x3, q8⟩
      have j6 : 0 < (E ∩ G).card := Qm.mpr ⟨x, hx⟩
      have g6 := i7 E hE G hG a0
      by_cases a6 : (E ∩ G).card = 1
      · have a4 : E ∩ G = {x} := by
          symm
          apply Ql (QW.mpr hx)
          simp [a6]
        exact (mo E hE G hG a0 x a4).elim py hEb
      · have jx : (E ∩ G).card = 2 := by omega
        rcases dx E hE G hG a0 jx with hQ | hQ
        · exact wv (mem_assigned_of_diff hE x3 q8 jx hQ)
        · exact wu (mem_assigned_of_diff hG q8 x3 (by rwa [Zl]) hQ)
  have d5 : incidences ⊆ marked ∪ remaining ∪ assigned := by
    intro a ha
    by_cases hm : a.1.erase a.2 ∈ M
    · exact Qt _ (Qt _ (Qa.mpr ⟨ha, hm⟩))
    by_cases hA : a ∈ assigned
    · exact Qr _ hA
    · exact Qt _ (Qr _ (Qa.mpr ⟨ha, hm, hA⟩))
  calc
    t * H.card = incidences.card := fh.symm
    _ ≤ (marked ∪ remaining ∪ assigned).card := Qb d5
    _ ≤ (marked ∪ remaining).card + assigned.card := Q1 _ _
    _ ≤ M.card + (Fintype.card α - 1) + 2 * O.card := by
      have := Q1 marked remaining
      omega

end Erdos643OffStarLower

namespace Erdos643OffStarProof

open Erdos643StarLinks
open Erdos643CommonFiller
open Erdos643ExceptionalBounds

theorem off_star_bound {n t : ℕ} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (F : Finset (Finset (Fin n))) (hF : F.IsUniform t) (a5 : ¬ F.HasRepeatedDisjointUnion)
    (v : Fin n)
    (b3     : 4 * (4 * t ^ (2 * t)) ^ 2 *
      ((n - 1).choose (t - 1) - (F.filter (λ e ↦ v ∈ e)).card) ≤ n ^ 2) :
    let m := (n - 1).choose (t - 1) - (F.filter (λ e ↦ v ∈ e)).card
    let c := 4 * t ^ (2 * t)
    let k := c * m / n
    t * (F.filter (λ e ↦ v ∉ e)).card ≤ m + (n - 1) + 2 * k * (k + 1) := by
  let H := F.filter (λ e ↦ v ∉ e)
  let M := missingLinks F v t
  let Q := exceptional F v t
  let m := (n - 1).choose (t - 1) - (F.filter (λ e ↦ v ∈ e)).card
  let c := 4 * t ^ (2 * t)
  let k := c * m / n
  let O := (H ×ˢ Q (t - 2)).filter (λ ET ↦ ET.2 ⊆ ET.1 ∧ ET.2.card = t - 2)
  change 4 * c ^ 2 * m ≤ n ^ 2 at b3
  have i5 : 0 < n := by omega
  have yn : 0 < c := by dsimp [c]; positivity
  have ji : M.card = m := by simpa [M, m] using missing_card v hF
  have cm      (i : ℕ) (hi : i ≤ t - 1) :
      (Q i).card * n ^ (t - 1 - i) ≤ c * m := by
    have i8 : (Q i).card * (n - 2 * t).choose (t - 1 - i) ≤
        2 * M.card * (t - 1).choose i := by
      apply exceptional_card_bound (missing_uniform F v t) (exceptional_uniform F v t i)
      intro T hT
      simpa only [Fintype.card_fin] using (Qa.mp hT).2
    rw [ji] at i8
    exact incidence_to_exceptional_bound ht hn hi i8
  have q3 (i : ℕ) (_ : 1 ≤ i) (hi : i ≤ t - 3) : Q i = ∅ := by
    apply Finset.card_eq_zero.mp
    exact exceptional_card_eq_zero i5 yn (by omega) b3 (cm i (by omega))
  have b54 : (Q 2).card ≤ k :=
    exceptional_card_le_div i5 (by omega) (cm 2 (by omega))
  have b55 : (Q (t - 2)).card ≤ k :=
    exceptional_card_le_div i5 (by omega) (cm (t - 2) (by omega))
  have p4 {S T U : Finset (Fin n)} {i : ℕ} (hi : 1 ≤ i) (s0 : i ≤ t - 1)
      (hS : S.card = t - i) (hT : T.card = i) (hU : U.card = i)
      (o4 : v ∉ S) (n6 : v ∉ T) (bg : v ∉ U)
      (s5 : Disjoint S T) (bw : Disjoint S U) (y7 : Disjoint T U)
      (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) : T ∈ Q i ∨ U ∈ Q i := by
    have base {R : Finset (Fin n)} (hvR : v ∉ R) (hR : R.card = i) : R ∈ starLinks v i := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, hR⟩
      intro x hx
      refine Qs.mpr ⟨?_, Q5 _⟩
      rintro rfl
      exact hvR hx
    rcases disjoint_remainders_force_exceptional hi s0 hS hT hU o4 n6 bg
      s5 bw y7 a5 hA hC with h | h
    · exact Or.inl (Qa.mpr ⟨base n6 hT, h⟩)
    · exact Or.inr (Qa.mpr ⟨base bg hU, h⟩)
  have k5 (E) (hE : E ∈ H) : E.card = t := hF E (Qa.mp hE).1
  have k8 (E) (hE : E ∈ H) : v ∉ E := (Qa.mp hE).2
  have d3    (E) (hE : E ∈ H) (G) (hG : G ∈ H) (z5  : E ≠ G) :
      (E ∩ G).card ≤ 2 ∧ ((E ∩ G).Nonempty →
        E \ G ∈ Q (t - (E ∩ G).card) ∨ G \ E ∈ Q (t - (E ∩ G).card)) :=
    Erdos643Intersections.intersection_card_le_two p4 q3
      (Qa.mp hE).1 (Qa.mp hG).1
      (k8 E hE) (k8 G hG) (k5 E hE) (k5 G hG) z5
  have i7 (E) (hE : E ∈ H) (G) (hG : G ∈ H) (z5 : E ≠ G) :
      (E ∩ G).card ≤ 2 :=
    (d3 E hE G hG z5).1
  have mo (E) (hE : E ∈ H) (G) (hG : G ∈ H) (z5 : E ≠ G) (x : Fin n)
      (co : E ∩ G = {x}) : E.erase x ∈ M ∨ G.erase x ∈ M := by
    have a0 : (E ∩ G).Nonempty := co ▸ Finset.singleton_nonempty _
    have h := (d3 E hE G hG z5).2 a0
    have rh : E \ G = E.erase x := by
      rw [← Finset.sdiff_inter_self_left E G, co, Finset.sdiff_singleton_eq_erase]
    have rg : G \ E = G.erase x := by
      rw [← Finset.sdiff_inter_self_right G E, co, Finset.sdiff_singleton_eq_erase]
    have hQM : Q (t - 1) = M := exceptional_full_eq_missing F v t
    rw [co, Finset.card_singleton, rh, rg, hQM] at h
    exact h
  have dx (E) (hE : E ∈ H) (G) (hG : G ∈ H) (z5 : E ≠ G)
      (co : (E ∩ G).card = 2) : E \ G ∈ Q (t - 2) ∨ G \ E ∈ Q (t - 2) := by
    have a0 : (E ∩ G).Nonempty := Qm.mp (by omega)
    simpa only [co] using (d3 E hE G hG z5).2 a0
  have jl : t * H.card ≤ M.card + (n - 1) + 2 * O.card := by
    simpa only [Fintype.card_fin] using
      Erdos643OffStarLower.off_star_incidence_lower v H M (Q (t - 2)) t ht k5 k8 i7 mo dx
  have fq : O.card ≤ (Q (t - 2)).card * ((Q 2).card + 1) := by
    apply Erdos643.card_exceptional_incidences_le H (Q (t - 2)) (Q 2) (t - 2)
    intro T _ hT E hE G hG z5 bv hTG
    have hTI : T ⊆ E ∩ G := Finset.subset_inter bv hTG
    have a6 := i7 E hE G hG z5
    have w5 : T = E ∩ G := Ql hTI (by omega)
    have a0 : (E ∩ G).Nonempty := by rw [← w5]; exact Qm.mp (by omega)
    have hr := (d3 E hE G hG z5).2 a0
    have tz : t - (E ∩ G).card = 2 := by rw [← w5, hT]; omega
    rw [tz] at hr
    simpa only [w5, Finset.sdiff_inter_self_left, Finset.sdiff_inter_self_right] using hr
  have xt : O.card ≤ k * (k + 1) := fq.trans (QK b55 (Xv b54 1))
  change t * H.card ≤ m + (n - 1) + 2 * k * (k + 1)
  rw [ji] at jl
  rw [Nat.mul_assoc]
  exact jl.trans (QV (Qd 2 xt) _)

end Erdos643OffStarProof

open Filter

theorem OMA.offStar : OMA.Exact.H3 := by
  intro t ht
  filter_upwards [eventually_ge_atTop (6 * t)] with n hn
  intro F hF a5 v
  exact Erdos643OffStarProof.off_star_bound ht hn F hF a5 v

end

theorem OMA.solution : OMA.R_Erdos643_erdos_643_variants_exact_t_ge_four_R1.H1 := by
  intro t ht δ hδ
  filter_upwards [Stability.stability_of_star_size OMA.localStars OMA.alignedStars
    OMA.alignedDeficit t ht δ hδ] with n hn
  intro F hF a5 k5
  exact hn F hF a5 (Nat.le_trans (XA _ _) k5)
