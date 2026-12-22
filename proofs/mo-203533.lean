import OMAStatements.S_mo_203533
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

-- Problem source: https://mathoverflow.net/questions/203533
-- Formal statement: formal-conjectures, statements/mo-203533.lean (credit: @LDJAI)
-- Proof credit: @grp06
-- Shortened from #25893. See also #132832 for the reference to Stinson (2011).

open Finset Configuration
open scoped BigOperators

open OMA.S_mo_203533 (contained)

section
variable {P L : Type*} [Fintype L] [Membership P L]

private theorem mem_contained' {S : Finset P} {l : L} :
    l ∈ contained P L S ↔ ∀ p : P, p ∈ l → p ∈ S := by
  classical
  simp [contained]

variable [Fintype P] [ProjectivePlane P L]

private theorem pencil_witness (m : ℕ) (hm : 1 ≤ m)
    (hm' : m ≤ Fintype.card P) :
    ∃ S : Finset P, S.card = m ∧
      (m - 1) / ProjectivePlane.order P L ≤ (contained P L S).card := by
  classical
  let q := ProjectivePlane.order P L
  let j := (m - 1) / q
  have hq : 0 < q := lt_trans Nat.zero_lt_one (ProjectivePlane.one_lt_order P L)
  have hjmul : j * q ≤ m - 1 := Nat.div_mul_le_self _ _
  have hj : j ≤ q + 1 := by
    apply Nat.le_of_mul_le_mul_right _ hq
    have hc : Fintype.card P = q ^ 2 + q + 1 := ProjectivePlane.card_points P L
    have h : m - 1 ≤ q ^ 2 + q := by omega
    exact hjmul.trans (by simpa only [add_mul, one_mul, pow_two] using h)
  obtain ⟨c, _⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  let pencil : Finset L := univ.filter (fun l : L => c ∈ l)
  have hpencil : pencil.card = q + 1 := by
    simpa only [pencil, lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      using ProjectivePlane.lineCount_eq L c
  obtain ⟨A, hA, hAj⟩ := Finset.exists_subset_card_eq (hj.trans_eq hpencil.symm)
  let off (l : L) : Finset P := (univ.filter (fun p : P => p ∈ l)).erase c
  have hcard (l : L) (hl : l ∈ A) : (off l).card = q := by
    have hline : (univ.filter (fun p : P => p ∈ l)).card = q + 1 := by
      simpa only [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
        using ProjectivePlane.pointCount_eq P l
    have hc : c ∈ univ.filter (fun p : P => p ∈ l) :=
      mem_filter.mpr ⟨mem_univ c, (mem_filter.mp (hA hl)).2⟩
    simp only [off, card_erase_of_mem hc, hline, Nat.add_sub_cancel]
  -- An upper bound suffices since we can enlarge the union to any feasible size.
  have hsize : (insert c (A.biUnion off)).card ≤ m := by
    apply (card_insert_le _ _).trans
    have hcover : (A.biUnion off).card ≤ j * q := by
      rw [← hAj, ← sum_const_nat hcard]
      exact card_biUnion_le
    omega
  obtain ⟨S, hUS, hSm⟩ := Finset.exists_superset_card_eq hsize hm'
  refine ⟨S, hSm, ?_⟩
  change j ≤ (contained P L S).card
  rw [← hAj]
  apply card_le_card
  intro l hl
  apply mem_contained'.mpr
  intro p hpl
  apply hUS
  by_cases hp : p = c
  · simp [hp]
  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨l, hl, by simp [off, hp, hpl]⟩)

private theorem incidence_bound (S : Finset P) :
    (contained P L S).card * (ProjectivePlane.order P L + 1)^2 ≤
      S.card * (ProjectivePlane.order P L + (contained P L S).card) := by
  classical
  let q := ProjectivePlane.order P L
  let B := contained P L S
  let w (p : P) (l : L) : ℕ := if p ∈ l then 1 else 0
  let r (p : P) : ℕ := ∑ l ∈ B, w p l
  have hcol (l : L) (hl : l ∈ B) : (∑ p ∈ S, w p l) = q + 1 := by
    have hfilter : S.filter (fun p : P => p ∈ l) = univ.filter (fun p : P => p ∈ l) := by
      ext p
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun hp => ⟨(mem_contained'.mp hl) p hp, hp⟩⟩
    unfold w
    rw [← Finset.card_filter (fun p : P => p ∈ l), hfilter]
    simpa only [pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      using ProjectivePlane.pointCount_eq P l
  have hfirst : (∑ p ∈ S, r p) = B.card * (q + 1) := by
    change (∑ p ∈ S, ∑ l ∈ B, w p l) = _
    rw [sum_comm]
    exact sum_const_nat hcol
  have hpair (l : L) (hl : l ∈ B) (k : L) :
      (∑ p ∈ S, w p l * w p k) = 1 + (if l = k then q else 0) := by
    by_cases hlk : l = k
    · subst k
      rw [if_pos (rfl : l = l)]
      calc
        (∑ p ∈ S, w p l * w p l) = ∑ p ∈ S, w p l := by
          apply sum_congr rfl
          intro p _
          by_cases hp : p ∈ l <;> simp [w, hp]
        _ = q + 1 := hcol l hl
        _ = 1 + q := Nat.add_comm _ _
    · obtain ⟨c, hc, hunique⟩ := HasPoints.existsUnique_point P L l k hlk
      have hcS : c ∈ S := (mem_contained'.mp hl) c hc.1
      simp only [if_neg hlk, add_zero]
      rw [sum_eq_single c]
      · simp [w, hc.1, hc.2]
      · intro p _ hpc
        by_cases hp : p ∈ l
        · have hpk : p ∉ k := fun hpk => hpc (hunique p ⟨hp, hpk⟩)
          simp [w, hp, hpk]
        · simp [w, hp]
      · exact fun h => (h hcS).elim
  have hsecond : (∑ p ∈ S, r p ^ 2) = B.card * (q + B.card) := by
    calc
      (∑ p ∈ S, r p ^ 2) = ∑ p ∈ S, ∑ l ∈ B, ∑ k ∈ B, w p l * w p k := by
        apply sum_congr rfl
        intro p _
        simp only [r, pow_two, sum_mul, mul_sum]
        exact sum_comm
      _ = ∑ l ∈ B, ∑ k ∈ B, ∑ p ∈ S, w p l * w p k := by
        rw [sum_comm]
        exact sum_congr rfl (fun l _ => sum_comm)
      _ = B.card * (q + B.card) := by
        apply sum_const_nat
        intro l hl
        simp_rw [hpair l hl]
        rw [sum_add_distrib, ← card_eq_sum_ones, sum_ite_eq, if_pos hl, add_comm]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := r)
  rw [hfirst, hsecond] at hcs
  change B.card * (q + 1)^2 ≤ S.card * (q + B.card)
  by_cases hf : B.card = 0
  · simp [hf]
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hf)
    calc
      B.card * (B.card * (q + 1)^2) = (B.card * (q + 1))^2 := by ring
      _ ≤ S.card * (B.card * (q + B.card)) := hcs
      _ = B.card * (S.card * (q + B.card)) := by ring

end

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_203533.main := by
  classical
  intro P L _ _ _ _
  dsimp only
  intro m hm hm'
  let q := ProjectivePlane.order P L
  change m ≤ q^2 + q + 1 at hm'
  have hmP : m ≤ Fintype.card P := by
    rw [ProjectivePlane.card_points P L]
    exact hm'
  obtain ⟨W, hW, hWbound⟩ := pencil_witness (L := L) m hm hmP
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (powersetCard m (univ : Finset P))
    (fun U => (contained P L U).card) ⟨W, mem_powersetCard_univ.mpr hW⟩
  let f := (contained P L S).card
  have hlo : (m - 1) / q ≤ f := hWbound.trans (hmax W (mem_powersetCard_univ.mpr hW))
  have hup : f * (q + 1)^2 ≤ m * (q + f) := by
    simpa only [f, q, mem_powersetCard_univ.mp hS] using incidence_bound (L := L) S
  refine ⟨f, ⟨⟨S, mem_powersetCard_univ.mp hS, rfl⟩, ?_⟩, hlo, hup, ?_⟩
  · rintro t ⟨U, hU, rfl⟩
    exact hmax U (mem_powersetCard_univ.mpr hU)
  intro T hT hTq hTm
  change T * q ≤ m at hTq
  change T * m ≤ q^2 at hTm
  change (T - 1) * m ≤ T * (q * f) ∧ (T - 1) * (q * f) ≤ T * m
  have hq : 0 < q := lt_trans Nat.zero_lt_one (ProjectivePlane.one_lt_order P L)
  have hfloor : m ≤ q * f + q := by
    have hd := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_of_le hlo)
    rw [Nat.succ_mul, Nat.mul_comm f q] at hd
    omega
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ T by omega)
  rw [Nat.add_sub_cancel_left]
  constructor
  · nlinarith only [Nat.mul_le_mul_left (1 + u) hfloor, hTq]
  · have hu : f * q^2 ≤ m * (q + f) :=
      (Nat.mul_le_mul_left f (Nat.pow_le_pow_left (Nat.le_succ q) 2)).trans hup
    apply Nat.le_of_mul_le_mul_right _ hq
    nlinarith only [Nat.mul_le_mul_left (1 + u) hu, Nat.mul_le_mul_right f hTm]
