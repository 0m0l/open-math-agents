import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-! The order-six nonexistence theorem of Bruck and Ryser. We use the binary
obstruction of Assmus and Maher (Nonexistence Proofs for Projective Designs,
1978, doi:10.1080/00029890.1978.11994535) in terms of point subsets.
Incidence moments control which cardinalities pass all parity checks. Toggling
a failed line cancels the two associated terms of the weight sum. -/

namespace OrderSixBinary
open Finset Configuration
variable {P L : Type*} [Fintype P] [Fintype L] [Membership P L] [ProjectivePlane P L]
private abbrev R := ZMod 8

noncomputable def row (l : L) : Finset P := by classical exact univ.filter (· ∈ l)

private lemma count_filter {α : Type*} [Fintype α] (f : α → Prop) [DecidablePred f] :
    (univ.filter f).card = Nat.card {x // f x} := by
  classical
  rw [Nat.card_eq_fintype_card,← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.refl α).subtypeEquiv (by simp))

theorem incidence [DecidableEq P] (h : ProjectivePlane.order P L = 6) :
    Fintype.card P = 43 ∧ (∀ l : L, (row l : Finset P).card = 7) ∧
    (∀ l m : L, ((row l ∩ row m : Finset P).card)%2=1) ∧
    ∀ s : Finset P, (∀ l : L, (s ∩ row l).card%2=s.card%2) → s.card%4=0 ∨ s.card%4=3 := by
  classical
  have cp : Fintype.card P = 43 := by rw [ProjectivePlane.card_points (P:=P) L,h]; decide
  have cl : Fintype.card L = 43 := by rw [ProjectivePlane.card_lines (L:=L) P,h]; decide
  have size (l : L) : (row l : Finset P).card = 7 :=
    (count_filter (fun p : P => p∈l)).trans ((ProjectivePlane.pointCount_eq P l).trans (by rw [h]))
  refine ⟨cp,size,?_,?_⟩
  · intro l m
    by_cases e : l=m
    · subst m; simp [size]
    · have one : ((row l ∩ row m : Finset P).card)=1 := by
        apply Finset.card_eq_one_iff_existsUnique.mpr
        simpa [row] using HasPoints.existsUnique_point P L l m e
      rw [one]
  intro s parity
  let a (p : P) (l : L) : R := if p∈l then 1 else 0
  let r (l : L) : ℕ := (s ∩ row l).card
  have deg (p : P) : (univ.filter (fun l : L => p∈l)).card = 7 :=
    (count_filter _).trans ((ProjectivePlane.lineCount_eq L p).trans (by rw [h]))
  have col (p : P) : ∑ l, a p l = 7 := by simp [a,deg]
  have pair (p q : P) : ∑ l, a p l * a q l = (if p=q then 6 else 0)+1 := by
    by_cases e : p=q
    · subst q
      have idem (l : L) : a p l * a p l = a p l := by by_cases e : p∈l <;> simp [a,e]
      simp_rw [idem]; rw [col]; decide
    · have one : (univ.filter (fun l : L => p∈l ∧ q∈l)).card=1 := by
        apply Finset.card_eq_one_iff_existsUnique.mpr
        simpa using HasLines.existsUnique_line P L p q e
      have term (l : L) : a p l * a q l = if p∈l ∧ q∈l then 1 else 0 := by
        by_cases hp : p∈l <;> by_cases hq : q∈l <;> simp [a,hp,hq]
      simp [term,one,e]
  have hr (l : L) : (r l : R) = ∑ p∈s, a p l := by
    have hi : s ∩ row l = s.filter (·∈l) := by ext; simp [row]
    simp [r,hi,a]
  -- Count incident point-line pairs and ordered pairs of points on a line.
  have sum1 : ∑ l, (r l : R) = 7*s.card := by
    simp_rw [hr]; rw [sum_comm]; simp [col,mul_comm]
  have sum2 : ∑ l, (r l : R)^2 = 6*s.card+(s.card:R)^2 := by
    simp_rw [hr,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ p∈s, ∑ q∈s, ∑ l, a p l * a q l := sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp [pair,sum_add_distrib]; ring
  let t : Fin 44 := ⟨s.card,by have := s.card_le_univ; omega⟩
  -- An even intersection has square twice itself modulo 8; an odd one has square one.
  have law : ∀ k : Fin 8, ∀ u : Fin 44, k.val%2=u.val%2 →
      (k.val:R)^2 = if u.val%2=0 then 2*(k.val:R) else 1 := by decide +kernel
  have rule (l : L) : (r l:R)^2 = if t.val%2=0 then 2*(r l:R) else 1 := by
    have le : r l ≤ (row l : Finset P).card := card_le_card inter_subset_right
    exact law ⟨r l,by rw [size] at le; omega⟩ t (parity l)
  have cert : ∀ u : Fin 44, 6*(u.val:R)+(u.val:R)^2 =
      (if u.val%2=0 then 2*(7*(u.val:R)) else 43) → u.val%4=0 ∨ u.val%4=3 := by decide +kernel
  apply cert t
  change 6*(s.card:R)+(s.card:R)^2 = _
  rw [← sum2]; simp_rw [rule]
  by_cases z : t.val%2=0
  · simp [z,← mul_sum,sum1,t]
  · simp [z,cl]
end OrderSixBinary

namespace OrderSixSignCancellation

open Finset
open scoped symmDiff

private def weight (k : ℕ) : ℤ :=
  if k % 4 = 0 ∨ k % 4 = 3 then 1 else -1

private theorem card_flip {α : Type*} [DecidableEq α] (s r : Finset α) :
    (s ∆ r).card + 2 * (s ∩ r).card = s.card + r.card := by
  have hu := card_union_add_card_inter s r
  have hs : s ∩ r ⊆ s ∪ r := inter_subset_union
  have hb := card_le_card hs
  rw [symmDiff_eq_sup_sdiff_inf]
  change ((s ∪ r) \ (s ∩ r)).card + 2 * (s ∩ r).card = _
  rw [card_sdiff_of_subset hs]
  omega

private theorem flip_sign {α : Type*} [DecidableEq α] {s r : Finset α}
    (hr : r.card = 7) (h : (s ∩ r).card % 2 ≠ s.card % 2) :
    weight s.card + weight (s ∆ r).card = 0 := by
  have he := card_flip s r
  unfold weight
  split_ifs <;> omega

private theorem signed_total {α : Type*} [Fintype α] (hcard : Fintype.card α = 43) :
    ∑ s ∈ (univ : Finset α).powerset, weight s.card = -4194304 := by
  rw [sum_powerset_apply_card, card_univ, hcard, Nat.choose_eq_fast_choose]
  decide +kernel

/-- An order-six incidence pattern necessarily has a subset with zero parity checks
whose cardinality is 1 or 2 modulo 4. -/
theorem impossible_of_even_checks {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (row : β → Finset α) (hcard : Fintype.card α = 43)
    (hrow : ∀ i, (row i).card = 7)
    (hpair : ∀ i j, (row i ∩ row j).card % 2 = 1)
    (hgood : ∀ s : Finset α, (∀ i, (s ∩ row i).card % 2 = s.card % 2) →
      s.card % 4 = 0 ∨ s.card % 4 = 3) : False := by
  classical
  let checks (s : Finset α) : Finset β := univ.filter (fun i ↦ (s ∩ row i).card % 2 ≠ s.card % 2)
  have stable (s : Finset α) (i : β) : checks (s ∆ row i) = checks s := by
    ext j
    simp only [checks, mem_filter, mem_univ, true_and]
    have h₁ := card_flip s (row i)
    have h₂ := card_flip (s ∩ row j) (row i ∩ row j)
    have h₃ := hpair i j
    have h₄ := hrow i
    have hd : (s ∆ row i) ∩ row j = (s ∩ row j) ∆ (row i ∩ row j) :=
      inf_symmDiff_distrib_right _ _ _
    rw [hd]
    omega
  let allSets := (univ : Finset α).powerset
  have hf (q : Finset β) :
      0 ≤ ∑ s ∈ allSets with checks s = q, weight s.card := by
    rcases q.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · apply sum_nonneg
      intro s hs
      have he := (mem_filter.mp hs).2
      have hp : ∀ j, (s ∩ row j).card % 2 = s.card % 2 := by
        intro j
        by_contra hj
        have hm : j ∈ checks s := by simp [checks, hj]
        simp [he] at hm
      simp [weight, hgood s hp]
    · have hz : ∑ s ∈ allSets with checks s = q, weight s.card = 0 := by
        apply sum_involution (fun s _ ↦ s ∆ row i)
        · intro s hs
          have hm : i ∈ checks s := (mem_filter.mp hs).2.symm ▸ hi
          exact flip_sign (hrow i) (mem_filter.mp hm).2
        · intro s hs hn he
          have hh := card_flip s (row i)
          rw [he, hrow] at hh
          omega
        · intro s hs
          exact mem_filter.mpr ⟨by simp [allSets], (stable s i).trans (mem_filter.mp hs).2⟩
        · intro s hs
          exact symmDiff_symmDiff_cancel_right _ _
      exact hz.ge
  have hn := sum_nonneg (s := (univ : Finset (Finset β))) (fun q _ ↦ hf q)
  rw [sum_fiberwise] at hn
  change 0 ≤ ∑ s ∈ (univ : Finset α).powerset, weight s.card at hn
  rw [signed_total hcard] at hn
  omega

end OrderSixSignCancellation

open Configuration in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H2 := by
  classical
  intro P L _ _ _ pp h
  let : ProjectivePlane P L := pp
  obtain ⟨points,lines,meet,good⟩ := OrderSixBinary.incidence h
  exact OrderSixSignCancellation.impossible_of_even_checks
    (fun l : L => (OrderSixBinary.row l : Finset P)) points lines meet good
