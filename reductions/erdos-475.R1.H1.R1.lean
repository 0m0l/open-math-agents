import OMAReductions.R_erdos_475_R1
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Certificate reduction for small Graham orderings

The two hypotheses are explicit integer coefficient identities for ten polynomials.
The degree bound, arithmetic showing these two coefficients cannot both vanish
at an eligible prime, and the conversion of a nonzero polynomial evaluation
into a valid ordering are proved below. The coefficient formulas are those of
S. Costa and M. A. Pellegrini, *Some new results about a conjecture by Brian Alspach*,
Section 4 (the polynomial f with one extra first variable).
-/

namespace OMA.R_erdos_475_R1_H1_R1
open MvPolynomial
open OMA.S_erdos_475
open scoped BigOperators

private theorem eval_prefix {k p : ℕ} (s : Fin k → ZMod p) (i : Fin k) :
    eval s ((((List.ofFn (fun j : Fin (k) => (X j : MvPolynomial (Fin (k)) (ZMod p)))).take ((i).val+1)).sum)) = ((List.ofFn s).take (i.val+1)).sum := by
  rw [map_list_sum, List.map_take, List.map_ofFn]
  have h : (⇑(eval s) ∘ fun j : Fin k => (X j : MvPolynomial (Fin k) (ZMod p))) = s := by funext j; simp
  rw [h]


private theorem bridge (p m : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hc : A.card = m+1)
    (hA : ∀ a ∈ A, a ≠ 0)
    (t : Fin (m+1) →₀ ℕ) (ht : (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))).coeff t ≠ 0)
    (hdeg : (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))).totalDegree = t.degree) (htk : ∀ i, t i < m+1) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  classical
  obtain ⟨s, hs, hval⟩ := combinatorial_nullstellensatz_exists_eval_nonzero
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))) t ht hdeg (fun _ => A) (by simpa [hc] using htk)
  have hdiff (i j : Fin (m+1)) (hij : i<j) : s j ≠ s i := by
    intro hz
    apply hval
    rw [map_mul,map_prod]
    have h : (∏ a ∈ ((Finset.univ : Finset (Fin ((m+1)) × Fin ((m+1)))).filter (fun ij => ij.1 < ij.2)), eval s (X a.2 - X a.1)) = 0 := by
      apply Finset.prod_eq_zero (i := (i,j))
      · simp [hij]
      · simp [hz]
    rw [h,zero_mul]
  have hinterval (i j : Fin m) (hij : i<j) :
      ((List.ofFn s).take (j.val+2)).sum ≠ ((List.ofFn s).take (i.val+1)).sum := by
    intro hz
    apply hval
    rw [map_mul]
    have h : eval s (∏ a ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)), ((((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((a.2.succ).val+1)).sum) -
        (((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((a.1.castSucc).val+1)).sum))) = 0 := by
      rw [map_prod]
      apply Finset.prod_eq_zero (i := (i,j))
      · simp [hij]
      · change eval s ((((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((j.succ).val+1)).sum) - (((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((i.castSucc).val+1)).sum)) = 0
        rw [map_sub,eval_prefix,eval_prefix]
        change ((List.ofFn s).take (j.val+2)).sum -
          ((List.ofFn s).take (i.val+1)).sum = 0
        rw [hz,sub_self]
    rw [h,mul_zero]
  have hinj : Function.Injective s := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (hdiff i j hij h.symm).elim
    · exact hij
    · exact (hdiff j i hji h).elim
  let l := List.ofFn s
  have hnodup : l.Nodup := (List.nodup_ofFn).2 hinj
  have hsub : l.toFinset ⊆ A := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
    exact hs i
  refine ⟨l,hnodup,Finset.eq_of_subset_of_card_le hsub ?_,?_⟩
  · rw [List.toFinset_card_of_nodup hnodup,hc]
    simp [l]
  · have hl : l.length = m+1 := by simp [l]
    have hinc : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ l.length →
        (l.take a).sum ≠ (l.take b).sum := by
      intro a b ha hab hb
      by_cases hh : b = a+1
      · subst b
        have ha' : a < m+1 := by omega
        have ham : a < l.length := by omega
        have htake := List.take_succ_eq_append_getElem (l := l) (i := a) ham
        rw [htake,List.sum_append,List.sum_singleton]
        intro he
        have hz : l[a] = 0 := by
          have hh' : (l.take a).sum + l[a] = (l.take a).sum + 0 := by simpa using he.symm
          exact add_left_cancel hh'
        have hpos : l[a] = s ⟨a,ha'⟩ := by simp only [l,List.getElem_ofFn]
        exact hA _ (hs ⟨a,ha'⟩) (hpos ▸ hz)
      · let i : Fin m := ⟨a-1,by omega⟩
        let j : Fin m := ⟨b-2,by omega⟩
        have hij : i<j := by change a-1 < b-2; omega
        have hi : i.val+1=a := by dsimp [i]; omega
        have hj : j.val+2=b := by dsimp [j]; omega
        have ho := hinterval i j hij
        rw [hi,hj] at ho
        exact ho.symm
    intro a b ha ha' hb hb' h
    rcases lt_trichotomy a b with hab | he | hba
    · exact (hinc a b ha hab hb' h).elim
    · exact he
    · exact (hinc b a hb hba ha' h.symm).elim

private theorem list_linear {k p : ℕ} [Fact p.Prime] (l : List (MvPolynomial (Fin k) (ZMod p)))
    (hl : ∀ a ∈ l, a.totalDegree ≤ 1) : l.sum.totalDegree ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons]
    exact (totalDegree_add a l.sum).trans (max_le (hl _ (by simp))
      (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))))

private theorem prefix_linear (k p : ℕ) [Fact p.Prime] (i : Fin k) :
    ((((List.ofFn (fun j : Fin (k) => (X j : MvPolynomial (Fin (k)) (ZMod p)))).take ((i).val+1)).sum)).totalDegree ≤ 1 := by
  apply list_linear
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take ha)
  simp [totalDegree_X]


private theorem card_pairs (k : ℕ) : (((Finset.univ : Finset (Fin (k) × Fin (k))).filter (fun ij => ij.1 < ij.2))).card = k.choose 2 := by
  simpa using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin k))))

private theorem degree_upper (m p : ℕ) [Fact p.Prime] :
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))).totalDegree ≤ (m+1).choose 2 + m.choose 2 := by
  classical
  have h1 : (∏ ij ∈ ((Finset.univ : Finset (Fin ((m+1)) × Fin ((m+1)))).filter (fun ij => ij.1 < ij.2)), (X ij.2-X ij.1) : MvPolynomial (Fin (m+1)) (ZMod p)).totalDegree ≤ (m+1).choose 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _ij ∈ ((Finset.univ : Finset (Fin ((m+1)) × Fin ((m+1)))).filter (fun ij => ij.1 < ij.2)), (1:ℕ) := Finset.sum_le_sum fun ij _ =>
        (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))
      _ = _ := by simp [card_pairs]
  have h2 : (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)), ((((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((ij.2.succ).val+1)).sum) -
      (((List.ofFn (fun j : Fin ((m+1)) => (X j : MvPolynomial (Fin ((m+1))) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))).totalDegree ≤ m.choose 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)), (1:ℕ) := Finset.sum_le_sum fun ij _ =>
        (totalDegree_sub _ _).trans (max_le (prefix_linear _ _ _) (prefix_linear _ _ _))
      _ = _ := by simp [card_pairs]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem bridge_of_coefficient (p m : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hc : A.card = m+1)
    (hA : ∀ a ∈ A, a ≠ 0)
    (t : Fin (m+1) →₀ ℕ) (ht : (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum))))).coeff t ≠ 0)
    (hdt : t.degree = (m+1).choose 2 + m.choose 2) (htk : ∀ i, t i < m+1) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  apply bridge p m A hc hA t ht _ htk
  apply le_antisymm ((degree_upper m p).trans_eq hdt.symm)
  by_contra! h
  exact ht (coeff_eq_zero_of_totalDegree_lt h)

private theorem deg_e (k : ℕ) (hk₀ : 3 ≤ k) (hk₁ : k ≤ 12) (j : ℕ) (hj : j=1 ∨ j=2) :
    (Finsupp.onFinset Finset.univ (fun i : Fin (k) => if i.val = j then 0 else (k)-1) (by simp)).degree = k.choose 2 + (k-1).choose 2 := by
  rw [Finsupp.degree_eq_sum]
  rcases hj with rfl | rfl <;> interval_cases k <;>
    norm_num [Finsupp.onFinset_apply, Fin.sum_univ_succ, Nat.choose]

private theorem lt_e (k j : ℕ) (hk : 0 < k) (i : Fin k) : (Finsupp.onFinset Finset.univ (fun i : Fin (k) => if i.val = j then 0 else (k)-1) (by simp)) i < k := by
  simp only [Finsupp.onFinset_apply]
  split <;> omega

private theorem no_both_zeros (k p : ℕ) [Fact p.Prime] (hk : 3 ≤ k) (hK : k ≤ 12) (hp : k < p) :
    ((([1,-1,-1,-4,-28,966,366468,359616276,595372941856,-18128730243333160] : List ℤ)[(k)-3]!) : ZMod p) ≠ 0 ∨ ((([-1,0,1,2,-40,1662,92412,130597656,1404671795722,-46383022877233608] : List ℤ)[(k)-3]!) : ZMod p) ≠ 0 := by
  have hz : (24:ZMod p) ≠ 0 := by
    intro hn
    have hd : p ∣ 24 := Int.natCast_dvd_natCast.mp
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (24:ℤ) p).mp (by simpa using hn))
    have hprime : p.Prime := Fact.out
    have h : p ∣ 2 ∨ p ∣ 3 := by
      rw [show (24:ℕ) = 2^3*3 by decide] at hd
      rcases hprime.dvd_mul.mp hd with ha | ha
      · exact Or.inl (hprime.dvd_of_dvd_pow ha)
      · exact Or.inr ha
    rcases h with h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  have hb (a b l r : ℤ) (hab : l*a+r*b=24) :
      (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 := by
    by_contra! h
    have hmap := congrArg (Int.castRingHom (ZMod p)) hab
    simp [h.1,h.2] at hmap
    exact hz hmap.symm
  interval_cases k
  · change ((1:ℤ) : ZMod p) ≠ 0 ∨ ((-1:ℤ) : ZMod p) ≠ 0
    exact hb (1) (-1) (0) (-24) (by norm_num)
  · change ((-1:ℤ) : ZMod p) ≠ 0 ∨ ((0:ℤ) : ZMod p) ≠ 0
    exact hb (-1) (0) (-24) (0) (by norm_num)
  · change ((-1:ℤ) : ZMod p) ≠ 0 ∨ ((1:ℤ) : ZMod p) ≠ 0
    exact hb (-1) (1) (0) (24) (by norm_num)
  · change ((-4:ℤ) : ZMod p) ≠ 0 ∨ ((2:ℤ) : ZMod p) ≠ 0
    exact hb (-4) (2) (0) (12) (by norm_num)
  · change ((-28:ℤ) : ZMod p) ≠ 0 ∨ ((-40:ℤ) : ZMod p) ≠ 0
    exact hb (-28) (-40) (-18) (12) (by norm_num)
  · change ((966:ℤ) : ZMod p) ≠ 0 ∨ ((1662:ℤ) : ZMod p) ≠ 0
    exact hb (966) (1662) (468) (-272) (by norm_num)
  · change ((366468:ℤ) : ZMod p) ≠ 0 ∨ ((92412:ℤ) : ZMod p) ≠ 0
    exact hb (366468) (92412) (6742) (-26736) (by norm_num)
  · change ((359616276:ℤ) : ZMod p) ≠ 0 ∨ ((130597656:ℤ) : ZMod p) ≠ 0
    exact hb (359616276) (130597656) (9060326) (-24948692) (by norm_num)
  · change ((595372941856:ℤ) : ZMod p) ≠ 0 ∨ ((1404671795722:ℤ) : ZMod p) ≠ 0
    exact hb (595372941856) (1404671795722) (852532033320) (-361347402468) (by norm_num)
  · change ((-18128730243333160:ℤ) : ZMod p) ≠ 0 ∨ ((-46383022877233608:ℤ) : ZMod p) ≠ 0
    exact hb (-18128730243333160) (-46383022877233608) (7651349460641352) (-2990517688693443) (by norm_num)

private theorem map_poly (m p : ℕ) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) ((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ℤ))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.1.castSucc).val+1)).sum)))) = ((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ZMod p))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ZMod p)))).take ((ij.1.castSucc).val+1)).sum)))) := by
  rw [map_mul, map_prod, map_prod]
  congr 1
  · apply Finset.prod_congr rfl
    intro ij hij
    simp
  · apply Finset.prod_congr rfl
    intro ij hij
    simp only [map_sub, map_list_sum, List.map_take, List.map_ofFn]
    have hf : (⇑(MvPolynomial.map (Int.castRingHom (ZMod p))) ∘
        fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) ℤ)) = (fun j => X j) := by
      funext j
      exact MvPolynomial.map_X _ _
    rw [hf]

/-- Coefficient with exponent zero at index 1 and exponent m at all other indices. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 11 →
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ℤ))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.1.castSucc).val+1)).sum))))).coeff (Finsupp.onFinset Finset.univ (fun i : Fin (m+1) => if i.val = 1 then 0 else (m+1)-1) (by simp)) = (([1,-1,-1,-4,-28,966,366468,359616276,595372941856,-18128730243333160] : List ℤ)[(m+1)-3]!)

/-- Coefficient with exponent zero at index 2 and exponent m at all other indices. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 11 →
    (((∏ ij ∈ ((Finset.univ : Finset (Fin (m+1) × Fin (m+1))).filter (fun ij => ij.1 < ij.2)), (X ij.2 - X ij.1 : MvPolynomial (Fin (m+1)) (ℤ))) *
       (∏ ij ∈ ((Finset.univ : Finset (Fin (m) × Fin (m))).filter (fun ij => ij.1 < ij.2)),
          ((((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.2.succ).val+1)).sum) - (((List.ofFn (fun j : Fin (m+1) => (X j : MvPolynomial (Fin (m+1)) (ℤ)))).take ((ij.1.castSucc).val+1)).sum))))).coeff (Finsupp.onFinset Finset.univ (fun i : Fin (m+1) => if i.val = 2 then 0 else (m+1)-1) (by simp)) = (([-1,0,1,2,-40,1662,92412,130597656,1404671795722,-46383022877233608] : List ℤ)[(m+1)-3]!)

theorem main : H1 → H2 → OMA.R_erdos_475_R1.H1 := by
  intro h1 h2 p _ A ha hA hzero
  let m := A.card-1
  have hc : A.card = m+1 := by dsimp [m]; omega
  have hmlo : 2 ≤ m := by omega
  have hmhi : m ≤ 11 := by omega
  have pp : p.Prime := Fact.out
  let _ : NeZero p := ⟨pp.ne_zero⟩
  have hsub : A ⊆ (Finset.univ : Finset (ZMod p)).erase 0 := by
    intro a hmem
    simp [hzero a hmem]
  have hp' : A.card ≤ p-1 := by simpa [ZMod.card] using Finset.card_le_card hsub
  have hp : m+1 < p := by omega
  have hm : 3 ≤ m+1 := by omega
  have hM : m+1 ≤ 12 := by omega
  rcases no_both_zeros (m+1) p hm hM hp with hne | hne
  · apply bridge_of_coefficient p m A hc hzero (Finsupp.onFinset Finset.univ (fun i : Fin (m+1) => if i.val = 1 then 0 else (m+1)-1) (by simp))
    · rw [← map_poly m p, MvPolynomial.coeff_map, h1 m hmlo hmhi]
      exact hne
    · simpa using deg_e (m+1) hm hM 1 (Or.inl rfl)
    · exact lt_e _ _ (by omega)
  · apply bridge_of_coefficient p m A hc hzero (Finsupp.onFinset Finset.univ (fun i : Fin (m+1) => if i.val = 2 then 0 else (m+1)-1) (by simp))
    · rw [← map_poly m p, MvPolynomial.coeff_map, h2 m hmlo hmhi]
      exact hne
    · simpa using deg_e (m+1) hm hM 2 (Or.inr rfl)
    · exact lt_e _ _ (by omega)

end OMA.R_erdos_475_R1_H1_R1
