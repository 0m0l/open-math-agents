import OMAStatements.S_oeis_a331921

-- Reduction oeis-a331921.R1
-- Credit: @bravehon8690

namespace OMA.R_oeis_a331921_R1
open OMA.S_oeis_a331921

-- It suffices to rule out escape to infinity along two types of new orbits.
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ IsCyclic (ZMod n)ˣ →
  (∀ j : ℕ, 0 < j → j < n → ∀ i l : ℕ, ¬ Iso (tower n i) (tower j l)) →
  ∃ B : ℕ, Set.Infinite {i : ℕ | Nat.card (tower n i).1 ≤ B}

def H2 : Prop := ∀ n : ℕ, 1 < n → 4 ∣ n → ¬ IsCyclic (ZMod n)ˣ →
  (∀ j : ℕ, 0 < j → j < n → ∀ i l : ℕ, ¬ Iso (tower n i) (tower j l)) →
  ∃ B : ℕ, Set.Infinite {i : ℕ | Nat.card (tower n i).1 ≤ B}

lemma finiteLevel (n : ℕ) [NeZero n] (i : ℕ) : Finite (tower n i).1 := by
  induction i with
  | zero => change Finite (Multiplicative (ZMod n)); infer_instance
  | succ i ih =>
    let _ := (tower n i).2
    change Finite (MulAut (tower n i).1)
    infer_instance

lemma copyIso {X Y : Σ G : Type, Group G} (h : Iso X Y) : Iso Y X := by
  let _ := X.2
  let _ := Y.2
  exact ⟨h.some.symm⟩

lemma joinIso {X Y Z : Σ G : Type, Group G} (h : Iso X Y) (g : Iso Y Z) : Iso X Z := by
  let _ := X.2
  let _ := Y.2
  let _ := Z.2
  exact ⟨h.some.trans g.some⟩

lemma shift {n j i l : ℕ} (e : Iso (tower n i) (tower j l)) (k : ℕ) :
    Iso (tower n (i+k)) (tower j (l+k)) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    let _ := (tower n (i+k)).2
    let _ := (tower j (l+k)).2
    exact ⟨MulAut.congr ih.some⟩

lemma inheritPeriod {n j i l : ℕ} (e : Iso (tower n i) (tower j l))
    (h : ∃ m r : ℕ, 0 < r ∧ Iso (tower j (m+r)) (tower j m)) :
    ∃ m r : ℕ, 0 < r ∧ Iso (tower n (m+r)) (tower n m) := by
  obtain ⟨m,r,hr,f⟩ := h
  refine ⟨i+m,r,hr,?_⟩
  have t := shift f l
  rw [show m+r+l=l+(m+r) by omega,show m+l=l+m by omega] at t
  rw [Nat.add_assoc]
  exact joinIso (shift e (m+r)) (joinIso t (copyIso (shift e m)))

lemma repeatOfBound (n : ℕ) [NeZero n] (B : ℕ)
    (h : Set.Infinite {i : ℕ | Nat.card (tower n i).1 ≤ B}) :
    ∃ m r : ℕ, 0 < r ∧ Iso (tower n (m+r)) (tower n m) := by
  classical
  obtain ⟨b,hb⟩ : ∃ b : Fin (B+1), Set.Infinite {i : ℕ | Nat.card (tower n i).1 = b.val} := by
    by_contra! bad
    apply h
    apply (Set.finite_iUnion bad).subset
    intro i hi
    exact Set.mem_iUnion.mpr ⟨⟨_,Nat.lt_succ_of_le hi⟩,rfl⟩
  let S := {i : ℕ | Nat.card (tower n i).1 = b.val}
  let _ : Infinite S := Set.infinite_coe_iff.mpr hb
  let e (i : S) : (tower n i.val).1 ≃ Fin b.val := by
    let _ := finiteLevel n i.val
    let _ := Fintype.ofFinite (tower n i.val).1
    exact Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card];exact i.property)
  let table (i : S) (x y : Fin b.val) : Fin b.val :=
    let _ := (tower n i.val).2
    e i ((e i).symm x * (e i).symm y)
  have notInj : ¬ Function.Injective table := by
    intro inj
    exact hb (Set.finite_coe_iff.mp (Finite.of_injective table inj))
  unfold Function.Injective at notInj
  push Not at notInj
  obtain ⟨i,j,eq,ne⟩ := notInj
  have iso : Iso (tower n i.val) (tower n j.val) := by
    let _ := (tower n i.val).2
    let _ := (tower n j.val).2
    refine ⟨{ toEquiv := (e i).trans (e j).symm, map_mul' := ?_ }⟩
    intro x y
    have q := congrFun (congrFun eq (e i x)) (e i y)
    apply (e j).injective
    simpa [table] using q
  have nv : i.val ≠ j.val := fun w => ne (Subtype.ext w)
  rcases lt_or_gt_of_ne nv with a|a
  · exact ⟨i.val,j.val-i.val,by omega,by rw [Nat.add_sub_of_le a.le];exact copyIso iso⟩
  · exact ⟨j.val,i.val-j.val,by omega,by rw [Nat.add_sub_of_le a.le];exact iso⟩

lemma unitsIso (n : ℕ) [NeZero n] :
    Nonempty (MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ) := by
  have h := IsCyclic.mulAutMulEquiv (Multiplicative (ZMod n))
  have c : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]
  rw [c] at h
  exact ⟨h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331921.main := by
  intro oddCase fourCase n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let _ : NeZero n := ⟨by omega⟩
    by_cases one : n = 1
    · subst n
      have u := (unitsIso 1).some.trans (MulEquiv.ofUnique : (ZMod 1)ˣ ≃* Multiplicative (ZMod 1))
      exact ⟨0,1,by decide,⟨u⟩⟩
    by_cases hit : ∃ j : ℕ, 0 < j ∧ j < n ∧ ∃ i l, Iso (tower n i) (tower j l)
    · obtain ⟨j,hj,hjn,i,l,e⟩ := hit
      exact inheritPeriod e (ih j hjn hj)
    push Not at hit
    have noncyc : ¬ IsCyclic (ZMod n)ˣ := by
      intro cyc
      have e := zmodCyclicMulEquiv cyc
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] at e
      have u := (unitsIso n).some.trans e.symm
      exact hit n.totient (Nat.totient_pos.mpr hn) (Nat.totient_lt _ (by omega)) 1 0
        ⟨u⟩
    by_cases odd : Odd n
    · obtain ⟨b,hb⟩ := oddCase n (by omega) odd noncyc hit
      exact repeatOfBound n b hb
    by_cases four : 4 ∣ n
    · obtain ⟨b,hb⟩ := fourCase n (by omega) four noncyc hit
      exact repeatOfBound n b hb
    exfalso
    rw [Nat.odd_iff] at odd
    let j := n/2
    have hj : 0 < j := by unfold j;omega
    have oj : Odd j := by rw [Nat.odd_iff];unfold j;omega
    have eq : n = 2*j := by unfold j;omega
    let _ : NeZero j := ⟨hj.ne'⟩
    have u : (ZMod n)ˣ ≃* (ZMod j)ˣ := by
      rw [eq]
      exact ((Units.mapEquiv (ZMod.chineseRemainder
        (Nat.coprime_two_left.mpr oj)).toMulEquiv).trans .prodUnits).trans .uniqueProd
    have v := ((unitsIso n).some.trans u).trans (unitsIso j).some.symm
    exact hit j hj (by omega) 1 1 ⟨v⟩

end OMA.R_oeis_a331921_R1

