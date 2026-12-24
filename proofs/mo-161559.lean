import OMAStatements.S_mo_161559

open OMA.S_mo_161559

namespace OMA.S_mo_161559.Steel

/-- Every ordinal below the supremum already occurs as a rank. -/
private theorem smallDelta (k : ℕ) : (Set.Iio (delta k)).Countable := by
  refine (Set.countable_range (fun i : Codes k × ℕ => position k i.1 i.2)).mono ?_
  intro a ha
  change a < delta k at ha
  unfold delta at ha
  obtain ⟨⟨p, i⟩, hi⟩ := Ordinal.lt_iSup_iff.mp ha
  have h : a ≤ position k p i := Order.lt_succ_iff.mp hi
  obtain ⟨j, _, hj⟩ := Acc.mem_range_rank_of_le (p.property.2.2.2.apply i) h
  exact ⟨(p,j), hj⟩

private theorem smallStep (P : Preds) (u : Z) (hu : (u : Set Z).Countable) :
    (step P u : Set Z).Countable := by
  have h : ((insert u u : Z) : Set Z).Countable := by
    rw [ZFSet.coe_insert]
    exact hu.insert u
  let _ : Countable ↥(insert u u : Z) := h.to_subtype
  unfold step
  rw [ZFSet.coe_range]
  exact Set.countable_range _

private theorem smallJ (E : O → Preds) (a : O) (ha : (Set.Iio a).Countable) :
    (J E a : Set Z).Countable := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    let _ : Countable (Set.Iio a) := ha.to_subtype
    have h : ∀ b : Set.Iio a, (step (E b.val) (J E b.val) : Set Z).Countable :=
      fun b => smallStep _ _ (ih b.val b.property (ha.mono (Set.Iio_subset_Iio b.property.le)))
    refine (Set.countable_iUnion h).mono ?_
    intro z hz
    change z ∈ J E a at hz
    rw [J, ZFSet.mem_iUnion] at hz
    exact Set.mem_iUnion.mpr hz

private theorem graphInj : Function.Injective graph := by
  intro x y h
  funext i
  have hm : ZFSet.pair (Ordinal.toZFSet i) (Ordinal.toZFSet (x i)) ∈ graph y := by
    rw [← h]
    exact ZFSet.mem_range.mpr ⟨i, rfl⟩
  obtain ⟨j,hj⟩ := ZFSet.mem_range.mp hm
  obtain ⟨hji,hy⟩ := ZFSet.pair_inj.mp hj
  have e : j = i := Nat.cast_injective (Ordinal.toZFSet_injective hji)
  subst j
  exact Nat.cast_injective (Ordinal.toZFSet_injective hy.symm)

private theorem allProject (k : ℕ) (b : Bool) (r : List RealCode) :
    project (.eq (.num 0) (.num 0)) [] k b r := by
  induction k generalizing b r with
  | zero => exact rfl
  | succ k ih =>
    cases b
    · exact ⟨fun _ => 0, ih _ _⟩
    · exact fun _ => ih _ _

private theorem noExtension (n : ℕ) (E : O → Preds) (bold : Bool) :
    ¬ extension n E bold := by
  rintro ⟨P, hP⟩
  have hp : pointclass (n+2) (decide (n % 2 = 1)) bold Set.univ :=
    ⟨.eq (.num 0) (.num 0), [], Or.inr rfl,
      fun _ => iff_of_true (Set.mem_univ _) (allProject _ _ _)⟩
  obtain ⟨_, _, _, _, _, h⟩ := (hP Set.univ).mp hp
  have hc := smallJ E _ (smallDelta (n+2))
  have hr : (Set.range graph).Countable := hc.mono (by
    rintro _ ⟨x,rfl⟩
    exact ((h x).mp (Set.mem_univ x)).1)
  have hu : (Set.univ : Set RealCode).Countable :=
    Set.countable_of_injective_of_countable_image graphInj.injOn
      (by rw [Set.image_univ]; exact hr)
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_subset_range.mp hu
  obtain ⟨i, hi⟩ := hf (Set.mem_univ (fun j => f j j + 1))
  exact Nat.ne_of_lt (Nat.lt_succ_self (f i i)) (congrFun hi i)

end OMA.S_mo_161559.Steel

theorem OMA.solution : type_of% @OMA.S_mo_161559.main := by
  intro n E
  exact ⟨Steel.noExtension n E false, Steel.noExtension n E true⟩
