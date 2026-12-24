import OMAStatements.S_mo_89469

/-!
Source: https://mathoverflow.net/questions/89469
Credit: @Kay0k1

Orbits under the coordinate reflection subgroup of the carpet homeomorphism
group. Two points are related by independent coordinate reflections exactly
when all distances to the coordinate midpoints agree. In particular every
pair of cube vertices belongs to one full homeomorphism orbit. The ternary
test uses open middle thirds at every level, so ambiguous endpoints are not
forced. This does not count all orbits under arbitrary homeomorphisms.
-/

open OMA.S_mo_89469

private theorem symmMiddle (m : ℕ) (t : ℝ) : middle m (1-t) ↔ middle m t := by
  induction m generalizing t with
  | zero => simp only [middle]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  | succ m ih =>
    rw [middle, middle, show 3*(1-t) = 1-(3*t-2) by ring,
      show 1-(3*t-2)-1 = 1-(3*t-1) by ring, show 1-(3*t-2)-2 = 1-3*t by ring,
      ih, ih, ih]
    tauto

private theorem vertex {n : ℕ} (hn : 1 < n) (x : ℕ → ℝ)
    (hx : ∀ i, x i = 0 ∨ x i = 1) : x ∈ carpet n := by
  have no (m : ℕ) (t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) : ¬ middle m t := by
    induction m generalizing t with
    | zero => simp only [middle]; rcases ht with h|h <;> rintro ⟨a,b⟩ <;> linarith
    | succ m ih =>
      rw [middle]
      rintro (h|h|h) <;> apply ih _ _ h <;> rcases ht with k|k <;>
        first | left; linarith | right; linarith
  constructor
  · intro i; rcases hx i with h|h <;> simp [h]
  · rintro m ⟨s,hs,hm⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    exact no m (x i) (by rcases hx i with h|h <;> simp [h]) (hm i hi)

theorem OMA.solution : type_of% @OMA.S_mo_89469.main := by
  intro n hn
  have act (s : ℕ → Bool) : ∃ h : carpet n ≃ₜ carpet n, ∀ z, (h z).val = carpetFlip s z.val := by
    have mem (z : carpet n) : carpetFlip s z.val ∈ carpet n := by
      constructor
      · intro i
        obtain ⟨a,b⟩ := z.property.1 i
        simp only [carpetFlip,Set.mem_Icc]; split <;> constructor <;> linarith
      · rintro m ⟨u,hu,h⟩
        refine z.property.2 m ⟨u,hu,?_⟩
        intro i hi
        simpa [carpetFlip,symmMiddle,apply_ite] using h i hi
    let F : carpet n → carpet n := fun z => ⟨carpetFlip s z.val,mem z⟩
    have inv : Function.Involutive F := by
      intro z; apply Subtype.ext; funext i
      cases hs : s i <;> simp [F,carpetFlip,hs]
    have cont : Continuous F := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      have c : Continuous (fun z : carpet n => z.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      cases hs : s i <;> simp only [carpetFlip,hs,Bool.false_eq_true,↓reduceIte]
      · exact c
      · exact continuous_const.sub c
    exact ⟨⟨⟨F,F,inv,inv⟩,cont,cont⟩,fun _ => rfl⟩
  have orbit (x y : carpet n) : (∀ i, |2*x.val i-1| = |2*y.val i-1|) ↔
      ∃ (s : ℕ → Bool) (h : carpet n ≃ₜ carpet n),
        (∀ z, (h z).val = carpetFlip s z.val) ∧ h x = y := by
    classical
    constructor
    · intro eq
      let s := fun i => decide (x.val i ≠ y.val i)
      obtain ⟨h,hh⟩ := act s
      refine ⟨s,h,hh,Subtype.ext ?_⟩
      rw [hh]; funext i
      by_cases e : x.val i = y.val i
      · simp [carpetFlip,s,e]
      · simp [carpetFlip,s,e]
        rcases abs_eq_abs.mp (eq i) with he|he
        · exact (e (by linarith)).elim
        · linarith
    · rintro ⟨s,h,hh,rfl⟩ i
      rw [hh,carpetFlip]; split
      · exact abs_eq_abs.mpr (Or.inr (by ring))
      · rfl
  refine ⟨orbit,?_⟩
  intro x y hx hy
  let a : carpet n := ⟨x,vertex hn x hx⟩
  let b : carpet n := ⟨y,vertex hn y hy⟩
  obtain ⟨_,h,_,he⟩ := (orbit a b).mp (by
    intro i; change |2*x i-1| = |2*y i-1|
    rcases hx i with u|u <;> rcases hy i with v|v <;> norm_num [u,v])
  exact ⟨a,b,h,rfl,rfl,he⟩
