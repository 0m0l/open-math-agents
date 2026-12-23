import OMAStatements.S_mo_372475
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

-- Credit: @PianothShaveck
-- Source: https://mathoverflow.net/questions/372475
-- See amp2600's PLAN 1343895. Crux: all permutations of the ends act
-- isometrically, but three marked images determine an algebraic automorphism.
namespace OMA.S_mo_372475
noncomputable section
open HahnSeries
variable {n : ℕ}

private lemma determine {f g : Equiv.Perm Point} (hf : Mobius f) (hg : Mobius g)
    {x y : ℂ} (ne : x ≠ y) (hi : f none = g none) (hx : f (some x) = g (some x))
    (hy : f (some y) = g (some y)) : f = g := by
  obtain ⟨A,B,C,D,_,h⟩ := hf
  obtain ⟨a,b,c,d,_,k⟩ := hg
  let R := fun p : Point => (A*(coord p).1+B*(coord p).2)*(c*(coord p).1+d*(coord p).2) -
    (a*(coord p).1+b*(coord p).2)*(C*(coord p).1+D*(coord p).2)
  have iff (p : Point) : f p = g p ↔ R p = 0 := by
    obtain ⟨l,hl,e₁,e₂⟩ := h p
    obtain ⟨m,hm,e₃,e₄⟩ := k p
    unfold R
    rw [e₁,e₂,e₃,e₄]
    constructor
    · intro he
      rw [he]
      ring
    · intro he
      have z : (coord (f p)).1 * (coord (g p)).2 -
          (coord (g p)).1 * (coord (f p)).2 = 0 := by
        apply (mul_eq_zero.mp (show l*m*((coord (f p)).1 * (coord (g p)).2 -
          (coord (g p)).1 * (coord (f p)).2) = 0 by linear_combination he)).resolve_left
        exact mul_ne_zero hl hm
      cases e : f p <;> cases d' : g p <;> simp [e,d',coord] at z ⊢
      exact sub_eq_zero.mp z
  have hi' := (iff _).mp hi
  have hx' := (iff _).mp hx
  have hy' := (iff _).mp hy
  simp only [R,coord,mul_one,mul_zero,add_zero] at hi' hx' hy'
  have lin : A*d+B*c-a*D-b*C = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(A*d+B*c-a*D-b*C) = 0 by
      linear_combination hx' - hy' - (x^2-y^2)*hi')).resolve_left
    exact sub_ne_zero.mpr ne
  apply Equiv.ext
  rintro (_|z)
  · exact hi
  · apply (iff _).mpr
    simp only [R,coord,mul_one]
    linear_combination hx' + (z^2-x^2)*hi' + (z-x)*lin

private lemma notEmbed (hn : 4 ≤ n) (a : Fin n → ℂ) (ha : Function.Injective a) :
    ¬ Nonempty (AutY n ↪ AutX a) := by
  rintro ⟨e⟩
  let Y : Equiv.Perm (End n) → AutY n := fun σ =>
    ⟨Equiv.optionCongr (Equiv.prodCongr σ (Equiv.refl _)), by
      rintro (_|⟨i,r⟩) (_|⟨j,s⟩) <;> simp [length]⟩
  have yi : Function.Injective Y := by
    intro σ τ h
    apply Equiv.ext
    intro i
    have hh := congrArg (fun u : AutY n => u.val (some (i,⟨1,one_pos⟩))) h
    exact congrArg Prod.fst (Option.some.inj hh)
  choose σ hσ using (fun g => (e (Y g)).property.2)
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let l : Fin n := ⟨3,by omega⟩
  have uniq (g h : Equiv.Perm (End n)) (hi : σ g none = σ h none)
      (hx : σ g (some i) = σ h (some i)) (hy : σ g (some j) = σ h (some j)) : g = h := by
    apply yi
    apply e.injective
    apply Subtype.ext
    apply determine (e (Y g)).property.1 (e (Y h)).property.1
      (ha.ne (show i ≠ j by simp [i,j]))
    · exact (hσ g none).trans ((congrArg (marked a) hi).trans (hσ h none).symm)
    · exact (hσ g (some i)).trans ((congrArg (marked a) hx).trans (hσ h (some i)).symm)
    · exact (hσ g (some j)).trans ((congrArg (marked a) hy).trans (hσ h (some j)).symm)
  have onto := Finite.surjective_of_injective (f := σ)
    (fun g h q => uniq g h (by rw [q]) (by rw [q]) (by rw [q]))
  obtain ⟨g,hg⟩ := onto 1
  obtain ⟨h,hh⟩ := onto (Equiv.swap (some k) (some l))
  have eq := uniq g h (by simp [hg,hh,Equiv.swap_apply_def]) (by simp [hg,hh,Equiv.swap_apply_def,i,k,l])
    (by simp [hg,hh,Equiv.swap_apply_def,j,k,l])
  subst h
  have z := DFunLike.congr_fun (hg.symm.trans hh) (some k)
  simp [k,l] at z

private lemma leading {x : HahnSeries ℝ ℂ} {r : ℝ} (h : x.coeff r ≠ 0)
    (b : ∀ s, s < r → x.coeff s = 0) : x ≠ 0 ∧ x.order = r := by
  have ne := ne_zero_of_coeff_ne_zero h
  exact ⟨ne,le_antisymm (order_le_of_coeff_ne_zero h)
    (le_of_not_gt fun lt => ne (coeff_order_eq_zero.mp (b _ lt)))⟩

private lemma image (a : Fin n → ℂ) (ha : Function.Injective a) :
    tropical a = Set.range (draw (n := n)) := by
  ext w
  constructor
  · rintro ⟨t,h⟩
    by_cases hn : t.order < 0
    · refine ⟨some (none, ⟨-t.order,neg_pos.mpr hn⟩),?_⟩
      funext i
      have e : (t - single 0 (a i)).order = t.order := by
        apply And.right (a := t - single 0 (a i) ≠ 0)
        apply leading
        · rw [coeff_sub, coeff_single_of_ne hn.ne, sub_zero, Ne, coeff_order_eq_zero]
          intro z
          rw [z,order_zero] at hn
          exact lt_irrefl _ hn
        · intro s hs
          rw [coeff_sub, coeff_single_of_ne (hs.trans hn).ne, sub_zero,
            coeff_eq_zero_of_lt_order hs]
      simpa only [draw, neg_neg] using e.symm.trans (h i).2
    have nonneg (i) : 0 ≤ w i := by
      by_contra! hneg
      have l : (t - single 0 (a i)).order < 0 := (h i).2.trans_lt hneg
      apply (h i).1
      rw [← coeff_order_eq_zero, coeff_sub,coeff_single_of_ne l.ne,
        coeff_eq_zero_of_lt_order (l.trans_le (le_of_not_gt hn)),sub_zero]
    have pos (i) (hi : 0 < w i) : t.coeff 0 = a i := by
      have e := coeff_eq_zero_of_lt_order (x := t - single 0 (a i)) (show (0 : ℝ) < (t - single 0 (a i)).order by
        rw [(h i).2]; exact hi)
      rwa [coeff_sub,coeff_single_same,sub_eq_zero] at e
    by_cases hp : ∃ i, 0 < w i
    · obtain ⟨i,hi⟩ := hp
      refine ⟨some (some i,⟨w i,hi⟩),?_⟩
      funext j
      by_cases e : j = i
      · simp [draw,e]
      · simp only [draw, if_neg e]
        exact le_antisymm (nonneg j) (le_of_not_gt fun hj =>
          e (ha ((pos j hj).symm.trans (pos i hi))))
    · exact ⟨none, funext fun i => le_antisymm (nonneg i)
        (le_of_not_gt fun hi => hp ⟨i,hi⟩)⟩
  · rintro ⟨(_|⟨(_|i),r⟩),rfl⟩
    · have : Infinite ℂ := Infinite.of_injective (fun j : ℕ => (j : ℂ)) Nat.cast_injective
      obtain ⟨c,hc⟩ := (Set.finite_range a).exists_notMem
      refine ⟨single 0 c,fun j => ?_⟩
      rw [← single_sub]
      have ne := sub_ne_zero.mpr (show c ≠ a j from fun e => hc ⟨j,e.symm⟩)
      exact ⟨single_ne_zero ne, order_single ne⟩
    · refine ⟨single (-r.val) 1, fun j => ?_⟩
      have lt := neg_lt_zero.mpr r.property
      apply leading (r := -r.val)
      · rw [coeff_sub,coeff_single_same,coeff_single_of_ne lt.ne,sub_zero]
        exact one_ne_zero
      · intro s hs
        rw [coeff_sub,coeff_single_of_ne hs.ne,coeff_single_of_ne (hs.trans lt).ne,sub_zero]
    · refine ⟨single 0 (a i) + single r.val 1, fun j => ?_⟩
      by_cases e : j = i
      · subst j
        simp only [draw,if_true,add_sub_cancel_left]
        exact ⟨single_ne_zero one_ne_zero,order_single one_ne_zero⟩
      · simp only [draw,if_neg e]
        apply leading
        · rw [coeff_sub,coeff_add,coeff_single_same,coeff_single_same,
            coeff_single_of_ne r.property.ne,add_zero]
          exact sub_ne_zero.mpr (ha.ne (Ne.symm e))
        · intro s hs
          rw [coeff_sub,coeff_add,coeff_single_of_ne hs.ne,coeff_single_of_ne hs.ne,
            coeff_single_of_ne (hs.trans r.property).ne,add_zero,sub_zero]

private lemma uniqueRay (hn : 4 ≤ n) : Function.Injective (draw (n := n)) := by
  let z : Fin n := ⟨0,by omega⟩
  rintro (_|⟨(_|i),r⟩) (_|⟨(_|j),s⟩) h
  · rfl
  · have := congrFun h z
    simp [draw,s.property.ne'] at this
  · have := congrFun h j
    simp [draw,s.property.ne] at this
  · have := congrFun h z
    simp [draw,r.property.ne'] at this
  · have e := congrFun h z
    simp only [draw,neg_inj] at e
    rw [Subtype.ext e]
  · have e := congrFun h j
    simp only [draw,if_true] at e
    linarith [r.property,s.property]
  · have := congrFun h i
    simp [draw,r.property.ne'] at this
  · have e := congrFun h i
    simp only [draw,if_true] at e
    linarith [r.property,s.property]
  · have e := congrFun h i
    by_cases eq : i = j
    · subst j
      simp only [draw,if_true] at e
      rw [Subtype.ext e]
    · simp [draw,eq,r.property.ne'] at e

end
end OMA.S_mo_372475
open OMA.S_mo_372475

theorem OMA.solution : type_of% @OMA.S_mo_372475.main := by
  intro n hn a ha
  exact ⟨image a ha,uniqueRay hn,notEmbed hn a ha⟩
