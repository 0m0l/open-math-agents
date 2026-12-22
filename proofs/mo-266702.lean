import OMAStatements.S_mo_266702
import Mathlib

-- Problem: mo-266702
-- Upstream: https://mathoverflow.net/questions/266702
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_266702
open OMA.S_mo_266702

theorem line {L : Type*} [Field L] (φ : L → L)
    (hp : ∀ x y, φ (x + y) = φ x + φ y)
    (hm : ∀ x y, φ (x * y) = φ x * φ y)
    (hi : ∀ x, φ (φ x) = x) (hw : ∃ w, φ w ≠ w)
    (a b : L) (h : ∀ x, a * φ (a * φ x + b) + b = x) :
    (a * φ a = 1 ∧ a * φ b + b = 0) ∧
    (∃ u v : L, u ≠ 0 ∧
      (∀ y, u * φ y + u * v = a * φ (u * y + u * v) + b) ∧
      ∃ ψ : {y : L // φ y = y} → {x : L // a * φ x + b = x},
        Function.Injective ψ ∧ Function.Surjective ψ) := by
  obtain ⟨w, hw⟩ := hw
  have hz : φ 0 = 0 := by simpa using (hp 0 0)
  have ho : φ 1 = 1 := by simpa [hi] using (hm 1 (φ 1)).symm
  let r : L →+* L := ⟨⟨⟨φ, ho⟩, hm⟩, hz, hp⟩
  have hb := h 0
  simp only [hp, hm, hi, mul_zero, zero_add] at hb
  have ha := h 1
  simp only [hp, hm, hi, mul_one, mul_add, add_assoc, hb, add_zero] at ha
  refine ⟨⟨ha, hb⟩, ?_⟩
  have he : ∃ u, u ≠ 0 ∧ a * φ u = u := by
    have hu (z : L) : a * φ (z + a * φ z) = z + a * φ z := by
      rw [hp, hm, hi, mul_add, ← mul_assoc, ha, one_mul, add_comm]
    by_cases h1 : 1 + a * φ 1 = 0
    · simp only [ho, mul_one] at h1
      refine ⟨_, ?_, hu w⟩
      rw [show a = -1 by linear_combination h1, neg_one_mul, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr (Ne.symm hw)
    · exact ⟨_, h1, hu 1⟩
  obtain ⟨u, hu, hua⟩ := he
  let t := w / (w - φ w)
  have ht : φ t + t = 1 := by
    change r (w / (w - φ w)) + t = 1
    rw [map_div₀, map_sub]
    change φ w / (φ w - φ (φ w)) + w / (w - φ w) = 1
    rw [hi, ← neg_sub w (φ w), div_neg, ← neg_div, ← add_div,
      neg_add_eq_sub, div_self (sub_ne_zero.mpr (Ne.symm hw))]
  let v := b * t / u
  have hv : u * v = b * t := mul_div_cancel₀ _ hu
  let g := fun y => u * y + u * v
  have hg (y) : g (φ y) = a * φ (g y) + b := by
    dsimp [g]
    rw [hv, hp, hm, hm, mul_add, ← mul_assoc, hua, ← mul_assoc a,
      show a * φ b = -b by linear_combination hb]
    linear_combination b * ht
  have hin : Function.Injective g := fun _ _ e =>
    mul_left_cancel₀ hu (add_right_cancel e)
  refine ⟨u, v, hu, hg, fun y => ⟨g y, (hg y).symm.trans (congrArg g y.property)⟩,
    fun _ _ e => Subtype.ext (hin (congrArg Subtype.val e)), ?_⟩
  intro x
  let y := (x.val - u * v) / u
  have hy : g y = x.val := by simp [g, y, mul_div_cancel₀ _ hu]
  have hfix : φ y = y := hin (by rw [hg, hy, x.property])
  exact ⟨⟨y, hfix⟩, Subtype.ext hy⟩

end OMA.Aux_mo_266702

open OMA.S_mo_266702

theorem OMA.solution : type_of% @OMA.S_mo_266702.main := by
  refine ⟨fun _ _ => OMA.Aux_mo_266702.line, ?_, ?_⟩
  · intro L inst φ hp hm hi hw n
    induction n with
    | zero =>
      intro a f _ _
      exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Fin.elim0, Subsingleton.elim _ _⟩⟩
    | succ n ih =>
      intro a f hf h
      let F := triFrob φ a f
      let b := f 0 0
      have head (x) : F x 0 = a 0 * φ (x 0) + b := by
        exact congrArg (_ + ·) (hf 0 x 0 (fun j hj => by simp at hj))
      have hh (z : L) : a 0 * φ (a 0 * φ z + b) + b = z := by
        have eq : F (F (fun _ => z)) 0 = z := congrFun (h (fun _ => z)) 0
        rw [head, head] at eq
        exact eq
      obtain ⟨_, _, _, _, e, ei, es⟩ :=
        (OMA.Aux_mo_266702.line φ hp hm hi hw (a 0) b hh).2
      let K := {z : L // φ z = z}
      let c (z : K) (x : Fin n → L) : Fin (n+1) → L := Fin.cons (e z).val x
      let g (z : K) (i : Fin n) (x : Fin n → L) := f i.succ (c z x)
      let G (z : K) := triFrob φ (fun i => a i.succ) (g z)
      have step (z x) : F (c z x) = c z (G z x) := by
        funext i
        cases i using Fin.cases with
        | zero => rw [head]; simpa [c] using (e z).property
        | succ i => simp [F, G, triFrob, g, c]
      have ci (z) : Function.Injective (c z) := by
        intro x y he
        funext i
        simpa [c] using congrFun he i.succ
      have gt (z i x y) (hx : ∀ j : Fin n, j.val < i.val → x j = y j) :
          g z i x = g z i y := by
        apply hf
        intro j
        cases j using Fin.cases with
        | zero => intro; simp [c]
        | succ j =>
          intro hj
          simpa [c] using hx j (Nat.lt_of_succ_lt_succ hj)
      have gi (z x) : G z (G z x) = x := by
        apply ci z
        rw [← step, ← step]
        exact h _
      choose d di ds using fun z => ih _ (g z) (gt z) (gi z)
      let tail (x : Fin (n+1) → K) := fun i : Fin n => x i.succ
      refine ⟨fun x => ⟨c (x 0) (d (x 0) (tail x)).val, ?_⟩, ?_, ?_⟩
      · change F _ = _
        rw [step]
        exact congrArg (c (x 0)) (d (x 0) (tail x)).property
      · intro x y he
        have eq : c (x 0) (d (x 0) (tail x)).val =
            c (y 0) (d (y 0) (tail y)).val := congrArg Subtype.val he
        have h0 : x 0 = y 0 := ei (Subtype.ext (by simpa [c] using congrFun eq 0))
        rw [h0] at eq
        have ht := di (y 0) (Subtype.ext (ci _ eq))
        funext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ i => exact congrFun ht i
      · intro x
        have hx : F x.val = x.val := x.property
        have hx0 := congrFun hx 0
        rw [head] at hx0
        obtain ⟨z, hz⟩ := es ⟨x.val 0, hx0⟩
        let t := fun i : Fin n => x.val i.succ
        have he : c z t = x.val := by
          funext i
          cases i using Fin.cases with
          | zero => exact congrArg Subtype.val hz
          | succ i => simp [c, t]
        have ht : G z t = t := ci z (by rw [← step, he, hx])
        obtain ⟨y, hy⟩ := ds z ⟨t, ht⟩
        refine ⟨Fin.cons z y, Subtype.ext ?_⟩
        change c z (d z (tail (Fin.cons z y))).val = x.val
        have ty : tail (Fin.cons z y) = y := by funext i; simp [tail]
        rw [ty, hy]
        exact he
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    let e : (Fin 2 × Fin 2) ≃
      {p : Fin 4 × Fin 4 // OMA.S_mo_266702.f4F1 p.1 = p.1 ∧
        OMA.S_mo_266702.f4F2 p.1 p.2 = p.2} := Fintype.equivOfCardEq (by decide)
    exact ⟨e, e.injective, e.surjective⟩
