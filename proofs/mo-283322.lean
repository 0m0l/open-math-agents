import OMAStatements.S_mo_283322

open OMA.S_mo_283322

theorem OMA.solution : type_of% @OMA.S_mo_283322.main := by
  intro A _ C G
  have moves (a : A) (x y) (h : Move C G x y) :
      Move C G (twist C a x) (twist C a y) := by
    induction h with
    | add i h x y =>
      simp only [twist, mul_add]
      exact Move.add _ _ _ _
    | boundary w i j hi hj l r b x =>
      simpa only [twist, map_mul, l.natural, r.natural] using
        (Move.boundary (D := C) (G := G) w i j hi hj l r b (C.pull w a * x))
    | modify i j hi hj p beta s x =>
      simpa only [twist, map_mul, p.natural, mul_assoc] using
        (Move.modify (D := C) (G := G) i j hi hj p beta s (C.pull i a * x))
    | swap x y => exact Move.swap _ _
    | assoc x y z => exact Move.assoc _ _ _
    | left z _ ih => exact Move.left _ ih
    | right z _ ih => exact Move.right _ ih
  let act (a : A) : Quot (Move C G) → Quot (Move C G) :=
    Quot.lift (fun x => Quot.mk _ (twist C a x))
      (fun x y h => Quot.sound (moves a x y h))
  have cancel (a b : A) (h : a*b = 1) : Function.LeftInverse (act a) (act b) := by
    have raw (x : SumCycle C) : twist C a (twist C b x) = x := by
      induction x with
      | gen i hi x => simp [twist, ← mul_assoc, ← map_mul, h]
      | plus s t hs ht => simp [twist, hs, ht]
    intro q
    refine Quot.inductionOn q fun x => ?_
    exact congrArg (Quot.mk (Move C G)) (raw x)
  constructor
  · exact fun a x y h => congrArg (act a) h
  · intro u
    exact ⟨⟨act u, act (↑u⁻¹ : A), cancel _ _ u.inv_val, cancel _ _ u.val_inv⟩,
      fun _ => rfl, fun _ => rfl⟩
