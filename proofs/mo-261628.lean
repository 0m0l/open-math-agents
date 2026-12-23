import OMAStatements.S_mo_261628
import Mathlib
open OMA.S_mo_261628
private theorem unitCrit (a : H) : IsUnit a ↔ a.toAdd.1 = 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    have h := congrArg (fun x : H => x.toAdd.1) u.val_inv
    change (u.val.toAdd.1 + (↑u⁻¹ : H).toAdd.1) = 0 at h
    omega
  · intro h
    refine ⟨⟨a, Multiplicative.ofAdd (0,-a.toAdd.2), ?_, ?_⟩, rfl⟩ <;> apply Prod.ext 
    · change a.toAdd.1 + 0 = 0; omega
    · change a.toAdd.2 + -a.toAdd.2 = 0; ring
    · change 0 + a.toAdd.1 = 0; omega
    · change -a.toAdd.2 + a.toAdd.2 = 0; ring
private theorem atomCrit (a : H) : Irreducible a ↔ a.toAdd.1 = 1 := by
  constructor
  · intro h
    have hn := h.not_isUnit
    rw [unitCrit] at hn
    by_contra bad
    have eqn : a = Multiplicative.ofAdd (1,(0 : ℤ)) * Multiplicative.ofAdd (a.toAdd.1-1,a.toAdd.2) := by
      apply Prod.ext
      · change a.toAdd.1 = 1 + (a.toAdd.1 - 1); omega
      · change a.toAdd.2 = 0 + a.toAdd.2; simp
    have hh := h.isUnit_or_isUnit eqn
    simp only [unitCrit] at hh
    change 1 = 0 ∨ a.toAdd.1 - 1 = 0 at hh
    omega
  · intro h
    refine ⟨fun hu => by have := (unitCrit a).mp hu; omega, ?_⟩
    intro b c eqn
    have he := congrArg (fun x : H => x.toAdd.1) eqn
    change a.toAdd.1 = b.toAdd.1 + c.toAdd.1 at he
    simp only [unitCrit]; omega
private def atom (z : ℤ) : A := ⟨Multiplicative.ofAdd (1,z), (atomCrit _).mpr rfl⟩
private def shift : W →* W := FreeMonoid.lift (fun a => FreeMonoid.of (atom (a.val.toAdd.2+1)))
private theorem facts (w : W) : (ev w).toAdd.1 = (deg w).toAdd ∧ deg (shift w) = deg w ∧ ev (shift w) = shear (ev w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => decide
  | of_mul x w ih =>
    have hx := (atomCrit _).mp x.property
    simp only [map_mul, ev, deg, shift, FreeMonoid.lift_eval_of] at *
    obtain ⟨h1,h2,h3⟩ := ih
    constructor
    · change x.val.toAdd.1 + _ = 1 + _; omega
    constructor
    · rw [h2]
    · rw [h3]; apply Prod.ext
      · change 1 + _ = x.val.toAdd.1 + _; rw [hx]; rfl
      · change (x.val.toAdd.2 + 1) + ((ev w).toAdd.2 + ((ev w).toAdd.1 : ℤ)) = (x.val.toAdd.2 + (ev w).toAdd.2) + ((x.val.toAdd.1 + (ev w).toAdd.1 : ℕ) : ℤ); rw [hx]; push_cast; ring
theorem OMA.solution : type_of% @OMA.S_mo_261628.main := by
  refine ⟨atomCrit, ?_, ?_, ?_⟩
  · intro a b
    let t : H := Multiplicative.ofAdd (0,b.val.toAdd.2-a.val.toAdd.2)
    obtain ⟨u,hu⟩ := (unitCrit t).mpr rfl
    refine ⟨u, ?_⟩; rw [hu]; apply Prod.ext
    · change a.val.toAdd.1 + 0 = b.val.toAdd.1; rw [(atomCrit _).mp a.property,(atomCrit _).mp b.property]
    · change a.val.toAdd.2 + (b.val.toAdd.2 - a.val.toAdd.2) = b.val.toAdd.2; ring
  · refine ⟨{ toFun := shear, invFun := fun a => Multiplicative.ofAdd (a.toAdd.1,a.toAdd.2-a.toAdd.1), left_inv := ?_, right_inv := ?_, map_mul' := ?_ }, fun _ => rfl⟩
    · intro a; apply Prod.ext <;> simp [shear]
    · intro a; apply Prod.ext <;> simp [shear]
    · intro a b; apply Prod.ext
      · rfl
      · change (a.toAdd.2 + b.toAdd.2) + ((a.toAdd.1 + b.toAdd.1 : ℕ) : ℤ) = (a.toAdd.2 + _) + (b.toAdd.2 + _); push_cast; ring
  · rintro ⟨f, hf, hn⟩
    let w := FreeMonoid.of (atom 0)
    obtain ⟨v,hv⟩ := (Con.mk'_surjective (c := fine)) (f (red.mk' w))
    have h := hn w v (shift v) hv.symm (facts v).2.2 (facts v).2.1
    rw [← hv] at h
    have rel := Quotient.exact h
    have he : ev v = ev (shift v) := rel.2
    rw [(facts v).2.2] at he
    have hz := congrArg (fun x : H => x.toAdd.2) he
    change _ = _ + ((ev v).toAdd.1 : ℤ) at hz
    have hd := (facts v).1
    have hd0 : deg v = 1 := by change (deg v).toAdd = 0; omega
    have hv1 : v = 1 := by
      induction v using FreeMonoid.inductionOn' with
      | one => rfl
      | of_mul x v ih => change (deg (FreeMonoid.of x * v)).toAdd = 0 at hd0; simp [deg] at hd0
    subst v
    have eqw := hf (show f (red.mk' w) = f 1 by simpa using hv.symm)
    have contra : deg w = deg 1 := Quotient.exact eqw
    simpa [w,deg] using contra
