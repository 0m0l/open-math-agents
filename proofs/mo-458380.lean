import OMAStatements.S_mo_458380

/-!
Source: https://mathoverflow.net/questions/458380
Credit: @Kay0k1

Split two-character period model with supplied nonzero eigenperiods. For a single diagonal action, compute invariant coordinates over the fixed scalars, conjugated Frobenius and coordinatewise filtration membership. No construction from torsion lifts or general period ring.
-/

open OMA.S_mo_458380

theorem OMA.solution : type_of% @OMA.S_mo_458380.main := by
  intro B inst g φ a b u v α β hu hv ha hb hp hq x y F
  have inv (r w z : B) (hw : w ≠ 0) (hr : r*g w = w) :
      r*g z = z ↔ g (z/w) = z/w := by
    have e : r*g z = g (z/w)*w := by
      calc
        r*g z = r*g (z/w*w) := by rw [div_mul_cancel₀ z hw]
        _ = g (z/w)*w := by rw [map_mul, mul_left_comm, hr]
    rw [e, ← eq_div_iff hw]
  have frob (w z l : B) (hw : w ≠ 0) (hl : φ w = l*w) : φ z/w = l*φ (z/w) := by
    apply (div_eq_iff hw).2
    calc
      φ z = φ (z/w*w) := by rw [div_mul_cancel₀ z hw]
      _ = l*φ (z/w)*w := by rw [map_mul, hl]; ring
  refine ⟨and_congr (inv a u x hu ha) (inv b v y hv hb), ⟨frob u x α hu hp, frob v y β hv hq⟩, ?_⟩
  simp [div_mul_cancel₀ x hu, div_mul_cancel₀ y hv]
