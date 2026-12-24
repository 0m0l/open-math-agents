import OMAStatements.S_mo_362291

open OMA.S_mo_362291

namespace OMA.P_mo_362291

def u {K : Type*} [Field K] (t : K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp [Matrix.det_fin_two_of])

lemma u_val {K : Type*} [Field K] (t : K) :
    (u t : Matrix (Fin 2) (Fin 2) K) = !![1, t; 0, 1] := rfl

def phi (K : Type*) [Field K] : Multiplicative K →* GL (Fin 2) K where
  toFun t := u (Multiplicative.toAdd t)
  map_one' := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u_val, Matrix.one_apply]
  map_mul' t s := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [u_val, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

def c {K : Type*} [Field K] (t : K) : Fin 2 → K :=
  ![t ^ 2 / 2, t]

lemma cocycle {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (t s : K) :
    c (t + s) = c t + Matrix.mulVec (u t : Matrix (Fin 2) (Fin 2) K) (c s) := by
  funext i
  fin_cases i <;> simp [c, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u_val]
  field_simp
  ring

end OMA.P_mo_362291

open OMA.P_mo_362291

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362291.main) := by
  rintro ⟨p, hp, hp2, hall⟩
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  let H := (phi (ZMod p)).range
  let f : H → Fin 2 → ZMod p := fun g =>
    c ((g.val : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1)
  have hf : ∀ g h : H, f (g * h) =
      f g + Matrix.mulVec (g.val : Matrix (Fin 2) (Fin 2) (ZMod p)) (f h) := by
    intro g h
    obtain ⟨t, ht⟩ := g.property
    obtain ⟨s, hs⟩ := h.property
    change u (Multiplicative.toAdd t) = g.val at ht
    change u (Multiplicative.toAdd s) = h.val at hs
    simp only [f, Subgroup.coe_mul, ← ht, ← hs, Matrix.GeneralLinearGroup.coe_mul,
      u_val, Matrix.mul_apply, Fin.sum_univ_two]
    simpa [u_val, add_comm] using cocycle h2 (Multiplicative.toAdd t) (Multiplicative.toAdd s)
  obtain ⟨v, hv⟩ := hall H f hf
  let g : H := ⟨u 1, ⟨Multiplicative.ofAdd 1, rfl⟩⟩
  have he := congrFun (hv g) 1
  simp [g, f, u_val, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at he
