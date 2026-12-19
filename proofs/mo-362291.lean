import OMAStatements.S_mo_362291

/-!
# Disproof of `OMA.S_mo_362291.main`

We disprove `OMA.S_mo_362291.main` by showing that for every odd prime `p`, the upper
triangular unipotent subgroup `H = { !![1, t; 0, 1] | t ∈ ZMod p } ≤ GL_2(ZMod p)` admits
a non-principal 1-cocycle `f : H → (Fin 2 → ZMod p)`.

Explicitly, writing `t = g_{0,1}`, we define `f(g) = (t(t - 1), 2t)`.
* Since `(t₁ + t₂)(t₁ + t₂ - 1) = t₁(t₁ - 1) + (t₂(t₂ - 1) + t₁ · 2t₂)` and
  `2(t₁ + t₂) = 2t₁ + 2t₂`, `f` satisfies the 1-cocycle condition on `H`.
* For any `v = (v₀, v₁)`, the coboundary `(g · v - v)₁` is `(0 · v₀ + 1 · v₁) - v₁ = 0`.
* Evaluating at `u = !![1, 1; 0, 1] ∈ H` yields `(2 : ZMod p) = 0`, contradicting `p.Prime`
  and `p ≠ 2`.
-/

namespace OMA.P_mo_362291

private theorem neg_main : ¬ (type_of% @OMA.S_mo_362291.main) := by
  rintro ⟨p, hp_prime, hp_ne2, hall⟩
  have hp2 : 2 < p := lt_of_le_of_ne hp_prime.two_le hp_ne2.symm
  let H : Subgroup (GL (Fin 2) (ZMod p)) :=
    { carrier := {g | (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 1 ∧
                      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 ∧
                      (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 = 1}
      one_mem' := by simp
      mul_mem' := by
        rintro a b ⟨ha00, ha10, ha11⟩ ⟨hb00, hb10, hb11⟩
        simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨?_, ?_, ?_⟩ <;> simp [ha00, ha10, ha11, hb00, hb10, hb11]
      inv_mem' := by
        rintro g ⟨hg00, hg10, hg11⟩
        let gm : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
        let im : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, -gm 0 1; 0, 1]
        have hmul : gm * im = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [gm, im, Matrix.mul_apply, Fin.sum_univ_two, hg00, hg10, hg11]
        have hginv : ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = im := by
          calc
            ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))
              = ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * 1 := by
                rw [Matrix.mul_one]
            _ = ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * (gm * im) := by
                rw [hmul]
            _ = (((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * gm) * im := by
                rw [Matrix.mul_assoc]
            _ = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) * im := by
                have hinv : ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * gm = 1 :=
                  Units.inv_mul g
                rw [hinv]
            _ = im := Matrix.one_mul im
        simp [hginv, im] }
  let f : H → (Fin 2 → ZMod p) := fun g =>
    let t : ZMod p := (g.1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1
    ![t * (t - 1), 2 * t]
  have hf : ∀ g h : H,
      f (g * h) = f g + Matrix.mulVec ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) (f h) := by
    intro g h
    rcases g.2 with ⟨hg00, hg10, hg11⟩
    rcases h.2 with ⟨hh00, hh10, hh11⟩
    have hgh01 :
        (((g * h : H) : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 =
          (g.1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 +
            (h.1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 := by
      rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hg00, hh11]
      ring
    have hf0 : ∀ x : H, f x 0 =
        (x.1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 *
          ((x.1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 - 1) := fun _ => rfl
    have hf1 : ∀ x : H, f x 1 =
        2 * (x.1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 := fun _ => rfl
    have h0 : f (g * h) 0 = (f g + Matrix.mulVec ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) (f h)) 0 := by
      rw [hf0 (g * h), Pi.add_apply, hf0 g, hgh01, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        hf0 h, hf1 h]
      simp only [hg00]
      ring
    have h1 : f (g * h) 1 = (f g + Matrix.mulVec ((g : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) (f h)) 1 := by
      rw [hf1 (g * h), Pi.add_apply, hf1 g, hgh01, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        hf0 h, hf1 h]
      simp only [hg10, hg11]
      ring
    ext i
    fin_cases i <;> [exact h0; exact h1]
  rcases hall H f hf with ⟨v, hv⟩
  let uMat : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 0, 1]
  let uInv : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, -1; 0, 1]
  have hu1 : uMat * uInv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uMat, uInv, Matrix.mul_apply, Fin.sum_univ_two]
  have hu2 : uInv * uMat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uMat, uInv, Matrix.mul_apply, Fin.sum_univ_two]
  let u : GL (Fin 2) (ZMod p) := ⟨uMat, uInv, hu1, hu2⟩
  have hu_mem : u ∈ H := by
    simp [H, u, uMat]
  let uH : H := ⟨u, hu_mem⟩
  have h1 := congrFun (hv uH) 1
  have hlhs : f uH 1 = (2 : ZMod p) := by
    simp [f, uH, u, uMat]
  have hrhs :
      (Matrix.mulVec ((uH : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) v - v) 1 = 0 := by
    simp [uH, u, uMat, dotProduct, Fin.sum_univ_two]
  have h2zero : (2 : ZMod p) = 0 := hlhs.symm.trans (h1.trans hrhs)
  have hval := congrArg ZMod.val h2zero
  have : NeZero p := ⟨by omega⟩
  have h2cast : ((2 : ℕ) : ZMod p).val = 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp2]
  have h2eq : (2 : ZMod p) = ((2 : ℕ) : ZMod p) := by norm_num
  rw [h2eq, h2cast, ZMod.val_zero] at hval
  omega

end OMA.P_mo_362291

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362291.main) := OMA.P_mo_362291.neg_main
