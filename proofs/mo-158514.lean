import OMAStatements.S_mo_158514
import Mathlib

-- Problem: mo-158514
-- Upstream: https://mathoverflow.net/questions/158514
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_158514
open OMA.S_mo_158514 MvPolynomial

lemma closure {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (k : ℕ) (S T : Set (Fin k → R)) (h : IsDiophantine S) (g : IsDiophantine T) :
    IsDiophantine (S ∩ T) ∧ IsDiophantine (S ∪ T) := by
  obtain ⟨m,P,h⟩ := h
  obtain ⟨n,Q,g⟩ := g
  let A := rename (Fin.append (Fin.castAdd (m+n) : Fin k → _)
    (fun i : Fin m => Fin.natAdd k (Fin.castAdd n i))) P
  let B := rename (Fin.append (Fin.castAdd (m+n) : Fin k → _)
    (fun i : Fin n => Fin.natAdd k (Fin.natAdd m i))) Q
  have ea (x : Fin k → R) (u : Fin m → R) (v : Fin n → R) :
      aeval (Fin.append x (Fin.append u v)) A = aeval (Fin.append x u) P := by
    unfold A
    rw [aeval_rename]
    congr 2
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  have eb (x : Fin k → R) (u : Fin m → R) (v : Fin n → R) :
      aeval (Fin.append x (Fin.append u v)) B = aeval (Fin.append x v) Q := by
    unfold B
    rw [aeval_rename]
    congr 2
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  constructor
  · refine ⟨m+n, A^2+B^2, fun x => ?_⟩
    rw [Set.mem_inter_iff,h,g]
    constructor
    · rintro ⟨⟨u,hu⟩,v,hv⟩
      exact ⟨Fin.append u v, by simp only [map_add,map_pow,ea,eb,hu,hv]; ring⟩
    · rintro ⟨w,hw⟩
      rw [← Fin.append_castAdd_natAdd (f := w), map_add,map_pow,map_pow,ea,eb] at hw
      exact ⟨⟨fun i => w (Fin.castAdd n i),sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aeval (Fin.append x
        (fun i : Fin n => w (Fin.natAdd m i))) Q)])⟩,
        ⟨fun i => w (Fin.natAdd m i),sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (aeval (Fin.append x
        (fun i : Fin m => w (Fin.castAdd n i))) P)])⟩⟩
  · refine ⟨m+n, A*B, fun x => ?_⟩
    rw [Set.mem_union,h,g]
    constructor
    · rintro (⟨u,hu⟩|⟨v,hv⟩)
      · exact ⟨Fin.append u 0, by rw [map_mul,ea,hu,zero_mul]⟩
      · exact ⟨Fin.append 0 v, by rw [map_mul,eb,hv,mul_zero]⟩
    · rintro ⟨w,hw⟩
      rw [← Fin.append_castAdd_natAdd (f := w),map_mul,ea,eb,mul_eq_zero] at hw
      exact hw.imp (fun a => ⟨_,a⟩) (fun b => ⟨_,b⟩)

lemma nz : IsDiophantine {x : Fin 1 → ℚ | x 0 ≠ 0} := by
  refine ⟨1, X (Fin.castAdd 1 (0 : Fin 1)) * X (Fin.natAdd 1 (0 : Fin 1)) - 1, fun x => ?_⟩
  simp only [Set.mem_ofPred_eq,map_sub,map_mul,aeval_X,Fin.append_left,Fin.append_right,
    map_one,sub_eq_zero]
  exact ⟨fun h => ⟨fun _ => (x 0)⁻¹,mul_inv_cancel₀ h⟩,
    fun ⟨_,h⟩ => left_ne_zero_of_mul_eq_one h⟩

lemma nn : IsDiophantine {x : Fin 1 → ℚ | 0 ≤ x 0} := by
  let Y := fun i : Fin 4 => X (R := ℤ) (Fin.natAdd 1 i)
  refine ⟨4, X (Fin.castAdd 4 (0 : Fin 1)) -
    (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2), fun x => ?_⟩
  simp only [Y,Set.mem_ofPred_eq,map_sub,map_add,map_pow,aeval_X,Fin.append_left,
    Fin.append_right,sub_eq_zero]
  constructor
  · intro hx
    let r := x 0
    have hn : 0 ≤ r.num := Rat.num_nonneg.mpr hx
    obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (r.num.toNat * r.den)
    have e : (a : ℚ)^2 + (b : ℚ)^2 + (c : ℚ)^2 + (d : ℚ)^2 =
        (r.num : ℚ) * r.den := by
      have hh := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at hh
      rw [← Int.cast_natCast r.num.toNat, Int.toNat_of_nonneg hn] at hh
      exact hh
    refine ⟨![a / (r.den : ℚ), b / (r.den : ℚ), c / (r.den : ℚ), d / (r.den : ℚ)], ?_⟩
    change r = (a / (r.den : ℚ))^2 + (b / (r.den : ℚ))^2 +
      (c / (r.den : ℚ))^2 + (d / (r.den : ℚ))^2
    rw [div_pow,div_pow,div_pow,div_pow,← add_div,← add_div,← add_div,e]
    have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    exact (Rat.num_div_den r).symm.trans (by field_simp)
  · rintro ⟨y,h⟩
    rw [h]
    positivity

lemma equivD : IsDiophantine IntInRat ↔ IsDiophantine NatInRat := by
  constructor
  · intro h
    have e : NatInRat = IntInRat ∩ {x : Fin 1 → ℚ | 0 ≤ x 0} := by
      ext x
      constructor
      · rintro ⟨n,hn⟩
        exact ⟨⟨n,by simpa using hn⟩,show 0 ≤ x 0 by rw [hn]; positivity⟩
      · rintro ⟨⟨z,hz⟩,hx⟩
        change 0 ≤ x 0 at hx
        rw [hz] at hx
        have hz' : 0 ≤ z := by exact_mod_cast hx
        exact ⟨z.toNat,by rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg hz']⟩
    rw [e]
    exact (closure _ _ _ h nn).1
  · intro h
    let T := {x : Fin 1 → ℚ | -x ∈ NatInRat}
    have t : IsDiophantine T := by
      obtain ⟨m,P,hp⟩ := h
      refine ⟨m,bind₁ (fun i => -X i) P,fun x => ?_⟩
      change -x ∈ NatInRat ↔ _
      rw [hp]
      have E (y : Fin m → ℚ) : (fun i => -Fin.append x y i) = Fin.append (-x) (-y) := by
        funext i
        refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
      simp only [aeval_bind₁,map_neg,aeval_X,E]
      exact ⟨fun ⟨y,hy⟩ => ⟨-y,by simpa using hy⟩,fun ⟨y,hy⟩ => ⟨-y,hy⟩⟩
    have e : IntInRat = NatInRat ∪ T := by
      ext x
      constructor
      · rintro ⟨z,hz⟩
        cases z with
        | ofNat n => exact Or.inl ⟨n,by simpa using hz⟩
        | negSucc n => exact Or.inr ⟨n+1,by simp [hz,Int.negSucc_eq]⟩
      · rintro (⟨n,hn⟩|⟨n,hn⟩)
        · exact ⟨n,by simpa using hn⟩
        · exact ⟨-(n : ℤ),by simpa using congrArg Neg.neg hn⟩
    rw [e]
    exact (closure _ _ _ h t).2

lemma noPoly : ¬ ∃ P : MvPolynomial (Fin 1) ℤ,
    ∀ x : Fin 1 → ℚ, x ∈ IntInRat ↔ aeval x P = (0 : ℚ) := by
  rintro ⟨P,h⟩
  have E (x : Fin 1 → ℚ) : eval x (MvPolynomial.map (algebraMap ℤ ℚ) P) = aeval x P :=
    eval_map _ _ _
  have hz : MvPolynomial.map (algebraMap ℤ ℚ) P = 0 := by
    apply funext_set (fun _ => Set.range (Int.cast : ℤ → ℚ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro x hx
    rw [E,map_zero]
    obtain ⟨z,hz⟩ := hx 0 trivial
    exact (h x).mp ⟨z,hz.symm⟩
  obtain ⟨z,hz'⟩ := (h (fun _ => 1/2)).mpr (by rw [← E,hz,map_zero])
  change (1:ℚ)/2 = z at hz'
  have a : (0 : ℤ) < z := by exact_mod_cast (show (0:ℚ) < z by rw [← hz']; norm_num)
  have b : z < (1 : ℤ) := by exact_mod_cast (show (z:ℚ) < 1 by rw [← hz']; norm_num)
  omega

lemma encode (R : Type) [CommRing R] [Nontrivial R] (k : ℕ) (p : Prop) :
    ∃ Q : MvPolynomial (Fin k) ℤ, p ↔ ∃ x : Fin k → R, aeval x Q = (0 : R) := by
  by_cases hp : p
  · exact ⟨0,fun _ => ⟨0,map_zero _⟩,fun _ => hp⟩
  · exact ⟨1,by simp [hp]⟩

end OMA.Aux_mo_158514

open OMA.Aux_mo_158514 in
theorem OMA.solution : type_of% @OMA.S_mo_158514.main := by
  refine ⟨closure,closure,nz,nn,?_,fun n _ => encode ℤ (n+5) _,equivD,
    fun _ _ _ => ⟨1,encode ℚ 1 _⟩,noPoly⟩
  convert (closure _ _ _ nn nz).1 using 1
  ext x
  change 0 < x 0 ↔ 0 ≤ x 0 ∧ x 0 ≠ 0
  rw [lt_iff_le_and_ne, ne_comm]

