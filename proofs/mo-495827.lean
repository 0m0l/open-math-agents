import OMAStatements.S_mo_495827

open OMA.S_mo_495827 FixedLine PowerSeries

namespace OMA.P_mo_495827

noncomputable def finiteLift {ι : Type} [Fintype ι] (e : ι → ℤ) (f : ι → ℂ) :
    overlap := by
  classical
  refine ⟨Function.extend e f 0, fun x _ => ?_⟩
  apply summable_of_ne_finset_zero (s := Finset.univ.image e)
  intro i hi
  rw [Function.extend_apply' (f := e) f 0 i (by simpa using hi)]
  simp

theorem matching_zero {n : ℕ} (a : H0 n) (i : ℤ)
    (h : n ≠ 0 ∨ i ≠ 0) : a.val.val i = 0 := by
  have hu : a.val ∈ U := a.property.1
  have hv : a.val ∈ V n := a.property.2
  by_cases hi : i < 0
  · exact hu i hi
  · apply hv i
    change -(n : ℤ) - i < 0
    rcases h with h | h <;> omega

noncomputable def hzero (n : ℕ) : H0 n ≃ₗ[ℂ] (Fin (if n = 0 then 1 else 0) → ℂ) := by
  let f : H0 n →ₗ[ℂ] (Fin (if n = 0 then 1 else 0) → ℂ) :=
    { toFun := fun a _ => a.val.val 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases h : n = 0 ∧ i = 0
    · obtain ⟨hn, rfl⟩ := h
      exact congrFun hab ⟨0, by simp [hn]⟩
    · have h' : n ≠ 0 ∨ i ≠ 0 := by tauto
      rw [matching_zero a i h', matching_zero b i h']
  · intro g
    by_cases hn : n = 0
    · subst n
      let g' : Fin 1 → ℂ := g
      let a := finiteLift (fun _ : Fin 1 => (0 : ℤ)) g'
      have hz (i : ℤ) (hi : i ≠ 0) : a.val i = 0 := by
        change Function.extend (fun _ : Fin 1 => (0 : ℤ)) g' 0 i = 0
        rw [Function.extend_apply' (f := fun _ : Fin 1 => (0 : ℤ)) g' 0 i (by simp [Ne.symm hi])]
        rfl
      refine ⟨⟨a, ⟨fun i hi => hz i (by change i < 0 at hi; omega),
        fun i hi => hz i (by change -(0 : ℤ) - i < 0 at hi; omega)⟩⟩, ?_⟩
      funext j
      change Function.extend (fun _ : Fin 1 => (0 : ℤ)) g' 0 0 = g' j
      exact (show Function.Injective (fun _ : Fin 1 => (0 : ℤ)) from
        fun _ _ _ => Subsingleton.elim _ _).extend_apply g' 0 j
    · refine ⟨0, ?_⟩
      funext j
      have hj := j.isLt
      simp [hn] at hj

def middle (n : ℕ) (j : Fin (n - 1)) : ℤ := -(j.val : ℤ) - 1

noncomputable def evalMiddle (n : ℕ) : overlap →ₗ[ℂ] (Fin (n - 1) → ℂ) where
  toFun a j := a.val (middle n j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def cut (s : Set ℤ) (a : overlap) : overlap := by
  refine ⟨s.indicator a.val, fun x hx => ?_⟩
  have h : Summable (fun i : ℤ => a.val i * x ^ i) := a.property x hx
  have he : (fun i : ℤ => s.indicator a.val i * x ^ i) =
      s.indicator (fun i : ℤ => a.val i * x ^ i) := by
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  rw [he]
  exact h.indicator s

theorem middle_ker (n : ℕ) : (evalMiddle n).ker = boundaries n := by
  apply le_antisymm
  · intro a ha
    let s : Set ℤ := {i | 0 ≤ i}
    refine Submodule.mem_sup.mpr ⟨cut s a, ?_, cut sᶜ a, ?_, ?_⟩
    · intro i hi
      change i < 0 at hi
      exact Set.indicator_of_notMem (by show ¬ 0 ≤ i; omega) _
    · intro i hi
      change -(n : ℤ) - i < 0 at hi
      change sᶜ.indicator a.val i = 0
      by_cases hj : 0 ≤ i
      · exact Set.indicator_of_notMem (by simpa [s] using hj) _
      · rw [Set.indicator_of_mem (show i ∈ sᶜ from hj)]
        let j : Fin (n - 1) := ⟨(-i - 1).toNat, by omega⟩
        have he : middle n j = i := by
          dsimp [middle, j]
          omega
        have hz := congrFun (LinearMap.mem_ker.mp ha) j
        change a.val (middle n j) = 0 at hz
        rwa [he] at hz
    · apply Subtype.ext
      funext i
      change s.indicator a.val i + sᶜ.indicator a.val i = a.val i
      by_cases hi : i ∈ s <;> simp [hi]
  · apply sup_le
    · intro a ha
      apply LinearMap.mem_ker.mpr
      funext j
      exact ha _ (by change middle n j < 0; unfold middle; omega)
    · intro a ha
      apply LinearMap.mem_ker.mpr
      funext j
      have hj := j.isLt
      apply ha
      change -(n : ℤ) - middle n j < 0
      unfold middle
      omega

noncomputable def hone (n : ℕ) : H1 n ≃ₗ[ℂ] (Fin (n - 1) → ℂ) := by
  have he : Function.Injective (middle n) := by
    intro j k h
    apply Fin.ext
    dsimp [middle] at h
    omega
  have hf : Function.Surjective (evalMiddle n) := by
    intro f
    exact ⟨finiteLift (middle n) f, funext (he.extend_apply f 0)⟩
  exact (Submodule.quotEquivOfEq _ _ (middle_ker n).symm).trans
    ((evalMiddle n).quotKerEquivOfSurjective hf)

end OMA.P_mo_495827

open OMA.P_mo_495827

theorem OMA.solution : type_of% @OMA.S_mo_495827.main := by
  have ht (n : ℕ) (z : ℂ) :
      LinearMap.trace ℂ (H0 n) (pull n z (H0 n)) = (if n = 0 then 1 else 0) ∧
      LinearMap.trace ℂ (H1 n) (pull n z (H1 n)) = z ^ n * ((n - 1 : ℕ) : ℂ) := by
    letI : Module.Free ℂ (H0 n) := Module.Free.of_equiv (hzero n).symm
    letI : Module.Finite ℂ (H0 n) :=
      Module.Finite.of_surjective (hzero n).symm.toLinearMap (hzero n).symm.surjective
    letI : Module.Finite ℂ (H1 n) :=
      Module.Finite.of_surjective (hone n).symm.toLinearMap (hone n).symm.surjective
    have htrace := LinearMap.trace_id ℂ (H0 n)
    simp only [pull, map_smul, htrace, LinearMap.trace_id, smul_eq_mul,
      (hzero n).finrank_eq, (hone n).finrank_eq, Module.finrank_fin_fun, and_true]
    by_cases h : n = 0 <;> simp_all
  have hc (n : ℕ) : coeff n (character H1) = ((n - 1 : ℕ) : ℂ) := by
    simpa [character] using (ht n 1).2
  have hc0 : constantCoeff (character H1) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hc]
    simp
  have hp : character H1 * (1 - X)^2 = X^2 := by
    rw [pow_two, ← mul_assoc, mul_sub, mul_one]
    ext k
    obtain _ | _ | _ | k := k <;>
      simp [mul_sub, coeff_zero_mul_X, coeff_succ_mul_X, hc, hc0, coeff_X_pow,
        Nat.succ_sub_one, Nat.cast_succ] <;> ring
  refine ⟨?_, ?_, fun n => ⟨⟨hzero n⟩, ⟨hone n⟩, ht n⟩, ?_, hp, ?_⟩
  · intro a b c hb hc'
    exact ⟨by simp [div_eq_mul_inv, mul_comm], (div_div_div_cancel_right₀ hb a c).symm⟩
  · intro n i x u z hx
    constructor
    · rw [secondExponent, inv_zpow', show - (-(n : ℤ) - i) = i + n by ring,
        zpow_add₀ hx, zpow_natCast, div_pow]
      field_simp
    · simp [pull, mul_pow, smul_eq_mul, mul_left_comm]
  · ext n
    simpa [character, coeff_one] using (ht n 1).1
  · rw [hp]
    intro h
    have hh := congrArg (coeff (R := ℂ) 1) h
    simpa [mul_sub, ← pow_two, coeff_X_pow, coeff_one_X] using hh
