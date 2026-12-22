import OMAStatements.S_mo_267196

open OMA.S_mo_267196 Polynomial

namespace OMA.P_mo_267196

lemma gA_inl (i : ℕ) : TrivSqZeroExt.inl (X ^ i : ℚ[X]) ∈ gA (2 * (i : ℤ)) :=
  Submodule.subset_span ⟨i, Or.inl ⟨rfl, rfl⟩⟩

lemma gA_inr (i : ℕ) : TrivSqZeroExt.inr (X ^ i : ℚ[X]) ∈ gA (2 * (i : ℤ) + 3) :=
  Submodule.subset_span ⟨i, Or.inr ⟨rfl, rfl⟩⟩

lemma gb0 : (1 : B) ∈ gB 0 :=
  Submodule.subset_span (Or.inl ⟨rfl, rfl⟩)

lemma gb3 (c : ℚ) : TrivSqZeroExt.inr c ∈ gB 3 := by
  have hz : (TrivSqZeroExt.inr 1 : B) ∈ gB 3 :=
    Submodule.subset_span (Or.inr ⟨rfl, rfl⟩)
  simpa using (gB 3).smul_mem c hz

lemma fc_gr (c : ℚ) (n : ℤ) (a : A) (ha : a ∈ gA n) : fc c a ∈ gB n := by
  classical
  unfold gA at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, hi | hi⟩ := ha
    · obtain ⟨rfl, rfl⟩ := hi
      cases i with
      | zero => simpa [fc] using gb0
      | succ i => simp [fc]
    · obtain ⟨rfl, rfl⟩ := hi
      cases i with
      | zero => simpa [fc] using gb3 c
      | succ i => simp [fc]
  | zero => simp
  | add a b ha hb ih ja => simpa only [map_add] using (gB n).add_mem ih ja
  | smul r a ha ih => simpa only [map_smul] using (gB n).smul_mem r ih

lemma chainh (c c' : ℚ) :
    ∃ h : A →ₗ[ℚ] B, (∀ n : ℤ, ∀ a ∈ gA n, h a ∈ gB (n - 1)) ∧
      ∀ a, h (dA a) = fc c a - fc c' a := by
  let h : A →ₗ[ℚ] B :=
    { toFun := fun a => TrivSqZeroExt.inr ((c - c') * a.fst.coeff 2)
      map_add' := by intros; ext <;> simp [mul_add]
      map_smul' := by intros; ext <;> simp [mul_left_comm] }
  refine ⟨h, ?_, ?_⟩
  · intro n a ha
    classical
    unfold gA at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, hi | hi⟩ := ha
      · obtain ⟨rfl, rfl⟩ := hi
        by_cases he : i = 2
        · subst i
          simpa [h] using gb3 (c - c')
        · simp [h, coeff_X_pow, Ne.symm he]
      · obtain ⟨rfl, rfl⟩ := hi
        simp [h]
    | zero => simp
    | add a b ha hb ih ja => simpa only [map_add] using (gB (n - 1)).add_mem ih ja
    | smul r a ha ih => simpa only [map_smul] using (gB (n - 1)).smul_mem r ih
  · intro a
    have hcoeff : (a.snd * X ^ 2).coeff 2 = a.snd.eval 0 := by
      rw [← coeff_zero_eq_eval_zero]
      exact coeff_mul_X_pow _ 2 0
    ext <;> simp [h, dA, fc, hcoeff] <;> ring

lemma gr2 (r : PF) (hr : r ∈ gR 2) : r = 0 := by
  have he : {r : PF | ∃ k : ℕ, ((2 : ℤ) = 0 ∧ r = X ^ k) ∨
    ((2 : ℤ) = 1 ∧ r = X ^ k * C sE) ∨
    ((2 : ℤ) = 3 ∧ r = X ^ k * C yE) ∨
    ((2 : ℤ) = 4 ∧ r = X ^ k * C (sE * yE))} = ∅ := by
    ext r
    simp
  simpa [gR, he] using hr

lemma coeff_gr3 (r : PF) (hr : r ∈ gR 3) (k : ℕ) :
    ∃ q : ℚ, r.coeff k = q • yE := by
  classical
  unfold gR at hr
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i, hi⟩ := hr
    norm_num at hi
    subst r
    by_cases he : k = i
    · exact ⟨1, by simp [coeff_mul_C, coeff_X_pow, he]⟩
    · exact ⟨0, by simp [coeff_mul_C, coeff_X_pow, he]⟩
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb ia ib =>
    obtain ⟨q, hq⟩ := ia
    obtain ⟨v, hv⟩ := ib
    exact ⟨q + v, by simp [hq, hv, add_smul]⟩
  | smul t a ha ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨t * q, by simp [hq, mul_smul]⟩

lemma sy_ne : sE * yE ≠ 0 := by
  intro h
  let d : Module.Dual ℚ (Fin 2 → ℚ) := LinearMap.proj 1
  have hc := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℚ (Fin 2 → ℚ))) d) h
  change CliffordAlgebra.contractLeft d
    (CliffordAlgebra.ι 0 (Pi.single 1 1) * CliffordAlgebra.ι 0 (Pi.single 0 1)) = _ at hc
  simp [CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, d] at hc

lemma const_of_closed (r : PF) (hr : r ∈ gR 3) (hd : dR r = 0) :
    r = C (r.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨q, hq⟩ := coeff_gr3 r hr (k + 1)
    have hc := congrArg (fun p : PF => p.coeff k) hd
    simp only [dR, LinearMap.coe_mk, AddHom.coe_mk, coeff_C_mul, coeff_derivative,
      coeff_zero, hq] at hc
    have hc' : ((k + 1 : ℕ) : ℚ) • (q • (sE * yE)) = 0 := by
      have he : sE * (q • yE * ((k + 1 : ℕ) : E)) = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using hc
      rw [← mul_assoc, mul_smul_comm, ← Nat.cast_comm, ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℚ] at he
      exact he
    have hq0 : q = 0 := by
      rcases smul_eq_zero.mp hc' with hh | hh
      · have hn : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        exact (hn hh).elim
      · exact (smul_eq_zero.mp hh).resolve_right sy_ne
    simp [hq, hq0]

end OMA.P_mo_267196

open OMA.P_mo_267196

theorem OMA.solution : type_of% @OMA.S_mo_267196.main := by
  intro c c'
  refine ⟨⟨fc_gr c, ?_⟩, chainh c c', ?_⟩
  · intro a
    ext <;> simp [fc, dA]
  · rintro ⟨H, hg, hd, h0, h1⟩
    let u : A := TrivSqZeroExt.inl X
    let v : A := TrivSqZeroExt.inr 1
    have hu : H u = 0 := gr2 _ (hg 2 _ (by simpa [u] using gA_inl 1))
    have hv : H v ∈ gR 3 := hg 3 _ (by simpa [v] using gA_inr 0)
    have hh : dA v = u * u := by ext <;> simp [v, u, dA, pow_two]
    have hz : dR (H v) = 0 := by rw [← hd, hh, map_mul, hu, zero_mul]
    have hconst := const_of_closed _ hv hz
    have he : evR 0 (H v) = evR 1 (H v) := by rw [hconst]; simp [evR]
    rw [h0, h1] at he
    have hs := congrArg TrivSqZeroExt.snd he
    simpa [fc, v] using hs
