import OMAStatements.S_mo_432648
import Mathlib

private lemma unip_pow {K : Type} [Field K] (N : Matrix (Fin 2) (Fin 2) K) (hN : N ^ 2 = 0) :
    ∀ k : ℕ, (1 + N) ^ k = 1 + (k : K) • N := by
  have hNN : N * N = 0 := by rwa [sq] at hN
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    calc (1 + (m : K) • N) * (1 + N)
        = 1 + (m : K) • N + N + (m : K) • (N * N) := by
            simp only [mul_add, add_mul, one_mul, mul_one, Algebra.smul_mul_assoc]
            abel
      _ = 1 + ((m : K) + 1) • N := by
            rw [hNN, smul_zero, add_zero, add_smul, one_smul]; abel
      _ = 1 + ((m + 1 : ℕ) : K) • N := by push_cast; rfl

private lemma gl2_card (p : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  classical
  have hp : p.Prime := Fact.out
  let V := Fin 2 → ZMod p
  let Good := {pr : V × V // pr.1 0 * pr.2 1 - pr.1 1 * pr.2 0 ≠ 0}
  let e : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) ≃ Good :=
    { toFun := fun g ↦
        ⟨(fun i ↦ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) i 0,
          fun i ↦ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) i 1), by
          have hd : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
            exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit |>.ne_zero
          rw [Matrix.det_fin_two] at hd
          exact fun h0 ↦ hd (by dsimp only at h0; linear_combination h0)⟩
      invFun := fun ⟨⟨v, w⟩, h⟩ ↦
        let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![v 0, w 0; v 1, w 1]
        have hd : M.det ≠ 0 := by rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val']; intro h0; apply h; linear_combination h0
        have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hd.isUnit
        hu.unit
      left_inv := fun g ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun ⟨⟨v, w⟩, h⟩ ↦ by
        apply Subtype.ext; apply Prod.ext <;> (funext i; fin_cases i <;> rfl) }
  have hcard_e : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = Fintype.card Good := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rw [hcard_e]
  have hS : ∀ v : V, v ≠ 0 →
      Fintype.card {w : V // v 0 * w 1 - v 1 * w 0 ≠ 0} = p ^ 2 - p := fun v hv ↦ by
    have hbad : Fintype.card {w : V // v 0 * w 1 - v 1 * w 0 = 0} = p := by
      by_cases hv0 : v 0 ≠ 0
      · let e1 : ZMod p ≃ {w : V // v 0 * w 1 - v 1 * w 0 = 0} :=
          { toFun := fun t ↦ ⟨![t, (v 0)⁻¹ * v 1 * t], by simp; field_simp [hv0]; ring⟩
            invFun := fun w ↦ w.1 0
            left_inv := fun t ↦ rfl
            right_inv := fun ⟨w, hw⟩ ↦ by
              apply Subtype.ext; funext i; fin_cases i
              · rfl
              · simp; have : v 0 * w 1 = v 1 * w 0 := sub_eq_zero.mp hw
                calc (v 0)⁻¹ * v 1 * w 0 = (v 0)⁻¹ * (v 1 * w 0) := by ring
                  _ = (v 0)⁻¹ * (v 0 * w 1) := by rw [← this]
                  _ = w 1 := by field_simp [hv0] }
        rw [← Fintype.card_congr e1, ZMod.card]
      · push Not at hv0
        have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by funext i; fin_cases i <;> assumption)
        let e1 : ZMod p ≃ {w : V // v 0 * w 1 - v 1 * w 0 = 0} :=
          { toFun := fun t ↦ ⟨![0, t], by simp [hv0]⟩
            invFun := fun w ↦ w.1 1
            left_inv := fun t ↦ rfl
            right_inv := fun ⟨w, hw⟩ ↦ by
              apply Subtype.ext; funext i; fin_cases i
              · simp [hv0] at hw
                change (0 : ZMod p) = w 0; exact (hw.resolve_left hv1).symm
              · rfl }
        rw [← Fintype.card_congr e1, ZMod.card]
    have htot : Fintype.card V = p ^ 2 := by simp [V, Fintype.card_pi, ZMod.card]
    have hcomp := Fintype.card_subtype_compl (fun w : V ↦ v 0 * w 1 - v 1 * w 0 = 0)
    simpa [htot, hbad] using hcomp
  let SigG := Σ v : {v : V // v ≠ 0}, {w : V // v.1 0 * w 1 - v.1 1 * w 0 ≠ 0}
  let e2 : Good ≃ SigG :=
    { toFun := fun ⟨⟨v, w⟩, h⟩ ↦ ⟨⟨v, fun hv ↦ h (by subst hv; show (0 : ZMod p) * w 1 - 0 * w 0 = 0; ring)⟩, ⟨w, h⟩⟩
      invFun := fun ⟨⟨v, _⟩, ⟨w, h⟩⟩ ↦ ⟨(v, w), h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e2, Fintype.card_sigma]
  have hconst : ∀ v : {v : V // v ≠ 0},
      Fintype.card {w : V // v.1 0 * w 1 - v.1 1 * w 0 ≠ 0} = p ^ 2 - p :=
    fun v ↦ hS v.1 v.2
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hvcard : Fintype.card {v : V // v ≠ 0} = p ^ 2 - 1 := by
    have htot : Fintype.card V = p ^ 2 := by simp [V, Fintype.card_pi, ZMod.card]
    have hcomp := Fintype.card_subtype_compl (fun v : V ↦ v = 0)
    have h0 : Fintype.card {v : V // v = 0} = 1 := by
      letI : Unique {v : V // v = 0} :=
        { default := ⟨0, rfl⟩, uniq := fun ⟨v, hv⟩ ↦ Subtype.ext hv }
      exact Fintype.card_unique
    simpa [htot, h0] using hcomp
  rw [hvcard]

theorem OMA.solution : type_of% @OMA.S_mo_432648.main := by
  refine ⟨gl2_card, ?_, ?_, ?_⟩
  · intro p hp
    have hgl : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) :=
      gl2_card p
    let detH : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) →* (ZMod p)ˣ :=
      Matrix.GeneralLinearGroup.det
    have hsurj : Function.Surjective detH := fun u ↦ by
      let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![(u : ZMod p), 0; 0, 1]
      let Mi : Matrix (Fin 2) (Fin 2) (ZMod p) := !![(↑u⁻¹ : ZMod p), 0; 0, 1]
      have h1 : M * Mi = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (rw [Matrix.mul_apply, Fin.sum_univ_two]
           simp only [M, Mi, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
             ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, Units.mul_inv])
      have h2 : Mi * M = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          (rw [Matrix.mul_apply, Fin.sum_univ_two]
           simp only [M, Mi, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
             ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, Units.inv_mul])
      refine ⟨⟨M, Mi, h1, h2⟩, Units.ext ?_⟩
      change M.det = (u : ZMod p); rw [Matrix.det_fin_two]; simp [M]
    have hker_e : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) ≃ detH.ker :=
      { toFun := fun g ↦ ⟨⟨g.1, (Matrix.isUnit_iff_isUnit_det g.1).mpr (by rw [g.2]; exact isUnit_one) |>.unit.inv,
          (Matrix.isUnit_iff_isUnit_det g.1).mpr (by rw [g.2]; exact isUnit_one) |>.unit.val_inv,
          (Matrix.isUnit_iff_isUnit_det g.1).mpr (by rw [g.2]; exact isUnit_one) |>.unit.inv_val⟩,
          Units.ext g.2⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨g.1, congrArg Units.val hg⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup detH.ker
    have hq : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p) ⧸ detH.ker) =
        Nat.card (ZMod p)ˣ :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detH hsurj).toEquiv
    have hu : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    rw [hq, hu, hgl, ← Nat.card_congr hker_e] at hmul
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    have hfact : (p ^ 2 - 1) * (p ^ 2 - p) = (p - 1) * (p * (p ^ 2 - 1)) := by
      have : p ^ 2 - p = (p - 1) * p := by
        zify [show p ≤ p ^ 2 by nlinarith [hp.out.two_le], hp.out.one_lt.le]; ring
      rw [this]; ring
    rw [hfact] at hmul
    exact (mul_left_cancel₀ hp1.ne' hmul).symm
  · intro p hp N hN
    refine ⟨?_, ?_⟩
    · rw [unip_pow N hN p, CharP.cast_eq_zero, zero_smul, add_zero]
    · intro hne k hk0 hkp heq
      rw [unip_pow N hN k] at heq
      have hsm : (k : ZMod p) • N = 0 := by
        have := congrArg (· - 1) heq; simpa using this
      have hk_ne : (k : ZMod p) ≠ 0 := fun h0 ↦ by
        have : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
        have := Nat.le_of_dvd hk0 this; omega
      exact hne ((smul_eq_zero.mp hsm).resolve_left hk_ne)
  · intro p hp
    have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    refine ⟨hcard, fun u ↦ ?_⟩
    have := pow_card_eq_one (x := u)
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at this
