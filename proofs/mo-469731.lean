import OMAStatements.S_mo_469731
import Mathlib

open Matrix OMA.S_mo_469731

private theorem scale_form {K : Type*} [Field K] {n : ℕ} (c : K) (S : M n K) :
    (c • S).transpose * J n K * (c • S) = c ^ 2 • (S.transpose * J n K * S) := by
  simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

private theorem scale_det {K : Type*} [Field K] {n : ℕ} (c : K) (S : M n K) :
    (c • S).det = (c ^ 2) ^ n * S.det := by
  rw [Matrix.det_smul, ← pow_mul]
  simp [I, two_mul]

theorem OMA.solution : type_of% @OMA.S_mo_469731.main := by
  intro K _ _ p f n _ _ hp hf hn A
  let q := p ^ f
  change FixedAdjoint q A ↔ PCSOplus q A
  constructor
  · rintro ⟨⟨S, hdet, hform, c, hc, rfl⟩, d, hd, hF⟩
    have hS : ∃ i j, S i j ≠ 0 := by
      by_contra! h
      have hzero : S = 0 := by ext i j; exact h i j
      letI : Nonempty (I n) := ⟨Sum.inl ⟨0, by omega⟩⟩
      simp [hzero] at hdet
    obtain ⟨i,j,hij⟩ := hS
    let t := (S i j)⁻¹
    have ht : t ≠ 0 := inv_ne_zero hij
    have hratio (a b : I n) : (t * S a b) ^ q = t * S a b := by
      have hx := congrFun (congrFun hF a) b
      have hy := congrFun (congrFun hF i) j
      change (c * S a b)^q = d * (c * S a b) at hx
      change (c * S i j)^q = d * (c * S i j) at hy
      have he : t * S a b = (c * S a b) / (c * S i j) := by
        dsimp [t]
        field_simp
      rw [he, div_pow, hx, hy]
      field_simp
    have hB : RationalMat q (t • S) := hratio
    have hm : (t ^ 2) ^ q = t ^ 2 := by
      let u : I n := Sum.inl ⟨0, by omega⟩
      let v : I n := Sum.inr ⟨0, by omega⟩
      have hJ : ∀ x y, (OMA.S_mo_469731.J n K x y)^q = OMA.S_mo_469731.J n K x y := by
        have hq : q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
        intro x y
        cases x <;> cases y <;> simp [OMA.S_mo_469731.J, Matrix.fromBlocks, Matrix.one_apply, apply_ite, hq]
      have hprod (X Y : M n K) (hX : RationalMat q X) (hY : RationalMat q Y) : RationalMat q (X * Y) := by
        intro x y
        rw [Matrix.mul_apply, sum_pow_char_pow]
        apply Finset.sum_congr rfl
        intro z hz
        rw [mul_pow,hX,hY]
      have hmat := hprod _ _ (hprod _ _ (fun x y => hB y x) hJ) hB
      change RationalMat q ((t • S).transpose * J n K * (t • S)) at hmat
      rw [scale_form, hform] at hmat
      have huv := hmat u v
      simpa [u, v, OMA.S_mo_469731.J, Matrix.fromBlocks] using huv
    refine ⟨t • S,hB,t^2,pow_ne_zero _ ht,hm, by rw [scale_form,hform], by rw [scale_det,hdet,mul_one], c / t, div_ne_zero hc ht, ?_⟩
    symm
    calc
      (c / t) • (t • S) = ((c / t) * t) • S := by rw [smul_smul]
      _ = c • S := by rw [div_mul_cancel₀ _ ht]
  · rintro ⟨B,hB,m,hm,_,hform,hdet,c,hc,rfl⟩
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (m⁻¹) (by omega : 0 < (2 : ℕ))
    have hs0 : s ≠ 0 := by
      intro h
      have hz : (0 : K) = m⁻¹ := by simpa [h] using hs
      exact (inv_ne_zero hm) hz.symm
    refine ⟨⟨s • B, ?_, ?_, c / s, div_ne_zero hc hs0, ?_⟩, c^q / c, div_ne_zero (pow_ne_zero _ hc) hc, ?_⟩
    · rw [scale_det,hdet,← mul_pow,hs,inv_mul_cancel₀ hm,one_pow]
    · rw [scale_form,hform,smul_smul,hs,inv_mul_cancel₀ hm,one_smul]
    · symm
      calc
        (c / s) • (s • B) = ((c / s) * s) • B := by rw [smul_smul]
        _ = c • B := by rw [div_mul_cancel₀ _ hs0]
    · ext i j
      change (c * B i j)^q = (c^q / c) * (c * B i j)
      rw [mul_pow,hB,← mul_assoc,div_mul_cancel₀ _ hc]
