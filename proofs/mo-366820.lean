import OMAStatements.S_mo_366820
import Mathlib

universe u

namespace OMA.S_mo_366820.Aux

open OMA.S_mo_366820 Polynomial

private lemma pow_zmod_val {K : Type u} [Field K] {n : ℕ} {ζ : K}
    (hn : 0 < n) (hζ : ζ ^ n = 1) (m : ℕ) :
    ζ ^ (m % n) = ζ ^ m := by
  have hdiv : n * (m / n) + m % n = m := Nat.div_add_mod m n
  calc ζ ^ (m % n) = 1 * ζ ^ (m % n) := (one_mul _).symm
    _ = (ζ ^ n) ^ (m / n) * ζ ^ (m % n) := by rw [hζ, one_pow]
    _ = ζ ^ (n * (m / n) + m % n) := by rw [← pow_mul, ← pow_add]
    _ = ζ ^ m := by rw [hdiv]

private lemma super_part {K : Type u} [Field K] (n : ℕ) (ζ : K) (f : Polynomial K)
    (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) (hζ : IsPrimitiveRoot ζ n) :
    (∀ p : K × K,
      superAct n ζ 0 p = p ∧
      (∀ k₁ k₂ : ZMod n, superAct n ζ (k₁ + k₂) p = superAct n ζ k₁ (superAct n ζ k₂ p)) ∧
      (∀ k : ZMod n, (superAct n ζ k p).1 = p.1 ∧ (onSuper n f p ↔ onSuper n f (superAct n ζ k p))) ∧
      (p.2 ≠ 0 → ∀ k : ZMod n, superAct n ζ k p = p → k = 0) ∧
      (p.2 = 0 → ∀ k : ZMod n, superAct n ζ k p = p)) ∧
    (∀ p q : K × K, onSuper n f p → onSuper n f q →
      (p.1 = q.1 ↔ ∃ k : ZMod n, q = superAct n ζ k p)) ∧
    ((∀ x : K, f.eval x = 0 → f.derivative.eval x ≠ 0) →
      ∀ p : K × K, onSuper n f p → isSmoothPt n f p) := by
  haveI : NeZero n := ⟨by omega⟩
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [superAct]
    · intro k₁ k₂
      refine Prod.ext rfl ?_
      simp only [superAct, ZMod.val_add]
      rw [pow_zmod_val (by omega) hζn, pow_add, mul_assoc]
    · intro k
      refine ⟨rfl, ?_⟩
      simp only [onSuper, superAct, mul_pow]
      rw [← pow_mul, mul_comm k.val n, pow_mul, hζn, one_pow, one_mul]
    · intro hp2 k hk
      have h2 := congrArg Prod.snd hk
      simp only [superAct] at h2
      have hpow1 : ζ ^ k.val = 1 := mul_right_cancel₀ hp2 (by rwa [one_mul])
      have hdvd : n ∣ k.val := (hζ.pow_eq_one_iff_dvd k.val).mp hpow1
      have hlt : k.val < n := ZMod.val_lt k
      have hv0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact (ZMod.val_eq_zero k).mp hv0
    · intro hp2 k
      refine Prod.ext rfl (by simp [superAct, hp2])
  · intro p q hp hq
    constructor
    · intro hx
      unfold onSuper at hp hq
      rw [← hx] at hq
      by_cases hp2 : p.2 = 0
      · have hq2 : q.2 = 0 := eq_zero_of_pow_eq_zero (by rw [hq, ← hp, hp2, zero_pow (by omega)])
        exact ⟨0, Prod.ext hx.symm (by simp [superAct, hp2, hq2])⟩
      · have hrat : (q.2 / p.2) ^ n = 1 := by
          rw [div_pow, hq, ← hp, div_self (pow_ne_zero n hp2)]
        -- Since ζ is a primitive n-th root in a field, every root of X^n - 1 is ζ^k!
        have hsub : ∀ r : K, r ^ n = 1 → ∃ j : ℕ, j < n ∧ r = ζ ^ j := by
          classical
          intro r hr
          let S : Finset K := (Finset.range n).image (fun j => ζ ^ j)
          have hinj : Set.InjOn (fun j : ℕ => ζ ^ j) (Finset.range n : Set ℕ) := by
            intro a ha b hb hab
            simp only [Finset.coe_range, Set.mem_Iio] at ha hb
            exact hζ.pow_inj ha hb hab
          have hcard : S.card = n := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_range]
          let poly : Polynomial K := X ^ n - 1
          have hpoly_ne : poly ≠ 0 := by
            intro h0
            have := congrArg (fun p : Polynomial K => p.coeff n) h0
            simp [poly, Polynomial.coeff_one, show n ≠ 0 by omega] at this
          have hS_sub : S.val ⊆ poly.roots := by
            intro x hx
            simp only [Finset.mem_val, S, Finset.mem_image, Finset.mem_range] at hx
            rcases hx with ⟨j, _, rfl⟩
            rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
            simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
            rw [← pow_mul, mul_comm j n, pow_mul, hζn, one_pow, sub_self]
          have hS_le : S.val ≤ poly.roots := (Multiset.le_iff_subset S.nodup).mpr hS_sub
          have hdeg : poly.roots.card ≤ n := by
            calc poly.roots.card ≤ poly.natDegree := Polynomial.card_roots' poly
              _ ≤ max (X ^ n : Polynomial K).natDegree (1 : Polynomial K).natDegree :=
                Polynomial.natDegree_sub_le _ _
              _ = n := by simp
          have heq_roots : S.val = poly.roots :=
            Multiset.eq_of_le_of_card_le hS_le (by
              have : S.val.card = n := hcard
              omega)
          have hr_root : r ∈ poly.roots := by
            rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
            simp [poly, hr]
          have hr_S : r ∈ S := by
            rw [← Finset.mem_val, heq_roots]; exact hr_root
          simp only [S, Finset.mem_image, Finset.mem_range] at hr_S
          rcases hr_S with ⟨j, hj, rfl⟩
          exact ⟨j, hj, rfl⟩
        obtain ⟨j, hj, hreq⟩ := hsub (q.2 / p.2) hrat
        refine ⟨(j : ZMod n), Prod.ext hx.symm ?_⟩
        simp only [superAct, ZMod.val_natCast, Nat.mod_eq_of_lt hj, ← hreq]
        exact (div_mul_cancel₀ q.2 hp2).symm
    · rintro ⟨k, rfl⟩; rfl
  · intro hsep p hp
    by_cases hy : p.2 = 0
    · left
      have hfx : f.eval p.1 = 0 := by
        unfold onSuper at hp; rw [hy, zero_pow (by omega)] at hp; exact hp.symm
      exact neg_ne_zero.mpr (hsep p.1 hfx)
    · right
      exact mul_ne_zero hnK (pow_ne_zero (n - 1) hy)

private lemma hyper_part {K : Type u} [Field K] (g : ℕ) (hg : 2 ≤ g)
    (f : Polynomial K) (h2 : (2 : K) ≠ 0) :
    (∀ p : K × K, canonProj g (by omega) (p.1, -p.2) = canonProj g (by omega) p) ∧
    ((∃ p : K × K, onSuper 2 f p ∧ p.2 ≠ 0) →
      ¬ Function.Injective (fun p : {q : K × K // onSuper 2 f q} => canonProj g (by omega) p.1)) ∧
    LinearIndependent K (fun j : Fin g => (Polynomial.X : Polynomial K) ^ j.val) ∧
    (∀ x : Fin g → K, Function.Injective x →
      LinearIndependent K (fun i : Fin g => canonVec g (x i, (0 : K)))) ∧
    (∀ p : K × K, ∀ i j k l : Fin g, i.val + j.val = k.val + l.val →
      canonVec g p i * canonVec g p j = canonVec g p k * canonVec g p l) ∧
    g - 1 < 2 * g - 2 := by
  refine ⟨fun p => rfl, ?_, ?_, ?_, ?_, by omega⟩
  · rintro ⟨⟨x, y⟩, hon, hy⟩ hinj
    have hneg_on : onSuper 2 f (x, -y) := by
      unfold onSuper at hon ⊢; simpa using hon
    have heq := hinj (a₁ := ⟨(x, -y), hneg_on⟩) (a₂ := ⟨(x, y), hon⟩) rfl
    have hy_eq : -y = y := congrArg (fun q : {q : K × K // onSuper 2 f q} => q.1.2) heq
    have h2y : (2 : K) * y = 0 := by linear_combination -hy_eq
    exact hy ((mul_eq_zero.mp h2y).resolve_left h2)
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hci := congrArg (fun p : Polynomial K => p.coeff i.val) hc
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_X_pow,
      smul_eq_mul, Polynomial.coeff_zero] at hci
    rw [Finset.sum_eq_single i] at hci
    · simpa using hci
    · intro j _ hji
      have : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro x hx
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdet : (Matrix.vandermonde x).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      apply Finset.prod_ne_zero_iff.mpr; intro i _
      apply Finset.prod_ne_zero_iff.mpr; intro j hj
      have hij : i < j := (Finset.mem_Ioi.mp hj)
      exact sub_ne_zero.mpr (hx.ne hij.ne')
    have hmul : Matrix.vecMul c (Matrix.vandermonde x) = 0 := by
      funext j
      have hj := congrFun hc j
      simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde, canonVec] using hj
    have htr : (Matrix.vandermonde x).transpose.mulVec c = 0 := by
      rwa [Matrix.mulVec_transpose]
    have hdetT : (Matrix.vandermonde x).transpose.det ≠ 0 := by
      rwa [Matrix.det_transpose]
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetT htr)
  · intro p i j k l hsum
    simp only [canonVec, ← pow_add, hsum]

end OMA.S_mo_366820.Aux

open OMA.S_mo_366820 OMA.S_mo_366820.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_366820.main :=
  ⟨fun _ _ n ζ f hn hnK hζ => super_part n ζ f hn hnK hζ,
   fun _ _ g hg f h2 => hyper_part g hg f h2⟩
