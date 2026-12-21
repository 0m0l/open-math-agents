import OMAStatements.S_mo_403420
import Mathlib

open OMA.S_mo_403420
open MeasureTheory Set Metric

namespace OMA.Mo403420

lemma row_ne_ae {m n : ℕ} (q : Fin n → ℤ) (hq : q ≠ 0)
    (i : Fin m) (c : ℝ) :
    ∀ᵐ A ∂(volume : Measure (Fin m → Fin n → ℝ)),
      Matrix.mulVec A (fun j => (q j : ℝ)) i ≠ c := by
  classical
  let f : (Fin m → Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j : Fin n, (q j : ℝ) •
      (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ).comp
        (LinearMap.proj i : (Fin m → Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hf (A : Fin m → Fin n → ℝ) :
      f A = Matrix.mulVec A (fun j => (q j : ℝ)) i := by
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  let S : AffineSubspace ℝ (Fin m → Fin n → ℝ) :=
    (affineSpan ℝ ({c} : Set ℝ)).comap f.toAffineMap
  have hmem (A : Fin m → Fin n → ℝ) : A ∈ S ↔ f A = c := by
    change f A ∈ affineSpan ℝ ({c} : Set ℝ) ↔ f A = c
    simp only [AffineSubspace.mem_affineSpan_singleton]
  have hS : S ≠ ⊤ := by
    intro htop
    have hall (A : Fin m → Fin n → ℝ) : f A = c :=
      (hmem A).mp (by simp [htop])
    have hc : (0 : ℝ) = c := by simpa only [map_zero] using hall 0
    obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by
      by_contra h
      apply hq
      funext j
      exact not_not.mp (fun hj => h ⟨j, hj⟩)
    let B : Matrix (Fin m) (Fin n) ℝ := fun _ l => if l = j then 1 else 0
    have hB : f B = (q j : ℝ) := by
      calc
        f B = ∑ l : Fin n, B i l * (q l : ℝ) := hf B
        _ = B i j * (q j : ℝ) :=
          Fintype.sum_eq_single j (by
            intro l hl
            simp [B, hl])
        _ = (q j : ℝ) := by simp [B]
    exact (Int.cast_ne_zero.mpr hj : (q j : ℝ) ≠ 0)
      (hB.symm.trans ((hall B).trans hc.symm))
  have hnull : volume (S : Set (Fin m → Fin n → ℝ)) = 0 :=
    Measure.addHaar_affineSubspace volume S hS
  have haway : ∀ᵐ A ∂(volume : Measure (Fin m → Fin n → ℝ)), A ∉ S :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [haway] with A hA
  rw [← hf A]
  exact fun h => hA ((hmem A).mpr h)

lemma find_threshold {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 2 ≤ T) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ^ n < T ∧ T ≤ ((k + 1 : ℕ) : ℝ) ^ n := by
  classical
  have h : ∃ l : ℕ, T ≤ ((l + 1 : ℕ) : ℝ) ^ n := by
    obtain ⟨l, hl⟩ := exists_nat_gt T
    have hle : (l : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ l
    have hone : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ l + 1 by omega)
    exact ⟨l, hl.le.trans (hle.trans (le_self_pow₀ hone hn.ne'))⟩
  let k := Nat.find h
  have hkT : T ≤ ((k + 1 : ℕ) : ℝ) ^ n := Nat.find_spec h
  have hk : 0 < k := by
    by_contra hzero
    have hk0 : k = 0 := by omega
    have ht : T ≤ 1 := by simpa [hk0] using hkT
    linarith
  have hmin : k - 1 < Nat.find h := by
    change k - 1 < k
    omega
  have hprev : ¬ T ≤ ((k - 1 + 1 : ℕ) : ℝ) ^ n := Nat.find_min h hmin
  have heq : k - 1 + 1 = k := by omega
  rw [heq] at hprev
  exact ⟨k, hk, lt_of_not_ge hprev, hkT⟩

lemma torus_close_pair {m n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (x : (Fin n → Fin (k + 1)) → Fin m → UnitAddCircle)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hp : r ^ m = 1 / (((k + 1 : ℕ) : ℝ) ^ n)) :
    ∃ a b, a ≠ b ∧ dist (x a) (x b) ≤ r := by
  classical
  letI : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let μ : Measure (Fin m → UnitAddCircle) :=
    Measure.pi (fun _ : Fin m => (volume : Measure UnitAddCircle))
  let B (a : Fin n → Fin (k + 1)) := closedBall (x a) (r / 2)
  have hhalf : 0 ≤ r / 2 := by positivity
  have hclosed (a : Fin n → Fin (k + 1)) : IsClosed (B a) := isClosed_closedBall
  have hnonempty (a : Fin n → Fin (k + 1)) : (B a).Nonempty :=
    ⟨x a, mem_closedBall_self hhalf⟩
  by_contra h
  have hdisj : Pairwise (fun a b => Disjoint (B a) (B b)) := by
    intro a b hab
    apply Metric.closedBall_disjoint_closedBall
    have hfar : r < dist (x a) (x b) :=
      lt_of_not_ge (fun hle => h ⟨a, b, hab, hle⟩)
    simpa only [show r / 2 + r / 2 = r from by ring] using hfar
  have hball (a : Fin n → Fin (k + 1)) : μ (B a) = ENNReal.ofReal (r ^ m) := by
    dsimp only [μ, B]
    rw [Measure.pi_closedBall _ _ hhalf]
    simp only [AddCircle.volume_closedBall, show 2 * (r / 2) = r from by ring,
      min_eq_right hr₁, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hr.le]
  have huniv : μ univ = 1 := by
    simp [μ, Measure.pi_univ, AddCircle.measure_univ]
  have hcard : (↑(Fintype.card (Fin n → Fin (k + 1))) : ℝ) =
      (((k + 1 : ℕ) : ℝ) ^ n) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hmul : (((k + 1 : ℕ) : ℝ) ^ n) * r ^ m = 1 := by
    have hpos : 0 < (((k + 1 : ℕ) : ℝ) ^ n) := by positivity
    rw [hp, div_eq_mul_inv, one_mul, mul_inv_cancel₀ hpos.ne']
  have hmass : μ (⋃ a, B a) = μ univ := by
    rw [measure_iUnion hdisj (fun a => (hclosed a).measurableSet), tsum_fintype, huniv]
    simp only [hball, Finset.sum_const, Finset.card_univ]
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, hcard, hmul, ENNReal.ofReal_one]
  have hcover : ⋃ a, B a = univ :=
    ((isClosed_iUnion_of_finite hclosed).measure_eq_univ_iff_eq (μ := μ)).mp hmass
  haveI : Subsingleton (Fin n → Fin (k + 1)) :=
    subsingleton_of_disjoint_isClosed_iUnion_eq_univ hnonempty hdisj hclosed hcover
  let a : Fin n → Fin (k + 1) := fun _ => ⟨0, by omega⟩
  let b : Fin n → Fin (k + 1) := fun _ => ⟨1, by omega⟩
  have hab := congrArg
    (fun f : Fin n → Fin (k + 1) => (f ⟨0, hn⟩).val) (Subsingleton.elim a b)
  change (0 : ℕ) = 1 at hab
  omega

end OMA.Mo403420

open OMA.Mo403420

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_403420.main := by
  classical
  intro m n hm hn _
  let ρ : ℕ → ℝ := fun k =>
    (1 / (((k + 1 : ℕ) : ℝ) ^ n)) ^ (1 / (m : ℝ))
  have hgeneric : ∀ᵐ A ∂(volume : Measure (Fin m → Fin n → ℝ)),
      ∀ (k : ℕ) (q : Fin n → ℤ) (i : Fin m) (z : ℤ), q ≠ 0 →
        |Matrix.mulVec A (fun j => (q j : ℝ)) i - (z : ℝ)| ≠ ρ k := by
    refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun q =>
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun z => ?_
    by_cases hq : q = 0
    · exact Filter.Eventually.of_forall (fun _ h => (h hq).elim)
    filter_upwards [row_ne_ae q hq i ((z : ℝ) + ρ k),
      row_ne_ae q hq i ((z : ℝ) - ρ k)] with A hplus hminus
    intro _ heq
    rcases le_total 0 (Matrix.mulVec A (fun j => (q j : ℝ)) i - (z : ℝ)) with hs | hs
    · apply hplus
      rw [abs_of_nonneg hs] at heq
      linarith
    · apply hminus
      rw [abs_of_nonpos hs] at heq
      linarith
  filter_upwards [hgeneric] with A hA
  refine ⟨2, ?_⟩
  intro T hT
  obtain ⟨k, hk, hklt, hkT⟩ := find_threshold hn hT
  let d : ℝ := ((k + 1 : ℕ) : ℝ) ^ n
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  have hd₁ : 1 ≤ d := by
    have hbase : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ k + 1 by omega)
    simpa only [one_pow, d] using pow_le_pow_left₀ zero_le_one hbase n
  have hdiv : 0 < 1 / d := one_div_pos.mpr hd
  have hdiv₁ : 1 / d ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    simpa only [one_mul] using hd₁
  have hr : 0 < ρ k := Real.rpow_pos_of_pos hdiv _
  have hr₁ : ρ k ≤ 1 := Real.rpow_le_one hdiv.le hdiv₁ (by positivity)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp : (ρ k) ^ m = 1 / d := by
    have hexp : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
      field_simp [hmR.ne']
    change ((1 / d) ^ (1 / (m : ℝ))) ^ m = 1 / d
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv.le, hexp, Real.rpow_one]
  let x (a : Fin n → Fin (k + 1)) : Fin m → UnitAddCircle :=
    fun i => ((Matrix.mulVec A (fun j => ((a j).val : ℝ)) i : ℝ) : UnitAddCircle)
  obtain ⟨a, b, hab, hdist⟩ := torus_close_pair hn hk x hr hr₁ hp
  let q : Fin n → ℤ := fun j => ((a j).val : ℤ) - ((b j).val : ℤ)
  have hq : q ≠ 0 := by
    intro hzero
    apply hab
    funext j
    apply Fin.ext
    have hj := congrFun hzero j
    change ((a j).val : ℤ) - ((b j).val : ℤ) = 0 at hj
    exact_mod_cast (sub_eq_zero.mp hj)
  have hqnorm : ‖(fun j : Fin n => (q j : ℝ))‖ ≤ (k : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (k : ℝ))).mpr ?_
    intro j
    have ha : ((a j).val : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (a j).isLt)
    have hb : ((b j).val : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (b j).isLt)
    have ha₀ : 0 ≤ ((a j).val : ℝ) := by positivity
    have hb₀ : 0 ≤ ((b j).val : ℝ) := by positivity
    simp only [q, Real.norm_eq_abs, Int.cast_sub, Int.cast_natCast]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul (i : Fin m) :
      Matrix.mulVec A (fun j => (q j : ℝ)) i =
        Matrix.mulVec A (fun j => ((a j).val : ℝ)) i -
          Matrix.mulVec A (fun j => ((b j).val : ℝ)) i := by
    simp only [Matrix.mulVec_apply_eq_sum, q, Int.cast_sub, Int.cast_natCast,
      mul_sub, Finset.sum_sub_distrib]
  let p : Fin m → ℤ := fun i => round (Matrix.mulVec A (fun j => (q j : ℝ)) i)
  have hcoord (i : Fin m) :
      |Matrix.mulVec A (fun j => (q j : ℝ)) i - (p i : ℝ)| ≤ ρ k := by
    have hi := (dist_pi_le_iff hr.le).mp hdist i
    rw [dist_eq_norm] at hi
    change ‖((Matrix.mulVec A (fun j => ((a j).val : ℝ)) i : ℝ) : UnitAddCircle) -
      ((Matrix.mulVec A (fun j => ((b j).val : ℝ)) i : ℝ) : UnitAddCircle)‖ ≤ ρ k at hi
    rw [← AddCircle.coe_sub (1 : ℝ), ← hmul i, UnitAddCircle.norm_eq] at hi
    exact hi
  have herr :
      ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ < ρ k := by
    refine (pi_norm_lt_iff hr).mpr ?_
    intro i
    change ‖Matrix.mulVec A (fun j => (q j : ℝ)) i - (p i : ℝ)‖ < ρ k
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_ne (hcoord i) (hA k q i (p i) hq)
  refine ⟨p, q, ?_, ?_, ?_⟩
  · intro hzero
    exact hq (congrArg Prod.snd hzero)
  · calc
      _ < (ρ k) ^ m := pow_lt_pow_left₀ herr (norm_nonneg _) hm.ne'
      _ = 1 / d := hp
      _ ≤ 1 / T := one_div_le_one_div_of_le (by linarith : 0 < T) hkT
  · exact (pow_le_pow_left₀ (norm_nonneg _) hqnorm n).trans_lt hklt
