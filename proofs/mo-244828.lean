import OMAStatements.S_mo_244828

namespace OMA.S_mo_244828

open scoped Matrix

-- RGerhardt-Pressmind reported a checked finite-horizon proof in desk note 1103965.
-- The following arguments give an independent verification of those two identities.

private theorem bit_eq_zero_or_one (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem signBit_add_one (b : Bit) : signBit (b + 1) = -signBit b := by
  rcases bit_eq_zero_or_one b with rfl | rfl
  · simp [signBit]
  · have h : (1 : Bit) + 1 = 0 := by decide
    simp [h, signBit]

private theorem signBit_matrix_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Bit) (i : ι) :
    ((∑ b : ι → Bit, signBit ((A *ᵥ b) i)) / Fintype.card (ι → Bit) : ℝ) =
      if A i = 0 then 1 else 0 := by
  classical
  by_cases hi : A i = 0
  · rw [if_pos hi]
    have hzero (b : ι → Bit) : (A *ᵥ b) i = 0 := by
      change (A i) ⬝ᵥ b = 0
      rw [hi]
      simp
    rw [div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp [hzero, signBit]
  · rw [if_neg hi]
    obtain ⟨j, hj⟩ : ∃ j, A i j ≠ 0 := by
      by_contra! h
      exact hi (funext h)
    have hj' : A i j = 1 := (bit_eq_zero_or_one (A i j)).resolve_left hj
    let v : ι → Bit := Pi.single j 1
    let f : (ι → Bit) → ℝ := fun b => signBit ((A *ᵥ b) i)
    have hneg (b : ι → Bit) : f (b + v) = - f b := by
      dsimp only [f]
      rw [Matrix.mulVec_add, Pi.add_apply, show (A *ᵥ v) i = 1 by
        rw [show v = Pi.single j 1 from rfl, Matrix.mulVec_single_one]
        exact hj', signBit_add_one]
    have hs : (∑ b, f (b + v)) = ∑ b, f b := Equiv.sum_comp (Equiv.addRight v) f
    simp_rw [hneg, Finset.sum_neg_distrib] at hs
    change (∑ b, f b) / _ = 0
    rw [show (∑ b, f b) = 0 by linarith, zero_div]

theorem finiteHorizonExtinction (p : ℝ) (t : ℕ) :
    extinctBy p t = dualMean p t := by
  unfold extinctBy dualMean
  apply Finset.sum_congr rfl
  intro h _
  rw [signBit_matrix_average]

theorem oneSiteTransition (p : ℝ) (l r : Bit) :
    (∑ a : Fin 3, weight p a * (if backwardBit a l r = 1 then 1 else 0)) =
      if l = 0 ∧ r = 0 then 0 else if l = r then 1-p else (1+p)/2 := by
  rcases bit_eq_zero_or_one l with rfl | rfl <;>
    rcases bit_eq_zero_or_one r with rfl | rfl <;>
    norm_num [Fin.sum_univ_three, weight, backwardBit,
      show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (1 : Bit) + 1 = 0 by decide] <;> ring

end OMA.S_mo_244828

open scoped BigOperators
namespace OMA.S_mo_244828
theorem latticeTent (e : ℝ) (he : 0 < e) (y : Point) :
    ∃ (φ : Point → ℝ) (T : Finset Point), φ y = 1 ∧ (∀ x, 0 ≤ φ x) ∧
      (∀ x, φ x ≤ 1) ∧ (∀ x ∉ T, φ x = 0) ∧ ∀ x k,
        2 * (1-e) * φ x ≤ φ (x + Pi.single k 1) + φ (x - Pi.single k 1) := by
  classical
  let t (z : ℤ) : ℝ := max 0 (1-e*|(z:ℝ)|)
  have nn (z : ℤ) : 0 ≤ t z := le_max_left _ _
  have le1 (z : ℤ) : t z ≤ 1 := by
    dsimp [t]; apply max_le (by norm_num); nlinarith [mul_nonneg he.le (abs_nonneg (z:ℝ))]
  have adj (z : ℤ) : 2*(1-e)*t z ≤ t (z+1)+t (z-1) := by
    by_cases hz : z = 0
    · subst z
      simp [t]
      linarith [le_max_right 0 (1-e)]
    by_cases hz' : 1-e*|(z:ℝ)| ≤ 0
    · rw [show t z = 0 from max_eq_left hz', mul_zero]
      exact add_nonneg (nn _) (nn _)
    have hmid : |((z+1:ℤ):ℝ)| + |((z-1:ℤ):ℝ)| = 2*|(z:ℝ)| := by
      push_cast
      rcases lt_or_gt_of_ne hz with h | h
      · have hz1 : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
        rw [abs_of_nonpos (by linarith : (z:ℝ)+1≤0), abs_of_nonpos (by linarith : (z:ℝ)-1≤0),abs_of_nonpos (by linarith : (z:ℝ)≤0)]
        ring
      · have hz1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
        rw [abs_of_nonneg (by linarith : 0≤(z:ℝ)+1), abs_of_nonneg (by linarith : 0≤(z:ℝ)-1),abs_of_nonneg (by linarith : 0≤(z:ℝ))]
        ring
    have hu := le_max_right 0 (1-e*|((z+1:ℤ):ℝ)|)
    have hv := le_max_right 0 (1-e*|((z-1:ℤ):ℝ)|)
    have hz0 := nn z
    change _ ≤ max _ _ + max _ _
    rw [show t z = 1-e*|(z:ℝ)| from max_eq_right (by linarith)] at hz0 ⊢
    nlinarith [congrArg (fun a : ℝ => e*a) hmid, mul_nonneg he.le hz0]
  let φ (x : Point) := ∏ i, t (x i-y i)
  obtain ⟨R,hR⟩ := exists_nat_gt (1/e)
  let T : Finset Point := Finset.Icc (fun i => y i-(R:ℤ)) (fun i => y i+(R:ℤ))
  refine ⟨φ,T,?_,?_,?_,?_,?_⟩
  · simp [φ,t]
  · exact fun x => Finset.prod_nonneg (fun _ _ => nn _)
  · exact fun x => Finset.prod_le_one (fun _ _ => nn _) (fun _ _ => le1 _)
  · intro x hx
    change x ∉ Finset.Icc _ _ at hx
    rw [Finset.mem_Icc] at hx
    change ¬ ((∀ i, y i-(R:ℤ) ≤ x i) ∧ ∀ i, x i ≤ y i+(R:ℤ)) at hx
    have hex : ∃ i, (R:ℤ) < |x i-y i| := by
      by_contra! h
      exact hx ⟨fun i => by have := (abs_le.mp (h i)).1; omega,
        fun i => by have := (abs_le.mp (h i)).2; omega⟩
    obtain ⟨i,hi⟩ := hex
    have hi' : (R:ℝ) < |((x i-y i:ℤ):ℝ)| := by exact_mod_cast hi
    have hm := (div_lt_iff₀ he).mp (hR.trans hi')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (show t (x i-y i)=0 from max_eq_left (by nlinarith))
  · intro x k
    let g (i : Fin 3) := t (x i-y i)
    let A := ∏ i ∈ Finset.univ.erase k, g i
    have hA : 0 ≤ A := Finset.prod_nonneg (fun _ _ => nn _)
    have base : φ x = A*g k := (Finset.prod_erase_mul _ _ (Finset.mem_univ k)).symm
    have plus : φ (x+Pi.single k 1) = A*t ((x k-y k)+1) := by
      dsimp [φ]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      congr 1
      · apply Finset.prod_congr rfl; intro i hi
        simp [g,Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      · simp; congr 1; omega
    have minus : φ (x-Pi.single k 1) = A*t ((x k-y k)-1) := by
      dsimp [φ]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      congr 1
      · apply Finset.prod_congr rfl; intro i hi
        simp [g,Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
      · simp; congr 1; omega
    rw [base,plus,minus,← mul_add]
    calc
      _ = A*(2*(1-e)*t (x k-y k)) := by dsimp [g]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (adj _) hA
end OMA.S_mo_244828

open Filter
open scoped Topology

namespace OMA.S_mo_244828

noncomputable def avoidOperator (p : ℝ) (H : Point → ℝ) (x : Point) : ℝ :=
  (∑ k : Fin 3, ((1 + p) / 2 * (H (x + Pi.single k 1) + H (x - Pi.single k 1)) -
    p * H (x + Pi.single k 1) * H (x - Pi.single k 1))) / 3

theorem avoid_tendsto_zero_of_positive_supersolution (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hunique : ∀ H : Point → ℝ, (∀ x, 0 < H x) → (∀ x, H x ≤ 1) →
      (∀ x, avoidOperator p H x ≤ H x) → ∀ x, H x = 1) :
    Tendsto (fun n => avoid p n 0) atTop (𝓝 0) := by
  classical
  let W (n : ℕ) (x : Point) : ℝ := if x = 0 then 1 else 1 - avoid p n x
  let term (a b : ℝ) := (1 + p) / 2 * (a + b) - p * a * b
  have hcoef (b : ℝ) (hb : b ≤ 1) : 0 ≤ (1 + p) / 2 - p * b := by
    have hm := mul_le_mul_of_nonneg_left hb hp.le
    linarith
  have hterm (a b c d : ℝ) (hac : a ≤ c) (hbd : b ≤ d) (hb : b ≤ 1) (hc : c ≤ 1) :
      term a b ≤ term c d := by
    calc
      term a b ≤ term c b := by
        dsimp [term]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (hcoef b hb)]
      _ ≤ term c d := by
        dsimp [term]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hbd) (hcoef c hc)]
  have hFmono (A B : Point → ℝ) (hAB : ∀ x, A x ≤ B x)
      (hA : ∀ x, A x ≤ 1) (hB : ∀ x, B x ≤ 1) (x : Point) :
      avoidOperator p A x ≤ avoidOperator p B x := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 3)
    exact Finset.sum_le_sum fun k _ => hterm _ _ _ _ (hAB _) (hAB _) (hA _) (hB _)
  have hFzero (x : Point) : avoidOperator p (fun _ => 0) x = 0 := by simp [avoidOperator]
  have hFone (x : Point) : avoidOperator p (fun _ => 1) x = 1 := by
    simp [avoidOperator]
    ring
  have hrec (n : ℕ) (x : Point) : 1 - avoid p (n + 1) x = avoidOperator p (W n) x := by
    rw [avoid]
    unfold avoidOperator
    have ht (y : Point) : (if y = 0 then 0 else avoid p n y) = 1 - W n y := by
      by_cases hy : y = 0 <;> simp [W, hy]
    simp only [ht]
    have htermSum : (∑ k : Fin 3,
        ((1 - p) / 2 * ((1 - W n (x + Pi.single k 1)) + (1 - W n (x - Pi.single k 1))) +
          p * (1 - W n (x + Pi.single k 1)) * (1 - W n (x - Pi.single k 1)))) =
        ∑ k : Fin 3, (1 - term (W n (x + Pi.single k 1)) (W n (x - Pi.single k 1))) := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp [term]
      ring
    rw [htermSum, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      mul_one]
    change 1 - (3 - ∑ k : Fin 3, term (W n (x + Pi.single k 1)) (W n (x - Pi.single k 1))) / 3 = _
    ring
  have hW (n : ℕ) (x : Point) : 0 ≤ W n x ∧ W n x ≤ 1 := by
    induction n generalizing x with
    | zero => by_cases hx : x = 0 <;> simp [W, hx, avoid]
    | succ n ih =>
      by_cases hx : x = 0
      · simp [W, hx]
      · simp only [W, hx, if_false, hrec]
        constructor
        · simpa only [hFzero] using
            (hFmono (fun _ => 0) (W n) (fun y => (ih y).1) (fun _ => by norm_num)
              (fun y => (ih y).2) x)
        · simpa only [hFone] using
            (hFmono (W n) (fun _ => 1) (fun y => (ih y).2) (fun y => (ih y).2)
              (fun _ => le_rfl) x)
  have hWinc (n : ℕ) (x : Point) : W n x ≤ W (n + 1) x := by
    induction n generalizing x with
    | zero =>
      by_cases hx : x = 0
      · simp [W, hx]
      · simpa only [show W 0 x = 0 by simp [W, avoid, hx]] using (hW 1 x).1
    | succ n ih =>
      by_cases hx : x = 0
      · simp [W, hx]
      · simp only [W, hx, if_false]
        rw [hrec n x, hrec (n + 1) x]
        exact hFmono (W n) (W (n + 1)) ih (fun y => (hW n y).2)
          (fun y => (hW (n + 1) y).2) x
  let H (x : Point) : ℝ := ⨆ n, W n x
  have hBdd (x : Point) : BddAbove (Set.range fun n => W n x) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hW n x).2⟩
  have hlim (x : Point) : Tendsto (fun n => W n x) atTop (𝓝 (H x)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => hWinc n x) (hBdd x)
  have hHle (x : Point) : H x ≤ 1 := ciSup_le fun n => (hW n x).2
  have hHge (x : Point) : 0 ≤ H x := (hW 0 x).1.trans (le_ciSup (hBdd x) 0)
  have hH0 : H 0 = 1 := by simp [H, W]
  have hFlim (x : Point) : Tendsto (fun n => avoidOperator p (W n) x) atTop
      (𝓝 (avoidOperator p H x)) := by
    unfold avoidOperator
    apply Tendsto.div_const
    exact tendsto_finsetSum Finset.univ fun k _ =>
      (((hlim (x + Pi.single k 1)).add (hlim (x - Pi.single k 1))).const_mul
        ((1 + p) / 2)).sub (((hlim (x + Pi.single k 1)).const_mul p).mul
        (hlim (x - Pi.single k 1)))
  have hsuper (x : Point) : avoidOperator p H x ≤ H x := by
    by_cases hx : x = 0
    · subst x
      rw [hH0]
      simpa only [hFone] using hFmono H (fun _ => 1) hHle hHle (fun _ => le_rfl) 0
    · have hshift : Tendsto (fun n => W (n + 1) x) atTop (𝓝 (H x)) :=
        (hlim x).comp (tendsto_add_atTop_nat 1)
      have he (n : ℕ) : W (n + 1) x = avoidOperator p (W n) x := by
        simpa only [W, hx, if_false] using hrec n x
      rw [tendsto_nhds_unique (hFlim x) (hshift.congr he)]
  have hpropagate (x : Point) (hx : H x = 0) (k : Fin 3) :
      H (x + Pi.single k 1) = 0 ∧ H (x - Pi.single k 1) = 0 := by
    let a (j : Fin 3) := H (x + Pi.single j 1)
    let b (j : Fin 3) := H (x - Pi.single j 1)
    have hnn (j : Fin 3) : 0 ≤ term (a j) (b j) := by
      have hm := hterm 0 0 (a j) (b j) (hHge _) (hHge _) (by norm_num) (hHle _)
      simpa [term] using hm
    have hsum : (∑ j : Fin 3, term (a j) (b j)) ≤ 0 := by
      have h := hsuper x
      rw [hx] at h
      change (∑ j : Fin 3, term (a j) (b j)) / 3 ≤ 0 at h
      simpa only [zero_mul] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mp h
    have hk := (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ k)).trans hsum
    have hka : term (a k) 0 ≤ 0 :=
      (hterm (a k) 0 (a k) (b k) le_rfl (hHge _) (by norm_num) (hHle _)).trans hk
    have hkb : term 0 (b k) ≤ 0 :=
      (hterm 0 (b k) (a k) (b k) (hHge _) le_rfl (hHle _) (hHle _)).trans hk
    have hcp : 0 < (1 + p) / 2 := by positivity
    have hza : (1 + p) / 2 * a k ≤ 0 := by simpa [term] using hka
    have hzb : (1 + p) / 2 * b k ≤ 0 := by simpa [term] using hkb
    exact ⟨le_antisymm (nonpos_of_mul_nonpos_right hza hcp) (hHge _),
      le_antisymm (nonpos_of_mul_nonpos_right hzb hcp) (hHge _)⟩
  have hpos (x : Point) : 0 < H x := by
    by_contra! hx
    have hzx : H x = 0 := le_antisymm hx (hHge x)
    let S : AddSubgroup Point :=
      { carrier := {z | ∀ y, H (y + z) = 0 ↔ H y = 0}
        zero_mem' := by simp
        add_mem' := by
          intro a b ha hb y
          exact (by simpa only [add_assoc] using (hb (y + a)).trans (ha y))
        neg_mem' := by
          intro a ha y
          simpa only [add_assoc, neg_add_cancel, add_zero] using (ha (y + -a)).symm }
    have hs (k : Fin 3) : Pi.single k (1 : ℤ) ∈ S := by
      intro y
      refine ⟨fun hy => ?_, fun hy => (hpropagate y hy k).1⟩
      simpa only [add_sub_cancel_right] using (hpropagate (y + Pi.single k 1) hy k).2
    have hmem (z : Point) : z ∈ S := by
      rw [← Finset.univ_sum_single z]
      apply S.sum_mem
      intro k _
      convert S.zsmul_mem (hs k) (z k) using 1
      ext j
      by_cases hj : j = k
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    have hz0 : H 0 = 0 := by
      simpa using (hmem (-x) x).mpr hzx
    linarith
  have hall := hunique H hpos hHle hsuper
  have hF0 : avoidOperator p H 0 = 1 := by
    have he : H = fun _ => 1 := funext hall
    rw [he, hFone]
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have hlim0 : Tendsto (fun n => 1 - avoidOperator p (W n) 0) atTop (𝓝 0) := by
    simpa only [hF0, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hFlim 0)
  exact hlim0.congr fun n => by rw [← hrec]; ring

end OMA.S_mo_244828

namespace OMA.S_mo_244828
/-- A positive supersolution is identically one. At a putative subunit value,
choose a tent with small enough decay and compare at its minimum ratio. -/
theorem latticeSupersolution (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (H : Point → ℝ)
    (hpos : ∀ x, 0 < H x) (hle : ∀ x, H x ≤ 1)
    (hs : ∀ x, avoidOperator p H x ≤ H x) : ∀ x, H x = 1 := by
  classical
  intro y
  by_contra hy
  let gap := p * (1 - H y)
  have hgap : 0 < gap := mul_pos hp (sub_pos.mpr (lt_of_le_of_ne (hle y) hy))
  let ε := gap / (2 * (1 + gap))
  have hε : 0 < ε := div_pos hgap (by positivity)
  have hε1 : ε < 1 := (div_lt_one (by positivity : 0 < 2 * (1 + gap))).2 (by linarith)
  obtain ⟨φ, T, hφy, hφnonneg, hφle, hφzero, htent⟩ := latticeTent ε hε y
  let S := T.filter fun x => 0 < φ x
  have hyS : y ∈ S := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · by_contra hn
      exact one_ne_zero (hφy.symm.trans (hφzero y hn))
    · rw [hφy]; exact one_pos
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image S (fun x => H x / φ x) ⟨y, hyS⟩
  let c := H m / φ m
  have hφm : 0 < φ m := (Finset.mem_filter.mp hmS).2
  have hc : 0 < c := div_pos (hpos m) hφm
  have hcy : c ≤ H y := by simpa only [hφy, div_one] using hmin y hyS
  have hc1 : c ≤ 1 := hcy.trans (hle y)
  have hcmp (x : Point) : c * φ x ≤ H x := by
    by_cases hn : x ∈ S
    · exact (le_div_iff₀ (Finset.mem_filter.mp hn).2).mp (hmin x hn)
    · have hz : φ x = 0 := by
        by_cases ht : x ∈ T
        · exact le_antisymm (le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨ht, h⟩))
            (hφnonneg x)
        · exact hφzero x ht
      rw [hz, mul_zero]
      exact (hpos x).le
  have heq : c * φ m = H m := div_mul_cancel₀ _ hφm.ne'
  let pair (u v : ℝ) := (1 + p) / 2 * (u + v) - p * u * v
  have coef_nonneg (w : ℝ) (hw : w ≤ 1) : 0 ≤ (1 + p) / 2 - p * w := by
    nlinarith only [hp1, mul_nonneg hp.le (sub_nonneg.mpr hw)]
  have pair_mono (u' u v' v : ℝ) (hu : u' ≤ u) (hv : v' ≤ v)
      (hv1 : v ≤ 1) (hu'1 : u' ≤ 1) : pair u' v' ≤ pair u v := by
    calc
      pair u' v' ≤ pair u' v' + ((1 + p) / 2 - p * v) * (u - u') +
          ((1 + p) / 2 - p * u') * (v - v') :=
        le_add_of_nonneg_right (mul_nonneg (coef_nonneg _ hu'1) (sub_nonneg.mpr hv)) |>.trans'
          (le_add_of_nonneg_right (mul_nonneg (coef_nonneg _ hv1) (sub_nonneg.mpr hu)))
      _ = pair u v := by dsimp [pair]; ring
  have pair_test (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1) :
      c * (1 + p - p * c) / 2 * (u + v) ≤ pair (c * u) (c * v) := by
    have h₂ : 0 ≤ u + v - 2 * u * v := by
      nlinarith only [mul_nonneg hu (sub_nonneg.mpr hv1), mul_nonneg hv (sub_nonneg.mpr hu1)]
    dsimp [pair]
    nlinarith only [mul_nonneg (show 0 ≤ p * c ^ 2 / 2 by positivity) h₂]
  have hfact : 0 ≤ 1 + p - p * c := by
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hc1)]
  have hterm (k : Fin 3) :
      c * (1 + p - p * c) * (1 - ε) * φ m ≤
        pair (H (m + Pi.single k 1)) (H (m - Pi.single k 1)) := by
    let l := m + Pi.single k 1
    let r := m - Pi.single k 1
    have h₁ := mul_le_mul_of_nonneg_left (htent m k)
      (show 0 ≤ c * (1 + p - p * c) / 2 by positivity)
    have hl := pair_test (φ l) (φ r) (hφnonneg l) (hφnonneg r) (hφle l) (hφle r)
    have hcl : c * φ l ≤ 1 := (hcmp l).trans (hle l)
    have hr := pair_mono (c * φ l) (H l) (c * φ r) (H r) (hcmp l) (hcmp r) (hle r) hcl
    refine le_trans ?_ (hl.trans hr)
    change c * (1 + p - p * c) / 2 * (2 * (1 - ε) * φ m) ≤ 
      c * (1 + p - p * c) / 2 * (φ l + φ r) at h₁
    nlinarith only [h₁]
  have havg : c * (1 + p - p * c) * (1 - ε) * φ m ≤ avoidOperator p H m := by
    have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hterm k)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    rw [mul_comm _ 3]
    simpa only [avoidOperator, pair, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] using hsum
  have hmax : (1 + p - p * c) * (1 - ε) ≤ 1 := by
    have hh := havg.trans (hs m)
    rw [← heq] at hh
    have hh' : c * φ m * ((1 + p - p * c) * (1 - ε)) ≤ c * φ m * 1 := by
      nlinarith only [hh]
    exact le_of_mul_le_mul_left hh' (mul_pos hc hφm)
  have hlarge : 1 + gap ≤ 1 + p - p * c := by
    dsimp [gap]
    nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hcy)]
  have hcontr := (mul_le_mul_of_nonneg_right hlarge (sub_nonneg.mpr hε1.le)).trans hmax
  have hexact : (1 + gap) * (1 - ε) = 1 + gap / 2 := by
    dsimp only [ε]
    field_simp [ne_of_gt (show 0 < 1 + gap by positivity)]
    ring
  linarith
end OMA.S_mo_244828

open OMA.S_mo_244828 in
theorem OMA.solution : type_of% @OMA.S_mo_244828.main := by
  intro p hp hp1
  exact ⟨finiteHorizonExtinction p, oneSiteTransition p,
    avoid_tendsto_zero_of_positive_supersolution p hp hp1 (latticeSupersolution p hp hp1)⟩
