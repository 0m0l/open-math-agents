import OMAReductions.R_PartitionParity_ahlgren_even_R3

/-! Prime refinement for the even values of the partition function.

The auxiliary eta quotient follows the modular form approach of Ono and Ahlgren
(Ahlgren, Indag. Math. 10 (1999), 173–181, DOI 10.1016/S0019-3577(99)80014-7).
A finite orbit for one Hecke operator gives the bounded gap certificate.
-/

section

/- Supporting algebra and counting for the partition-parity refinement. -/

open Filter Asymptotics
open scoped Function

namespace PartitionParityRefinement

theorem iterate_returns {α : Type*} {β : Type*} [Finite β] {f : α → α}
    (hf : Function.Injective f) (x : α) (g : ℕ → β)
    (hg : ∀ i j, g i = g j → f^[i] x = f^[j] x) :
    ∃ k > 0, f^[k] x = x := by
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite g
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h.symm (by omega)
  have h := hg i j h
  have hj : j = i + (j-i) := by omega
  rw [hj, Function.iterate_add_apply] at h
  exact ⟨j-i, by omega, ((hf.iterate i) h).symm⟩

abbrev BinarySeq := ℕ → ZMod 2

def u (l : ℕ) (f : BinarySeq) : BinarySeq := fun n => f (l*n)

def v (l : ℕ) (f : BinarySeq) : BinarySeq := fun n =>
  if l ∣ n then f (n/l) else 0

def step (l : ℕ) (s : BinarySeq × BinarySeq) : BinarySeq × BinarySeq :=
  (s.2, u l s.2 + v l s.2 + s.1)

theorem step_injective (l : ℕ) : Function.Injective (step l) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have e : b = d := congrArg Prod.fst h
  subst d
  exact Prod.ext (add_left_cancel (congrArg Prod.snd h)) rfl

theorem u_v (l : ℕ) (hl : 0 < l) (f : BinarySeq) : u l (v l f) = f := by
  funext n
  simp [u,v, Nat.mul_div_cancel_left _ hl]

def heckePow (l : ℕ) (f : BinarySeq) : ℕ → BinarySeq
  | 0 => f
  | k+1 => (u l)^[k+1] f + v l (heckePow l f k)

theorem u_add (l : ℕ) (f g : BinarySeq) : u l (f + g) = u l f + u l g := rfl

theorem binary_add_self (f : BinarySeq) : f + f = 0 := by
  ext n
  exact CharTwo.add_self_eq_zero (f n)

theorem heckePow_rec (l : ℕ) (hl : 0 < l) (f : BinarySeq) (k : ℕ) :
    heckePow l f (k+2) = u l (heckePow l f (k+1)) + v l (heckePow l f (k+1)) +
      heckePow l f k := by
  have h : u l (heckePow l f (k+1)) = (u l)^[k+2] f + heckePow l f k := by
    rw [heckePow, u_add, u_v l hl, Function.iterate_succ_apply' (u l) (k+1) f]
  rw [h, heckePow, add_right_comm _ (heckePow l f k),
    add_assoc (_ + v l (heckePow l f (k+1))), binary_add_self, add_zero]

theorem step_iterate_succ (l : ℕ) (hl : 0 < l) (f : BinarySeq) (k : ℕ) :
    (step l)^[k+1] (0, f) = (heckePow l f k, heckePow l f (k+1)) := by
  induction k with
  | zero =>
    simp [step, heckePow]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, heckePow_rec l hl f k]
    rfl

theorem heckePow_coprime (l : ℕ) (f : BinarySeq) (k n : ℕ) (hn : ¬ l ∣ n) :
    heckePow l f k n = f (l^k*n) := by
  have hU (i m : ℕ) : (u l)^[i] f m = f (l^i*m) := by
    induction i generalizing m with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', u, ih, pow_succ, mul_assoc]
  cases k with
  | zero => simp [heckePow]
  | succ k =>
    rw [heckePow]
    change (u l)^[k+1] f n + (if l ∣ n then heckePow l f k (n/l) else 0) = _
    rw [if_neg hn, add_zero, hU]

theorem valuation_zeros {l : ℕ} (hl : 0 < l) (f : BinarySeq) {β : Type*} [Finite β]
    (g : ℕ → β)
    (hg : ∀ i j, g i = g j → (step l)^[i] (0, f) = (step l)^[j] (0, f)) :
    ∃ e, ∀ n, ¬ l ∣ n → f (l^e*n) = 0 := by
  obtain ⟨k, hk, h⟩ := iterate_returns (step_injective l) (0, f) g hg
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [step_iterate_succ l hl] at h
  have e0 : heckePow l f e = 0 := congrArg Prod.fst h
  exact ⟨e, fun n hn => (heckePow_coprime l f e n hn).symm.trans (congr_fun e0 n)⟩

theorem progression_hits_mod (a b m r : ℕ) (hm : 0 < m) (hab : a.Coprime m) :
    ∃ s < m, a*s+b ≡ r [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  let z : ZMod m := ((ZMod.unitOfCoprime a hab)⁻¹ : (ZMod m)ˣ) * ((r : ZMod m) - b)
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  have he : (a : ZMod m) * z = (r : ZMod m) - b := by
    let w := ZMod.unitOfCoprime a hab
    change (a : ZMod m) * ((w⁻¹ : (ZMod m)ˣ) * _) = _
    have hw : (w : ZMod m) = (a : ZMod m) := ZMod.coe_unitOfCoprime _ _
    rw [← hw, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [he, sub_add_cancel]

theorem progression_hits_valuation (a b l e : ℕ) (hl : l.Prime) (ha : ¬ l ∣ a) :
    ∃ s < l^(e+1), ∃ n, ¬ l ∣ n ∧ a*s+b = l^e*n := by
  obtain ⟨s, hs, h⟩ := progression_hits_mod a b (l^(e+1)) (l^e) (pow_pos hl.pos _)
    (Nat.Coprime.pow_right _ ((hl.coprime_iff_not_dvd.mpr ha).symm))
  have hdiv : l^e ∣ a*s+b := by
    exact Nat.modEq_zero_iff_dvd.mp
      ((h.of_dvd (pow_dvd_pow _ (by omega))).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  obtain ⟨n, hn⟩ := hdiv
  refine ⟨s, hs, n, ?_, hn⟩
  intro hd
  obtain ⟨m, rfl⟩ := hd
  rw [hn, ← mul_assoc, ← pow_succ, Nat.ModEq] at h
  rw [Nat.mul_mod_right, Nat.mod_eq_of_lt] at h
  · exact (pow_pos hl.pos _).ne' h.symm
  · rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hl.pos _) hl.one_lt

theorem finite_binary_reduction (W : Submodule ℤ (ℕ → ℤ)) {N : ℕ}
    (hN : Function.Injective (fun f : W => fun n : Fin N => f.val n)) :
    (Set.range (fun f : W => fun n => (f.val n : ZMod 2))).Finite := by
  let trunc : W →ₗ[ℤ] (Fin N → ℤ) :=
    { toFun := fun f n => f.val n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : Module.Finite ℤ W :=
    ⟨Submodule.fg_of_fg_map_injective trunc hN (IsNoetherian.noetherian _)⟩
  obtain ⟨k, gen, hgen⟩ := Module.Finite.exists_fin (R := ℤ) (M := W)
  let red : W → BinarySeq := fun f n => f.val n
  let V : Submodule (ZMod 2) BinarySeq := Submodule.span _ (Set.range (red ∘ gen))
  have hV : ∀ f : W, red f ∈ V := by
    intro f
    have h : f ∈ Submodule.span ℤ (Set.range gen) := by simp [hgen]
    refine Submodule.span_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_)
      (fun a x _ hx => ?_) h
    · obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    · have h0 : red 0 = 0 := by ext n; simp [red]
      rw [h0]
      exact V.zero_mem
    · have ha : red (x+y) = red x + red y := by ext n; simp [red]
      rw [ha]
      exact V.add_mem hx hy
    · have ha : red (a • x) = (a : ZMod 2) • red x := by ext n; simp [red]
      rw [ha]
      exact V.smul_mem _ hx
  let : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite _ (Set.finite_range _)
  let : Finite V := Module.finite_of_finite (ZMod 2)
  exact (Set.toFinite (V : Set BinarySeq)).subset (Set.range_subset_iff.mpr hV)

theorem restriction (r d D : ℕ) (h : d ∣ D)
    (hD : (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD D] ∧
        Even n.partitionNumber}.ncard : ℝ))) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧
        Even n.partitionNumber}.ncard : ℝ)) := by
  refine hD.trans (.of_bound 1 (.of_forall fun X => ?_))
  let S (m : ℕ) := {n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD m] ∧ Even n.partitionNumber}
  have hS : (S d).Finite :=
    (Set.finite_Iic ⌊X⌋₊).subset (fun _ hn => Nat.le_floor hn.1)
  have hsub : S D ⊆ S d := fun _ hn => ⟨hn.1, hn.2.1.of_dvd h, hn.2.2⟩
  change ‖((S D).ncard : ℝ)‖ ≤ 1 * ‖((S d).ncard : ℝ)‖
  simpa using (show ((S D).ncard : ℝ) ≤ (S d).ncard by
    exact_mod_cast Set.ncard_le_ncard hsub hS)

open PowerSeries in
theorem count_from_valuation_zeros (D r l offset stepSize : ℕ) (hD : 0 < D)
    (hl : l.Prime) (hcop : ¬ l ∣ stepSize * D) (f : BinarySeq)
    (hf : ∀ n, f (offset + stepSize*n) = coeff n
      (expand D hD.ne' (pentagonalSeries (ZMod 2)) *
        (PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2))))
    (e : ℕ) (hz : ∀ n, ¬ l ∣ n → f (l^e*n) = 0) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD D] ∧
        Even n.partitionNumber}.ncard : ℝ)) := by
  have cover := OMA.R_PartitionParity_ahlgren_even_R3.boundedGapReal
    D (r % D) (l^(e+1)) hD (Nat.mod_lt _ hD) (pow_pos hl.pos _) ?_
  · simpa [Nat.ModEq] using cover
  intro B
  obtain ⟨s, hs, n, hn, he⟩ := progression_hits_valuation
    (stepSize*D) (offset + stepSize*(D*B + r%D)) l e hl hcop
  refine ⟨s, hs, ?_⟩
  rw [← hf, show offset + stepSize*(D*(B+s)+ r%D) =
    stepSize*D*s + (offset + stepSize*(D*B + r%D)) by ring, he]
  exact hz _ hn

end PartitionParityRefinement

section

/- Formal Euler series and changes of variable in Fourier expansions. -/

open Matrix UpperHalfPlane Complex Filter PowerSeries Function
open scoped MatrixGroups ModularForm ComplexConjugate Real Topology PowerSeries.WithPiTopology
open scoped Manifold

namespace PartitionParityRefinement

noncomputable section

theorem hasSum_expand_series (a : ℕ) (ha : a ≠ 0) (s : PowerSeries ℂ)
    (q t : ℂ) (h : HasSum (fun n => coeff n s * (q^a)^n) t) :
    HasSum (fun n => coeff n (expand a ha s) * q^n) t := by
  let e : ℕ → ℕ := fun i => a*i
  have hi : Injective e := fun b c h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) h
  apply (hi.hasSum_iff (fun n hn => ?_)).mp
  · simpa only [Function.comp_def, e, coeff_expand_mul, pow_mul] using h
  · have hd : ¬ a ∣ n := fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩
    rw [coeff_expand_of_not_dvd _ _ _ hd, zero_mul]

theorem hasSum_shift_series (a : ℕ) (s : PowerSeries ℂ)
    (q t : ℂ) (h : HasSum (fun n => coeff n s * q^n) t) :
    HasSum (fun n => coeff n (X^a * s) * q^n) (q^a * t) := by
  let e : ℕ → ℕ := fun n => a+n
  have hi : Injective e := fun b c h => Nat.add_left_cancel h
  apply (hi.hasSum_iff (fun n hn => ?_)).mp
  · refine (h.mul_left (q^a)).congr_fun (fun n => ?_)
    dsimp [Function.comp_def,e]
    rw [add_comm a, coeff_X_pow_mul, pow_add]
    ring
  · have hlt : n < a := by
      by_contra! h
      exact hn ⟨n-a, Nat.add_sub_of_le h⟩
    have ho : (a : ℕ∞) ≤ (X^a * s).order := by
      exact (by
        rw [order_X_pow]
        exact le_add_of_nonneg_right bot_le : (a : ℕ∞) ≤ (X^a : PowerSeries ℂ).order + s.order).trans
        (le_order_mul (X^a) s)
    rw [coeff_of_lt_order _ ((by exact_mod_cast hlt : (n : ℕ∞) < a).trans_le ho), zero_mul]

theorem qParam_pow_scale (h : ℕ) (hh : h ≠ 0) (a : ℕ) (τ : ℍ) :
    (Periodic.qParam (h : ℝ) τ) ^ (h*a) = Periodic.qParam 1 ((a : ℂ) * τ) := by
  have hne : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  simp only [Periodic.qParam, ← Complex.exp_nat_mul, Complex.ofReal_natCast, Nat.cast_mul,
    Complex.ofReal_one, div_one]
  congr 1
  field_simp

theorem pentagonal_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (pentagonalSeries R) = pentagonalSeries S := by
  ext n
  rw [coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨a,rfl⟩ := h
    simp
  · rw [coeff_pentagonalSeries_eq_zero _ h, coeff_pentagonalSeries_eq_zero _ h, map_zero]

theorem pentagonal_unit (R : Type*) [CommRing R] : IsUnit (pentagonalSeries R) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff]
  have h := coeff_pentagonalSeries_pentagonal R 0
  have h0 : pentagonal 0 = 0 := by decide
  rw [h0] at h
  rw [h]
  simp

def partitionSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk (fun n => (Nat.partitionNumber n : R))

theorem geomPS {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R]
    {i : ℕ} (hi : i ≠ 0) :
    (1 - (X : PowerSeries R)^i) * (1 + ∑' j : ℕ, (X : PowerSeries R)^(i*(j+1))) = 1 := by
  have hsum : Summable (fun j : ℕ => (X : PowerSeries R)^(i*(j+1))) := by
    convert Nat.Partition.summable_genFun_term' (R := R) (fun _ _ => 1) hi using 1
    simp
  rw [sub_mul, one_mul, mul_add, mul_one, ← hsum.tsum_mul_left]
  have hshift : (∑' j : ℕ, (X : PowerSeries R)^(i*(j+1))) =
      X^i + ∑' j : ℕ, (X : PowerSeries R)^i * X^(i*(j+1)) := by
    rw [← hsum.sum_add_tsum_nat_add 1]
    rw [Finset.sum_range_one, zero_add, Nat.mul_one]
    apply congrArg (fun t : PowerSeries R => X^i + t)
    exact tsum_congr (fun j : ℕ => by rw [← pow_add]; congr 1; ring)
  rw [hshift]
  abel

theorem partition_inverse (R : Type*) [CommRing R] :
    pentagonalSeries R * partitionSeries R = 1 := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  let f : ℕ → ℕ → R := fun _ _ => 1
  have he : Nat.Partition.genFun f = partitionSeries R := by
    ext n
    simp [f, partitionSeries, Nat.partitionNumber, Finsupp.prod]
  have hprod := Nat.Partition.hasProd_genFun f
  rw [he] at hprod
  have both := (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).mul hprod
  have hterm (i : ℕ) :
      (1 - (X : PowerSeries R)^(i+1)) *
        (1 + ∑' j, f (i+1) (j+1) • (X : PowerSeries R)^((i+1)*(j+1))) = 1 := by
    simpa [f] using (geomPS (R := R) (i := i+1) (by omega))
  simp only [hterm] at both
  exact both.unique hasProd_one

theorem expand_frob (s : PowerSeries (ZMod 2)) (n : ℕ) :
    expand (2^n) (by positivity) s = s ^ (2^n) := by
  have he : iterateFrobenius (ZMod 2) 2 n = RingHom.id _ := by
    ext a
    fin_cases a
    · change iterateFrobenius (ZMod 2) 2 n 0 = 0
      exact map_zero _
    · change iterateFrobenius (ZMod 2) 2 n 1 = 1
      exact map_one _
  have hh := MvPowerSeries.map_iterateFrobenius_expand
    (p := 2) (hp := by decide) s n
  simpa [he, PowerSeries.expand] using hh

end

end PartitionParityRefinement

end

end


section

/- Analytic pentagonal identity for the Euler product.
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Adapted from Weiyi Wang, Mathlib/Combinatorics/Enumerative/Pentagonal/EulerFunction.lean
at mathlib4 commit a78f66ab84d18caad4f74f242218038874bfd5ad (Apache 2.0).
-/

open Filter Finset

namespace PartitionParityRefinement

noncomputable section

variable {R : Type*} [NormedCommRing R] [NormOneClass R]

lemma pow_mul_prod_bound (k n : ℕ) {x : R} (hx : ‖x‖ < 1) :
    ‖x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      ‖x‖ ^ ((k + 1) * n) * ∏' i, (1 + ‖x‖ ^ i) := by
  grw [norm_mul_le, Finset.norm_prod_le, norm_pow_le]
  refine mul_le_mul_of_nonneg_left ?_ (by simp)
  trans ∏ i ∈ Ico (k + 1) (n + 1 + (k + 1)), (1 + ‖x‖ ^ i)
  · rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    gcongr
    grw [norm_sub_le, norm_one, norm_pow_le, add_right_comm]
  have : Multipliable (1 + ‖x‖ ^ ·) := multipliable_one_add_of_summable (by simpa using hx)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds this.hasProd
    (eventually_atTop.2 ⟨Ico (k+1) (n+1+(k+1)), fun s hs => ?_⟩)
  exact prod_le_prod_of_subset_of_one_le hs (fun _ _ => by positivity)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))

lemma summable_norm_pow_mul_prod (k : ℕ) {x : R} (hx : ‖x‖ < 1) :
    Summable fun n ↦ ‖x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ := by
  refine (Summable.mul_right _ ?_).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (pow_mul_prod_bound k · hx)
  simp_rw [pow_mul]
  apply summable_geometric_of_lt_one (by simp)
  exact (pow_lt_one_iff_of_nonneg (by simp) (by simp)).mpr hx

lemma tsum_pow_mul_prod_bound (k : ℕ) {x : R} (hx : ‖x‖ < 1) :
    ‖∑' n, x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      (1 - ‖x‖)⁻¹ * ∏' i, (1 + ‖x‖ ^ i) := by
  refine tsum_of_norm_bounded (g := fun n ↦ ‖x‖ ^ n * ∏' i, (1 + ‖x‖ ^ i)) ?_ fun n ↦ ?_
  · rw [← tsum_geometric_of_lt_one (by simp) hx]
    exact (summable_geometric_of_lt_one (by simp) hx).hasSum.mul_right _
  · apply (pow_mul_prod_bound k n hx).trans
    gcongr ?_ * ?_
    · exact tprod_nonneg fun _ ↦ by positivity
    · grind [mul_comm, pow_mul, pow_le_of_le_one (by simp) (pow_le_one₀ (by simp) hx.le)]

lemma multipliable_one_sub_pow_add [CompleteSpace R] (k : ℕ) {x : R} (hx : ‖x‖ < 1) :
    Multipliable (fun n ↦ 1 - x ^ (n + k + 1)) := by
  simp_rw [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  simp only [norm_neg]
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_pow_le _ _)
  simp_rw [pow_add]
  exact ((summable_geometric_of_lt_one (by simp) hx).mul_right _).mul_right _

def eulerFun (x : R) : R := ∑' n, (PowerSeries.pentagonalSeries R).coeff n * x ^ n

variable [CompleteSpace R]

theorem hasSum_eulerFun_pentagonalSeries {x : R} (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ (PowerSeries.pentagonalSeries R).coeff n * x ^ n) (eulerFun x) := by
  refine (Summable.hasSum_iff ?_).mpr rfl
  refine (summable_geometric_of_lt_one (norm_nonneg x) hx).of_norm_bounded fun n ↦ ?_
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    grw [norm_mul_le, norm_pow_le, norm_pow_le]
    simp
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero R hn]

theorem hasSum_eulerFun_pentagonal {x : R} (hx : ‖x‖ < 1) :
    HasSum (fun k ↦ k.negOnePow * x ^ pentagonal k) (eulerFun x) := by
  refine (pentagonal_injective.hasSum_iff (fun n hn => ?_)).mpr
    (hasSum_eulerFun_pentagonalSeries hx) |>.congr_fun (fun k => ?_)
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero R hn]
  · simp

theorem hasSum_eulerFun_pentagonal_pair {x : R} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)))
      (eulerFun x) := by
  have h := hasSum_eulerFun_pentagonal hx
  rw [← neg_injective.hasSum_iff (by simp [neg_involutive.surjective.range_eq])] at h
  convert h.nat_add_neg_add_one with k
  simp [-Int.coe_negOnePow, Int.negOnePow_add, Int.coe_negOnePow_natCast]
  ring

theorem eulerFun_eq_tsum_pentagonal_pair {x : R} (hx : ‖x‖ < 1) :
    eulerFun x = ∑' k : ℕ, (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)) :=
  (hasSum_eulerFun_pentagonal_pair hx).tsum_eq.symm

/-- **Pentagonal number theorem** for Euler function, expressed as an infinite product.
See `eulerFun_eq_tsum_pentagonal` that expresses `eulerFun` as an infinite sum. -/
theorem eulerFun_eq_tprod {x : R} (hx : ‖x‖ < 1) :
    eulerFun x = ∏' n : ℕ, (1 - x ^ (n + 1)) := by
  rw [eulerFun_eq_tsum_pentagonal_pair hx]
  refine (Pentagonal.tprod_one_sub_pow ?_ ?_ ?_ ?_ ?_).symm
  · exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  · exact fun k ↦ (summable_norm_pow_mul_prod k hx).of_norm
  · exact (multipliable_one_sub_pow_add · hx)
  · exact (hasSum_eulerFun_pentagonal_pair hx).summable
  · apply Tendsto.zero_mul_isBoundedUnder_le
    · have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun k : ℕ => (-1 : R) ^ (k+1)) := by
        refine isBoundedUnder_of ⟨1, fun n => (norm_pow_le _ _).trans ?_⟩
        rw [norm_neg, norm_one, one_pow]
      refine isBoundedUnder_le_mul_tendsto_zero hb ?_
      apply (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).comp
      rw [tendsto_atTop_atTop]
      exact fun k ↦ ⟨k, fun n hn ↦ hn.trans (by grind)⟩
    · exact isBoundedUnder_of ⟨_, fun k ↦ tsum_pow_mul_prod_bound k hx⟩


end

end PartitionParityRefinement

end


section

/- Finiteness of integral expansions modulo two at a principal congruence level. -/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane Filter PowerSeries Function
open scoped MatrixGroups ModularForm ComplexConjugate Real Topology Pointwise
open CongruenceSubgroup

namespace PartitionParityRefinement

noncomputable section

abbrev level (N : ℕ) := (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ))

theorem period_level (N : ℕ) : (N : ℝ) ∈ (level N).strictPeriods := by
  simp

theorem period_full (N : ℕ) : (N : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_SL2Z, AddSubgroup.mem_zmultiples_iff]
  exact ⟨(N : ℤ), by simp⟩

theorem level_le_full (N : ℕ) : level N ≤ 𝒮ℒ := by
  rintro _ ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

theorem norm_slash_level {N : ℕ} (γ : SL(2, ℤ)) :
    ConjAct.toConjAct ((γ : GL (Fin 2) ℝ)⁻¹) • level N = level N := by
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · rintro ⟨a, ha, he⟩
    have hh : γ⁻¹*a*γ ∈ Gamma N := by
      have : (Gamma N).Normal := Gamma_normal N
      simpa [mul_assoc] using this.conj_mem a ha γ⁻¹
    refine ⟨_, hh, ?_⟩
    simp only [ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul] at he
    change mapGL ℝ a = mapGL ℝ γ * g * (mapGL ℝ γ)⁻¹ at he
    simp [he, mul_assoc, map_mul]
  · rintro ⟨a, ha, rfl⟩
    have : (Gamma N).Normal := Gamma_normal N
    refine ⟨γ*a*γ⁻¹, this.conj_mem a ha γ, ?_⟩
    simp only [ConjAct.toConjAct_inv, inv_inv, ConjAct.toConjAct_smul]
    change mapGL ℝ (γ*a*γ⁻¹) = mapGL ℝ γ * mapGL ℝ a * (mapGL ℝ γ)⁻¹
    simp

theorem exp_expand {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    qExpansion N f = expand N (NeZero.ne _) (qExpansion 1 f) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  ext m
  symm
  refine ModularFormClass.qExpansion_coeff_unique hN (period_full N) (f := f)
    (c := fun i => coeff i (expand N (NeZero.ne _) (qExpansion 1 f))) ?_ m
  intro τ
  have h1 : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have hf := ModularForm.hasSum_qExpansion f one_pos h1 τ
  have he : (Periodic.qParam ↑N τ) ^ N = Periodic.qParam 1 τ := by
    have hne : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp only [Periodic.qParam, ← Complex.exp_nat_mul, Complex.ofReal_natCast, Complex.ofReal_one, div_one]
    congr 1
    field_simp
  let e : ℕ → ℕ := fun i => N*i
  have hi : Function.Injective e := fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne N)) h
  let s := fun i : ℕ => (expand N (NeZero.ne _) (qExpansion 1 f)).coeff i • Periodic.qParam ↑N τ ^ i
  have hsub : Function.support s ⊆ Set.range e := by
    intro i hi
    have hd : N ∣ i := by
      by_contra h
      exact hi (by simp [s, coeff_expand_of_not_dvd _ _ _ h])
    obtain ⟨j, rfl⟩ := hd
    exact ⟨j, rfl⟩
  change HasSum s (f τ)
  apply (hi.hasSum_iff (fun i hi => notMem_support.mp (fun hs => hi (hsub hs)))).mp
  simpa [Function.comp_def, s, e, coeff_expand_mul, pow_mul, he, smul_eq_mul] using hf

theorem exp_prod {ι : Type*} (s : Finset ι) {h : ℝ} (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (f i)) 0) :
    qExpansion h (∏ i ∈ s, f i) = ∏ i ∈ s, qExpansion h (f i) ∧
    AnalyticAt ℂ (cuspFunction h (∏ i ∈ s, f i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp [qExpansion_one], ?_⟩
    have he : cuspFunction h (1 : ℍ → ℂ) = 1 := by
      ext z
      by_cases hz : z = 0
      · subst z
        simp only [cuspFunction, Periodic.cuspFunction, Function.update_self]
        change (𝓝[≠] (0 : ℂ)).limUnder (fun _ : ℂ => (1 : ℂ)) = 1
        exact tendsto_const_nhds.limUnder_eq
      · simp [cuspFunction, Periodic.cuspFunction, hz]
    rw [Finset.prod_empty, he]
    exact analyticAt_const
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    obtain ⟨eq, an⟩ := ih hf.2
    simp only [Finset.prod_insert hi]
    refine ⟨?_, ?_⟩
    · rw [qExpansion_mul hf.1 an, eq]
    · rw [cuspFunction_mul hf.1.continuousAt an.continuousAt]
      exact hf.1.mul an

theorem jet_injective {N : ℕ} [NeZero N] (k : ℤ) :
    ∃ B : ℕ, Function.Injective
      (fun f : ModularForm (level N) k => fun n : Fin B => coeff n (qExpansion N f)) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let Q := 𝒮ℒ ⧸ (level N).subgroupOf 𝒮ℒ
  let : Fintype Q := Fintype.ofFinite Q
  let K := k * Nat.card Q
  let B := N * (K.toNat / 12) + 1
  have hzero (f : ModularForm (level N) k)
      (hz : ∀ n < B, coeff n (qExpansion N f) = 0) : f = 0 := by
    let g : ModularForm 𝒮ℒ K := ModularForm.norm 𝒮ℒ f
    let tr : Q → ℍ → ℂ := SlashInvariantForm.quotientFunc f
    have han (q : Q) : AnalyticAt ℂ (cuspFunction N (tr q)) 0 := by
      induction q using Quotient.inductionOn with
      | h a =>
        obtain ⟨γ, hγ⟩ := a.2
        let fa : ModularForm (level N) k :=
          (ModularForm.translate f a.val⁻¹).mcast rfl (by
            rw [inv_inv, ← hγ]
            have h := (norm_slash_level (N := N) γ⁻¹).symm
            change level N = ConjAct.toConjAct (((mapGL ℝ) γ⁻¹)⁻¹) • level N at h
            simpa using h)
        change AnalyticAt ℂ (cuspFunction N (f ∣[k] a.val⁻¹)) 0
        exact ModularFormClass.analyticAt_cuspFunction_zero fa hN (period_level N)
    have hg : (g : ℍ → ℂ) = ∏ q : Q, tr q := ModularForm.coe_norm 𝒮ℒ f
    have hord : (B : ℕ∞) ≤ (qExpansion N g).order := by
      rw [hg, (exp_prod _ tr (fun i _ => han i)).1]
      refine le_trans ?_ (PowerSeries.le_order_prod _ _)
      let i : Q := ⟦(1 : 𝒮ℒ)⟧
      have hle : (qExpansion N (tr i)).order ≤ ∑ q : Q, (qExpansion N (tr q)).order :=
        Finset.single_le_sum (f := fun q : Q => (qExpansion N (tr q)).order)
          (fun _ _ => bot_le) (Finset.mem_univ i)
      apply le_trans ?_ hle
      have hi : tr i = f := by simp [i, tr]
      rw [hi]
      refine PowerSeries.le_order _ _ (fun n hn => hz n ?_)
      exact_mod_cast hn
    have hsturm : (↑(K.toNat / 12) : ℕ∞) < (qExpansion 1 g).order := by
      by_contra! hn
      rw [exp_expand, order_expand] at hord
      have hN' := nsmul_le_nsmul_right hn N
      have : (B : ℕ∞) ≤ ((N * (K.toNat / 12) : ℕ) : ℕ∞) := by
        exact hord.trans (by simpa [nsmul_eq_mul] using hN')
      have hB : B ≤ N * (K.toNat / 12) := by exact_mod_cast this
      dsimp [B] at hB
      omega
    exact DFunLike.coe_injective (ModularForm.norm_eq_zero_iff 𝒮ℒ f |>.mp
      (ModularForm.sturm_bound_levelOne hsturm))
  refine ⟨B, fun f g he => sub_eq_zero.mp (hzero (f-g) fun n hn => ?_)⟩
  have e := congrFun he ⟨n, hn⟩
  simp [FunLike.coe_sub, ModularForm.qExpansion_sub hN (period_level N), e]

def intSeries (N : ℕ) [NeZero N] (k : ℤ) : Submodule ℤ (ℕ → ℤ) where
  carrier := {a | ∃ f : ModularForm (level N) k, ∀ n, coeff n (qExpansion N f) = (a n : ℂ)}
  zero_mem' := ⟨0, by simp [qExpansion_zero]⟩
  add_mem' := by
    rintro a b ⟨f,hf⟩ ⟨g,hg⟩
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    refine ⟨f+g, fun n => ?_⟩
    simp only [FunLike.coe_add, ModularForm.qExpansion_add hN (period_level N), map_add,
      Pi.add_apply, Int.cast_add, hf, hg]
  smul_mem' := by
    rintro a b ⟨f,hf⟩
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    refine ⟨(a : ℂ) • f, fun n => ?_⟩
    simp [FunLike.coe_smul, ModularForm.qExpansion_smul hN (period_level N), hf]

end

end PartitionParityRefinement

end


section

/- Determinant-prime matrices for a single Fourier operator. -/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane Filter Function CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise Real Topology

namespace PartitionParityRefinement

noncomputable section

def tri (a b d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a,b;0,d]

theorem tri_det (a b d : ℤ) : (tri a b d).det = a*d := by simp [tri, Matrix.det_fin_two]

def hRep (N l : ℕ) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => tri l 0 1
  | some i => tri 1 ((N : ℤ)*i.val) l

theorem hRep_det (N l : ℕ) (i : Option (Fin l)) : (hRep N l i).det = l := by
  cases i <;> simp [hRep, tri_det]

theorem hRep_mod (N l : ℕ) (hl : l ≡ 1 [MOD N]) (i : Option (Fin l)) :
    (hRep N l i).map (Int.castRingHom (ZMod N)) = 1 := by
  have h : (l : ZMod N) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff l 1 N).mpr hl
  cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [hRep, tri, h]

theorem factor_prime_matrix {N l : ℕ} (hN : ¬ l ∣ N) [Fact l.Prime]
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = (l : ℤ)) :
    ∃ i : Option (Fin l), ∃ B : SL(2, ℤ), A = B.val * hRep N l i := by
  classical
  have hl := (Fact.out : l.Prime)
  let z (i j : Fin 2) : ZMod l := A i j
  have hD : z 0 0 * z 1 1 = z 0 1 * z 1 0 := by
    have e := congrArg (fun x : ℤ => (x : ZMod l)) hA
    simp only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self] at e
    exact sub_eq_zero.mp e
  have wrap (i : Option (Fin l)) (B : Matrix (Fin 2) (Fin 2) ℤ)
      (e : A = B * hRep N l i) : ∃ j, ∃ C : SL(2, ℤ), A = C.val * hRep N l j := by
    have h := congrArg Matrix.det e
    rw [hA, Matrix.det_mul, hRep_det] at h
    have hn : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hb : B.det = 1 := mul_right_cancel₀ hn (by simpa only [one_mul] using h.symm)
    exact ⟨i, ⟨B,hb⟩, e⟩
  by_cases hz : ∀ i, z i 0 = 0
  · let B : Matrix (Fin 2) (Fin 2) ℤ := of fun i j =>
        if j = 0 then A i 0 / l else A i 1
    refine wrap none B ?_
    have div (i : Fin 2) : (l : ℤ) ∣ A i 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz i)
    ext i j
    fin_cases j
    · simp [B, hRep, tri, Matrix.mul_apply, Fin.sum_univ_two, Int.ediv_mul_cancel (div i)]
    · simp [B, hRep, tri, Matrix.mul_apply, Fin.sum_univ_two]
  · have hn : (N : ZMod l) ≠ 0 := by
      exact fun h => hN ((ZMod.natCast_eq_zero_iff N l).mp h)
    obtain ⟨w, hw⟩ : ∃ w : ZMod l, ∀ i, z i 1 = w * z i 0 := by
      by_cases h0 : z 0 0 = 0
      · have h1 : z 1 0 ≠ 0 := fun h => hz (fun i => by fin_cases i <;> assumption)
        refine ⟨z 1 1 / z 1 0, fun i => ?_⟩
        fin_cases i
        · change z 0 1 = _ * z 0 0
          simpa [h0, h1, eq_comm] using hD
        · exact (div_mul_cancel₀ _ h1).symm
      · refine ⟨z 0 1 / z 0 0, fun i => ?_⟩
        fin_cases i
        · exact (div_mul_cancel₀ _ h0).symm
        · change z 1 1 = z 0 1 / z 0 0 * z 1 0
          rw [div_mul_eq_mul_div, eq_div_iff h0, mul_comm (z 1 1)]
          exact hD
    let j : Fin l := ⟨(w / (N : ZMod l)).val, ZMod.val_lt _⟩
    let b : ℤ := (N : ℤ)*j.val
    have hb : (b : ZMod l) = w := by
      change (((N : ℤ) * (j.val : ℤ) : ℤ) : ZMod l) = w
      push_cast
      rw [ZMod.natCast_zmod_val, mul_comm, div_mul_cancel₀ _ hn]
    have div (i : Fin 2) : (l : ℤ) ∣ A i 1 - b * A i 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, Int.cast_mul, hb]
      exact sub_eq_zero.mpr (hw i)
    let B : Matrix (Fin 2) (Fin 2) ℤ := of fun i k =>
      if k = 0 then A i 0 else (A i 1 - b*A i 0) / l
    refine wrap (some j) B ?_
    ext i k
    fin_cases k
    · simp [B, hRep, tri, Matrix.mul_apply, Fin.sum_univ_two]
    · change A i 1 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [B, of_apply, hRep, tri, Fin.isValue, cons_val_zero, cons_val_one,
        Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, if_true, if_false]
      rw [Int.ediv_mul_cancel (div i)]
      dsimp [b]
      ring

theorem hRep_unique {N l : ℕ} (hN : ¬ l ∣ N) [Fact l.Prime]
    {i j : Option (Fin l)} (B : SL(2, ℤ)) (h : hRep N l i = B.val * hRep N l j) : i = j := by
  have hd := B.property
  have hl := (Fact.out : l.Prime)
  have h00 := congr_fun₂ h (0 : Fin 2) (0 : Fin 2)
  have h10 := congr_fun₂ h (1 : Fin 2) (0 : Fin 2)
  have h01 := congr_fun₂ h (0 : Fin 2) (1 : Fin 2)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hRep] at h00 h10 h01
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      simp [tri] at h00 h10
      rw [Matrix.det_fin_two, ← h00, ← h10, mul_zero, sub_zero] at hd
      have hz : (l : ℤ) ∣ 1 := ⟨_, hd.symm⟩
      have hn := Int.natAbs_dvd_natAbs.mpr hz
      exact False.elim (hl.ne_one (Nat.dvd_one.mp (by simpa using hn)))
  | some i =>
    cases j with
    | none =>
      simp [tri] at h00
      have hz : (l : ℤ) ∣ 1 := ⟨_, h00.trans (mul_comm _ _)⟩
      have hn := Int.natAbs_dvd_natAbs.mpr hz
      exact False.elim (hl.ne_one (Nat.dvd_one.mp (by simpa using hn)))
    | some j =>
      simp [tri] at h00 h01
      rw [← h00, one_mul] at h01
      have e := congrArg (fun x : ℤ => (x : ZMod l)) h01
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero] at e
      have hn : (N : ZMod l) ≠ 0 := fun h => hN ((ZMod.natCast_eq_zero_iff N l).mp h)
      have he := mul_left_cancel₀ hn e
      congr
      apply Fin.ext
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
        congrArg ZMod.val he

def castMatrix {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin 2) (Fin 2) R := A.map (Int.castRingHom R)

def toRatGL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det ≠ 0) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero (castMatrix A) (by
    change ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0
    rw [← (Int.castRingHom ℚ).map_det]
    change (A.det : ℚ) ≠ 0
    exact_mod_cast h)

def toRealGL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det ≠ 0) : GL (Fin 2) ℝ :=
  (toRatGL A h).map (Rat.castHom ℝ)

theorem coe_real_GL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det ≠ 0) :
    (toRealGL A h).val = castMatrix A := by
  ext i j
  simp [toRealGL, toRatGL, castMatrix]

theorem det_real_GL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det ≠ 0) :
    (GeneralLinearGroup.det (toRealGL A h)).val = (A.det : ℝ) := by
  change (toRealGL A h).val.det = _
  rw [coe_real_GL]
  change ((Int.castRingHom ℝ).mapMatrix A).det = _
  rw [← (Int.castRingHom ℝ).map_det]
  rfl

theorem matrix_factor_slash (N l : ℕ) (hN : ¬ l ∣ N) [Fact l.Prime] (lN : l ≡ 1 [MOD N])
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma N) :
    ∃ e : Equiv.Perm (Option (Fin l)), ∀ i,
      ∃ B : SL(2, ℤ), B ∈ Gamma N ∧ hRep N l i * γ.val = B.val * hRep N l (e i) := by
  classical
  have hd (i : Option (Fin l)) : (hRep N l i * γ.val).det = (l : ℤ) := by
    simp [Matrix.det_mul, hRep_det]
  choose g B e using fun i => factor_prime_matrix hN _ (hd i)
  have hinj : Injective g := by
    intro i j he
    apply hRep_unique hN (B i * (B j)⁻¹)
    have h := calc
      hRep N l i * γ.val = (B i).val * hRep N l (g i) := e i
      _ = (B i * (B j)⁻¹).val * (hRep N l j * γ.val) := by
        rw [e j, ← he, ← Matrix.mul_assoc]
        have heq := congrArg (fun b : SL(2, ℤ) => b.val)
          (inv_mul_cancel_right (B i) (B j))
        change ((B i * (B j)⁻¹) * B j).val = (B i).val at heq
        change _ * _ = (((B i * (B j)⁻¹) * B j).val) * _
        rw [heq]
    have := congrArg (· * (γ⁻¹).val) h
    have hi : γ.val * (γ⁻¹).val = 1 := congrArg (fun b : SL(2, ℤ) => b.val) (mul_inv_cancel γ)
    simpa only [Matrix.mul_assoc, hi, Matrix.mul_one] using this
  refine ⟨Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩, fun i => ⟨B i, ?_, e i⟩⟩
  apply Gamma_mem'.mpr
  let f := Int.castRingHom (ZMod N)
  have he := congrArg (RingHom.mapMatrix f) (e i)
  have hrep (j) : f.mapMatrix (hRep N l j) = 1 := hRep_mod N l lN j
  rw [map_mul, map_mul, hrep, hrep, one_mul, mul_one] at he
  apply Subtype.ext
  exact he.symm.trans (congrArg Subtype.val (Gamma_mem'.mp hγ))

end

end PartitionParityRefinement

end


section

/- A weight-four modular form obtained from the eighth power of Dedekind eta.
The S and T transformations use the same q-parameter calculation as
T. Diffloth, EML/EtaCocycle, and the Dedekind eta transformation in Mathlib. -/

open Complex Function Filter Asymptotics
open Matrix Matrix.SpecialLinearGroup ModularGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped ModularForm MatrixGroups Real Topology Pointwise Manifold

namespace PartitionParityRefinement

noncomputable section

def chi3 (a b c d : ZMod 3) : ZMod 3 :=
  if c = 0 then a*b else (a+d)*c

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
theorem chi3_mul :
    ∀ a b c d u v x y : ZMod 3, a*d-b*c = 1 → u*y-v*x = 1 →
      chi3 (a*u+b*x) (a*v+b*y) (c*u+d*x) (c*v+d*y) =
        chi3 a b c d + chi3 u v x y := by
  decide +kernel

def c3 (A : SL(2, ℤ)) : ZMod 3 := chi3 (A 0 0) (A 0 1) (A 1 0) (A 1 1)

theorem c3_mul (A B : SL(2, ℤ)) : c3 (A*B) = c3 A + c3 B := by
  have hd (A : SL(2, ℤ)) : (A 0 0 : ZMod 3)*(A 1 1 : ZMod 3) - (A 0 1 : ZMod 3)*(A 1 0 : ZMod 3) = 1 := by
    have := congrArg (fun n : ℤ => (n : ZMod 3)) A.prop
    simpa only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_one] using this
  simpa [c3, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
    chi3_mul _ _ _ _ _ _ _ _ (hd A) (hd B)

def zeta3 : ℂ := Complex.exp (2 * π * I / 3)

theorem zeta3_root : IsPrimitiveRoot zeta3 3 := by
  simpa [zeta3] using Complex.isPrimitiveRoot_exp 3 (by decide)

def etaChar : SL(2, ℤ) →* ℂ where
  toFun A := zeta3^(c3 A).val
  map_one' := by simp [c3, chi3]
  map_mul' A B := by
    change zeta3^(c3 (A*B)).val = zeta3^(c3 A).val * zeta3^(c3 B).val
    rw [c3_mul, ZMod.val_add, ← pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) zeta3_root.pow_eq_one

def etaEight (τ : ℍ) : ℂ := ModularForm.eta τ ^ 8

theorem etaEight_cube : etaEight ^ 3 = ModularForm.discriminant := by
  ext τ
  change (ModularForm.eta τ ^ 8)^3 = ModularForm.eta τ ^ 24
  ring

theorem etaEight_at_S : etaEight ∣[(4 : ℤ)] S = etaEight := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  have hS : ((S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [div_eq_mul_inv]
  have h := ModularForm.eta_comp_eq_csqrt_I_inv τ.2
  change ModularForm.eta (-1 / (τ : ℂ)) =
    (sqrt I)⁻¹ * (sqrt (τ : ℂ) * ModularForm.eta τ) at h
  have hs {z : ℂ} (hz : z ≠ 0) : sqrt z ^ 8 = z^4 := by
    calc sqrt z ^ 8 = Complex.exp ((4 : ℕ) * log z) := by
          rw [sqrt_eq_exp hz, ← exp_nat_mul]
          congr 1
          push_cast
          ring
      _ = z^4 := by rw [exp_nat_mul, exp_log hz]
  have h₁ : sqrt I ^ 8 = 1 := (hs I_ne_zero).trans I_pow_four
  have h₂ := hs (UpperHalfPlane.ne_zero τ)
  have hden : denom S τ = (τ : ℂ) := ModularGroup.denom_S τ
  rw [etaEight, etaEight, hS, h, hden, mul_pow, mul_pow, inv_pow, h₁, h₂,
    inv_one, one_mul, _root_.zpow_neg]
  field_simp [UpperHalfPlane.ne_zero τ]

theorem eta_add_one' (z : ℂ) :
    ModularForm.eta (z+1) = Complex.exp (2*π*I/24) * ModularForm.eta z := by
  have eq (n : ℕ) : ModularForm.eta_q n (z+1) = ModularForm.eta_q n z := by
    simp only [ModularForm.eta_q_eq_cexp]
    rw [show (2*π*I*(n+1)*(z+1) : ℂ) =
      2*π*I*(n+1)*z + ((n+1 : ℕ) : ℂ)*(2*π*I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  unfold ModularForm.eta
  simp only [eq, Function.Periodic.qParam]
  push_cast
  rw [show (2*π*I*(z+1)/24 : ℂ) = 2*π*I/24 + 2*π*I*z/24 by ring, Complex.exp_add]
  ring

theorem etaEight_at_T : etaEight ∣[(4 : ℤ)] T = zeta3 • etaEight := by
  ext τ
  rw [ModularForm.SL_slash_apply]
  have hT : ((T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    simpa using (ModularGroup.coe_T_zpow_smul_eq (z := τ) (n := 1))
  have hden : denom T τ = 1 := by
    change ((T 1 0 : ℤ) : ℂ)*(τ : ℂ) + ((T 1 1 : ℤ) : ℂ) = 1
    simp [ModularGroup.T]
  rw [etaEight, hT, hden, eta_add_one', mul_pow, _root_.one_zpow, mul_one, ← Complex.exp_nat_mul]
  change _ = zeta3 * ModularForm.eta τ ^ 8
  congr 1
  unfold zeta3
  congr 1
  push_cast
  ring

theorem etaEight_slash (A : SL(2, ℤ)) : etaEight ∣[(4 : ℤ)] A = etaChar A • etaEight := by
  have hA : A ∈ Subgroup.closure ({S,T} : Set SL(2, ℤ)) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  refine Subgroup.closure_induction (fun a ha => ?_) ?_ (fun a b _ _ ha hb => ?_)
    (fun a _ ha => ?_) hA
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · simpa [etaChar, c3, chi3, ModularGroup.S] using etaEight_at_S
    · have h : etaChar T = zeta3 := by
        change zeta3^((1 : ZMod 3).val) = _
        rw [show (1 : ZMod 3).val = 1 by decide, pow_one]
      rw [h, etaEight_at_T]
  · simp
  · rw [SlashAction.slash_mul, ha, ModularForm.SL_smul_slash, hb, smul_smul, map_mul]
  · have h := congrArg (fun f : ℍ → ℂ => f ∣[(4 : ℤ)] a⁻¹) ha
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one, ModularForm.SL_smul_slash] at h
    calc
      _ = etaChar a⁻¹ • (etaChar a • (etaEight ∣[(4 : ℤ)] a⁻¹)) := by
        rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      _ = _ := congrArg (etaChar a⁻¹ • ·) h.symm

theorem bounded_cube {f : ℍ → ℂ} (hf : IsBoundedAtImInfty (f^3)) :
    IsBoundedAtImInfty f := by
  obtain ⟨c, hc⟩ := isBigO_iff.mp hf
  refine IsBigO.of_bound (1+c) ?_
  filter_upwards [hc] with τ ht
  simp only [Pi.pow_apply, norm_pow, Pi.one_apply, norm_one, mul_one] at ht ⊢
  have hc0 : 0 ≤ c := (pow_nonneg (norm_nonneg _) 3).trans ht
  by_cases h : ‖f τ‖ ≤ 1
  · linarith
  · have h1 : 1 ≤ ‖f τ‖ := le_of_lt (lt_of_not_ge h)
    have h2 : ‖f τ‖^1 ≤ ‖f τ‖^3 := pow_le_pow_right₀ h1 (by decide)
    rw [pow_one] at h2
    linarith

def etaEightForm : ModularForm (↑(CongruenceSubgroup.Gamma 3) : Subgroup (GL (Fin 2) ℝ)) 4 where
  toFun := etaEight
  slash_action_eq' := by
    rintro _ ⟨a,ha,rfl⟩
    change etaEight ∣[(4 : ℤ)] a = etaEight
    rw [etaEight_slash]
    obtain ⟨a0,a1,a2,a3⟩ := Gamma_mem.mp ha
    have h : etaChar a = 1 := by
      change zeta3^(chi3 (a 0 0) (a 0 1) (a 1 0) (a 1 1)).val = 1
      simp [chi3,a0,a1,a2,a3]
    rw [h,one_smul]
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine .congr (fun z hz => ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 8).differentiableWithinAt)
      (fun z hz => ?_)
    simp [etaEight, ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    apply bounded_cube
    have hP : (etaEight ∣[(4 : ℤ)] γ)^3 = ModularForm.discriminant ∣[(12 : ℤ)] γ := by
      rw [← etaEight_cube]
      ext τ
      simp only [Pi.pow_apply, ModularForm.SL_slash_apply, mul_pow]
      congr 1
      rw [← zpow_natCast, ← _root_.zpow_mul]
      norm_num
    have h := ModularFormClass.bdd_at_infty_slash CuspForm.discriminant γ
    simpa only [SlashInvariantForm.toFun_eq_coe,CuspForm.coe_discriminant,hP] using h

end

end PartitionParityRefinement

end


section

/- One determinant-prime operator, at a prime congruent to one modulo the level. -/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane Filter Function Complex PowerSeries
open scoped MatrixGroups ModularForm Pointwise Real Topology Manifold
open CongruenceSubgroup

namespace PartitionParityRefinement

noncomputable section

def triGL (a b d : ℤ) (ha : a ≠ 0) (hd : d ≠ 0) : GL (Fin 2) ℝ :=
  toRealGL (tri a b d) (by rw [tri_det]; exact mul_ne_zero ha hd)

theorem triGL_det (a b d : ℤ) (ha : a ≠ 0) (hd : d ≠ 0) :
    (GeneralLinearGroup.det (triGL a b d ha hd)).val = ((a : ℝ)*d) := by
  rw [triGL, det_real_GL, tri_det, Int.cast_mul]

theorem triGL_den (a b d : ℤ) (ha : a ≠ 0) (hd : d ≠ 0) (τ : ℍ) :
    denom (triGL a b d ha hd) τ = (d : ℂ) := by
  change ((triGL a b d ha hd).val 1 0 : ℝ) * (τ : ℂ) +
    ((triGL a b d ha hd).val 1 1 : ℝ) = _
  rw [triGL, coe_real_GL] <;> simp [castMatrix, tri]

theorem triGL_apply (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    ((triGL a b d ha.ne' hd.ne' • τ : ℍ) : ℂ) = ((a : ℂ)*(τ : ℂ) + b)/d := by
  rw [coe_smul_of_det_pos (by rw [triGL_det]; positivity), triGL_den]
  congr 1

theorem slash_tri (a b d : ℤ) (ha : 0 < a) (hd : 0 < d)
    (f : ℍ → ℂ) (k : ℤ) (τ : ℍ) :
    (f ∣[k] triGL a b d ha.ne' hd.ne') τ =
      f (triGL a b d ha.ne' hd.ne' • τ) * ((a : ℂ)*d)^(k-1) * (d : ℂ)^(-k) := by
  have hp : 0 < (GeneralLinearGroup.det (triGL a b d ha.ne' hd.ne')).val := by
    rw [triGL_det]
    positivity
  rw [ModularForm.slash_apply, σ, if_pos hp, ContinuousAlgEquiv.refl_apply, abs_of_pos hp,
    triGL_det, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_intCast, triGL_den]

def repGL (N l : ℕ) [Fact l.Prime] (i : Option (Fin l)) : GL (Fin 2) ℝ :=
  toRealGL (hRep N l i) (by
    rw [hRep_det]
    exact_mod_cast (Fact.out : l.Prime).ne_zero)

theorem rep_factor {N l : ℕ} [Fact l.Prime] {i j : Option (Fin l)} {A B : SL(2, ℤ)}
    (h : hRep N l i * A.val = B.val * hRep N l j) :
    repGL N l i * (A : GL (Fin 2) ℝ) = (B : GL (Fin 2) ℝ) * repGL N l j := by
  apply Units.ext
  simp only [Units.val_mul, repGL, coe_real_GL]
  change (Int.castRingHom ℝ).mapMatrix (hRep N l i) * (Int.castRingHom ℝ).mapMatrix A.val =
    (Int.castRingHom ℝ).mapMatrix B.val * (Int.castRingHom ℝ).mapMatrix (hRep N l j)
  rw [← map_mul, ← map_mul, h]

def heckeForm {N l : ℕ} [NeZero N] [Fact l.Prime] (hlN : l ≡ 1 [MOD N]) (hN : ¬ l ∣ N)
    {k : ℤ} (f : ModularForm (level N) k) : ModularForm (level N) k where
  toFun := ∑ i : Option (Fin l), (f : ℍ → ℂ) ∣[k] repGL N l i
  slash_action_eq' := by
    rintro _ ⟨γ,hγ,rfl⟩
    obtain ⟨e, he⟩ := matrix_factor_slash N l hN hlN γ hγ
    rw [SlashAction.sum_slash]
    calc
      _ = ∑ i, (f : ℍ → ℂ) ∣[k] repGL N l (e i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        obtain ⟨B,hB,h⟩ := he i
        have hEq := rep_factor h
        change repGL N l i * (mapGL ℝ γ) = (mapGL ℝ B) * repGL N l (e i) at hEq
        rw [← SlashAction.slash_mul, hEq, SlashAction.slash_mul]
        exact congrArg (· ∣[k] repGL N l (e i))
          (SlashInvariantFormClass.slash_action_eq f _ ⟨B,hB,rfl⟩)
      _ = _ := Equiv.sum_comp e (fun i => (f : ℍ → ℂ) ∣[k] repGL N l i)
  holo' := by
    change MDiff (∑ i : Option (Fin l), (f : ℍ → ℂ) ∣[k] repGL N l i)
    exact .sum (t := Finset.univ) (fun i _ => f.holo'.slash k (repGL N l i))
  bdd_at_cusps' {c} hc g hg := by
    rw [SlashAction.sum_slash, Finset.sum_fn]
    apply Asymptotics.IsBigO.fun_sum
    intro i _
    let A := toRatGL (hRep N l i) (by rw [hRep_det]; exact_mod_cast (Fact.out : l.Prime).ne_zero)
    have : (ConjAct.toConjAct (repGL N l i)⁻¹ • level N).IsArithmetic := by
      change (ConjAct.toConjAct (A.map (Rat.castHom ℝ))⁻¹ • level N).IsArithmetic
      simpa only [map_inv] using (Subgroup.IsArithmetic.conj (level N) A⁻¹)
    have hc' : IsCusp c (ConjAct.toConjAct (repGL N l i)⁻¹ • level N) := by
      rwa [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact (ModularForm.translate f (repGL N l i)).bdd_at_cusps' hc' g hg

theorem hecke_apply {N l k : ℕ} [NeZero N] [Fact l.Prime] (hlN : l ≡ 1 [MOD N])
    (hN : ¬ l ∣ N) (f : ModularForm (level N) ((k : ℤ)+1)) (τ : ℍ) :
    heckeForm hlN hN f τ =
    (l : ℂ)^k * f (repGL N l none • τ) +
      ∑ i : Fin l, (l : ℂ)⁻¹ * f (repGL N l (some i) • τ) := by
  have hl := (Fact.out : l.Prime)
  have hlz : (0 : ℤ) < l := by exact_mod_cast hl.pos
  have hn : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hfun : (heckeForm hlN hN f : ℍ → ℂ) =
      ∑ i : Option (Fin l), ((f : ℍ → ℂ) ∣[(k : ℤ)+1] repGL N l i) := by
    change (heckeForm hlN hN f).toFun = _
    rfl
  rw [show heckeForm hlN hN f τ = ((heckeForm hlN hN f : ℍ → ℂ) τ) from rfl,
    hfun, Finset.sum_apply, Fintype.sum_option]
  congr 1
  · change ((f : ℍ → ℂ) ∣[(k : ℤ)+1] triGL l 0 1 hlz.ne' one_ne_zero) τ = _
    rw [slash_tri _ _ _ hlz zero_lt_one]
    change f (repGL N l none • τ) * _ * _ = _
    simp [mul_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    change ((f : ℍ → ℂ) ∣[(k : ℤ)+1] triGL 1 ((N : ℤ)*i.val) l one_ne_zero hlz.ne') τ = _
    rw [slash_tri _ _ _ zero_lt_one hlz, Int.cast_one, one_mul, Int.cast_natCast,
      mul_assoc, ← zpow_add₀ hn]
    change f (repGL N l (some i) • τ) * _ = _
    norm_num [add_assoc, _root_.zpow_neg_one, mul_comm]

theorem q_rep_none (N l : ℕ) [Fact l.Prime] (τ : ℍ) :
    Periodic.qParam N (repGL N l none • τ : ℍ) = (Periodic.qParam N τ)^l := by
  have hlz : (0 : ℤ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h : ((repGL N l none • τ : ℍ) : ℂ) = (l : ℂ)*τ := by
    change ((triGL l 0 1 hlz.ne' one_ne_zero • τ : ℍ) : ℂ) = _
    simp [triGL_apply _ _ _ hlz zero_lt_one]
  simp only [Periodic.qParam, ← exp_nat_mul, h]
  congr 1
  ring

def rootOf (l : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / (l : ℂ))

theorem q_rep_some (N l : ℕ) [NeZero N] [Fact l.Prime] (i : Fin l) (τ : ℍ) :
    Periodic.qParam N (repGL N l (some i) • τ : ℍ) =
    Periodic.qParam ((N*l : ℕ) : ℝ) τ * rootOf l ^ i.val := by
  have hlz : (0 : ℤ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have h : ((repGL N l (some i) • τ : ℍ) : ℂ) = ((τ : ℂ) + (N : ℂ)*i.val)/l := by
    change ((triGL 1 ((N : ℤ)*i.val) l one_ne_zero hlz.ne' • τ : ℍ) : ℂ) = _
    simp [triGL_apply _ _ _ zero_lt_one hlz]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hl : (l : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  simp only [Periodic.qParam, h, rootOf, ← exp_nat_mul, Nat.cast_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  rw [← exp_add]
  congr 1
  field_simp
  <;> ring

theorem root_sum (l : ℕ) [Fact l.Prime] (m : ℕ) :
    (∑ i : Fin l, (rootOf l^i.val)^m) = if l ∣ m then (l : ℂ) else 0 := by
  have hroot : IsPrimitiveRoot (rootOf l) l :=
    Complex.isPrimitiveRoot_exp l (Fact.out : l.Prime).ne_zero
  simp_rw [← pow_mul, mul_comm _ m, pow_mul]
  by_cases hd : l ∣ m
  · simp [hd, (hroot.pow_eq_one_iff_dvd m).mpr hd]
  · rw [if_neg hd, Fin.sum_univ_eq_sum_range]
    have he := geom_sum_mul (rootOf l ^ m) l
    rw [← pow_mul, mul_comm m, pow_mul, hroot.pow_eq_one, one_pow, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (fun e => hd ((hroot.pow_eq_one_iff_dvd m).mp e)))

theorem hasSum_fin {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) (a : ι → ℂ)
    (h : ∀ i ∈ s, HasSum (f i) (a i)) :
    HasSum (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.forall_mem_insert] at *
    exact h.1.add (ih h.2)

def heckeIntegers (l k : ℕ) (b : ℕ → ℤ) : ℕ → ℤ := fun n =>
  b (l*n) + if l ∣ n then (l : ℤ)^k * b (n/l) else 0

theorem hecke_coeff {N l k : ℕ} [NeZero N] [Fact l.Prime] (hlN : l ≡ 1 [MOD N]) (hN : ¬ l ∣ N)
    (f : ModularForm (level N) ((k : ℤ)+1)) (b : ℕ → ℤ)
    (hb : ∀ n, coeff n (qExpansion N f) = (b n : ℂ)) (n : ℕ) :
    coeff n (qExpansion N (heckeForm hlN hN f)) = (heckeIntegers l k b n : ℂ) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  symm
  refine ModularFormClass.qExpansion_coeff_unique hp (period_level N)
    (f := heckeForm hlN hN f) (c := fun n => (heckeIntegers l k b n : ℂ)) ?_ n
  intro τ
  rw [hecke_apply]
  let q := Periodic.qParam N τ
  let Q := Periodic.qParam ((N*l : ℕ) : ℝ) τ
  have hl := (Fact.out : l.Prime)
  have hln : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hNn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hQ : Q^l = q := by
    simp only [Q,q,Periodic.qParam, ← exp_nat_mul, Nat.cast_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    congr 1
    field_simp
    <;> ring
  have hs (z : ℍ) : HasSum (fun m => (b m : ℂ) * (Periodic.qParam N z)^m) (f z) := by
    simpa only [hb] using ModularForm.hasSum_qExpansion f hp (period_level N) z
  have hdiag : HasSum
      (fun m => (if l ∣ m then (l : ℂ)^k * (b (m/l) : ℂ) else 0) * q^m)
      ((l : ℂ)^k * f (repGL N l none • τ)) := by
    have he := hasSum_expand_series l hl.ne_zero (PowerSeries.mk fun m => (l : ℂ)^k * (b m : ℂ))
      q _ (by simpa [q_rep_none, q, mul_assoc] using (hs (repGL N l none • τ)).mul_left ((l : ℂ)^k))
    simpa only [coeff_expand, coeff_mk] using he
  have hsu := hasSum_fin Finset.univ
    (fun (i : Fin l) m => (l : ℂ)⁻¹ * ((b m : ℂ) * (Q * rootOf l^i.val)^m))
    (fun i => (l : ℂ)⁻¹ * f (repGL N l (some i) • τ))
    (fun i _ => by simpa only [q_rep_some, Q] using (hs (repGL N l (some i) • τ)).mul_left ((l : ℂ)⁻¹))
  have hval (m : ℕ) : (∑ i : Fin l, (l : ℂ)⁻¹ * ((b m : ℂ) * (Q * rootOf l^i.val)^m)) =
    if l ∣ m then (b m : ℂ) * Q^m else 0 := by
    simp only [mul_pow, ← mul_assoc, ← Finset.mul_sum, root_sum]
    split_ifs <;> simp [hln, mul_assoc, mul_left_comm, mul_comm]
  simp only [hval] at hsu
  have hsum : HasSum (fun m => (b (l*m) : ℂ) * q^m)
      (∑ i : Fin l, (l : ℂ)⁻¹ * f (repGL N l (some i) • τ)) := by
    let e : ℕ → ℕ := fun m => l*m
    have he : Injective e := fun a b h => Nat.eq_of_mul_eq_mul_left hl.pos h
    refine ((he.hasSum_iff (fun m hm => ?_)).mpr hsu).congr_fun ?_
    · have hn : ¬ l ∣ m := fun ⟨i,h⟩ => hm ⟨i,h.symm⟩
      exact if_neg hn
    · intro m
      simp [e, q, pow_mul, hQ]
  refine (hdiag.add hsum).congr_fun (fun m => ?_)
  change (heckeIntegers l k b m : ℂ) * q^m = _
  by_cases h : l ∣ m <;> simp [heckeIntegers,h,q,add_mul,add_comm]

end

end PartitionParityRefinement

end


section

/- At the cusps, the discriminant correction offsets the poles of the eta ratio. -/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane Filter Function Asymptotics
open scoped MatrixGroups ModularForm Pointwise Real Topology Manifold

namespace PartitionParityRefinement

noncomputable section

abbrev DeltaF := ModularForm.discriminant

def scaleMat (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℝ :=
  triGL d 0 1 (by exact_mod_cast hd.ne') (by decide)

def scaled (d : ℕ) (hd : 0 < d) (f : ℍ → ℂ) : ℍ → ℂ := fun τ => f (scaleMat d hd • τ)

theorem scaled_slash (d : ℕ) (hd : 0 < d) (f : ℍ → ℂ) (k : ℤ) :
    (f ∣[k] scaleMat d hd) = (d : ℂ)^(k-1) • scaled d hd f := by
  ext τ
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  change (f ∣[k] triGL d 0 1 hdz.ne' one_ne_zero) τ = _
  rw [slash_tri _ _ _ hdz zero_lt_one]
  simp [scaled, scaleMat, mul_comm]

theorem cusp_factor (d : ℕ) (hd : 0 < d) (A : SL(2, ℤ)) :
    let g : ℕ := Int.gcd (d : ℤ) (A 1 0)
    ∃ (b e : ℤ) (hg : 0 < (g : ℤ)) (he : 0 < e) (B : SL(2, ℤ)),
      (g : ℤ)*e = (d : ℤ) ∧
      scaleMat d hd * (A : GL (Fin 2) ℝ) =
        (B : GL (Fin 2) ℝ) * triGL g b e hg.ne' he.ne' := by
  let c : ℤ := A 1 0
  let g : ℕ := Int.gcd (d : ℤ) c
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hg : (0 : ℤ) < g := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left c hdz.ne')
  let u := Int.gcdA (d : ℤ) c
  let v := Int.gcdB (d : ℤ) c
  have hbez : (g : ℤ) = (d : ℤ)*u + c*v := Int.gcd_eq_gcd_ab _ _
  let p : ℤ := (d : ℤ)*A 0 0 / g
  let q : ℤ := c / g
  let r : ℤ := u * A 1 1
  let s : ℤ := v - (d : ℤ)*u*A 0 1
  have hp : p*(g : ℤ) = (d : ℤ)*A 0 0 :=
    Int.ediv_mul_cancel (dvd_mul_of_dvd_left (Int.gcd_dvd_left (d : ℤ) c) _)
  have hq : q*(g : ℤ) = c := Int.ediv_mul_cancel (Int.gcd_dvd_right (d : ℤ) c)
  have hA : A 0 0 * A 1 1 - A 0 1 * c = 1 := by
    have h := A.prop
    change A.val.det = 1 at h
    rw [Matrix.det_fin_two] at h
    exact h
  have hrow : p*r + q*s = 1 := by
    apply mul_right_cancel₀ hg.ne'
    calc
      (p*r+q*s)*(g : ℤ) = (d : ℤ)*u*(A 0 0*A 1 1-A 0 1*c)+c*v := by
        rw [add_mul, mul_right_comm p, mul_right_comm q, hp,hq]
        dsimp [r,s]
        ring
      _ = 1*(g : ℤ) := by rw [hA, hbez]; ring
  let B : SL(2, ℤ) := ⟨!![p,-s;q,r], by simpa [Matrix.det_fin_two, mul_comm s q] using hrow⟩
  let e : ℤ := p*A 1 1 - q*((d : ℤ)*A 0 1)
  let b : ℤ := r*((d : ℤ)*A 0 1) + s*A 1 1
  have hmul : e*(g : ℤ) = (d : ℤ) := by
    calc
      e*(g : ℤ) = (d : ℤ)*(A 0 0*A 1 1-A 0 1*c) := by
        dsimp [e]
        rw [sub_mul, mul_right_comm p, mul_right_comm q, hp,hq]
        ring
      _ = (d : ℤ) := by rw [hA,mul_one]
  have he : 0 < e := by
    by_contra! hh
    have h := mul_nonpos_of_nonpos_of_nonneg hh hg.le
    omega
  refine ⟨b,e,hg,he,B,by rw [mul_comm]; exact hmul,?_⟩
  have hmat : tri d 0 1 * A.val = B.val * tri g b e := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [B,tri,Matrix.mul_apply,Fin.sum_univ_two] using hp.symm
    · simp only [B,tri,Matrix.mul_apply,Fin.sum_univ_two,Fin.isValue,cons_val_zero,cons_val_one,
        mul_zero,zero_mul,add_zero,zero_add]
      dsimp [b,e]
      linear_combination - (d : ℤ)* A 0 1*hrow
    · simpa [B,tri,Matrix.mul_apply,Fin.sum_univ_two,c] using hq.symm
    · simp only [B,tri,Matrix.mul_apply,Fin.sum_univ_two,Fin.isValue,cons_val_zero,cons_val_one,
        mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
      dsimp [b,e]
      linear_combination - A 1 1*hrow
  apply Units.ext
  simp only [Units.val_mul,scaleMat,triGL,coe_real_GL]
  change (Int.castRingHom ℝ).mapMatrix (tri d 0 1) * (Int.castRingHom ℝ).mapMatrix A.val =
    (Int.castRingHom ℝ).mapMatrix B.val * (Int.castRingHom ℝ).mapMatrix (tri g b e)
  rw [← map_mul, ← map_mul, hmat]

theorem tri_im (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    (triGL a b d ha.ne' hd.ne' • τ).im = ((a : ℝ)/d)*τ.im := by
  rw [UpperHalfPlane.im_smul_eq_div_normSq, triGL_det, triGL_den]
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  rw [abs_of_pos (mul_pos hA hD), ← Complex.ofReal_intCast, Complex.normSq_ofReal]
  field_simp

theorem delta_cusp_bounds (d : ℕ) (hd : 0 < d) (A : SL(2, ℤ)) :
    let g : ℝ := Int.gcd (d : ℤ) (A 1 0)
    let rate : ℍ → ℝ := fun τ => Real.exp (-2*π*(g^2/(d : ℝ))*τ.im)
    (scaled d hd DeltaF ∣[(12 : ℤ)] A) =O[atImInfty] rate ∧
      rate =O[atImInfty] (scaled d hd DeltaF ∣[(12 : ℤ)] A) := by
  dsimp only
  obtain ⟨b, e, hg, he, B, hge, hf⟩ := cusp_factor d hd A
  let g : ℕ := Int.gcd (d : ℤ) (A 1 0)
  let M := triGL g b e hg.ne' he.ne'
  have d0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have sm : scaled d hd DeltaF ∣[(12 : ℤ)] A = ((e : ℂ)^12)⁻¹ • (DeltaF ∘ (M • ·)) := by
    have hc : (DeltaF ∣[(12 : ℤ)] scaleMat d hd) ∣[(12 : ℤ)] A =
        (DeltaF ∣[(12 : ℤ)] M) := by
      rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hf, SlashAction.slash_mul]
      rw [show DeltaF ∣[(12 : ℤ)] (B : GL (Fin 2) ℝ) = DeltaF from
        SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _ ⟨B,rfl⟩]
    have hf' := calc
      (DeltaF ∣[(12 : ℤ)] scaleMat d hd) ∣[(12 : ℤ)] A
          = (d : ℂ)^11 • (scaled d hd DeltaF ∣[(12 : ℤ)] A) := by
            rw [scaled_slash, ModularForm.SL_smul_slash]
            norm_num
      _ = _ := rfl
    rw [hf'] at hc
    ext τ
    have ha := congrFun hc τ
    rw [slash_tri _ _ _ hg he] at ha
    have heq : ((g : ℂ)*(e : ℂ)) = (d : ℂ) := by exact_mod_cast hge
    push_cast at ha
    change ((Int.gcd (d : ℤ) (A 1 0) : ℕ) : ℂ) * (e : ℂ) = (d : ℂ) at heq
    simp only [heq, Pi.smul_apply, smul_eq_mul] at ha
    norm_num [_root_.zpow_neg, zpow_natCast] at ha
    change _ = ((e : ℂ)^12)⁻¹ * DeltaF (M • τ)
    apply mul_left_cancel₀ (pow_ne_zero 11 d0)
    rw [ha]
    ring
  have hM : Tendsto (M • · : ℍ → ℍ) atImInfty atImInfty := by
    apply tendsto_smul_atImInfty
    change M.val 1 0 = 0
    simp [M,triGL,coe_real_GL,castMatrix,tri]
  let rate : ℍ → ℝ := fun τ => Real.exp (-2*π*τ.im)
  have hu : DeltaF =O[atImInfty] rate := by
    have h1 : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
    simpa [rate] using CuspFormClass.exp_decay_atImInfty CuspForm.discriminant one_pos h1
  have hl : rate =O[atImInfty] DeltaF := ModularForm.exp_isBigO_discriminant
  have hrate (τ : ℍ) : rate (M • τ) =
      Real.exp (-2*π*((g : ℝ)^2/(d : ℝ))*τ.im) := by
    dsimp [rate,M]
    rw [tri_im _ _ _ hg he]
    push_cast
    congr 1
    have hr : (g : ℝ)*(e : ℝ) = (d : ℝ) := by exact_mod_cast hge
    have heR : (0 : ℝ) < e := by exact_mod_cast he
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hgR : (0 : ℝ) < g := by exact_mod_cast hg
    rw [← hr]
    field_simp
    <;> ring
  rw [sm]
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_def, hrate] using (hu.comp_tendsto hM).const_smul_left (((e : ℂ)^12)⁻¹)
  · obtain ⟨C, hC⟩ := isBigO_iff.mp (hl.comp_tendsto hM)
    let c : ℂ := ((e : ℂ)^12)⁻¹
    have cn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr (inv_ne_zero (pow_ne_zero 12 e0))
    refine IsBigO.of_bound (C / ‖c‖) ?_
    filter_upwards [hC] with τ hτ
    change ‖_‖ ≤ C / ‖c‖ * ‖c * DeltaF (M • τ)‖
    rw [← hrate, norm_mul, ← mul_assoc, div_mul_cancel₀ _ cn]
    exact hτ

theorem pow_slash_SL (n : ℕ) (k : ℤ) (A : SL(2, ℤ)) (f : ℍ → ℂ) :
    ((f^n) ∣[(n : ℤ)*k] A) = (f ∣[k] A)^n := by
  ext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply, mul_pow]
  congr 1
  rw [← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  ring

theorem mul_slash_SL (k j : ℤ) (A : SL(2, ℤ)) (f g : ℍ → ℂ) :
    ((f*g) ∣[k+j] A) = (f ∣[k] A)*(g ∣[j] A) := by
  simp [ModularForm.SL_slash, ModularForm.mul_slash]

theorem correction_inequality (d L : ℕ) (hd : 0 < d) (hLd : d ≤ L) (c : ℤ) :
    let g := Int.gcd (L : ℤ) c
    let G := Int.gcd ((L*d : ℕ) : ℤ) c
    3*(g : ℝ)^2/(L : ℝ) ≤ (G : ℝ)^2/((L*d : ℕ) : ℝ) + ((3*L-1 : ℕ) : ℝ) := by
  dsimp only
  let g := Nat.gcd L c.natAbs
  let G := Nat.gcd (L*d) c.natAbs
  have hL : 0 < L := hd.trans_le hLd
  have h0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hD : (0 : ℝ) < ((L*d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hL hd
  have hm : g ≤ L := Nat.gcd_le_left c.natAbs hL
  change 3*(g : ℝ)^2/(L : ℝ) ≤ (G : ℝ)^2/((L*d : ℕ) : ℝ) + ((3*L-1 : ℕ) : ℝ)
  have hcast : ((3*L-1 : ℕ) : ℝ) = 3*(L : ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]
  rcases hm.eq_or_lt with heq | hlt
  · have hc : L ∣ c.natAbs := by
      rw [← heq]
      exact Nat.gcd_dvd_right _ _
    have hLG : L ≤ G := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hL hd))
      (Nat.dvd_gcd (dvd_mul_right _ _) hc)
    have hgd : ((L*d : ℕ) : ℝ) ≤ (G : ℝ)^2 := by
      rw [pow_two]
      exact_mod_cast ((Nat.mul_le_mul_left L hLd).trans (Nat.mul_le_mul hLG hLG))
    have h1 : 1 ≤ (G : ℝ)^2/((L*d : ℕ) : ℝ) :=
      (le_div_iff₀ hD).mpr (by simpa using hgd)
    have hg0 : (g : ℝ) = L := by exact_mod_cast heq
    rw [hg0, show 3*(L : ℝ)^2/(L : ℝ) = 3*L by field_simp]
    linarith
  · have h := (div_le_iff₀ h0).mpr (show 3*(g : ℝ)^2 ≤ (3*(L : ℝ)-1)*L by
      have hlt' : (g : ℝ)+1 ≤ L := by exact_mod_cast hlt
      nlinarith [mul_nonneg (show 0 ≤ (g : ℝ) by positivity) (show 0 ≤ (L : ℝ)-g by linarith),
        mul_nonneg (show 0 ≤ (L : ℝ) by positivity) (show 0 ≤ (L : ℝ)-g-1 by linarith)])
    exact h.trans (le_add_of_nonneg_left (by positivity))

end

end PartitionParityRefinement

end


section

/- The discriminant correction makes the Euler quotient holomorphic at the cusps. -/

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane Filter Function Asymptotics PowerSeries
open CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise Real Topology Manifold

namespace PartitionParityRefinement

noncomputable section

theorem level_dvd {m N : ℕ} (h : m ∣ N) : level N ≤ level m := by
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨a,b,c,d⟩ := Gamma_mem.mp hA
  refine ⟨A, Gamma_mem.mpr ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · simpa only [map_intCast, map_one] using congrArg (ZMod.castHom h (ZMod m)) a
  · simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom h (ZMod m)) b
  · simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom h (ZMod m)) c
  · simpa only [map_intCast, map_one] using congrArg (ZMod.castHom h (ZMod m)) d

def restrictForm {G H : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic] [H.IsArithmetic]
    (h : G ≤ H) {k : ℤ} (f : ModularForm H k) : ModularForm G k where
  toFun := f
  slash_action_eq' g hg := SlashInvariantFormClass.slash_action_eq f g (h hg)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc)

def scaleRat (s : ℕ) (hs : 0 < s) : GL (Fin 2) ℚ :=
  toRatGL (tri s 0 1) (by rw [tri_det, mul_one]; exact_mod_cast hs.ne')

theorem exists_scale_level (s : ℕ) (hs : 0 < s) (j : ℕ) [NeZero j] :
    ∃ M ≠ 0, level M ≤ ConjAct.toConjAct ((scaleMat s hs)⁻¹) • level j := by
  obtain ⟨M, hM, hm⟩ := exists_Gamma_le_conj' (scaleRat s hs) j
  refine ⟨M, hM, fun x hx => ?_⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.toConjAct_inv, inv_inv]
  exact hm (Subgroup.smul_mem_pointwise_smul x _ _ hx)

def scaledForm {N j : ℕ} [NeZero N] [NeZero j] (s : ℕ) (hs : 0 < s)
    (h : level N ≤ ConjAct.toConjAct ((scaleMat s hs)⁻¹) • level j)
    {k : ℤ} (f : ModularForm (level j) k) : ModularForm (level N) k := by
  have : (ConjAct.toConjAct ((scaleMat s hs)⁻¹) • level j).IsArithmetic := by
    change (ConjAct.toConjAct ((scaleRat s hs).map (Rat.castHom ℝ))⁻¹ • level j).IsArithmetic
    simpa only [map_inv] using (Subgroup.IsArithmetic.conj (level j) (scaleRat s hs)⁻¹)
  exact ((s : ℂ)^(k-1))⁻¹ • restrictForm h (ModularForm.translate f (scaleMat s hs))

theorem coe_scaledForm {N j : ℕ} [NeZero N] [NeZero j] (s : ℕ) (hs : 0 < s)
    (h : level N ≤ ConjAct.toConjAct ((scaleMat s hs)⁻¹) • level j)
    {k : ℤ} (f : ModularForm (level j) k) :
    (scaledForm s hs h f : ℍ → ℂ) = scaled s hs f := by
  have hne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hcoe : (scaledForm s hs h f : ℍ → ℂ) =
      ((s : ℂ)^(k-1))⁻¹ • ((f : ℍ → ℂ) ∣[k] scaleMat s hs) := by
    rw [scaledForm, FunLike.coe_smul]
    rfl
  rw [hcoe, scaled_slash, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ hne), one_smul]

def correctionWeight (L : ℕ) : ℤ := (L : ℤ)*12-12

def realFunc (L D : ℕ) (hL : 0 < L) (hD : 0 < D) : ℍ → ℂ :=
  (scaled D hD etaEight * etaEight^(3*L-1)) / scaled L hL DeltaF

theorem correction_weight_eta (L : ℕ) (hL : 0 < L) :
    correctionWeight L = (4 + ((3*L-1 : ℕ) : ℤ)*4) - 12 := by
  unfold correctionWeight
  rw [Nat.cast_sub (by omega : 1 ≤ 3*L)]
  push_cast
  ring

theorem realFunc_cube (L D : ℕ) (hL : 0 < L) (hD : 0 < D) (A : SL(2, ℤ)) :
    (realFunc L D hL hD ∣[correctionWeight L] A)^3 =
      ((scaled D hD DeltaF ∣[(12 : ℤ)] A) * (DeltaF ∣[(12 : ℤ)] A)^(3*L-1)) /
        (scaled L hL DeltaF ∣[(12 : ℤ)] A)^3 := by
  have he : (realFunc L D hL hD)^3 =
      (scaled D hD DeltaF * DeltaF^(3*L-1)) / (scaled L hL DeltaF)^3 := by
    have hf : (scaled D hD etaEight)^3 = scaled D hD DeltaF := by
      ext τ
      exact congrFun etaEight_cube (scaleMat D hD • τ)
    rw [realFunc, div_pow, mul_pow, pow_right_comm etaEight, etaEight_cube, hf]
  rw [← pow_slash_SL, he]
  have hk : ((3 : ℕ) : ℤ)*correctionWeight L = (12+((3*L-1 : ℕ) : ℤ)*12) - ((3 : ℕ) : ℤ)*12 := by
    rw [correction_weight_eta L hL]
    ring
  rw [hk, ModularForm.div_slash_SL2, mul_slash_SL, pow_slash_SL, pow_slash_SL]

def decay (a : ℝ) : ℍ → ℝ := fun τ => Real.exp (-2*π*a*τ.im)

theorem decay_mul (a b : ℝ) : decay a * decay b = decay (a+b) := by
  ext τ
  simp only [Pi.mul_apply, decay, ← Real.exp_add]
  congr 1
  ring

theorem decay_pow (a : ℝ) (n : ℕ) : decay a^n = decay ((n : ℝ)*a) := by
  ext τ
  simp only [Pi.pow_apply, decay, ← Real.exp_nat_mul]
  congr 1
  ring

theorem decay_div_le_one (a b : ℝ) (h : b ≤ a) :
    (decay a / decay b) =O[atImInfty] (1 : ℍ → ℝ) := by
  apply isBigO_of_le
  intro τ
  simp only [Pi.div_apply, Pi.one_apply, norm_one, decay, ← Real.exp_sub, Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_one_iff.mpr
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 2*π by positivity) (sub_nonneg.mpr h)) τ.im_pos.le]

theorem realFunc_cusp (d L : ℕ) (hd : 0 < d) (hLd : d ≤ L) (A : SL(2, ℤ)) :
    let hL : 0 < L := hd.trans_le hLd
    let hD : 0 < L*d := Nat.mul_pos hL hd
    IsBoundedAtImInfty (realFunc L (L*d) hL hD ∣[correctionWeight L] A) := by
  dsimp only
  let hL : 0 < L := hd.trans_le hLd
  let hD : 0 < L*d := Nat.mul_pos hL hd
  apply bounded_cube
  rw [realFunc_cube]
  let g : ℝ := Int.gcd (L : ℤ) (A 1 0)
  let G : ℝ := Int.gcd ((L*d : ℕ) : ℤ) (A 1 0)
  have ha : (scaled (L*d) hD DeltaF ∣[(12 : ℤ)] A) =O[atImInfty]
      decay (G^2 / ((L*d : ℕ) : ℝ)) := (delta_cusp_bounds _ hD A).1
  have hb : decay (g^2/(L : ℝ)) =O[atImInfty] (scaled L hL DeltaF ∣[(12 : ℤ)] A) :=
    (delta_cusp_bounds L hL A).2
  have hΔ : (DeltaF ∣[(12 : ℤ)] A) =O[atImInfty] decay 1 := by
    have h : (DeltaF ∣[(12 : ℤ)] A) = DeltaF :=
      SlashInvariantFormClass.slash_action_eq CuspForm.discriminant _ ⟨A,rfl⟩
    rw [h]
    have h1 : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
    have he : decay 1 = (fun τ : ℍ => Real.exp (-(2*π*τ.im))) := by
      ext τ
      simp [decay, neg_mul]
    rw [he]
    simpa only [CuspForm.coe_discriminant, div_one, neg_mul] using
      CuspFormClass.exp_decay_atImInfty CuspForm.discriminant one_pos h1
  have hnum : ((scaled (L*d) hD DeltaF ∣[(12 : ℤ)] A) * (DeltaF ∣[(12 : ℤ)] A)^(3*L-1))
      =O[atImInfty] (decay (G^2/((L*d : ℕ) : ℝ)) * decay 1^(3*L-1)) := ha.mul (hΔ.pow _)
  rw [decay_pow, mul_one, decay_mul] at hnum
  have hden : (decay (g^2/(L : ℝ))^3) =O[atImInfty] ((scaled L hL DeltaF ∣[(12 : ℤ)] A)^3) := hb.pow 3
  rw [decay_pow, Nat.cast_ofNat] at hden
  have hden' := hden.inv_rev (.of_forall fun τ h => (Real.exp_ne_zero _ h).elim)
  have hr : 3*(g^2/(L:ℝ)) ≤ G^2 / ((L*d : ℕ) : ℝ) + ((3*L-1 : ℕ) : ℝ) := by
    have h := correction_inequality d L hd hLd (A 1 0)
    simpa [g,G,mul_div_assoc] using h
  have hc' : (((scaled (L*d) hD DeltaF ∣[(12 : ℤ)] A) * (DeltaF ∣[(12 : ℤ)] A)^(3*L-1)) /
       (scaled L hL DeltaF ∣[(12 : ℤ)] A)^3) =O[atImInfty]
      (decay (G^2/((L*d : ℕ) : ℝ) + ((3*L-1 : ℕ) : ℝ)) / decay (3*(g^2/(L:ℝ)))) := by
    rw [div_eq_mul_inv (_ * _), div_eq_mul_inv (decay _)]
    exact hnum.mul hden'
  exact hc'.trans (decay_div_le_one _ _ hr)

def realForm {N : ℕ} [NeZero N] (d L : ℕ) (hd : 0 < d) (hLd : d ≤ L)
    (hL : 0 < L) (hD : 0 < L*d)
    (h3 : 3 ∣ N)
    (ha : level N ≤ ConjAct.toConjAct ((scaleMat (L*d) hD)⁻¹) • level 3)
    (hb : level N ≤ ConjAct.toConjAct ((scaleMat L hL)⁻¹) • level 1) :
    ModularForm (level N) (correctionWeight L) := by
  let eta0 := restrictForm (level_dvd h3) etaEightForm
  let etaD := scaledForm (L*d) hD ha etaEightForm
  let deltaL := scaledForm L hL hb
    (restrictForm (level_le_full 1) (ModularFormClass.modularForm CuspForm.discriminant))
  have hη0 : (eta0 : ℍ → ℂ) = etaEight := rfl
  have hηD : (etaD : ℍ → ℂ) = scaled (L*d) hD etaEight := coe_scaledForm _ _ _ _
  have hΔL : (deltaL : ℍ → ℂ) = scaled L hL DeltaF := coe_scaledForm _ _ _ _
  refine { toFun := realFunc L (L*d) hL hD, slash_action_eq' := ?_, holo' := ?_, bdd_at_cusps' := ?_ }
  · rintro _ ⟨A, hA, rfl⟩
    change (realFunc L (L*d) hL hD ∣[correctionWeight L] A) = _
    rw [realFunc, correction_weight_eta L hL, ModularForm.div_slash_SL2, mul_slash_SL, pow_slash_SL,
      ← hηD, ← hη0, ← hΔL]
    have e0 : (eta0 : ℍ → ℂ) ∣[(4:ℤ)] A = eta0 :=
      SlashInvariantFormClass.slash_action_eq eta0 _ ⟨A,hA,rfl⟩
    have eD : (etaD : ℍ → ℂ) ∣[(4:ℤ)] A = etaD :=
      SlashInvariantFormClass.slash_action_eq etaD _ ⟨A,hA,rfl⟩
    have eL : (deltaL : ℍ → ℂ) ∣[(12:ℤ)] A = deltaL :=
      SlashInvariantFormClass.slash_action_eq deltaL _ ⟨A,hA,rfl⟩
    rw [e0,eD,eL]
  · change MDiff (realFunc L (L*d) hL hD)
    rw [realFunc, ← hηD, ← hη0, ← hΔL]
    exact (etaD.holo'.mul (eta0.holo'.pow _)).div deltaL.holo'
      (fun τ => by rw [hΔL]; exact ModularForm.discriminant_ne_zero _)
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro A _
    exact realFunc_cusp d L hd hLd A

end

end PartitionParityRefinement

end


section

/- Integral Fourier coefficients of the quotient, and their reduction modulo two. -/

open Matrix UpperHalfPlane Filter Function PowerSeries Asymptotics
open scoped MatrixGroups ModularForm Pointwise Real Topology Manifold

namespace PartitionParityRefinement

noncomputable section

def eAt (R : Type*) [CommRing R] (a : ℕ) (ha : 0 < a) : PowerSeries R :=
  expand a ha.ne' (pentagonalSeries R)

def pAt (R : Type*) [CommRing R] (a : ℕ) (ha : 0 < a) : PowerSeries R :=
  expand a ha.ne' (partitionSeries R)

theorem eAt_congr (R : Type*) [CommRing R] {a b : ℕ} (h : a = b) (ha : 0 < a) (hb : 0 < b) :
    eAt R a ha = eAt R b hb := by subst b; rfl

theorem eAt_mul_pAt (R : Type*) [CommRing R] (a : ℕ) (ha : 0 < a) :
    eAt R a ha * pAt R a ha = 1 := by
  rw [eAt, pAt, ← map_mul, partition_inverse, map_one]

theorem partition_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (partitionSeries R) = partitionSeries S := by
  ext n
  simp [partitionSeries, coeff_map]

def qModel (R : Type*) [CommRing R] (W L D : ℕ) (hW : 0 < W) (hL : 0 < L) (hD : 0 < D) :
    PowerSeries R :=
  X^(W*(D-1)) * (eAt R (3*W*D) (by positivity))^8 *
    (eAt R (3*W) (by positivity))^(8*(3*L-1)) * (pAt R (3*W*L) (by positivity))^24

theorem qModel_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (W L D : ℕ) (hW : 0 < W) (hL : 0 < L) (hD : 0 < D) :
    PowerSeries.map f (qModel R W L D hW hL hD) = qModel S W L D hW hL hD := by
  simp only [qModel, map_mul, map_pow, PowerSeries.map_X, eAt, pAt, map_expand,
    pentagonal_map, partition_map]

theorem euler_abs (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n => ‖coeff n (pentagonalSeries ℂ) * q^n‖) := by
  refine (summable_geometric_of_lt_one (norm_nonneg _) hq).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := hn
    simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
  · simp [coeff_pentagonalSeries_eq_zero _ hn]

theorem abs_series_mul {U V : PowerSeries ℂ} {q a b : ℂ}
    (hU : Summable (fun n => ‖coeff n U * q^n‖))
    (hV : Summable (fun n => ‖coeff n V * q^n‖))
    (ha : HasSum (fun n => coeff n U * q^n) a)
    (hb : HasSum (fun n => coeff n V * q^n) b) :
    Summable (fun n => ‖coeff n (U*V) * q^n‖) ∧
      HasSum (fun n => coeff n (U*V) * q^n) (a*b) := by
  have he (n : ℕ) : coeff n (U*V) * q^n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (coeff p.1 U * q^p.1) * (coeff p.2 V * q^p.2) := by
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [he] using summable_norm_sum_mul_antidiagonal_of_summable_norm hU hV
  · rw [← ha.tsum_eq, ← hb.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hU hV]
    simpa only [he] using (summable_norm_sum_mul_antidiagonal_of_summable_norm hU hV).of_norm.hasSum

theorem euler_pow_sum (q : ℂ) (hq : ‖q‖ < 1) (a : ℕ) :
    Summable (fun n => ‖coeff n (pentagonalSeries ℂ ^ a) * q^n‖) ∧
      HasSum (fun n => coeff n (pentagonalSeries ℂ ^ a) * q^n) (eulerFun q ^ a) := by
  induction a with
  | zero =>
    have h : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq _ _
    have hnorm : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq _ _
    exact ⟨by simpa +contextual [coeff_one, ite_mul, apply_ite] using hnorm.summable,
      by simpa +contextual [coeff_one, ite_mul] using h⟩
  | succ a ih =>
    simpa only [pow_succ] using abs_series_mul ih.1 (euler_abs q hq) ih.2 (hasSum_eulerFun_pentagonalSeries hq)

theorem scaled_coe (s : ℕ) (hs : 0 < s) (τ : ℍ) :
    ((scaleMat s hs • τ : ℍ) : ℂ) = (s : ℂ) * τ := by
  have hz : (0 : ℤ) < s := by exact_mod_cast hs
  change ((triGL s 0 1 hz.ne' one_ne_zero • τ : ℍ) : ℂ) = _
  simp [triGL_apply _ _ _ hz zero_lt_one]

theorem scaled_one (f : ℍ → ℂ) : scaled 1 (by decide) f = f := by
  ext τ
  change f (scaleMat 1 (by decide) • τ) = f τ
  congr 1
  apply UpperHalfPlane.ext
  simp [scaled_coe]

theorem scaled_pow (s : ℕ) (hs : 0 < s) (f : ℍ → ℂ) (a : ℕ) :
    scaled s hs (f^a) = scaled s hs f ^ a := rfl

theorem sum_eta_power (W s a : ℕ) (hW : 0 < W) (hs : 0 < s) (τ : ℍ) :
    HasSum (fun n => coeff n (X^(W*s*a) * (eAt ℂ (3*W*s) (by positivity))^(8*a)) *
      (Periodic.qParam ((3*W : ℕ) : ℝ) τ)^n) (scaled s hs (etaEight^a) τ) := by
  have hN : 0 < (3*W : ℕ) := by positivity
  let q := Periodic.qParam ((3*W : ℕ) : ℝ) τ
  let z := scaleMat s hs • τ
  let y := Periodic.qParam 1 z
  have hq : q^(3*W*s) = y := by
    change q^(3*W*s) = Periodic.qParam 1 (z : ℂ)
    rw [show (z : ℂ) = (s : ℂ)*τ from scaled_coe s hs τ]
    exact qParam_pow_scale (3*W) hN.ne' s τ
  have hy : ‖y‖ < 1 := Periodic.norm_qParam_lt_one one_pos z.im_pos
  have hroot : q^(W*s*a) = (Periodic.qParam 24 z)^(8*a) := by
    have hw : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    simp only [q, z, Periodic.qParam, ← Complex.exp_nat_mul, scaled_coe,
      Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    congr 1
    field_simp
    <;> ring
  have hEuler : eulerFun y = ∏' n : ℕ, (1 - ModularForm.eta_q n z) := by
    rw [eulerFun_eq_tprod hy]
  have hval : q^(W*s*a) * eulerFun y^(8*a) = scaled s hs (etaEight^a) τ := by
    rw [hroot, hEuler, ← mul_pow]
    simp only [scaled, Pi.pow_apply, etaEight, ModularForm.eta, pow_mul]
    rfl
  rw [← hval]
  apply hasSum_shift_series
  have h := hasSum_expand_series (3*W*s) (Nat.mul_pos hN hs).ne'
    (pentagonalSeries ℂ ^ (8*a)) q (eulerFun y^(8*a)) (by
      rw [hq]
      exact (euler_pow_sum y hy (8*a)).2)
  simpa only [eAt, map_pow] using h

theorem q_eq_of_series {f : ℍ → ℂ} {h : ℝ} {P : PowerSeries ℂ}
    (hh : 0 < h) (han : AnalyticAt ℂ (cuspFunction h f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun n => coeff n P * (Periodic.qParam h τ)^n) (f τ)) :
    qExpansion h f = P := by
  let fn : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, injective_id⟩
  have hs (τ : ℍ) : HasSum (fun n => coeff n P • (Periodic.qParam h τ)^n) (f τ) := by
    simpa only [smul_eq_mul] using hf τ
  refine PowerSeries.ext fun n => ?_
  exact (@UpperHalfPlane.qExpansion_coeff_unique (ℍ → ℂ) fn h f (fun m => coeff m P) hh han
    (fun τ => by
      change HasSum (fun m => coeff m P • (Periodic.qParam h τ)^m) (f τ)
      exact hs τ) n).symm

theorem q_eta_power (W s a : ℕ) (hW : 0 < W) (hs : 0 < s)
    (han : AnalyticAt ℂ (cuspFunction ((3*W : ℕ) : ℝ) (scaled s hs (etaEight^a))) 0) :
    qExpansion ((3*W : ℕ) : ℝ) (scaled s hs (etaEight^a)) =
      X^(W*s*a) * (eAt ℂ (3*W*s) (by positivity))^(8*a) := by
  have hN : 0 < (3*W : ℕ) := by positivity
  have hnR : 0 < ((3*W : ℕ) : ℝ) := by exact_mod_cast hN
  exact q_eq_of_series (f := scaled s hs (etaEight^a)) hnR han
    (sum_eta_power W s a hW hs)

set_option maxHeartbeats 800000 in
theorem q_realForm {W : ℕ} (hW : 0 < W) [NeZero (3*W)] (d L : ℕ) (hd : 0 < d) (hLd : d ≤ L)
    (hL : 0 < L) (hD : 0 < L*d)
    (ha : level (3*W) ≤ ConjAct.toConjAct ((scaleMat (L*d) hD)⁻¹) • level 3)
    (hb : level (3*W) ≤ ConjAct.toConjAct ((scaleMat L hL)⁻¹) • level 1) :
    qExpansion ((3*W : ℕ) : ℝ)
      (realForm d L hd hLd hL hD (dvd_mul_right _ _) ha hb) = qModel ℂ W L (L*d) hW hL hD := by
  let N := 3*W
  let D := L*d
  let J := 3*L-1
  let q : (ℍ → ℂ) → PowerSeries ℂ := qExpansion (N : ℝ)
  let deltaL := scaledForm L hL hb
    (restrictForm (level_le_full 1) (ModularFormClass.modularForm CuspForm.discriminant))
  let etaD := scaledForm D hD ha etaEightForm
  let eta0 := restrictForm (level_dvd (dvd_mul_right 3 W)) etaEightForm
  let f := realForm d L hd hLd hL hD (dvd_mul_right _ _) ha hb
  have hN : 0 < N := by dsimp [N]; positivity
  have hR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hAn {k : ℤ} (g : ModularForm (level N) k) :
      AnalyticAt ℂ (cuspFunction (N : ℝ) g) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero g hR (period_level N)
  have ha0 : AnalyticAt ℂ (cuspFunction (N : ℝ) etaEight) 0 := hAn eta0
  have haD : AnalyticAt ℂ (cuspFunction (N : ℝ) (scaled D hD etaEight)) 0 := by
    have he : (etaD : ℍ → ℂ) = scaled D hD etaEight := coe_scaledForm _ _ _ _
    rw [← he]
    exact hAn etaD
  have haL : AnalyticAt ℂ (cuspFunction (N : ℝ) (scaled L hL DeltaF)) 0 := by
    have he : (deltaL : ℍ → ℂ) = scaled L hL DeltaF := coe_scaledForm _ _ _ _
    rw [← he]
    exact hAn deltaL
  have haJ : AnalyticAt ℂ (cuspFunction (N : ℝ) (etaEight^J)) 0 := by
    simpa using (exp_prod (Finset.range J) (fun _ => etaEight) (fun _ _ => ha0)).2
  have E0 : q (etaEight^J) = X^(W*J) * (eAt ℂ N hN)^(8*J) := by
    have h := q_eta_power W 1 J hW (by decide) (by simpa only [scaled_one] using haJ)
    rw [eAt_congr ℂ (Nat.mul_one (3*W)) _ hN] at h
    simpa only [q, N, scaled_one, mul_one] using h
  have ED : q (scaled D hD etaEight) = X^(W*D) * (eAt ℂ (N*D) (by positivity))^8 := by
    have h := q_eta_power W D 1 hW hD (by simpa only [pow_one] using haD)
    simpa only [q, N, pow_one, mul_one] using h
  have EL : q (scaled L hL DeltaF) = X^(N*L) * (eAt ℂ (N*L) (by positivity))^24 := by
    have h := q_eta_power W L 3 hW hL (by simpa only [etaEight_cube] using haL)
    rw [etaEight_cube] at h
    convert h using 2
    ring
  have hm : q f * q (scaled L hL DeltaF) = q (scaled D hD etaEight) * q (etaEight^J) := by
    have he : (f : ℍ → ℂ) * scaled L hL DeltaF = scaled D hD etaEight * etaEight^J := by
      ext τ
      change (realFunc L D hL hD τ) * scaled L hL DeltaF τ = _
      exact div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero _)
    calc
      _ = q ((f : ℍ → ℂ) * scaled L hL DeltaF) := (qExpansion_mul (hAn f) haL).symm
      _ = _ := by rw [he, show q (scaled D hD etaEight * etaEight^J) = _ from qExpansion_mul haD haJ]
  rw [EL, ED, E0] at hm
  have hOff : W*D+W*J = W*(D-1)+N*L := by
    have hDL : D-1+3*L = D+J := by dsimp [J]; omega
    calc
      W*D+W*J = W*(D+J) := by ring
      _ = W*(D-1+3*L) := by rw [hDL]
      _ = _ := by dsimp [N]; ring
  let P := pAt ℂ (N*L) (by positivity)
  have hp : (eAt ℂ (N*L) (by positivity))^24 * P^24 = 1 := by
    rw [← mul_pow, eAt_mul_pAt, one_pow]
  change q f = qModel ℂ W L D hW hL hD
  apply mul_right_cancel₀ (pow_ne_zero (N*L) PowerSeries.X_ne_zero)
  calc
    q f * X^(N*L) = (q f * (X^(N*L)*(eAt ℂ (N*L) (by positivity))^24))*P^24 := by
      rw [mul_assoc (q f), mul_assoc (X^(N*L)), hp, mul_one]
    _ = ((X^(W*D)*(eAt ℂ (N*D) (by positivity))^8)*
        (X^(W*J)*(eAt ℂ N hN)^(8*J)))*P^24 := by rw [hm]
    _ = _ := by
      rw [show ((X^(W*D)*(eAt ℂ (N*D) (by positivity))^8)*
            (X^(W*J)*(eAt ℂ N hN)^(8*J)))*P^24 =
          ((X^(W*D)*X^(W*J))*(eAt ℂ (N*D) (by positivity))^8*
            (eAt ℂ N hN)^(8*J))*P^24 by ac_rfl, ← pow_add, hOff, pow_add]
      dsimp only [qModel, N, J, P]
      ac_rfl

theorem model_binary (W d j : ℕ) (hW : 0 < W) (hd : 0 < d) :
    let L := 2^j
    let D := L*d
    let N := 3*W
    qModel (ZMod 2) W L D hW (by positivity) (by positivity) =
      X^(W*(D-1)) * expand (8*N) (by positivity)
        (expand D (by positivity) (pentagonalSeries (ZMod 2)) * partitionSeries (ZMod 2)) := by
  dsimp only
  let L := 2^j
  let D := L*d
  let N := 3*W
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := pow_pos (by decide) _
  have hD : 0 < D := Nat.mul_pos hL hd
  let E := eAt (ZMod 2) N hN
  let P := pAt (ZMod 2) N hN
  let P' := pAt (ZMod 2) (N*L) (by positivity)
  have hE : E^L = eAt (ZMod 2) (N*L) (by positivity) := calc
    _ = expand L hL.ne' E := (expand_frob E j).symm
    _ = expand (L*N) (by positivity) (pentagonalSeries _) :=
      (expand_mul L hL.ne' N hN.ne' _).symm
    _ = _ := eAt_congr _ (mul_comm L N) (Nat.mul_pos hL hN) (Nat.mul_pos hN hL)
  have hEP : E^L*P' = 1 := by rw [hE]; exact eAt_mul_pAt _ _ _
  have he : E*P = 1 := eAt_mul_pAt _ _ _
  have hne : E ≠ 0 := fun h => by simp [h] at he
  have hp : E^(8*(3*L-1)) * P'^24 = P^8 := by
    apply mul_left_cancel₀ (pow_ne_zero 8 hne)
    calc
      E^8 * (E^(8*(3*L-1)) * P'^24) = (E^L*P')^24 := by
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
        congr 2
        omega
      _ = E^8 * P^8 := by rw [hEP, ← mul_pow, he, one_pow, one_pow]
  change X^(W*(D-1)) * (eAt (ZMod 2) (N*D) (by positivity))^8 * E^(8*(3*L-1)) * P'^24 = _
  rw [mul_assoc (X^(W*(D-1)) * _), hp, mul_assoc, ← mul_pow]
  congr 1
  have h : ((eAt (ZMod 2) (N*D) (by positivity)) * P)^8 =
      expand 8 (by decide) ((eAt (ZMod 2) (N*D) (by positivity)) * P) :=
    (expand_frob _ 3).symm
  have hx : eAt (ZMod 2) (N*D) (by positivity) * P =
      expand N hN.ne' (expand D hD.ne' (pentagonalSeries _) * partitionSeries _) := by
    rw [map_mul, ← expand_mul]
    rfl
  rw [h, hx]
  exact (expand_mul 8 (by decide) N hN.ne' _).symm

end

end PartitionParityRefinement

end


/- A periodic orbit modulo two supplies the certificate in every progression. -/

open Matrix UpperHalfPlane Filter Asymptotics Function PowerSeries
open scoped MatrixGroups ModularForm Pointwise Real Topology

namespace PartitionParityRefinement

noncomputable section

theorem finite_intSeries_binary (N : ℕ) [NeZero N] (k : ℤ) :
    (Set.range (fun b : intSeries N k => fun n => (b.val n : ZMod 2))).Finite := by
  obtain ⟨B, hB⟩ := jet_injective (N := N) k
  apply finite_binary_reduction (N := B)
  intro a b hab
  obtain ⟨f,hf⟩ := a.prop
  obtain ⟨g,hg⟩ := b.prop
  have h : f = g := hB (funext fun i => by
    change coeff (i : ℕ) (qExpansion N f) = coeff (i : ℕ) (qExpansion N g)
    rw [hf, hg]
    exact congrArg (fun z : ℤ => (z : ℂ)) (congrFun hab i))
  subst g
  apply Subtype.ext
  funext n
  exact Int.cast_injective (α := ℂ) ((hf n).symm.trans (hg n))

def redInt (b : ℕ → ℤ) : BinarySeq := fun n => b n

theorem red_hecke (l k : ℕ) (hodd : Odd l) (b : ℕ → ℤ) :
    redInt (heckeIntegers l k b) = u l (redInt b) + v l (redInt b) := by
  have hl : (l : ZMod 2) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff l 1 2).mpr
    obtain ⟨a, ha⟩ := hodd
    change l%2 = 1
    omega
  funext n
  by_cases h : l ∣ n <;> simp [redInt, heckeIntegers, u, v, h, hl]

theorem modular_valuation_zeros {N l k : ℕ} [NeZero N] [Fact l.Prime]
    (hlN : l ≡ 1 [MOD N]) (hn : ¬ l ∣ N) (hodd : Odd l) (b : ℕ → ℤ)
    (hb : b ∈ intSeries N ((k : ℤ)+1)) :
    ∃ e, ∀ n, ¬ l ∣ n → redInt b (l^e*n) = 0 := by
  let M := intSeries N ((k : ℤ)+1)
  have hM (x : M) : heckeIntegers l k x.val ∈ M := by
    obtain ⟨f,hf⟩ := x.prop
    exact ⟨heckeForm hlN hn f, hecke_coeff hlN hn f x.val hf⟩
  let st : M × M → M × M := fun x =>
    (x.2, ⟨heckeIntegers l k x.2.val+x.1.val, M.add_mem (hM x.2) x.1.prop⟩)
  let red : M × M → BinarySeq × BinarySeq := fun x => (redInt x.1.val, redInt x.2.val)
  have hred (x : M × M) : red (st x) = step l (red x) := by
    refine Prod.ext rfl ?_
    change redInt (heckeIntegers l k x.2.val + x.1.val) =
      (u l (redInt x.2.val) + v l (redInt x.2.val)) + redInt x.1.val
    rw [← red_hecke l k hodd]
    ext n
    simp [redInt]
  let x : M × M := (0,⟨b,hb⟩)
  have hiter (i : ℕ) : red (st^[i] x) = (step l)^[i] (0,redInt b) := by
    induction i with
    | zero =>
      change (redInt 0, redInt b) = (0, redInt b)
      exact Prod.ext (funext (fun n => by simp [redInt])) rfl
    | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', hred, ih]
  let S := Set.range (fun a : M => redInt a.val)
  letI : Finite S := (finite_intSeries_binary N ((k : ℤ)+1)).to_subtype
  let g (i : ℕ) : S × S :=
    (⟨redInt (st^[i] x).1.val, ⟨_,rfl⟩⟩, ⟨redInt (st^[i] x).2.val, ⟨_,rfl⟩⟩)
  refine valuation_zeros (Fact.out : l.Prime).pos (redInt b) g (fun i j hij => ?_)
  rw [← hiter, ← hiter]
  exact congrArg (fun y : S × S => (y.1.val, y.2.val)) hij

theorem all_progressions (d r : ℕ) (hd : 0 < d) :
    (fun X : ℝ => Real.sqrt X) =O[atTop]
      (fun X : ℝ => ({n : ℕ | (n:ℝ) ≤ X ∧ n ≡ r [MOD d] ∧
        Even n.partitionNumber}.ncard : ℝ)) := by
  let j := d+1
  let L := 2^j
  let D := L*d
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := Nat.mul_pos hL hd
  have hLd : d ≤ L := d.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hL2 : 2 ≤ L := by
    calc 2 = 2^1 := by decide
         _ ≤ L := Nat.pow_le_pow_right (by decide) (show 1 ≤ j by dsimp [j]; omega)
  obtain ⟨A, hA, ha⟩ := exists_scale_level D hD 3
  obtain ⟨B, hB, hb⟩ := exists_scale_level L hL 1
  let W := A*B
  let N := 3*W
  have hW : 0 < W := Nat.mul_pos (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB)
  have hN : 0 < N := by dsimp [N]; positivity
  letI : NeZero N := ⟨hN.ne'⟩
  have ha' := (level_dvd (show A ∣ N from dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).trans ha
  have hb' := (level_dvd (show B ∣ N from dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).trans hb
  let f := realForm d L hd hLd hL hD (dvd_mul_right 3 W) ha' hb'
  let b (n : ℕ) := coeff n (qModel ℤ W L D hW hL hD)
  have hf : b ∈ intSeries N (correctionWeight L) := by
    refine ⟨f, fun n => ?_⟩
    have hq := q_realForm hW d L hd hLd hL hD ha' hb'
    change coeff n (qExpansion (N : ℝ) f) = (b n : ℂ)
    rw [hq, ← qModel_map (Int.castRingHom ℂ) W L D hW hL hD, coeff_map]
    rfl
  let k := 12*(L-1)-1
  have hk : correctionWeight L = (k : ℤ)+1 := by
    unfold correctionWeight k
    rw [Nat.cast_sub (by omega : 1 ≤ 12*(L-1)), Nat.cast_mul, Nat.cast_sub hL]
    push_cast
    ring
  rw [hk] at hf
  obtain ⟨l, hlgt, hl, hlN⟩ := Nat.forall_exists_prime_gt_and_modEq (8*N*D) hN.ne' (Nat.coprime_one_left N)
  letI : Fact l.Prime := ⟨hl⟩
  have htot : N ≤ 8*N*D := by
    calc N = 1*N*1 := by simp
         _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hD
  have hlN' : ¬ l ∣ N := fun h => hlgt.not_ge ((Nat.le_of_dvd hN h).trans htot)
  have hcop : ¬ l ∣ 8*N*D := fun h => hlgt.not_ge (Nat.le_of_dvd (by positivity) h)
  have hlodd : Odd l := hl.odd_of_ne_two (by
    have hh : 8 ≤ 8*N*D := by
      calc 8 = 8*1*1 := by decide
           _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hD
    omega)
  obtain ⟨e,hz⟩ := modular_valuation_zeros hlN hlN' hlodd b hf
  apply restriction r d D (dvd_mul_left _ _)
  refine count_from_valuation_zeros D r l (W*(D-1)) (8*N) hD hl hcop (redInt b) ?_ e hz
  intro n
  have h := congrArg (coeff (W*(D-1)+8*N*n))
    ((qModel_map (Int.castRingHom (ZMod 2)) W L D hW hL hD).trans (model_binary W d j hW hd))
  rw [coeff_map, add_comm (W*(D-1)), coeff_X_pow_mul, coeff_expand_mul] at h
  change ((b (8*N*n+W*(D-1)) : ℤ) : ZMod 2) =
    coeff n (expand D hD.ne' (pentagonalSeries (ZMod 2)) * partitionSeries (ZMod 2)) at h
  change ((b (W*(D-1)+8*N*n) : ℤ) : ZMod 2) =
    coeff n (expand D hD.ne' (pentagonalSeries (ZMod 2)) * partitionSeries (ZMod 2))
  rw [Nat.add_comm (W*(D-1)) (8*N*n)]
  exact h

end

end PartitionParityRefinement

theorem OMA.solution : OMA.R_PartitionParity_ahlgren_even_R3.H2 := by
  intro t p r ht _ hp _
  exact PartitionParityRefinement.all_progressions (t*p) r (Nat.mul_pos ht hp.pos)
