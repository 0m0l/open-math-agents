import OMAReductions.R_arxiv_2005_01272_R2_H1_R1

namespace LeafModP

open OMA.S_arxiv_2005_01272

private noncomputable def deltaPS {K : Type*} [CommRing K] (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => (n : K) * PowerSeries.coeff n f

private lemma deltaPS_coeff {K : Type*} [CommRing K] (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (deltaPS f) = (n : K) * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

private lemma ps_coeff_mul {K : Type*} [CommRing K] (f g : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (f * g) = ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]

private lemma deltaPS_add {K : Type*} [CommRing K] (f g : PowerSeries K) :
    deltaPS (f + g) = deltaPS f + deltaPS g := by
  ext n; simp [deltaPS_coeff, mul_add]

private lemma deltaPS_sub {K : Type*} [CommRing K] (f g : PowerSeries K) :
    deltaPS (f - g) = deltaPS f - deltaPS g := by
  ext n; simp [deltaPS_coeff, mul_sub]

private lemma deltaPS_neg {K : Type*} [CommRing K] (f : PowerSeries K) :
    deltaPS (-f) = -deltaPS f := by
  ext n; simp [deltaPS_coeff]

private lemma deltaPS_C {K : Type*} [CommRing K] (c : K) :
    deltaPS (PowerSeries.C c) = 0 := by
  ext n; rw [deltaPS_coeff, PowerSeries.coeff_C]; split_ifs with h <;> simp [h]

private lemma deltaPS_one {K : Type*} [CommRing K] : deltaPS (1 : PowerSeries K) = 0 := by
  rw [← map_one PowerSeries.C, deltaPS_C]

private lemma deltaPS_smul {K : Type*} [CommRing K] (c : K) (f : PowerSeries K) :
    deltaPS (c • f) = c • deltaPS f := by
  ext n; simp [deltaPS_coeff]; ring

private lemma deltaPS_mul {K : Type*} [CommRing K] (f g : PowerSeries K) :
    deltaPS (f * g) = deltaPS f * g + f * deltaPS g := by
  ext n
  rw [deltaPS_coeff, map_add, ps_coeff_mul, ps_coeff_mul, ps_coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [deltaPS_coeff, deltaPS_coeff]
  have hcast : (n : K) = (i : K) + ((n - i : ℕ) : K) := by rw [← Nat.cast_add, Nat.add_sub_of_le hi']
  rw [hcast]; ring

private lemma deltaPS_pow {K : Type*} [CommRing K] (f : PowerSeries K) (k : ℕ) :
    deltaPS (f ^ k) = PowerSeries.C (k : K) * (f ^ (k - 1) * deltaPS f) := by
  induction k with
  | zero => simp [deltaPS_one]
  | succ k ih =>
    rw [pow_succ, deltaPS_mul, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ, map_add, map_one, pow_succ]
      ring

private lemma deltaPS_X {K : Type*} [CommRing K] :
    deltaPS (PowerSeries.X : PowerSeries K) = PowerSeries.X := by
  ext n; rw [deltaPS_coeff, PowerSeries.coeff_X]; split_ifs with h <;> simp [h]

private lemma C_mul_eq_smul {R : Type*} [CommRing R] (c : R) (f : PowerSeries R) :
    PowerSeries.C c * f = c • f := by
  ext n; simp [PowerSeries.coeff_C_mul]

private def sigmaNat (r n : ℕ) : ℕ := ∑ d ∈ n.divisors, d ^ r

private noncomputable def sigmaPS (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (∑ d ∈ n.divisors, (d : ℚ) ^ r)

private lemma sigmaPS_coeff (r n : ℕ) :
    PowerSeries.coeff n (sigmaPS r) = if n = 0 then 0 else (sigmaNat r n : ℚ) := by
  rw [sigmaPS, PowerSeries.coeff_mk]
  split_ifs with h
  · rfl
  · simp [sigmaNat]

private noncomputable def E2 : PowerSeries ℚ := 1 - (24 : ℚ) • sigmaPS 1
private noncomputable def E4 : PowerSeries ℚ := 1 + (240 : ℚ) • sigmaPS 3
private noncomputable def E6 : PowerSeries ℚ := 1 - (504 : ℚ) • sigmaPS 5
private noncomputable def E8 : PowerSeries ℚ := 1 + (480 : ℚ) • sigmaPS 7
private noncomputable def E10 : PowerSeries ℚ := 1 - (264 : ℚ) • sigmaPS 9
private noncomputable def E12 : PowerSeries ℚ := 1 + (65520 / 691 : ℚ) • sigmaPS 11
private noncomputable def E14 : PowerSeries ℚ := 1 - (24 : ℚ) • sigmaPS 13
private noncomputable def partGF : PowerSeries ℚ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)
private lemma partGF_coeff (n : ℕ) : PowerSeries.coeff n partGF = (Fintype.card (Nat.Partition n) : ℚ) :=
  PowerSeries.coeff_mk n _

private noncomputable def partGFZ0 : PowerSeries ℤ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)
private lemma partGFZ0_isUnit : IsUnit partGFZ0 := by
  refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, partGFZ0, PowerSeries.coeff_mk]
  have h0 : Fintype.card (Nat.Partition 0) = 1 := by decide
  rw [h0]; exact isUnit_one

private noncomputable def eulerProd {K : Type*} [CommRing K] : PowerSeries K :=
  PowerSeries.map (Int.castRingHom K) ((partGFZ0_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)

private lemma eulerProd_constantCoeff {K : Type*} [CommRing K] :
    PowerSeries.constantCoeff (eulerProd (K := K)) = 1 := by
  have h1 : (((partGFZ0_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) * partGFZ0 = 1 := by
    have h := partGFZ0_isUnit.unit.inv_mul
    rwa [IsUnit.unit_spec] at h
  have hc := congrArg PowerSeries.constantCoeff h1
  rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff] at hc
  change PowerSeries.coeff 0 _ * PowerSeries.coeff 0 (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)) = 1 at hc
  rw [PowerSeries.coeff_mk] at hc
  have h0 : Fintype.card (Nat.Partition 0) = 1 := by decide
  rw [h0, Nat.cast_one, mul_one] at hc
  rw [eulerProd, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, hc, map_one]

private lemma map_eulerProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (eulerProd (K := R)) = eulerProd (K := S) := by
  ext n; simp [eulerProd, PowerSeries.coeff_map]

private lemma eulerProd_mul_partGF : eulerProd (K := ℚ) * partGF = 1 := by
  have h1 : (((partGFZ0_isUnit.unit⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) * partGFZ0 = 1 := by
    have h := partGFZ0_isUnit.unit.inv_mul
    rwa [IsUnit.unit_spec] at h
  have h2 := congrArg (PowerSeries.map (Int.castRingHom ℚ)) h1
  rw [map_mul, map_one] at h2
  have hp : PowerSeries.map (Int.castRingHom ℚ) partGFZ0 = partGF := by
    ext n; simp [partGFZ0, partGF, PowerSeries.coeff_map]
  rwa [hp] at h2

private noncomputable def DeltaPS : PowerSeries ℚ := PowerSeries.X * (eulerProd (K := ℚ)) ^ 24

private noncomputable def crankMoment (a : ℕ) : PowerSeries ℚ :=
  if a = 0 then partGF
  else PowerSeries.mk fun n => (-2 : ℚ) * ∑ p : Nat.Partition n, (crank p : ℚ) ^ (2 * a - 1) * (numOnes p : ℚ)

private noncomputable def rankMoment (a : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ p : Nat.Partition n, (rank p : ℚ) ^ (2 * a)

private noncomputable def C3_moment (a : ℕ) : PowerSeries ℚ :=
  eulerProd ^ 2 *
    ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1 - i),
      (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
        (crankMoment i * crankMoment j * crankMoment (a - i - j))

private lemma crankMoment_zero : crankMoment 0 = partGF := rfl
private lemma rankMoment_zero : rankMoment 0 = partGF := by ext n; simp [rankMoment, partGF]
private lemma Mω_odd_moment (a n : ℕ) (ha : 1 ≤ a) :
    (-2 : ℚ) * ∑ p : Nat.Partition n, (crank p : ℚ) ^ (2 * a - 1) * (numOnes p : ℚ) =
      PowerSeries.coeff n (crankMoment a) := by
  have hne : a ≠ 0 := by omega
  simp [crankMoment, hne]
private lemma euler2_partGF3 : eulerProd (K := ℚ) ^ 2 * (partGF * partGF * partGF) = partGF := by
  calc eulerProd (K := ℚ) ^ 2 * (partGF * partGF * partGF) = (eulerProd (K := ℚ) * partGF) ^ 2 * partGF := by ring
    _ = partGF := by rw [eulerProd_mul_partGF, one_pow, one_mul]

private lemma C3_moment_eq (a : ℕ) :
    C3_moment a = eulerProd ^ 2 *
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1 - i),
        (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
          (crankMoment i * crankMoment j * crankMoment (a - i - j)) := rfl


section Ferrers
def countGe (M : Multiset ℕ) (j : ℕ) : ℕ := (M.filter (j ≤ ·)).card
lemma countGe_antitone (M : Multiset ℕ) {i j : ℕ} (h : i ≤ j) : countGe M j ≤ countGe M i :=
  Multiset.card_le_card (Multiset.le_iff_count.2 fun x => by
    simp only [Multiset.count_filter]; split_ifs <;> omega)
lemma countGe_eq_zero_of_sup_lt (M : Multiset ℕ) {j : ℕ} (h : M.sup < j) : countGe M j = 0 := by
  rw [countGe, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro x hx; have := Multiset.le_sup hx; omega
lemma countGe_pos_of_le_sup (M : Multiset ℕ) {j : ℕ} (hj : 1 ≤ j) (hle : j ≤ M.sup) :
    0 < countGe M j := by
  by_contra h0; push Not at h0
  have hnil : M.filter (j ≤ ·) = 0 := Multiset.card_eq_zero.1 (Nat.eq_zero_of_le_zero h0)
  have hle' : M.sup ≤ j - 1 := by
    rw [Multiset.sup_le]; intro x hx
    by_contra hgt; push Not at hgt
    have : x ∈ M.filter (j ≤ ·) := Multiset.mem_filter.2 ⟨hx, by omega⟩
    rw [hnil] at this; exact Multiset.notMem_zero x this
  omega
lemma count_eq_countGe_sub (M : Multiset ℕ) (x : ℕ) :
    M.count x = countGe M x - countGe M (x + 1) := by
  have hdisj : M.filter (x ≤ ·) = M.filter (· = x) + M.filter (x + 1 ≤ ·) := by
    ext y; simp only [Multiset.count_add, Multiset.count_filter]; split_ifs <;> omega
  have hcard := congrArg Multiset.card hdisj
  rw [Multiset.card_add] at hcard
  have hcnt : (M.filter (· = x)).card = M.count x := by
    rw [Multiset.count_eq_card_filter_eq]; congr 1; ext y; simp [eq_comm]
  rw [hcnt] at hcard; unfold countGe; omega
lemma sum_countGe_eq_sum (N : ℕ) (M : Multiset ℕ) (hM : ∀ x ∈ M, x ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, countGe M j = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp [countGe]
  | cons a s ih =>
    have ha : a ≤ N := hM a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, x ≤ N := fun x hx => hM x (Multiset.mem_cons_of_mem hx)
    have hstep : ∀ j, countGe (a ::ₘ s) j = (if j ≤ a then 1 else 0) + countGe s j := fun j => by
      simp only [countGe, Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, ih hs, Multiset.sum_cons]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id]
    have : (Finset.Icc 1 N).filter (· ≤ a) = Finset.Icc 1 a := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]; omega
def conjM (M : Multiset ℕ) : Multiset ℕ :=
  (Finset.Icc 1 M.sup).val.map (countGe M)
lemma conjM_pos (M : Multiset ℕ) {x : ℕ} (hx : x ∈ conjM M) : 0 < x := by
  rcases Multiset.mem_map.1 hx with ⟨j, hj, rfl⟩
  have hj' := Finset.mem_Icc.1 (show j ∈ Finset.Icc 1 M.sup from hj)
  exact countGe_pos_of_le_sup M hj'.1 hj'.2
lemma conjM_card (M : Multiset ℕ) : (conjM M).card = M.sup := by
  simp [conjM, Nat.card_Icc]
lemma conjM_sum (M : Multiset ℕ) : (conjM M).sum = M.sum := by
  change ∑ j ∈ Finset.Icc 1 M.sup, countGe M j = M.sum
  exact sum_countGe_eq_sum M.sup M fun _ hx => Multiset.le_sup hx
lemma conjM_sup (M : Multiset ℕ) (hpos : ∀ x ∈ M, 0 < x) : (conjM M).sup = M.card := by
  by_cases hM : M = 0
  · subst hM; simp [conjM]
  · have hsup : 1 ≤ M.sup := by
      rcases Multiset.exists_mem_of_ne_zero hM with ⟨x, hx⟩
      exact le_trans (hpos x hx) (Multiset.le_sup hx)
    apply le_antisymm
    · rw [Multiset.sup_le]; intro y hy
      rcases Multiset.mem_map.1 hy with ⟨j, _, rfl⟩
      exact Multiset.card_le_card (Multiset.filter_le _ M)
    · have h1 : countGe M 1 ∈ conjM M :=
        Multiset.mem_map.2 ⟨1, Finset.mem_Icc.2 ⟨le_refl 1, hsup⟩, rfl⟩
      have hc1 : countGe M 1 = M.card := by
        rw [countGe, Multiset.filter_eq_self.2 fun x hx => show 1 ≤ x from hpos x hx]
      rw [← hc1]; exact Multiset.le_sup h1
lemma conjM_countGe_ge_iff (M : Multiset ℕ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a ≤ countGe (conjM M) b ↔ b ≤ countGe M a := by
  have hfilt : countGe (conjM M) b = ((Finset.Icc 1 M.sup).filter (fun j => b ≤ countGe M j)).card := by
    simp only [countGe, conjM, Multiset.filter_map, Multiset.card_map]; rfl
  rw [hfilt]
  constructor
  · intro hle
    by_contra hlt; push Not at hlt
    have hsub : (Finset.Icc 1 M.sup).filter (fun j => b ≤ countGe M j) ⊆ Finset.Ico 1 a := by
      intro j hj
      have hj' := Finset.mem_filter.1 hj
      have hj1 := (Finset.mem_Icc.1 hj'.1).1
      refine Finset.mem_Ico.2 ⟨hj1, ?_⟩
      by_contra hge; push Not at hge
      have := countGe_antitone M hge; omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard; omega
  · intro hle
    have hasup : a ≤ M.sup := by
      by_contra hgt; push Not at hgt
      have := countGe_eq_zero_of_sup_lt M hgt; omega
    have hsub : Finset.Icc 1 a ⊆ (Finset.Icc 1 M.sup).filter (fun j => b ≤ countGe M j) := by
      intro j hj; have hj' := Finset.mem_Icc.1 hj
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj'.1, le_trans hj'.2 hasup⟩,
        le_trans hle (countGe_antitone M hj'.2)⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard; omega
lemma conjM_conjM (M : Multiset ℕ) (hpos : ∀ x ∈ M, 0 < x) : conjM (conjM M) = M := by
  ext x
  by_cases hx : x = 0
  · subst hx
    rw [Multiset.count_eq_zero.2 fun h => Nat.ne_of_gt (conjM_pos _ h) rfl,
        Multiset.count_eq_zero.2 fun h => Nat.ne_of_gt (hpos 0 h) rfl]
  · have hcg : ∀ j, 1 ≤ j → countGe (conjM (conjM M)) j = countGe M j := fun j hj => by
      apply le_antisymm
      · by_cases h0 : countGe (conjM (conjM M)) j = 0
        · omega
        · have hpos1 : 1 ≤ countGe (conjM (conjM M)) j := by omega
          exact (conjM_countGe_ge_iff M (a := j) (b := countGe (conjM (conjM M)) j) hj hpos1).1
            ((conjM_countGe_ge_iff (conjM M) (a := countGe (conjM (conjM M)) j) (b := j) hpos1 hj).1 (le_refl _))
      · by_cases h0 : countGe M j = 0
        · omega
        · have hpos2 : 1 ≤ countGe M j := by omega
          exact (conjM_countGe_ge_iff (conjM M) (a := countGe M j) (b := j) hpos2 hj).2
            ((conjM_countGe_ge_iff M (a := j) (b := countGe M j) hj hpos2).2 (le_refl _))
    rw [count_eq_countGe_sub, count_eq_countGe_sub, hcg x (by omega), hcg (x + 1) (by omega)]
def conjugate {n : ℕ} (p : Nat.Partition n) : Nat.Partition n where
  parts := conjM p.parts
  parts_pos := fun hx => conjM_pos p.parts hx
  parts_sum := by rw [conjM_sum, p.parts_sum]
lemma conjugate_involutive {n : ℕ} (p : Nat.Partition n) : conjugate (conjugate p) = p :=
  Nat.Partition.ext (conjM_conjM p.parts fun _ hx => p.parts_pos hx)
lemma card_conjugate {n : ℕ} (p : Nat.Partition n) : (conjugate p).parts.card = p.parts.sup :=
  conjM_card p.parts
lemma sup_conjugate {n : ℕ} (p : Nat.Partition n) : (conjugate p).parts.sup = p.parts.card :=
  conjM_sup p.parts fun _ hx => p.parts_pos hx
lemma rank_conjugate {n : ℕ} (p : Nat.Partition n) : rank (conjugate p) = -rank p := by
  simp only [rank, sup_conjugate, card_conjugate]; ring
theorem NT_sub_symm (m k n : ℕ) (_hk : 0 < k) (hm : m ≤ k) :
    NT m k n - NT (k - m) k n =
      -∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => rank p ≡ (m : ℤ) [ZMOD k]),
        rank p := by
  classical
  have hkm : ((k - m : ℕ) : ℤ) ≡ -(m : ℤ) [ZMOD k] := by
    rw [Int.ModEq, Int.ofNat_sub hm]
    have : ((k : ℤ) - (m : ℤ)) % (k : ℤ) = (-(m : ℤ)) % (k : ℤ) := by
      have : (k : ℤ) - (m : ℤ) = -(m : ℤ) + (k : ℤ) * 1 := by ring
      rw [this, Int.add_mul_emod_self_left]
    exact this
  have h2 : NT (k - m) k n =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => rank p ≡ (m : ℤ) [ZMOD k]),
        (p.parts.sup : ℤ) := by
    unfold NT
    refine Finset.sum_bij (fun p _ => conjugate p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [rank_conjugate]
      have := hp.2.trans hkm
      have hneg := this.neg
      rwa [neg_neg] at hneg
    · intro p₁ _ p₂ _ h
      have := congrArg conjugate h; rwa [conjugate_involutive, conjugate_involutive] at this
    · intro q hq
      refine ⟨conjugate q, ?_, conjugate_involutive q⟩
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [rank_conjugate]
      exact hq.2.neg.trans hkm.symm
    · intro p _
      rw [← sup_conjugate p]
  unfold NT at h2 ⊢
  rw [h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => by simp only [rank]; ring
theorem NT_odd_moment_mod (p a n : ℕ) (hp : Odd p) (ha : 1 ≤ a) :
    2 * ∑ m ∈ Finset.Icc 1 ((p - 1) / 2), ((m : ℤ) ^ (2 * a - 1)) * (NT m p n - NT (p - m) p n) ≡
      -(∑ q : Nat.Partition n, (rank q) ^ (2 * a)) [ZMOD p] := by
  classical
  rcases hp with ⟨h, rfl⟩
  have hpos : 0 < 2 * h + 1 := by omega
  have hhalf : (2 * h + 1 - 1) / 2 = h := by omega
  rw [hhalf]
  have hsplit : ∀ f : Nat.Partition n → ℤ,
      ∑ q : Nat.Partition n, f q =
        ∑ r ∈ Finset.range (2 * h + 1),
          ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (rank q % (2 * h + 1 : ℤ)).toNat = r),
            f q := fun f => by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun q _ => Finset.mem_range.2 ?_) f
    have hnn : 0 ≤ rank q % (2 * h + 1 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : rank q % (2 * h + 1 : ℤ) < (2 * h + 1 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have hfib : ∀ r < 2 * h + 1,
      (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (rank q % (2 * h + 1 : ℤ)).toNat = r) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (r : ℤ) [ZMOD (2 * h + 1 : ℕ)]) := by
    intro r hr; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Int.ModEq]
    have hnn : 0 ≤ rank q % (2 * h + 1 : ℤ) := Int.emod_nonneg _ (by omega)
    have hr' : (r : ℤ) % ((2 * h + 1 : ℕ) : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hr']; push_cast; constructor
    · intro h1; omega
    · intro h1; rw [h1]; exact Int.toNat_natCast r
  have hpow : 2 * a = 1 + (2 * a - 1) := by omega
  have hRHS_mod : ∑ q : Nat.Partition n, (rank q) ^ (2 * a) ≡
      ∑ m ∈ Finset.Icc 1 h,
        2 * ((m : ℤ) ^ (2 * a - 1)) *
          (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            rank q) [ZMOD (2 * h + 1 : ℕ)] := by
    rw [hsplit]
    rw [Finset.sum_range_succ']
    have h0 : ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (rank q % (2 * h + 1 : ℤ)).toNat = 0),
        (rank q) ^ (2 * a) ≡ 0 [ZMOD (2 * h + 1 : ℕ)] := by
      rw [hfib 0 hpos]
      have : ∀ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (0 : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
          (rank q) ^ (2 * a) ≡ 0 [ZMOD (2 * h + 1 : ℕ)] := fun q hq => by
        have hq' := (Finset.mem_filter.1 hq).2
        have hp' := hq'.pow (2 * a)
        rwa [zero_pow (by omega)] at hp'
      simpa using Int.ModEq.sum this
    have hpair : ∑ r ∈ Finset.range (2 * h),
        ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (rank q % (2 * h + 1 : ℤ)).toNat = r + 1),
          (rank q) ^ (2 * a) =
        ∑ m ∈ Finset.Icc 1 h,
          ((∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
              (rank q) ^ (2 * a)) +
           (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ ((2 * h + 1 - m : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
              (rank q) ^ (2 * a))) := by
      have hsplit2 : Finset.range (2 * h) = Finset.range h ∪ (Finset.range h).image (fun j => 2 * h - 1 - j) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
        constructor
        · intro hx
          by_cases hlt : x < h
          · exact Or.inl hlt
          · exact Or.inr ⟨2 * h - 1 - x, by omega, by omega⟩
        · rintro (hx | ⟨j, hj, rfl⟩) <;> omega
      rw [hsplit2, Finset.sum_union]
      · rw [Finset.sum_image (by intro x hx y hy heq; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at heq; omega),
          ← Finset.sum_add_distrib]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro _ _ _ _ h; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj
          rw [hfib (j + 1) (by omega), hfib (2 * h - 1 - j + 1) (by omega),
            show 2 * h - 1 - j + 1 = 2 * h + 1 - (j + 1) by omega]
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_image.1 hx2 with ⟨j, hj, rfl⟩
        simp only [Finset.mem_range] at hx1 hj; omega
    rw [hpair]
    have hsum_mod : ∑ m ∈ Finset.Icc 1 h,
        ((∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            (rank q) ^ (2 * a)) +
         (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ ((2 * h + 1 - m : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            (rank q) ^ (2 * a))) ≡
      ∑ m ∈ Finset.Icc 1 h,
        2 * ((m : ℤ) ^ (2 * a - 1)) *
          (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            rank q) [ZMOD (2 * h + 1 : ℕ)] := by
      refine Int.ModEq.sum fun m hm => ?_
      have hm' := Finset.mem_Icc.1 hm
      have hconj_eq :
          ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ ((2 * h + 1 - m : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            (rank q) ^ (2 * a) =
          ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
            (rank q) ^ (2 * a) := by
        have hkm : ((2 * h + 1 - m : ℕ) : ℤ) ≡ -(m : ℤ) [ZMOD (2 * h + 1 : ℕ)] := by
          rw [Int.ModEq, Int.ofNat_sub (by omega)]
          have : ((2 * h + 1 : ℕ) : ℤ) - (m : ℤ) = -(m : ℤ) + ((2 * h + 1 : ℕ) : ℤ) * 1 := by ring
          rw [this, Int.add_mul_emod_self_left]
        refine Finset.sum_bij (fun q _ => conjugate q) ?_ ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [rank_conjugate]; have := (hq.2.trans hkm).neg; rwa [neg_neg] at this
        · intro q₁ _ q₂ _ heq; have := congrArg conjugate heq; rwa [conjugate_involutive, conjugate_involutive] at this
        · intro q hq; refine ⟨conjugate q, ?_, conjugate_involutive q⟩
          rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, by rw [rank_conjugate]; exact hq.2.neg.trans hkm.symm⟩
        · intro q _; rw [rank_conjugate, Even.neg_pow ⟨a, by omega⟩]
      rw [hconj_eq, ← two_mul, mul_assoc]
      refine Int.ModEq.mul_left 2 ?_
      rw [Finset.mul_sum]
      refine Int.ModEq.sum fun q hq => ?_
      have hq' := (Finset.mem_filter.1 hq).2
      conv_lhs => rw [hpow, pow_add, pow_one, mul_comm]
      exact (hq'.pow (2 * a - 1)).mul_right (rank q)
    simpa [add_zero] using hsum_mod.add h0
  have hLHS_eq : 2 * ∑ m ∈ Finset.Icc 1 h, ((m : ℤ) ^ (2 * a - 1)) * (NT m (2 * h + 1) n - NT (2 * h + 1 - m) (2 * h + 1) n) =
      -(∑ m ∈ Finset.Icc 1 h, 2 * ((m : ℤ) ^ (2 * a - 1)) *
        (∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => rank q ≡ (m : ℤ) [ZMOD (2 * h + 1 : ℕ)]), rank q)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Icc.1 hm
    rw [NT_sub_symm m (2 * h + 1) n hpos (by omega)]; ring
  rw [hLHS_eq]
  exact hRHS_mod.symm.neg
end Ferrers
private lemma sigma_part_ext {n k a b : ℕ}
    {p₁ : Nat.Partition a} {p₂ : Nat.Partition (n - k - a)}
    {q₁ : Nat.Partition b} {q₂ : Nat.Partition (n - k - b)}
    (h1 : p₁.parts = q₁.parts) (h2 : p₂.parts = q₂.parts) :
    (⟨a, p₁, p₂⟩ : Σ i : ℕ, Nat.Partition i × Nat.Partition (n - k - i)) = ⟨b, q₁, q₂⟩ := by
  have hab : a = b := by rw [← p₁.parts_sum, h1, q₁.parts_sum]
  subst hab
  exact congrArg (Sigma.mk a) (Prod.ext (Nat.Partition.ext h1) (Nat.Partition.ext h2))

private lemma C_intCast {R : Type*} [CommRing R] (c : ℤ) :
    PowerSeries.C (c : R) = (c : PowerSeries R) := map_intCast _ c
private lemma C_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    PowerSeries.C (OfNat.ofNat n : R) = OfNat.ofNat n := map_ofNat _ n
private lemma deltaPS_zero {R : Type*} [CommRing R] : deltaPS (0 : PowerSeries R) = 0 := by
  ext n; simp [deltaPS_coeff]
private lemma zmod_intCast_eq {p : ℕ} (a b : ℤ) (h : (a : ZMod p) = (b : ZMod p)) :
    ((a : ℤ) : PowerSeries (ZMod p)) = ((b : ℤ) : PowerSeries (ZMod p)) := by
  rw [← C_intCast, ← C_intCast, h]
private lemma zmod_C_neg_eq {p : ℕ} (a b : ZMod p) (h : -a = b) :
    -PowerSeries.C a = PowerSeries.C b := by rw [← map_neg, h]
private lemma zmod_C_intCast_eq {p : ℕ} (c : ℤ) (a : ZMod p) (h : (c : ZMod p) = a) :
    ((c : ℤ) : PowerSeries (ZMod p)) = PowerSeries.C a := by rw [← C_intCast, h]
private lemma zmod_C_mul_intCast_one {p : ℕ} (a : ZMod p) (b : ℤ) (h : a * (b : ZMod p) = 1) :
    PowerSeries.C a * ((b : ℤ) : PowerSeries (ZMod p)) = 1 := by
  rw [← C_intCast, ← map_mul, h, map_one]
abbrev P3Z := List (ℕ × ℕ × ℕ × ℤ)
def p3zIns (a b d : ℕ) (c : ℤ) : P3Z → P3Z
  | [] => if c == 0 then [] else [(a, b, d, c)]
  | (a', b', d', c') :: rest =>
    if a == a' && b == b' && d == d' then
      let s := c + c'
      if s == 0 then rest else (a', b', d', s) :: rest
    else if (a < a') || (a == a' && b < b') || (a == a' && b == b' && d < d') then
      if c == 0 then (a', b', d', c') :: rest else (a, b, d, c) :: (a', b', d', c') :: rest
    else
      (a', b', d', c') :: p3zIns a b d c rest
def p3zAdd (p q : P3Z) : P3Z :=
  p.foldl (fun acc x => p3zIns x.1 x.2.1 x.2.2.1 x.2.2.2 acc) q
def p3zScale (c : ℤ) (p : P3Z) : P3Z :=
  if c == 0 then [] else p.foldl (fun acc x => p3zIns x.1 x.2.1 x.2.2.1 (c * x.2.2.2) acc) []
private lemma p3zScale_nil (c : ℤ) : p3zScale c [] = [] := by
  unfold p3zScale; split_ifs <;> rfl
def p3zMul (p q : P3Z) : P3Z :=
  p.foldl (fun acc x =>
    q.foldl (fun acc2 y =>
      p3zIns (x.1 + y.1) (x.2.1 + y.2.1) (x.2.2.1 + y.2.2.1) (x.2.2.2 * y.2.2.2) acc2) acc) []
def p3zDeltaP24 (p : P3Z) : P3Z :=
  p.foldl (fun acc x =>
    let a := x.1; let b := x.2.1; let d := x.2.2.1; let c := x.2.2.2
    let acc1 := p3zIns (a + 1) b d (c * (2 * (a : ℤ) + 8 * (b : ℤ) + 12 * (d : ℤ) - 1)) acc
    let acc2 := p3zIns a b d c acc1
    let acc3 := if a > 0 then p3zIns (a - 1) (b + 1) d (-2 * (a : ℤ) * c) acc2 else acc2
    let acc4 := if b > 0 then p3zIns a (b - 1) (d + 1) (-8 * (b : ℤ) * c) acc3 else acc3
    if d > 0 then p3zIns a (b + 2) (d - 1) (-12 * (d : ℤ) * c) acc4 else acc4) []
def evalP3 {R : Type*} [CommRing R] (e2 e4 e6 : R) : P3Z → R
  | [] => 0
  | (a, b, d, c) :: rest => (c : R) * (e2 ^ a * e4 ^ b * e6 ^ d) + evalP3 e2 e4 e6 rest
lemma evalP3_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (e2 e4 e6 : R) (p : P3Z) :
    φ (evalP3 e2 e4 e6 p) = evalP3 (φ e2) (φ e4) (φ e6) p := by
  induction p with
  | nil => simp [evalP3]
  | cons x rest ih =>
    rcases x with ⟨a, b, d, c⟩
    simp only [evalP3, map_add, map_mul, map_pow, map_intCast, ih]
lemma evalP3_ins {R : Type*} [CommRing R] (e2 e4 e6 : R) (a b d : ℕ) (c : ℤ) (p : P3Z) :
    evalP3 e2 e4 e6 (p3zIns a b d c p) = (c : R) * (e2 ^ a * e4 ^ b * e6 ^ d) + evalP3 e2 e4 e6 p := by
  induction p with
  | nil =>
    unfold p3zIns
    by_cases hc : c = 0
    · subst hc; simp [evalP3]
    · have hbeq : (c == 0) = false := beq_false_of_ne hc
      simp [hbeq, evalP3]
  | cons x rest ih =>
    rcases x with ⟨a', b', d', c'⟩
    unfold p3zIns
    by_cases heq : (a == a' && b == b' && d == d') = true
    · simp only [heq, ↓reduceIte]
      have ha : a = a' := by
        have := Bool.and_eq_true_iff.1 heq
        exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 this.1).1
      have hb : b = b' := by
        have := Bool.and_eq_true_iff.1 heq
        exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 this.1).2
      have hd : d = d' := beq_iff_eq.1 (Bool.and_eq_true_iff.1 heq).2
      subst ha; subst hb; subst hd
      by_cases hs : c + c' = 0
      · have hbeq : (c + c' == 0) = true := beq_iff_eq.2 hs
        simp only [hbeq, ↓reduceIte, evalP3]
        have hcast : ((c : R) + (c' : R)) = 0 := by rw [← Int.cast_add, hs, Int.cast_zero]
        calc evalP3 e2 e4 e6 rest = evalP3 e2 e4 e6 rest := rfl
          _ = ((c : R) + (c' : R)) * (e2 ^ a * e4 ^ b * e6 ^ d) + evalP3 e2 e4 e6 rest := by rw [hcast, zero_mul, zero_add]
          _ = (c : R) * (e2 ^ a * e4 ^ b * e6 ^ d) + ((c' : R) * (e2 ^ a * e4 ^ b * e6 ^ d) + evalP3 e2 e4 e6 rest) := by ring
      · have hbeq : (c + c' == 0) = false := beq_false_of_ne hs
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalP3, Int.cast_add]
        ring
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hlt hc0
      · have hc : c = 0 := beq_iff_eq.1 hc0
        subst hc; simp [evalP3]
      · simp only [evalP3]
      · simp only [evalP3, ih]; ring
private lemma evalP3_foldl_ins {R : Type*} [CommRing R] (e2 e4 e6 : R) (p q : P3Z) :
    evalP3 e2 e4 e6 (p.foldl (fun acc x => p3zIns x.1 x.2.1 x.2.2.1 x.2.2.2 acc) q) =
      evalP3 e2 e4 e6 p + evalP3 e2 e4 e6 q := by
  induction p generalizing q with
  | nil => simp [evalP3]
  | cons x rest ih =>
    rcases x with ⟨a, b, d, c⟩
    simp only [List.foldl_cons, ih, evalP3_ins, evalP3]
    ring
lemma evalP3_add {R : Type*} [CommRing R] (e2 e4 e6 : R) (p q : P3Z) :
    evalP3 e2 e4 e6 (p3zAdd p q) = evalP3 e2 e4 e6 p + evalP3 e2 e4 e6 q :=
  evalP3_foldl_ins e2 e4 e6 p q
lemma evalP3_scale {R : Type*} [CommRing R] (e2 e4 e6 : R) (c : ℤ) (p : P3Z) :
    evalP3 e2 e4 e6 (p3zScale c p) = (c : R) * evalP3 e2 e4 e6 p := by
  unfold p3zScale
  by_cases hc : c = 0
  · subst hc; simp [evalP3]
  · have hbeq : (c == 0) = false := beq_false_of_ne hc
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    suffices ∀ q, evalP3 e2 e4 e6 (p.foldl (fun acc x => p3zIns x.1 x.2.1 x.2.2.1 (c * x.2.2.2) acc) q) =
        (c : R) * evalP3 e2 e4 e6 p + evalP3 e2 e4 e6 q by
      simpa [evalP3] using this []
    induction p with
    | nil => intro q; simp [evalP3]
    | cons x rest ih =>
      intro q; rcases x with ⟨a, b, d, k⟩
      simp only [List.foldl_cons, ih, evalP3_ins, evalP3, Int.cast_mul]
      ring
lemma evalP3_mul {R : Type*} [CommRing R] (e2 e4 e6 : R) (p q : P3Z) :
    evalP3 e2 e4 e6 (p3zMul p q) = evalP3 e2 e4 e6 p * evalP3 e2 e4 e6 q := by
  unfold p3zMul
  have hinner : ∀ (a1 b1 d1 : ℕ) (c1 : ℤ) (acc : P3Z),
      evalP3 e2 e4 e6 (q.foldl (fun acc2 y =>
        p3zIns (a1 + y.1) (b1 + y.2.1) (d1 + y.2.2.1) (c1 * y.2.2.2) acc2) acc) =
      (c1 : R) * (e2 ^ a1 * e4 ^ b1 * e6 ^ d1) * evalP3 e2 e4 e6 q + evalP3 e2 e4 e6 acc := by
    intro a1 b1 d1 c1
    induction q with
    | nil => intro acc; simp [evalP3]
    | cons y rest ih =>
      intro acc; rcases y with ⟨a2, b2, d2, c2⟩
      simp only [List.foldl_cons, ih, evalP3_ins, evalP3, pow_add, Int.cast_mul]
      ring
  suffices ∀ acc, evalP3 e2 e4 e6 (p.foldl (fun acc x =>
      q.foldl (fun acc2 y =>
        p3zIns (x.1 + y.1) (x.2.1 + y.2.1) (x.2.2.1 + y.2.2.1) (x.2.2.2 * y.2.2.2) acc2) acc) acc) =
      evalP3 e2 e4 e6 p * evalP3 e2 e4 e6 q + evalP3 e2 e4 e6 acc by
    simpa [evalP3] using this []
  induction p with
  | nil => intro acc; simp [evalP3]
  | cons x rest ih =>
    intro acc; rcases x with ⟨a1, b1, d1, c1⟩
    simp only [List.foldl_cons, ih, hinner, evalP3]
    ring

def sigP3Z : ℕ → P3Z
  | 1 => [(0, 0, 0, 1), (1, 0, 0, -1)]
  | 3 => [(0, 0, 0, -1), (0, 1, 0, 1)]
  | 5 => [(0, 0, 0, 1), (0, 0, 1, -1)]
  | 7 => [(0, 0, 0, -1), (0, 2, 0, 1)]
  | 9 => [(0, 0, 0, 1), (0, 1, 1, -1)]
  | 11 => [(0, 0, 0, -691), (0, 0, 2, 250), (0, 3, 0, 441)]
  | 13 => [(0, 0, 0, 1), (0, 2, 1, -1)]
  | _ => []

private lemma sigmaPS_1_eq : (24 : ℚ) • sigmaPS 1 = evalP3 E2 E4 E6 (sigP3Z 1) := by
  simp only [sigP3Z, evalP3, E2, pow_zero, pow_one, mul_one, Int.cast_one, Int.cast_neg,
    add_zero]; ring
private lemma sigmaPS_3_eq : (240 : ℚ) • sigmaPS 3 = evalP3 E2 E4 E6 (sigP3Z 3) := by
  simp only [sigP3Z, evalP3, E4, pow_zero, pow_one, mul_one, one_mul, Int.cast_one, Int.cast_neg,
    add_zero]; abel
private lemma sigmaPS_5_eq : (504 : ℚ) • sigmaPS 5 = evalP3 E2 E4 E6 (sigP3Z 5) := by
  simp only [sigP3Z, evalP3, E6, pow_zero, pow_one, mul_one, Int.cast_one, Int.cast_neg,
    add_zero]; ring
private lemma smul_cancel_q {c : ℚ} (hc : c ≠ 0) {f g : PowerSeries ℚ} (h : c • f = c • g) : f = g := by
  have h2 := congrArg (c⁻¹ • ·) h
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_smul] at h2
private lemma smul_eq_intCast_mul (q : ℚ) (z : ℤ) (hq : q = (z : ℚ)) (f : PowerSeries ℚ) :
    q • f = (z : PowerSeries ℚ) * f := by
  rw [hq, ← C_mul_eq_smul, map_intCast]

def mP3Z_0 : P3Z := [(0, 0, 0, 1)]
def mP3Z_1 : P3Z := [(0, 0, 0, 1), (1, 0, 0, -1)]
def mP3Z_2 : P3Z := [(0, 0, 0, 3), (0, 1, 0, 2), (1, 0, 0, -10), (2, 0, 0, 5)]
def mP3Z_3 : P3Z := [(0, 0, 0, 9), (0, 0, 1, -16), (0, 1, 0, 42), (1, 0, 0, -63), (1, 1, 0, -42), (2, 0, 0, 105), (3, 0, 0, -35)]
def mP3Z_4 : P3Z := [(0, 0, 0, 15), (0, 0, 1, -320), (0, 1, 0, 252), (0, 2, 0, 228), (1, 0, 0, -180), (1, 0, 1, 320), (1, 1, 0, -840), (2, 0, 0, 630), (2, 1, 0, 420), (3, 0, 0, -700), (4, 0, 0, 175)]
def mP3Z_5 : P3Z := [(0, 0, 0, 9), (0, 0, 1, -1056), (0, 1, 0, 396), (0, 1, 1, -1472), (0, 2, 0, 2508), (1, 0, 0, -165), (1, 0, 1, 3520), (1, 1, 0, -2772), (1, 2, 0, -2508), (2, 0, 0, 990), (2, 0, 1, -1760), (2, 1, 0, 4620), (3, 0, 0, -2310), (3, 1, 0, -1540), (4, 0, 0, 1925), (5, 0, 0, -385)]
def mP3Z_6 : P3Z := [(0, 0, 0, 945), (0, 0, 1, -411840), (0, 0, 2, 750080), (0, 1, 0, 90090), (0, 1, 1, -4018560), (0, 2, 0, 2054052), (0, 3, 0, 1710408), (1, 0, 0, -24570), (1, 0, 1, 2882880), (1, 1, 0, -1081080), (1, 1, 1, 4018560), (1, 2, 0, -6846840), (2, 0, 0, 225225), (2, 0, 1, -4804800), (2, 1, 0, 3783780), (2, 2, 0, 3423420), (3, 0, 0, -900900), (3, 0, 1, 1601600), (3, 1, 0, -4204200), (4, 0, 0, 1576575), (4, 1, 0, 1051050), (5, 0, 0, -1051050), (6, 0, 0, 175175)]
def mP3Z_7 : P3Z := [(0, 0, 0, 27), (0, 0, 1, -34320), (0, 0, 2, 750080), (0, 1, 0, 4914), (0, 1, 1, -1205568), (0, 2, 0, 293436), (0, 2, 1, -1493952), (0, 3, 0, 1710408), (1, 0, 0, -945), (1, 0, 1, 411840), (1, 0, 2, -750080), (1, 1, 0, -90090), (1, 1, 1, 4018560), (1, 2, 0, -2054052), (1, 3, 0, -1710408), (2, 0, 0, 12285), (2, 0, 1, -1441440), (2, 1, 0, 540540), (2, 1, 1, -2009280), (2, 2, 0, 3423420), (3, 0, 0, -75075), (3, 0, 1, 1601600), (3, 1, 0, -1261260), (3, 2, 0, -1141140), (4, 0, 0, 225225), (4, 0, 1, -400400), (4, 1, 0, 1051050), (5, 0, 0, -315315), (5, 1, 0, -210210), (6, 0, 0, 175175), (7, 0, 0, -25025)]
def c3P3Z_2 : P3Z := [(0, 0, 0, 13), (0, 1, 0, 2), (1, 0, 0, -30), (2, 0, 0, 15)]
def c3P3Z_3 : P3Z := [(0, 0, 0, 205), (0, 0, 1, -16), (0, 1, 0, 126), (1, 0, 0, -819), (1, 1, 0, -126), (2, 0, 0, 945), (3, 0, 0, -315)]
def c3P3Z_4 : P3Z := [(0, 0, 0, 671), (0, 0, 1, -320), (0, 1, 0, 1092), (0, 2, 0, 132), (1, 0, 0, -4100), (1, 0, 1, 320), (1, 1, 0, -2520), (2, 0, 0, 8190), (2, 1, 0, 1260), (3, 0, 0, -6300), (4, 0, 0, 1575)]
def c3P3Z_5 : P3Z := [(0, 0, 0, 2555), (0, 0, 1, -4576), (0, 1, 0, 9020), (0, 1, 1, -960), (0, 2, 0, 4356), (1, 0, 0, -22143), (1, 0, 1, 10560), (1, 1, 0, -36036), (1, 2, 0, -4356), (2, 0, 0, 67650), (2, 0, 1, -5280), (2, 1, 0, 41580), (3, 0, 0, -90090), (3, 1, 0, -13860), (4, 0, 0, 51975), (5, 0, 0, -10395)]
def c3P3Z_6 : P3Z := [(0, 0, 0, 1793613), (0, 0, 1, -9380800), (0, 0, 2, 494080), (0, 1, 0, 12090078), (0, 1, 1, -7862400), (0, 2, 0, 15459444), (0, 3, 0, 1595160), (1, 0, 0, -20925450), (1, 0, 1, 37477440), (1, 1, 0, -73873800), (1, 1, 1, 7862400), (1, 2, 0, -35675640), (2, 0, 0, 90675585), (2, 0, 1, -43243200), (2, 1, 0, 147567420), (2, 2, 0, 17837820), (3, 0, 0, -184684500), (3, 0, 1, 14414400), (3, 1, 0, -113513400), (4, 0, 0, 184459275), (4, 1, 0, 28378350), (5, 0, 0, -85135050), (6, 0, 0, 14189175)]
def c3P3Z_7 : P3Z := [(0, 0, 0, 118695), (0, 0, 1, -1535248), (0, 0, 2, 494080), (0, 1, 0, 1395030), (0, 1, 1, -3407040), (0, 2, 0, 3869580), (0, 2, 1, -503232), (0, 3, 0, 1595160), (1, 0, 0, -1793613), (1, 0, 1, 9380800), (1, 0, 2, -494080), (1, 1, 0, -12090078), (1, 1, 1, 7862400), (1, 2, 0, -15459444), (1, 3, 0, -1595160), (2, 0, 0, 10462725), (2, 0, 1, -18738720), (2, 1, 0, 36936900), (2, 1, 1, -3931200), (2, 2, 0, 17837820), (3, 0, 0, -30225195), (3, 0, 1, 14414400), (3, 1, 0, -49189140), (3, 2, 0, -5945940), (4, 0, 0, 46171125), (4, 0, 1, -3603600), (4, 1, 0, 28378350), (5, 0, 0, -36891855), (5, 1, 0, -5675670), (6, 0, 0, 14189175), (7, 0, 0, -2027025)]
def nP3Z_0 : P3Z := [(0, 0, 0, 1)]
def nP3Z_1 : P3Z := []
def nP3Z_2 : P3Z := [(0, 0, 0, -7), (0, 1, 0, 2), (1, 0, 0, -10), (2, 0, 0, 15)]
def nP3Z_3 : P3Z := [(0, 0, 0, -9), (0, 0, 1, 16), (0, 1, 0, -14), (1, 0, 0, -35), (1, 1, 0, 42), (2, 0, 0, 63), (3, 0, 0, -63)]
def nP3Z_4 : P3Z := [(0, 0, 0, -55), (0, 0, 1, -320), (0, 1, 0, -756), (0, 2, 0, 1596), (1, 0, 0, -420), (1, 0, 1, 960), (1, 1, 0, 2760), (2, 0, 0, 1050), (2, 1, 0, -4140), (3, 0, 0, -2700), (4, 0, 0, 2025)]
def nP3Z_5 : P3Z := [(0, 0, 0, -13), (0, 0, 1, -2112), (0, 1, 0, -660), (0, 1, 1, 6272), (0, 2, 0, 2244), (1, 0, 0, -165), (1, 0, 1, 7040), (1, 1, 0, 4356), (1, 2, 0, -6732), (2, 0, 0, 594), (2, 0, 1, -10560), (2, 1, 0, -13860), (3, 0, 0, -2574), (3, 1, 0, 13860), (4, 0, 0, 5775), (5, 0, 0, -3465)]
def nP3Z_6 : P3Z := [(0, 0, 0, -2625), (0, 0, 1, -2608320), (0, 0, 2, 9971200), (0, 1, 0, -350350), (0, 1, 1, 17763200), (0, 2, 0, -3015012), (0, 3, 0, 12299112), (1, 0, 0, -50050), (1, 0, 1, 18898880), (1, 1, 0, 3963960), (1, 1, 1, -53289600), (1, 2, 0, -9598680), (2, 0, 0, 255255), (2, 0, 1, -53726400), (2, 1, 0, -21441420), (2, 2, 0, 14398020), (3, 0, 0, -1621620), (3, 0, 1, 53726400), (3, 1, 0, 56183400), (4, 0, 0, 6831825), (4, 1, 0, -42137550), (5, 0, 0, -12899250), (6, 0, 0, 6449625)]
def nP3Z_7 : P3Z := [(0, 0, 0, -51), (0, 0, 1, -194480), (0, 0, 2, 4206080), (0, 1, 0, -14742), (0, 1, 1, 891072), (0, 2, 0, -828828), (0, 2, 1, 8219328), (0, 3, 0, 5553576), (1, 0, 0, -1365), (1, 0, 1, 2608320), (1, 0, 2, -12618240), (1, 1, 0, 261690), (1, 1, 1, -21383040), (1, 2, 0, 3777228), (1, 3, 0, -16660728), (2, 0, 0, 9555), (2, 0, 1, -13409760), (2, 1, 0, -2239380), (2, 1, 1, 32074560), (2, 2, 0, -540540), (3, 0, 0, -83655), (3, 0, 1, 32155200), (3, 1, 0, 10434060), (3, 2, 0, 540540), (4, 0, 0, 546975), (4, 0, 1, -24116400), (4, 1, 0, -22557150), (5, 0, 0, -2035215), (5, 1, 0, 13534290), (6, 0, 0, 3274425), (7, 0, 0, -1403325)]

noncomputable def sigmaPSZ (r : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (sigmaNat r n : ℤ)
noncomputable def E2Z : PowerSeries ℤ := 1 - (24 : ℤ) • sigmaPSZ 1
noncomputable def E4Z : PowerSeries ℤ := 1 + (240 : ℤ) • sigmaPSZ 3
noncomputable def E6Z : PowerSeries ℤ := 1 - (504 : ℤ) • sigmaPSZ 5
noncomputable def E8Z : PowerSeries ℤ := 1 + (480 : ℤ) • sigmaPSZ 7
noncomputable def E10Z : PowerSeries ℤ := 1 - (264 : ℤ) • sigmaPSZ 9
noncomputable def E12Z_691 : PowerSeries ℤ := (691 : ℤ) • (1 : PowerSeries ℤ) + (65520 : ℤ) • sigmaPSZ 11
noncomputable def E14Z : PowerSeries ℤ := 1 - (24 : ℤ) • sigmaPSZ 13
noncomputable def partGFZ : PowerSeries ℤ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)
noncomputable def DeltaPSZ : PowerSeries ℤ := PowerSeries.X * (eulerProd (K := ℤ)) ^ 24
noncomputable def rankMomentZ (a : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ p : Nat.Partition n, (rank p) ^ (2 * a)
noncomputable def crankMomentZ (a : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (-2 : ℤ) * ∑ p : Nat.Partition n, (crank p) ^ (2 * a - 1) * (numOnes p : ℤ)
noncomputable abbrev toQ : PowerSeries ℤ →+* PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ)
noncomputable abbrev redP (p : ℕ) : PowerSeries ℤ →+* PowerSeries (ZMod p) := PowerSeries.map (Int.castRingHom (ZMod p))
lemma toQ_injective : Function.Injective toQ := by
  intro f g h; ext n
  have := congrArg (PowerSeries.coeff n) h
  simpa [toQ, PowerSeries.coeff_map] using this
lemma map_deltaPS {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (deltaPS f) = deltaPS (PowerSeries.map φ f) := by
  ext n; simp [PowerSeries.coeff_map, deltaPS_coeff]
lemma toQ_sigmaPSZ (r : ℕ) : toQ (sigmaPSZ r) = sigmaPS r := by
  ext n; simp [toQ, PowerSeries.coeff_map, sigmaPSZ, sigmaPS_coeff]
lemma toQ_E2Z : toQ E2Z = E2 := by
  simp only [E2Z, E2, map_sub, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 24, Int.cast_ofNat]
lemma toQ_E4Z : toQ E4Z = E4 := by
  simp only [E4Z, E4, map_add, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 240, Int.cast_ofNat]
lemma toQ_E6Z : toQ E6Z = E6 := by
  simp only [E6Z, E6, map_sub, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 504, Int.cast_ofNat]
lemma toQ_E8Z : toQ E8Z = E8 := by
  simp only [E8Z, E8, map_add, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 480, Int.cast_ofNat]
lemma toQ_E10Z : toQ E10Z = E10 := by
  simp only [E10Z, E10, map_sub, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 264, Int.cast_ofNat]
lemma toQ_E12Z_691 : toQ E12Z_691 = (691 : ℚ) • E12 := by
  unfold E12Z_691 E12
  rw [smul_add, smul_smul, show (691 : ℚ) * (65520 / 691 : ℚ) = 65520 by norm_num,
    map_add, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast, map_one,
    toQ_sigmaPSZ, ← C_mul_eq_smul, ← C_mul_eq_smul, C_ofNat 691, C_ofNat 65520]
  simp
lemma toQ_E14Z : toQ E14Z = E14 := by
  simp only [E14Z, E14, map_sub, map_one, zsmul_eq_mul, map_mul, map_intCast, toQ_sigmaPSZ, ← C_mul_eq_smul]
  rw [C_ofNat 24, Int.cast_ofNat]
lemma toQ_partGFZ : toQ partGFZ = partGF := by
  ext n; simp [toQ, PowerSeries.coeff_map, partGFZ, partGF_coeff]
lemma toQ_DeltaPSZ : toQ DeltaPSZ = DeltaPS := by
  simp [DeltaPSZ, DeltaPS, PowerSeries.map_X, map_eulerProd]
lemma toQ_rankMomentZ (a : ℕ) : toQ (rankMomentZ a) = rankMoment a := by
  ext n; simp [toQ, PowerSeries.coeff_map, rankMomentZ, rankMoment]
lemma toQ_crankMomentZ (a : ℕ) (ha : 1 ≤ a) : toQ (crankMomentZ a) = crankMoment a := by
  ext n
  rw [PowerSeries.coeff_map, crankMomentZ, PowerSeries.coeff_mk, ← Mω_odd_moment a n ha]
  simp only [map_mul, map_neg, map_ofNat, map_sum, map_pow, eq_intCast, map_natCast]
lemma toQ_evalP3Z (p : P3Z) : toQ (evalP3 E2Z E4Z E6Z p) = evalP3 E2 E4 E6 p := by
  rw [evalP3_map, toQ_E2Z, toQ_E4Z, toQ_E6Z]
lemma eulerProdZ_mul_partGFZ : eulerProd (K := ℤ) * partGFZ = 1 :=
  toQ_injective (by rw [map_mul, map_eulerProd, toQ_partGFZ, map_one]; exact eulerProd_mul_partGF)

lemma coeff_pow_prime_eq_zero {p : ℕ} [Fact p.Prime] (g : PowerSeries (ZMod p)) {m : ℕ} (hm : ¬ p ∣ m) :
    PowerSeries.coeff m (g ^ p) = 0 := by
  have htrunc : PowerSeries.coeff m (g ^ p) = ((g.trunc (m + 1) : Polynomial (ZMod p)) ^ p).coeff m := by
    have hcoeff : ∀ k ≤ m, PowerSeries.coeff k g = PowerSeries.coeff k (g.trunc (m + 1) : PowerSeries (ZMod p)) := fun k hk => by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos (by omega)]
    have hpow : ∀ r : ℕ, ∀ k ≤ m, PowerSeries.coeff k (g ^ r) =
        PowerSeries.coeff k ((g.trunc (m + 1) : PowerSeries (ZMod p)) ^ r) := fun r => by
      induction r with
      | zero => intro k _; simp
      | succ r ih =>
        intro k hk
        rw [pow_succ, pow_succ, ps_coeff_mul, ps_coeff_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [ih i (by omega), hcoeff (k - i) (by omega)]
    rw [hpow p m le_rfl, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [htrunc]
  generalize g.trunc (m + 1) = P
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_pow_char, Polynomial.coeff_add, ih₁, ih₂, add_zero]
  | monomial n c =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    rw [if_neg (fun h => hm ⟨n, h.symm.trans (mul_comm _ _)⟩)]
lemma coeff_prog_eq_zero_of_mul_pow_prime {p : ℕ} [Fact p.Prime]
    {f g : PowerSeries (ZMod p)} (hg0 : PowerSeries.constantCoeff g = 1)
    {r : ℕ} (hr : r < p) (hfg : ∀ n : ℕ, PowerSeries.coeff (p * n + r) (f * g ^ p) = 0) :
    ∀ n : ℕ, PowerSeries.coeff (p * n + r) f = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 := hfg n
    rw [ps_coeff_mul] at h0
    have hsingle : ∑ i ∈ Finset.range (p * n + r + 1),
        PowerSeries.coeff i f * PowerSeries.coeff (p * n + r - i) (g ^ p) =
        PowerSeries.coeff (p * n + r) f * PowerSeries.coeff 0 (g ^ p) := by
      rw [Finset.sum_eq_single (p * n + r)]
      · simp
      · intro i hi hne
        have hi' := Finset.mem_range.1 hi
        by_cases hdiv : p ∣ (p * n + r - i)
        · rcases hdiv with ⟨k, hk⟩
          have hk_pos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with rfl | hpos
            · omega
            · exact hpos
          have hk_le : k ≤ n := by
            by_contra hgt; push Not at hgt
            have : p * n + r < p * k := by nlinarith
            omega
          have hi_eq : i = p * (n - k) + r := by
            have h1 : p * k ≤ p * n := Nat.mul_le_mul_left p hk_le
            have h2 : p * n + r - p * k = p * (n - k) + r := by rw [Nat.mul_sub]; omega
            have h3 : i = p * n + r - p * k := by omega
            rw [h3, h2]
          have hlt : n - k < n := by omega
          rw [hi_eq, ih (n - k) hlt, zero_mul]
        · rw [coeff_pow_prime_eq_zero g hdiv, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hnot
    rw [hsingle, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hg0, one_pow, mul_one] at h0
    exact h0
lemma coeff_mul_X_pow {R : Type*} [CommRing R] (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff (n + k) (PowerSeries.X ^ k * f) = PowerSeries.coeff n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, PowerSeries.coeff_succ_X_mul, ih]
lemma coeff_deltaPS_sub_eq_zero {p : ℕ} (c : ZMod p) (G : PowerSeries (ZMod p)) {k : ℕ} (hk : (k : ZMod p) = c) :
    PowerSeries.coeff k (deltaPS G - PowerSeries.C c * G) = 0 := by
  rw [map_sub, deltaPS_coeff, PowerSeries.coeff_C_mul, hk, sub_self]
lemma deltaPS_mul_pow_prime {p : ℕ} [Fact p.Prime] (f g : PowerSeries (ZMod p)) :
    deltaPS (f * g ^ p) = deltaPS f * g ^ p := by
  rw [deltaPS_mul, deltaPS_pow, CharP.cast_eq_zero, map_zero, zero_mul, mul_zero, add_zero]
lemma deltaPS_iter_coeff {R : Type*} [CommRing R] (r n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (deltaPS^[r] f) = (n : R) ^ r * PowerSeries.coeff n f := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', deltaPS_coeff, ih, pow_succ']; ring
private lemma intModEq_of_zmod {p : ℕ} {a : ℤ} (h : (a : ZMod p) = 0) : a ≡ 0 [ZMOD (p : ℤ)] :=
  (ZMod.intCast_eq_intCast_iff a 0 p).1 (by simpa using h)
private lemma zmod_prog_cast (p m r : ℕ) : ((p * m + r : ℕ) : ZMod p) = (r : ZMod p) := by
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
private lemma constantCoeff_redP_eulerProd_pow (p : ℕ) :
    PowerSeries.constantCoeff (redP p (eulerProd (K := ℤ)) ^ p) = 1 := by
  rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, redP, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, eulerProd_constantCoeff, map_one, one_pow]
lemma sigmaPSZ_fermat_mod {p : ℕ} [Fact p.Prime] :
    redP p (sigmaPSZ p) = redP p (sigmaPSZ 1) := by
  ext n; simp only [redP, PowerSeries.coeff_map, sigmaPSZ, PowerSeries.coeff_mk]
  split_ifs with h0
  · simp
  · simp only [sigmaNat, eq_intCast]; push_cast
    refine Finset.sum_congr rfl fun d _ => (ZMod.pow_card (d : ZMod p)).trans (pow_one _).symm
lemma Mω_odd_moment_mod {p : ℕ} [Fact p.Prime] (a n : ℕ) (ha : 1 ≤ a) (hp : Odd p) :
    ((PowerSeries.coeff n (redP p (crankMomentZ a))) : ZMod p) =
      (-2 : ZMod p) * ∑ m ∈ Finset.Icc 1 ((p - 1) / 2),
        ((m : ZMod p) ^ (2 * a - 1)) * ((Mω m p n - Mω (p - m) p n : ℤ) : ZMod p) := by
  rcases hp with ⟨h, rfl⟩
  have hpos : 0 < 2 * h + 1 := by omega
  have hhalf : (2 * h + 1 - 1) / 2 = h := by omega
  classical
  rw [hhalf, redP, PowerSeries.coeff_map, crankMomentZ, PowerSeries.coeff_mk]
  simp only [map_mul, map_neg, map_ofNat, map_sum, map_pow, eq_intCast, Int.cast_natCast]
  congr 1
  have hsplit : ∑ q : Nat.Partition n, ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) =
      ∑ r ∈ Finset.range (2 * h + 1),
        ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (crank q % (2 * h + 1 : ℤ)).toNat = r),
          ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun q _ => Finset.mem_range.2 ?_) _
    have hnn : 0 ≤ crank q % (2 * h + 1 : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : crank q % (2 * h + 1 : ℤ) < (2 * h + 1 : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have hfib : ∀ r < 2 * h + 1,
      (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (crank q % (2 * h + 1 : ℤ)).toNat = r) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun q => crank q ≡ (r : ℤ) [ZMOD (2 * h + 1 : ℕ)]) := by
    intro r hr; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Int.ModEq]
    have hnn : 0 ≤ crank q % (2 * h + 1 : ℤ) := Int.emod_nonneg _ (by omega)
    have hr' : (r : ℤ) % ((2 * h + 1 : ℕ) : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hr']; push_cast; constructor <;> intro h1
    · omega
    · rw [h1]; exact Int.toNat_natCast r
  rw [hsplit, Finset.sum_range_succ']
  have h0 : ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => (crank q % (2 * h + 1 : ℤ)).toNat = 0),
      ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) = 0 := by
    rw [hfib 0 hpos]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hc0 : (crank q : ZMod (2 * h + 1)) = 0 := by
      have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (Finset.mem_filter.1 hq).2
      simpa using this
    rw [hc0, zero_pow (by omega), zero_mul]
  rw [h0, add_zero]
  have hsplit2 : Finset.range (2 * h) = Finset.range h ∪ (Finset.range h).image (fun j => 2 * h - 1 - j) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hx; by_cases hlt : x < h
      · exact Or.inl hlt
      · exact Or.inr ⟨2 * h - 1 - x, by omega, by omega⟩
    · rintro (hx | ⟨j, hj, rfl⟩) <;> omega
  rw [hsplit2, Finset.sum_union]
  · rw [Finset.sum_image (by intro x hx y hy heq; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp only at heq; omega),
      ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro _ _ _ _ heq; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro j hj; simp only [Finset.mem_range] at hj
      rw [hfib (j + 1) (by omega), hfib (2 * h - 1 - j + 1) (by omega),
        show 2 * h - 1 - j + 1 = 2 * h + 1 - (j + 1) by omega]
      have hsum1 : ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => crank q ≡ ((j + 1 : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
          ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) =
          ((j + 1 : ℕ) : ZMod (2 * h + 1)) ^ (2 * a - 1) * ((Mω (j + 1) (2 * h + 1) n : ℤ) : ZMod (2 * h + 1)) := by
        unfold Mω; rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (Finset.mem_filter.1 hq).2
        simp only [Int.cast_natCast] at this ⊢; rw [this]
      have hsum2 : ∑ q ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun q => crank q ≡ ((2 * h + 1 - (j + 1) : ℕ) : ℤ) [ZMOD (2 * h + 1 : ℕ)]),
          ((crank q : ZMod (2 * h + 1)) ^ (2 * a - 1) * (numOnes q : ZMod (2 * h + 1))) =
          -(((j + 1 : ℕ) : ZMod (2 * h + 1)) ^ (2 * a - 1) * ((Mω (2 * h + 1 - (j + 1)) (2 * h + 1) n : ℤ) : ZMod (2 * h + 1))) := by
        unfold Mω; rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hcq : (crank q : ZMod (2 * h + 1)) = -(((j + 1 : ℕ) : ZMod (2 * h + 1))) := by
          have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (Finset.mem_filter.1 hq).2
          rw [this, Int.cast_natCast, Nat.cast_sub (by omega : j + 1 ≤ 2 * h + 1), CharP.cast_eq_zero, zero_sub]
        rw [hcq, Odd.neg_pow ⟨a - 1, by omega⟩]; simp only [Int.cast_natCast]; ring
      rw [hsum1, hsum2, Int.cast_sub]; ring
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.1 hx2 with ⟨j, hj, rfl⟩
    simp only [Finset.mem_range] at hx1 hj; omega
noncomputable def evalL {p : ℕ} (x : PowerSeries (ZMod p)) : List (ZMod p) → PowerSeries (ZMod p)
  | [] => 0
  | c :: rest => PowerSeries.C c + x * evalL x rest
def lNorm {p : ℕ} : List (ZMod p) → List (ZMod p)
  | [] => []
  | c :: rest =>
    let r := lNorm rest
    if r.isEmpty && c == 0 then [] else c :: r
def lAddRaw {p : ℕ} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: lAddRaw as bs
def lAdd {p : ℕ} (a b : List (ZMod p)) : List (ZMod p) := lNorm (lAddRaw a b)
def lScale {p : ℕ} (c : ZMod p) (a : List (ZMod p)) : List (ZMod p) :=
  if c == 0 then [] else lNorm (a.map (c * ·))
def lMul {p : ℕ} : List (ZMod p) → List (ZMod p) → List (ZMod p)
  | [], _ => []
  | a :: as, b => lAdd (lScale a b) (0 :: lMul as b)
def lPow {p : ℕ} (a : List (ZMod p)) : ℕ → List (ZMod p)
  | 0 => [1]
  | k + 1 => lMul a (lPow a k)
def lDerivPoly {p : ℕ} (k : ℕ) : List (ZMod p) → List (ZMod p)
  | [] => []
  | c :: rest => lNorm (((k : ZMod p) * c) :: lDerivPoly (k + 1) rest)
def lDeriv {p : ℕ} (a : List (ZMod p)) : List (ZMod p) :=
  match a with
  | [] => []
  | _ :: rest => lDerivPoly 1 rest
def lDelta {p : ℕ} (dX a : List (ZMod p)) : List (ZMod p) := lMul (lDeriv a) dX
lemma evalL_norm {p : ℕ} (x : PowerSeries (ZMod p)) (a : List (ZMod p)) :
    evalL x (lNorm a) = evalL x a := by
  induction a with
  | nil => rfl
  | cons c rest ih =>
    unfold lNorm
    by_cases h : (lNorm rest).isEmpty && (c == 0)
    · simp only [h, ↓reduceIte, evalL]
      have hr : lNorm rest = [] := List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 h).1
      have hc : c = 0 := beq_iff_eq.1 (Bool.and_eq_true_iff.1 h).2
      rw [← ih, hr, hc]; simp [evalL]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, evalL, ih]
lemma evalL_add {p : ℕ} (x : PowerSeries (ZMod p)) (a b : List (ZMod p)) :
    evalL x (lAdd a b) = evalL x a + evalL x b := by
  unfold lAdd; rw [evalL_norm]
  induction a generalizing b with
  | nil => simp [lAddRaw, evalL]
  | cons c as ih =>
    cases b with
    | nil => simp [lAddRaw, evalL]
    | cons d bs =>
      simp only [lAddRaw, evalL, ih, map_add]; ring
lemma evalL_scale {p : ℕ} (x : PowerSeries (ZMod p)) (c : ZMod p) (a : List (ZMod p)) :
    evalL x (lScale c a) = PowerSeries.C c * evalL x a := by
  unfold lScale
  by_cases hc : c = 0
  · subst hc; simp [evalL]
  · have hbeq : (c == 0) = false := beq_false_of_ne hc
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, evalL_norm]
    induction a with
    | nil => simp [evalL]
    | cons d rest ih => simp only [List.map_cons, evalL, ih, map_mul]; ring
lemma evalL_mul {p : ℕ} (x : PowerSeries (ZMod p)) (a b : List (ZMod p)) :
    evalL x (lMul a b) = evalL x a * evalL x b := by
  induction a with
  | nil => simp [lMul, evalL]
  | cons c as ih =>
    simp only [lMul, evalL_add, evalL_scale, evalL, ih, map_zero, zero_add]; ring
lemma evalL_pow {p : ℕ} (x : PowerSeries (ZMod p)) (a : List (ZMod p)) (k : ℕ) :
    evalL x (lPow a k) = evalL x a ^ k := by
  induction k with
  | zero => simp [lPow, evalL]
  | succ k ih => simp [lPow, evalL_mul, ih, pow_succ']
private lemma evalL_derivPoly {p : ℕ} (x : PowerSeries (ZMod p)) (a : List (ZMod p)) :
    ∀ k : ℕ, 1 ≤ k → deltaPS (x ^ k * evalL x a) =
      x ^ (k - 1) * evalL x (lDerivPoly k a) * deltaPS x := by
  induction a with
  | nil => intro k _; simp [lDerivPoly, evalL, deltaPS_zero]
  | cons c rest ih =>
    intro k hk
    have hstep := ih (k + 1) (by omega)
    have h1 : deltaPS (x ^ k * PowerSeries.C c) = PowerSeries.C ((k : ZMod p) * c) * x ^ (k - 1) * deltaPS x := by
      rw [deltaPS_mul, deltaPS_C, mul_zero, add_zero, deltaPS_pow, map_mul]; ring
    have h2 : x ^ k * (x * evalL x rest) = x ^ (k + 1) * evalL x rest := by rw [pow_succ]; ring
    simp only [lDerivPoly, evalL_norm, evalL, mul_add, deltaPS_add]
    rw [h1, h2, hstep]
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, pow_succ]; ring
lemma evalL_delta {p : ℕ} {x : PowerSeries (ZMod p)} {dX : List (ZMod p)} (hdX : deltaPS x = evalL x dX)
    (a : List (ZMod p)) : deltaPS (evalL x a) = evalL x (lDelta dX a) := by
  unfold lDelta; rw [evalL_mul, ← hdX]
  cases a with
  | nil => simp [lDeriv, evalL, deltaPS_zero]
  | cons c rest =>
    simp only [lDeriv, evalL, deltaPS_add, deltaPS_C, zero_add]
    have h := evalL_derivPoly x rest 1 le_rfl
    simpa using h

private instance : Fact (Nat.Prime 13) := ⟨by decide⟩
abbrev R13 := List (ZMod 13) × List (ZMod 13) × List (ZMod 13) × List (ZMod 13) × List (ZMod 13) × List (ZMod 13)
def r13Zero : R13 := ([], [], [], [], [], [])
def r13Add (A B : R13) : R13 :=
  (lAdd A.1 B.1, lAdd A.2.1 B.2.1, lAdd A.2.2.1 B.2.2.1,
   lAdd A.2.2.2.1 B.2.2.2.1, lAdd A.2.2.2.2.1 B.2.2.2.2.1, lAdd A.2.2.2.2.2 B.2.2.2.2.2)
def r13Scale (c : ZMod 13) (A : R13) : R13 :=
  (lScale c A.1, lScale c A.2.1, lScale c A.2.2.1,
   lScale c A.2.2.2.1, lScale c A.2.2.2.2.1, lScale c A.2.2.2.2.2)
def r13Put (i j : ℕ) (P : List (ZMod 13)) : R13 :=
  match i, j with
  | 0, 0 => (lNorm P, [], [], [], [], [])
  | 1, 0 => ([], lNorm P, [], [], [], [])
  | 2, 0 => ([], [], lNorm P, [], [], [])
  | 0, 1 => ([], [], [], lNorm P, [], [])
  | 1, 1 => ([], [], [], [], lNorm P, [])
  | _, _ => ([], [], [], [], [], lNorm P)
def r13Basis (i j : ℕ) (P : List (ZMod 13)) : R13 :=
  let Q := lMul P (lMul (lPow [1, 5] (i / 3)) (lPow [1, 6] (j / 2)))
  r13Put (i % 3) (j % 2) Q
noncomputable def r13Eval (e4 e6 d : PowerSeries (ZMod 13)) (A : R13) : PowerSeries (ZMod 13) :=
  evalL d A.1 + e4 * evalL d A.2.1 + e4 ^ 2 * evalL d A.2.2.1 +
  e6 * evalL d A.2.2.2.1 + e4 * e6 * evalL d A.2.2.2.2.1 + e4 ^ 2 * e6 * evalL d A.2.2.2.2.2
def r13Delta (A : R13) : R13 :=
  let step := fun (i j : ℕ) (P : List (ZMod 13)) =>
    let t1 := if i > 0 then r13Basis (i - 1) (j + 1) (lMul [0, (6 * i : ZMod 13)] P) else r13Zero
    let t2 := if j > 0 then r13Basis (i + 2) (j - 1) (lMul [0, (3 * j : ZMod 13)] P) else r13Zero
    let t3 := r13Basis (i + 2) (j + 1) (lMul [0, 1] (lDeriv P))
    r13Add t1 (r13Add t2 t3)
  r13Add (step 0 0 A.1) (r13Add (step 1 0 A.2.1) (r13Add (step 2 0 A.2.2.1)
    (r13Add (step 0 1 A.2.2.2.1) (r13Add (step 1 1 A.2.2.2.2.1) (step 2 1 A.2.2.2.2.2)))))
def r13MulD7 (A : R13) : R13 :=
  let d7 : List (ZMod 13) := [0, 0, 0, 0, 0, 0, 0, 1]
  (lMul d7 A.1, lMul d7 A.2.1, lMul d7 A.2.2.1,
   lMul d7 A.2.2.2.1, lMul d7 A.2.2.2.2.1, lMul d7 A.2.2.2.2.2)
def p3zMod13 (p : P3Z) : R13 :=
  p.foldl (fun acc x => r13Add acc (r13Basis (2 * x.1 + x.2.1) (x.1 + x.2.2.1) [(x.2.2.2 : ZMod 13)])) r13Zero
lemma r13Eval_zero (e4 e6 d : PowerSeries (ZMod 13)) : r13Eval e4 e6 d r13Zero = 0 := by
  simp [r13Eval, r13Zero, evalL]
lemma r13Eval_add (e4 e6 d : PowerSeries (ZMod 13)) (A B : R13) :
    r13Eval e4 e6 d (r13Add A B) = r13Eval e4 e6 d A + r13Eval e4 e6 d B := by
  simp only [r13Eval, r13Add, evalL_add]; ring
lemma r13Eval_scale (e4 e6 d : PowerSeries (ZMod 13)) (c : ZMod 13) (A : R13) :
    r13Eval e4 e6 d (r13Scale c A) = PowerSeries.C c * r13Eval e4 e6 d A := by
  simp only [r13Eval, r13Scale, evalL_scale]; ring
lemma r13Eval_mulD7 (e4 e6 d : PowerSeries (ZMod 13)) (A : R13) :
    r13Eval e4 e6 d (r13MulD7 A) = d ^ 7 * r13Eval e4 e6 d A := by
  simp only [r13Eval, r13MulD7, evalL_mul, evalL, map_zero, map_one, zero_add]; ring
lemma r13Eval_basis {e4 e6 d : PowerSeries (ZMod 13)}
    (he43 : e4 ^ 3 = evalL d [1, 5]) (he62 : e6 ^ 2 = evalL d [1, 6])
    (i j : ℕ) (P : List (ZMod 13)) :
    r13Eval e4 e6 d (r13Basis i j P) = e4 ^ i * e6 ^ j * evalL d P := by
  unfold r13Basis
  have hi : e4 ^ i = e4 ^ (i % 3) * evalL d (lPow [1, 5] (i / 3)) := by
    rw [evalL_pow, ← he43, ← pow_mul, ← pow_add, show i % 3 + 3 * (i / 3) = i by omega]
  have hj : e6 ^ j = e6 ^ (j % 2) * evalL d (lPow [1, 6] (j / 2)) := by
    rw [evalL_pow, ← he62, ← pow_mul, ← pow_add, show j % 2 + 2 * (j / 2) = j by omega]
  have hr1 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hr2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rw [hi, hj]
  rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 <;>
    simp only [h1, h2, r13Put, r13Eval, evalL_norm, evalL_mul, evalL, pow_zero, pow_one] <;> ring
lemma evalP3_mod13 {e4 e6 d : PowerSeries (ZMod 13)}
    (he43 : e4 ^ 3 = evalL d [1, 5]) (he62 : e6 ^ 2 = evalL d [1, 6]) (p : P3Z) :
    evalP3 (e4 ^ 2 * e6) e4 e6 p = r13Eval e4 e6 d (p3zMod13 p) := by
  unfold p3zMod13
  suffices ∀ acc, r13Eval e4 e6 d (p.foldl (fun acc x =>
      r13Add acc (r13Basis (2 * x.1 + x.2.1) (x.1 + x.2.2.1) [(x.2.2.2 : ZMod 13)])) acc) =
      r13Eval e4 e6 d acc + evalP3 (e4 ^ 2 * e6) e4 e6 p by
    simpa [r13Eval_zero] using (this r13Zero).symm
  induction p with
  | nil => intro acc; simp [evalP3]
  | cons x rest ih =>
    intro acc; rcases x with ⟨a, b, k, c⟩
    simp only [List.foldl_cons, ih, r13Eval_add, r13Eval_basis he43 he62, evalP3, evalL,
      mul_zero, add_zero, C_intCast, pow_add, pow_mul, mul_pow]
    ring
lemma r13Eval_delta {e4 e6 d : PowerSeries (ZMod 13)}
    (he43 : e4 ^ 3 = evalL d [1, 5]) (he62 : e6 ^ 2 = evalL d [1, 6])
    (hde4 : deltaPS e4 = PowerSeries.C (6 : ZMod 13) * d * e6)
    (hde6 : deltaPS e6 = PowerSeries.C (3 : ZMod 13) * d * e4 ^ 2)
    (hdd : deltaPS d = e4 ^ 2 * e6 * d) (A : R13) :
    deltaPS (r13Eval e4 e6 d A) = r13Eval e4 e6 d (r13Delta A) := by
  have hterm : ∀ (i j : ℕ) (P : List (ZMod 13)),
      deltaPS (e4 ^ i * e6 ^ j * evalL d P) =
      r13Eval e4 e6 d (r13Add
        (if i > 0 then r13Basis (i - 1) (j + 1) (lMul [0, (6 * i : ZMod 13)] P) else r13Zero)
        (r13Add
          (if j > 0 then r13Basis (i + 2) (j - 1) (lMul [0, (3 * j : ZMod 13)] P) else r13Zero)
          (r13Basis (i + 2) (j + 1) (lMul [0, 1] (lDeriv P))))) := by
    intro i j P
    have hdP : deltaPS (evalL d P) = e4 ^ 2 * e6 * d * evalL d (lDeriv P) := by
      cases P with
      | nil => simp [lDeriv, evalL, deltaPS_zero]
      | cons c rest =>
        simp only [lDeriv, evalL, deltaPS_add, deltaPS_C, zero_add]
        have h := evalL_derivPoly d rest 1 le_rfl
        simp only [Nat.sub_self, pow_zero, one_mul, pow_one] at h
        rw [h, hdd]; ring
    have h1 : deltaPS (e4 ^ i) * e6 ^ j * evalL d P =
        r13Eval e4 e6 d (if i > 0 then r13Basis (i - 1) (j + 1) (lMul [0, (6 * i : ZMod 13)] P) else r13Zero) := by
      cases i with
      | zero => simp [deltaPS_one, r13Eval_zero]
      | succ m =>
        rw [deltaPS_pow, Nat.add_sub_cancel, hde4]
        have hc : PowerSeries.C (6 * ((m + 1 : ℕ) : ZMod 13)) = PowerSeries.C (6 : ZMod 13) * PowerSeries.C ((m + 1 : ℕ) : ZMod 13) :=
          map_mul _ _ _
        simp only [Nat.succ_pos, ↓reduceIte, r13Eval_basis he43 he62, evalL_mul, evalL,
          map_zero, mul_zero, zero_add, add_zero, pow_succ, hc]
        ring
    have h2 : e4 ^ i * deltaPS (e6 ^ j) * evalL d P =
        r13Eval e4 e6 d (if j > 0 then r13Basis (i + 2) (j - 1) (lMul [0, (3 * j : ZMod 13)] P) else r13Zero) := by
      cases j with
      | zero => simp [deltaPS_one, r13Eval_zero]
      | succ m =>
        rw [deltaPS_pow, Nat.add_sub_cancel, hde6]
        have hc : PowerSeries.C (3 * ((m + 1 : ℕ) : ZMod 13)) = PowerSeries.C (3 : ZMod 13) * PowerSeries.C ((m + 1 : ℕ) : ZMod 13) :=
          map_mul _ _ _
        simp only [Nat.succ_pos, ↓reduceIte, r13Eval_basis he43 he62, evalL_mul, evalL,
          map_zero, mul_zero, zero_add, add_zero, pow_succ, hc]
        ring
    have h3 : e4 ^ i * e6 ^ j * deltaPS (evalL d P) =
        r13Eval e4 e6 d (r13Basis (i + 2) (j + 1) (lMul [0, 1] (lDeriv P))) := by
      rw [hdP, r13Eval_basis he43 he62, evalL_mul]
      simp only [evalL, map_zero, map_one, mul_zero, zero_add, add_zero, pow_succ]; ring
    rw [r13Eval_add, r13Eval_add, ← h1, ← h2, ← h3, deltaPS_mul, deltaPS_mul]; ring
  rw [r13Delta]
  conv_lhs => rw [r13Eval]
  simp only [deltaPS_add, r13Eval_add]
  have h00 := hterm 0 0 A.1; have h10 := hterm 1 0 A.2.1; have h20 := hterm 2 0 A.2.2.1
  have h01 := hterm 0 1 A.2.2.2.1; have h11 := hterm 1 1 A.2.2.2.2.1; have h21 := hterm 2 1 A.2.2.2.2.2
  simp only [pow_zero, pow_one, one_mul, mul_one] at h00 h10 h20 h01 h11 h21
  rw [h00, h10, h20, h01, h11, h21]; simp only [r13Eval_add]; ring
private def N2_13 : R13 := r13Scale (11 : ZMod 13) (p3zMod13 nP3Z_2)
private def N3_13 : R13 := r13Scale (3 : ZMod 13) (p3zMod13 nP3Z_3)
private def N4_13 : R13 := r13Scale (7 : ZMod 13) (p3zMod13 nP3Z_4)
private def N7_13 : R13 := r13Scale (12 : ZMod 13) (p3zMod13 nP3Z_7)
private def T131 : R13 := r13MulD7 (r13Add N2_13 (r13Add (r13Scale 12 N3_13) (r13Scale 2 N4_13)))
private def T133 : R13 := r13MulD7 (r13Add (r13Scale 3 N2_13) (r13Add N3_13 (r13Add (r13Scale 2 N4_13) (r13Scale 4 N7_13))))
private def G131 : R13 := ([0, 0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 0, 0, 0, 11, 11, 4], [], [0, 0, 0, 0, 0, 0, 0, 11, 3, 11, 11], [], [0, 0, 0, 0, 0, 0, 0, 12])
private def G133 : R13 := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 1, 8, 9, 0, 6], [0, 0, 0, 0, 0, 0, 0, 11, 5, 3], [0, 0, 0, 0, 0, 0, 0, 12, 10, 6, 7, 6], [0, 0, 0, 0, 0, 0, 0, 4, 11, 7, 7], [0, 0, 0, 0, 0, 0, 0, 11, 2, 8, 10, 11, 9], [0, 0, 0, 0, 0, 0, 0, 1])
private lemma mod13_con131_chk : r13Add (r13Delta G131) (r13Scale 5 G131) = T131 := by decide
private lemma mod13_con133_chk : r13Add (r13Delta G133) (r13Scale 3 G133) = T133 := by decide


private def Prem : Prop :=
  deltaPS partGF = sigmaPS 1 * partGF ∧
  (12 : ℚ) • deltaPS E2 = E2 ^ 2 - E4 ∧ (3 : ℚ) • deltaPS E4 = E2 * E4 - E6 ∧ (2 : ℚ) • deltaPS E6 = E2 * E6 - E4 ^ 2 ∧
  1 + (480 : ℚ) • sigmaPS 7 = E4 ^ 2 ∧ 1 - (264 : ℚ) • sigmaPS 9 = E4 * E6 ∧
  (691 : ℚ) • (1 : PowerSeries ℚ) + (65520 : ℚ) • sigmaPS 11 = (441 : ℚ) • E4 ^ 3 + (250 : ℚ) • E6 ^ 2 ∧
  1 - (24 : ℚ) • sigmaPS 13 = E4 ^ 2 * E6 ∧
  partGF ^ 24 * (E4 ^ 3 - E6 ^ 2) = (1728 : ℚ) • PowerSeries.X ∧
  (∀ a, 1 ≤ a → crankMoment a = (2 : ℚ) • ∑ j ∈ Finset.Icc 1 a, ((2 * a - 1).choose (2 * j - 1) : ℚ) • (sigmaPS (2 * j - 1) * crankMoment (a - j))) ∧
  (∀ a, 1 ≤ a → partGF ^ 2 * ((((a - 1) * (2 * a - 1) : ℕ) : ℚ) • rankMoment a +
      ∑ k ∈ Finset.Icc 1 a, ((6 * (2 * a).choose (2 * k) : ℚ)) • deltaPS (rankMoment (a - k)) +
      ∑ k ∈ Finset.Icc 2 a, (((2 * a).choose (2 * k) : ℚ) - ((2 * a).choose (2 * k - 1) : ℚ)) • rankMoment (a - k + 1)) =
    ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (a + 1 - i),
      (((2 * a).factorial : ℚ) / (((2 * i).factorial : ℚ) * ((2 * j).factorial : ℚ) * ((2 * (a - i - j)).factorial : ℚ))) •
        (crankMoment i * crankMoment j * crankMoment (a - i - j)))



private lemma deltaPS_partGF [h : Fact Prem] : deltaPS partGF = sigmaPS 1 * partGF := h.out.1
private lemma ramanujan_E2 [h : Fact Prem] : (12 : ℚ) • deltaPS E2 = E2 ^ 2 - E4 := h.out.2.1
private lemma ramanujan_E4 [h : Fact Prem] : (3 : ℚ) • deltaPS E4 = E2 * E4 - E6 := h.out.2.2.1
private lemma ramanujan_E6 [h : Fact Prem] : (2 : ℚ) • deltaPS E6 = E2 * E6 - E4 ^ 2 := h.out.2.2.2.1

private lemma E8_eq [h : Fact Prem] : E8 = E4 ^ 2 := h.out.2.2.2.2.1
private lemma E10_eq [h : Fact Prem] : E10 = E4 * E6 := h.out.2.2.2.2.2.1
private lemma E12_eq [h : Fact Prem] : (691 : ℚ) • E12 = (441 : ℚ) • E4 ^ 3 + (250 : ℚ) • E6 ^ 2 := by
  have h12 := h.out.2.2.2.2.2.2.1
  unfold E12; rw [smul_add, smul_smul, show (691 : ℚ) * (65520 / 691 : ℚ) = 65520 by norm_num]; exact h12
private lemma E14_eq [h : Fact Prem] : E14 = E4 ^ 2 * E6 := h.out.2.2.2.2.2.2.2.1

private lemma DeltaPS_eq [h : Fact Prem] : (1728 : ℚ) • DeltaPS = E4 ^ 3 - E6 ^ 2 := by
  have hdel : partGF ^ 24 * (E4 ^ 3 - E6 ^ 2) = (1728 : ℚ) • PowerSeries.X := h.out.2.2.2.2.2.2.2.2.1
  have hm := congrArg (eulerProd (K := ℚ) ^ 24 * ·) hdel
  rw [← mul_assoc, ← mul_pow, eulerProd_mul_partGF, one_pow, one_mul, mul_smul_comm] at hm
  rw [DeltaPS, mul_comm, hm]

private lemma deltaPS_DeltaPS [h : Fact Prem] : deltaPS DeltaPS = E2 * DeltaPS := by
  have hdeu : deltaPS (eulerProd (K := ℚ)) = -sigmaPS 1 * eulerProd (K := ℚ) := by
    have hd := congrArg deltaPS eulerProd_mul_partGF
    rw [deltaPS_mul, deltaPS_one, deltaPS_partGF] at hd
    have hm := congrArg (· * eulerProd (K := ℚ)) hd
    rw [zero_mul, add_mul] at hm
    have h1 : deltaPS (eulerProd (K := ℚ)) * partGF * eulerProd (K := ℚ) = deltaPS (eulerProd (K := ℚ)) := by
      calc deltaPS (eulerProd (K := ℚ)) * partGF * eulerProd (K := ℚ)
          = deltaPS (eulerProd (K := ℚ)) * (eulerProd (K := ℚ) * partGF) := by ring
        _ = deltaPS (eulerProd (K := ℚ)) := by rw [eulerProd_mul_partGF, mul_one]
    have h2 : eulerProd (K := ℚ) * (sigmaPS 1 * partGF) * eulerProd (K := ℚ) = sigmaPS 1 * eulerProd (K := ℚ) := by
      calc eulerProd (K := ℚ) * (sigmaPS 1 * partGF) * eulerProd (K := ℚ)
          = sigmaPS 1 * eulerProd (K := ℚ) * (eulerProd (K := ℚ) * partGF) := by ring
        _ = sigmaPS 1 * eulerProd (K := ℚ) := by rw [eulerProd_mul_partGF, mul_one]
    rw [h1, h2] at hm
    have hsub : deltaPS (eulerProd (K := ℚ)) = -(sigmaPS 1 * eulerProd (K := ℚ)) := eq_neg_of_add_eq_zero_left hm
    simpa [neg_mul] using hsub
  rw [DeltaPS, deltaPS_mul, deltaPS_X, deltaPS_pow, hdeu]
  rw [show E2 = 1 - PowerSeries.C (24 : ℚ) * sigmaPS 1 by rw [E2, C_mul_eq_smul]]
  norm_num; ring

private lemma crankMoment_rec [h : Fact Prem] (a : ℕ) (ha : 1 ≤ a) :
    crankMoment a = (2 : ℚ) • ∑ j ∈ Finset.Icc 1 a,
      (((2 * a - 1).choose (2 * j - 1) : ℚ)) • (sigmaPS (2 * j - 1) * crankMoment (a - j)) :=
  h.out.2.2.2.2.2.2.2.2.2.1 a ha

private lemma rankMoment_rec [h : Fact Prem] (a : ℕ) (ha : 1 ≤ a) :
    (((a - 1 : ℕ) * (2 * a - 1) : ℚ)) • rankMoment a =
      C3_moment a -
      ∑ k ∈ Finset.Icc 1 a, ((6 * ((2 * a).choose (2 * k)) : ℚ)) • deltaPS (rankMoment (a - k)) -
      ∑ k ∈ Finset.Icc 2 a, ((((2 * a).choose (2 * k) : ℚ) - ((2 * a).choose (2 * k - 1) : ℚ))) • rankMoment (a - k + 1) := by
  have hn := h.out.2.2.2.2.2.2.2.2.2.2 a ha
  have hm := congrArg (eulerProd (K := ℚ) ^ 2 * ·) hn
  rw [← mul_assoc, ← mul_pow, eulerProd_mul_partGF, one_pow, one_mul] at hm
  change ((((a - 1) * (2 * a - 1) : ℕ) : ℚ)) • rankMoment a +
      ∑ k ∈ Finset.Icc 1 a, ((6 * (2 * a).choose (2 * k) : ℚ)) • deltaPS (rankMoment (a - k)) +
      ∑ k ∈ Finset.Icc 2 a, (((2 * a).choose (2 * k) : ℚ) - ((2 * a).choose (2 * k - 1) : ℚ)) • rankMoment (a - k + 1) =
    C3_moment a at hm
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * a), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hm
  linear_combination hm


section WithPrem
variable [Fact Prem]

lemma deltaPS_E2_24 : (24 : ℚ) • deltaPS E2 = (2 : ℚ) • (E2 ^ 2 - E4) := by
  have h := congrArg ((2 : ℚ) • ·) ramanujan_E2
  rw [smul_smul] at h; norm_num at h; exact h
lemma deltaPS_E4_24 : (24 : ℚ) • deltaPS E4 = (8 : ℚ) • (E2 * E4 - E6) := by
  have h := congrArg ((8 : ℚ) • ·) ramanujan_E4
  rw [smul_smul] at h; norm_num at h; exact h
lemma deltaPS_E6_24 : (24 : ℚ) • deltaPS E6 = (12 : ℚ) • (E2 * E6 - E4 ^ 2) := by
  have h := congrArg ((12 : ℚ) • ·) ramanujan_E6
  rw [smul_smul] at h; norm_num at h; exact h
lemma deltaPS_partGF_24 : (24 : ℚ) • deltaPS partGF = (1 - E2) * partGF := by
  rw [deltaPS_partGF, ← smul_mul_assoc]
  congr 1; unfold E2; rw [sub_sub_cancel]
lemma evalP3_deltaP24 (p : P3Z) :
    (24 : ℚ) • deltaPS (evalP3 E2 E4 E6 p * partGF) = evalP3 E2 E4 E6 (p3zDeltaP24 p) * partGF := by
  unfold p3zDeltaP24
  have hmon : ∀ (a b d : ℕ) (c : ℤ),
      (24 : ℚ) • deltaPS (((c : PowerSeries ℚ) * (E2 ^ a * E4 ^ b * E6 ^ d)) * partGF) =
      ((((c * (2 * (a : ℤ) + 8 * (b : ℤ) + 12 * (d : ℤ) - 1) : ℤ) : PowerSeries ℚ) * (E2 ^ (a + 1) * E4 ^ b * E6 ^ d) +
        (c : PowerSeries ℚ) * (E2 ^ a * E4 ^ b * E6 ^ d)) +
       (if a > 0 then ((-2 * (a : ℤ) * c : ℤ) : PowerSeries ℚ) * (E2 ^ (a - 1) * E4 ^ (b + 1) * E6 ^ d) else 0) +
       (if b > 0 then ((-8 * (b : ℤ) * c : ℤ) : PowerSeries ℚ) * (E2 ^ a * E4 ^ (b - 1) * E6 ^ (d + 1)) else 0) +
       (if d > 0 then ((-12 * (d : ℤ) * c : ℤ) : PowerSeries ℚ) * (E2 ^ a * E4 ^ (b + 2) * E6 ^ (d - 1)) else 0)) * partGF := by
    intro a b d c
    have hc_d : deltaPS (c : PowerSeries ℚ) = 0 := by
      rw [show (c : PowerSeries ℚ) = PowerSeries.C (c : ℚ) by rw [map_intCast], deltaPS_C]
    have hE2p : (24 : ℚ) • deltaPS (E2 ^ a) =
        ((2 * (a : ℤ) : ℤ) : PowerSeries ℚ) * E2 ^ (a + 1) +
        if a > 0 then ((-2 * (a : ℤ) : ℤ) : PowerSeries ℚ) * (E2 ^ (a - 1) * E4) else 0 := by
      cases a with
      | zero => simp [deltaPS_one]
      | succ k =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, deltaPS_pow, ← C_mul_eq_smul,
          Nat.cast_succ, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
        have h24 := deltaPS_E2_24
        rw [← C_mul_eq_smul, ← C_mul_eq_smul] at h24
        calc PowerSeries.C (24 : ℚ) * (PowerSeries.C ((k : ℚ) + 1) * (E2 ^ k * deltaPS E2))
            = PowerSeries.C ((k : ℚ) + 1) * E2 ^ k * (PowerSeries.C (24 : ℚ) * deltaPS E2) := by ring
          _ = PowerSeries.C ((k : ℚ) + 1) * E2 ^ k * (PowerSeries.C (2 : ℚ) * (E2 ^ 2 - E4)) := by rw [h24]
          _ = _ := by
              rw [show PowerSeries.C ((k : ℚ) + 1) = (k : PowerSeries ℚ) + 1 by simp [map_add, map_natCast, map_one],
                C_ofNat 2]; ring
    have hE4p : (24 : ℚ) • deltaPS (E4 ^ b) =
        ((8 * (b : ℤ) : ℤ) : PowerSeries ℚ) * (E2 * E4 ^ b) +
        if b > 0 then ((-8 * (b : ℤ) : ℤ) : PowerSeries ℚ) * (E4 ^ (b - 1) * E6) else 0 := by
      cases b with
      | zero => simp [deltaPS_one]
      | succ k =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, deltaPS_pow, ← C_mul_eq_smul,
          Nat.cast_succ, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
        have h24 := deltaPS_E4_24
        rw [← C_mul_eq_smul, ← C_mul_eq_smul] at h24
        calc PowerSeries.C (24 : ℚ) * (PowerSeries.C ((k : ℚ) + 1) * (E4 ^ k * deltaPS E4))
            = PowerSeries.C ((k : ℚ) + 1) * E4 ^ k * (PowerSeries.C (24 : ℚ) * deltaPS E4) := by ring
          _ = PowerSeries.C ((k : ℚ) + 1) * E4 ^ k * (PowerSeries.C (8 : ℚ) * (E2 * E4 - E6)) := by rw [h24]
          _ = _ := by
              rw [show PowerSeries.C ((k : ℚ) + 1) = (k : PowerSeries ℚ) + 1 by simp [map_add, map_natCast, map_one],
                C_ofNat 8]; ring
    have hE6p : (24 : ℚ) • deltaPS (E6 ^ d) =
        ((12 * (d : ℤ) : ℤ) : PowerSeries ℚ) * (E2 * E6 ^ d) +
        if d > 0 then ((-12 * (d : ℤ) : ℤ) : PowerSeries ℚ) * (E4 ^ 2 * E6 ^ (d - 1)) else 0 := by
      cases d with
      | zero => simp [deltaPS_one]
      | succ k =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, deltaPS_pow, ← C_mul_eq_smul,
          Nat.cast_succ, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
        have h24 := deltaPS_E6_24
        rw [← C_mul_eq_smul, ← C_mul_eq_smul] at h24
        calc PowerSeries.C (24 : ℚ) * (PowerSeries.C ((k : ℚ) + 1) * (E6 ^ k * deltaPS E6))
            = PowerSeries.C ((k : ℚ) + 1) * E6 ^ k * (PowerSeries.C (24 : ℚ) * deltaPS E6) := by ring
          _ = PowerSeries.C ((k : ℚ) + 1) * E6 ^ k * (PowerSeries.C (12 : ℚ) * (E2 * E6 - E4 ^ 2)) := by rw [h24]
          _ = _ := by
              rw [show PowerSeries.C ((k : ℚ) + 1) = (k : PowerSeries ℚ) + 1 by simp [map_add, map_natCast, map_one],
                C_ofNat 12]; ring
    have hfull : (24 : ℚ) • deltaPS (((c : PowerSeries ℚ) * (E2 ^ a * E4 ^ b * E6 ^ d)) * partGF) =
        (c : PowerSeries ℚ) * (((24 : ℚ) • deltaPS (E2 ^ a)) * E4 ^ b * E6 ^ d * partGF +
          E2 ^ a * ((24 : ℚ) • deltaPS (E4 ^ b)) * E6 ^ d * partGF +
          E2 ^ a * E4 ^ b * ((24 : ℚ) • deltaPS (E6 ^ d)) * partGF +
          E2 ^ a * E4 ^ b * E6 ^ d * ((24 : ℚ) • deltaPS partGF)) := by
      simp only [deltaPS_mul, hc_d, zero_mul, zero_add, ← C_mul_eq_smul]; ring
    rw [hfull, hE2p, hE4p, hE6p, deltaPS_partGF_24]
    split_ifs <;> simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat,
      Int.cast_natCast, pow_succ] <;> ring
  suffices ∀ acc, evalP3 E2 E4 E6 (p.foldl (fun acc x =>
      let a := x.1; let b := x.2.1; let d := x.2.2.1; let c := x.2.2.2
      let acc1 := p3zIns (a + 1) b d (c * (2 * (a : ℤ) + 8 * (b : ℤ) + 12 * (d : ℤ) - 1)) acc
      let acc2 := p3zIns a b d c acc1
      let acc3 := if a > 0 then p3zIns (a - 1) (b + 1) d (-2 * (a : ℤ) * c) acc2 else acc2
      let acc4 := if b > 0 then p3zIns a (b - 1) (d + 1) (-8 * (b : ℤ) * c) acc3 else acc3
      if d > 0 then p3zIns a (b + 2) (d - 1) (-12 * (d : ℤ) * c) acc4 else acc4) acc) * partGF =
      (24 : ℚ) • deltaPS (evalP3 E2 E4 E6 p * partGF) + evalP3 E2 E4 E6 acc * partGF by
    simpa [evalP3] using (this []).symm
  induction p with
  | nil => intro acc; simp [evalP3, deltaPS_zero]
  | cons x rest ih =>
    intro acc; rcases x with ⟨a, b, d, c⟩
    simp only [List.foldl_cons, ih, evalP3, add_mul, deltaPS_add, smul_add]
    have hstep : evalP3 E2 E4 E6
        (let acc1 := p3zIns (a + 1) b d (c * (2 * (a : ℤ) + 8 * (b : ℤ) + 12 * (d : ℤ) - 1)) acc
         let acc2 := p3zIns a b d c acc1
         let acc3 := if a > 0 then p3zIns (a - 1) (b + 1) d (-2 * (a : ℤ) * c) acc2 else acc2
         let acc4 := if b > 0 then p3zIns a (b - 1) (d + 1) (-8 * (b : ℤ) * c) acc3 else acc3
         if d > 0 then p3zIns a (b + 2) (d - 1) (-12 * (d : ℤ) * c) acc4 else acc4) * partGF =
        (24 : ℚ) • deltaPS (((c : PowerSeries ℚ) * (E2 ^ a * E4 ^ b * E6 ^ d)) * partGF) + evalP3 E2 E4 E6 acc * partGF := by
      dsimp only; rw [hmon]
      split_ifs <;> simp only [evalP3_ins] <;> ring
    rw [hstep]; ring

private lemma sigmaPS_7_eq : (480 : ℚ) • sigmaPS 7 = evalP3 E2 E4 E6 (sigP3Z 7) := by
  have h := E8_eq; unfold E8 at h
  simp only [sigP3Z, evalP3, pow_zero, mul_one, one_mul, Int.cast_one, Int.cast_neg, add_zero]
  rw [← h]; ring
private lemma sigmaPS_9_eq : (264 : ℚ) • sigmaPS 9 = evalP3 E2 E4 E6 (sigP3Z 9) := by
  have h := E10_eq; unfold E10 at h
  simp only [sigP3Z, evalP3, pow_zero, pow_one, mul_one, one_mul, Int.cast_one, Int.cast_neg, add_zero]
  rw [← h]; ring
private lemma sigmaPS_11_eq : (65520 : ℚ) • sigmaPS 11 = evalP3 E2 E4 E6 (sigP3Z 11) := by
  have h := E12_eq; unfold E12 at h
  rw [smul_add, smul_smul, show (691 : ℚ) * (65520 / 691 : ℚ) = (65520 : ℚ) by norm_num] at h
  simp only [sigP3Z, evalP3, pow_zero, mul_one, one_mul, Int.cast_neg, Int.cast_ofNat, add_zero]
  have h1 : (65520 : ℚ) • sigmaPS 11 = (441 : ℚ) • E4 ^ 3 + (250 : ℚ) • E6 ^ 2 - (691 : ℚ) • (1 : PowerSeries ℚ) := by
    calc (65520 : ℚ) • sigmaPS 11 = ((691 : ℚ) • (1 : PowerSeries ℚ) + (65520 : ℚ) • sigmaPS 11) - (691 : ℚ) • 1 := by ring
      _ = (441 : ℚ) • E4 ^ 3 + (250 : ℚ) • E6 ^ 2 - (691 : ℚ) • 1 := by rw [h]
  rw [h1, ← C_mul_eq_smul, ← C_mul_eq_smul, ← C_mul_eq_smul]
  simp only [C_ofNat 441,
    C_ofNat 250,
    C_ofNat 691]
  ring
private lemma sigmaPS_13_eq : (24 : ℚ) • sigmaPS 13 = evalP3 E2 E4 E6 (sigP3Z 13) := by
  have h := E14_eq; unfold E14 at h
  simp only [sigP3Z, evalP3, pow_zero, pow_one, mul_one, one_mul, Int.cast_one, Int.cast_neg, add_zero]
  rw [← h]; ring

omit [Fact Prem] in
lemma crankMoment_0_p3 : (1 : ℚ) • crankMoment 0 = evalP3 E2 E4 E6 mP3Z_0 * partGF := by
  simp [crankMoment_zero, mP3Z_0, evalP3]
private def mChk_1_L : P3Z := p3zScale (1) mP3Z_1
private def mChk_1_R : P3Z := p3zScale (1) (p3zMul (sigP3Z 1) mP3Z_0)
omit [Fact Prem] in
private lemma mChk_1_eq : mChk_1_L = mChk_1_R := by decide
lemma crankMoment_1_p3 : (12 : ℚ) • crankMoment 1 = evalP3 E2 E4 E6 mP3Z_1 * partGF := by
  apply smul_cancel_q (c := (1 : ℚ)) (by norm_num)
  rw [smul_smul, show (1 : ℚ) * (12 : ℚ) = (12 : ℚ) by norm_num]
  have hrec := congrArg ((12 : ℚ) • ·) (crankMoment_rec 1 (by omega))
  rw [hrec, smul_smul, Finset.smul_sum]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hterms : ∀ (c s1 s2 : ℚ) (f g : PowerSeries ℚ),
      (c * (s1 * s2)) • (f * g) = c • ((s1 • f) * (s2 • g)) := fun c s1 s2 f g => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have ht1 : ((12 : ℚ) * 2) • ((((2 * 1 - 1).choose (2 * 1 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 1 - 1) * crankMoment (1 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (sigP3Z 1) mP3Z_0)) * partGF := by
    have hsc : ((12 : ℚ) * 2) * ((((2 * 1 - 1 : ℕ).choose (2 * 1 - 1 : ℕ) : ℕ) : ℚ)) = (1 : ℚ) * ((24 : ℚ) * (1 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_1_eq, crankMoment_0_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (1) (by norm_num)]; ring
  rw [ht1]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) mChk_1_eq
  dsimp only [mChk_1_L, mChk_1_R] at hev
  simp only [evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (1) (by norm_num), ← mul_assoc, hev]
private def mChk_2_L : P3Z := p3zScale (1) mP3Z_2
private def mChk_2_R : P3Z := p3zAdd (p3zScale (5) (p3zMul (sigP3Z 1) mP3Z_1)) (p3zScale (2) (p3zMul (sigP3Z 3) mP3Z_0))
omit [Fact Prem] in
private lemma mChk_2_eq : mChk_2_L = mChk_2_R := by decide
lemma crankMoment_2_p3 : (240 : ℚ) • crankMoment 2 = evalP3 E2 E4 E6 mP3Z_2 * partGF := by
  apply smul_cancel_q (c := (1 : ℚ)) (by norm_num)
  rw [smul_smul, show (1 : ℚ) * (240 : ℚ) = (240 : ℚ) by norm_num]
  have hrec := congrArg ((240 : ℚ) • ·) (crankMoment_rec 2 (by omega))
  rw [hrec, smul_smul, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hterms : ∀ (c s1 s2 : ℚ) (f g : PowerSeries ℚ),
      (c * (s1 * s2)) • (f * g) = c • ((s1 • f) * (s2 • g)) := fun c s1 s2 f g => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have ht1 : ((240 : ℚ) * 2) • ((((2 * 2 - 1).choose (2 * 1 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 1 - 1) * crankMoment (2 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (5) (p3zMul (sigP3Z 1) mP3Z_1)) * partGF := by
    have hsc : ((240 : ℚ) * 2) * ((((2 * 2 - 1 : ℕ).choose (2 * 1 - 1 : ℕ) : ℕ) : ℚ)) = (5 : ℚ) * ((24 : ℚ) * (12 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_1_eq, crankMoment_1_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (5) (by norm_num)]; ring
  have ht2 : ((240 : ℚ) * 2) • ((((2 * 2 - 1).choose (2 * 2 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 2 - 1) * crankMoment (2 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (2) (p3zMul (sigP3Z 3) mP3Z_0)) * partGF := by
    have hsc : ((240 : ℚ) * 2) * ((((2 * 2 - 1 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (2 : ℚ) * ((240 : ℚ) * (1 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_3_eq, crankMoment_0_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (2) (by norm_num)]; ring
  rw [ht1, ht2]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) mChk_2_eq
  dsimp only [mChk_2_L, mChk_2_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (1) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]
private def mChk_3_L : P3Z := p3zScale (1) mP3Z_3
private def mChk_3_R : P3Z := p3zAdd (p3zAdd (p3zScale (7) (p3zMul (sigP3Z 1) mP3Z_2)) (p3zScale (28) (p3zMul (sigP3Z 3) mP3Z_1))) (p3zScale (16) (p3zMul (sigP3Z 5) mP3Z_0))
omit [Fact Prem] in
private lemma mChk_3_eq : mChk_3_L = mChk_3_R := by decide
lemma crankMoment_3_p3 : (4032 : ℚ) • crankMoment 3 = evalP3 E2 E4 E6 mP3Z_3 * partGF := by
  apply smul_cancel_q (c := (1 : ℚ)) (by norm_num)
  rw [smul_smul, show (1 : ℚ) * (4032 : ℚ) = (4032 : ℚ) by norm_num]
  have hrec := congrArg ((4032 : ℚ) • ·) (crankMoment_rec 3 (by omega))
  rw [hrec, smul_smul, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hterms : ∀ (c s1 s2 : ℚ) (f g : PowerSeries ℚ),
      (c * (s1 * s2)) • (f * g) = c • ((s1 • f) * (s2 • g)) := fun c s1 s2 f g => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have ht1 : ((4032 : ℚ) * 2) • ((((2 * 3 - 1).choose (2 * 1 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 1 - 1) * crankMoment (3 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (7) (p3zMul (sigP3Z 1) mP3Z_2)) * partGF := by
    have hsc : ((4032 : ℚ) * 2) * ((((2 * 3 - 1 : ℕ).choose (2 * 1 - 1 : ℕ) : ℕ) : ℚ)) = (7 : ℚ) * ((24 : ℚ) * (240 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_1_eq, crankMoment_2_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (7) (by norm_num)]; ring
  have ht2 : ((4032 : ℚ) * 2) • ((((2 * 3 - 1).choose (2 * 2 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 2 - 1) * crankMoment (3 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (28) (p3zMul (sigP3Z 3) mP3Z_1)) * partGF := by
    have hsc : ((4032 : ℚ) * 2) * ((((2 * 3 - 1 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (28 : ℚ) * ((240 : ℚ) * (12 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_3_eq, crankMoment_1_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (28) (by norm_num)]; ring
  have ht3 : ((4032 : ℚ) * 2) • ((((2 * 3 - 1).choose (2 * 3 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 3 - 1) * crankMoment (3 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (16) (p3zMul (sigP3Z 5) mP3Z_0)) * partGF := by
    have hsc : ((4032 : ℚ) * 2) * ((((2 * 3 - 1 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (16 : ℚ) * ((504 : ℚ) * (1 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_5_eq, crankMoment_0_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (16) (by norm_num)]; ring
  rw [ht1, ht2, ht3]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) mChk_3_eq
  dsimp only [mChk_3_L, mChk_3_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (1) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]
private def mChk_4_L : P3Z := p3zScale (1) mP3Z_4
private def mChk_4_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zScale (5) (p3zMul (sigP3Z 1) mP3Z_3)) (p3zScale (42) (p3zMul (sigP3Z 3) mP3Z_2))) (p3zScale (240) (p3zMul (sigP3Z 5) mP3Z_1))) (p3zScale (144) (p3zMul (sigP3Z 7) mP3Z_0))
omit [Fact Prem] in
private lemma mChk_4_eq : mChk_4_L = mChk_4_R := by decide
lemma crankMoment_4_p3 : (34560 : ℚ) • crankMoment 4 = evalP3 E2 E4 E6 mP3Z_4 * partGF := by
  apply smul_cancel_q (c := (1 : ℚ)) (by norm_num)
  rw [smul_smul, show (1 : ℚ) * (34560 : ℚ) = (34560 : ℚ) by norm_num]
  have hrec := congrArg ((34560 : ℚ) • ·) (crankMoment_rec 4 (by omega))
  rw [hrec, smul_smul, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hterms : ∀ (c s1 s2 : ℚ) (f g : PowerSeries ℚ),
      (c * (s1 * s2)) • (f * g) = c • ((s1 • f) * (s2 • g)) := fun c s1 s2 f g => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have ht1 : ((34560 : ℚ) * 2) • ((((2 * 4 - 1).choose (2 * 1 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 1 - 1) * crankMoment (4 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (5) (p3zMul (sigP3Z 1) mP3Z_3)) * partGF := by
    have hsc : ((34560 : ℚ) * 2) * ((((2 * 4 - 1 : ℕ).choose (2 * 1 - 1 : ℕ) : ℕ) : ℚ)) = (5 : ℚ) * ((24 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_1_eq, crankMoment_3_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (5) (by norm_num)]; ring
  have ht2 : ((34560 : ℚ) * 2) • ((((2 * 4 - 1).choose (2 * 2 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 2 - 1) * crankMoment (4 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (42) (p3zMul (sigP3Z 3) mP3Z_2)) * partGF := by
    have hsc : ((34560 : ℚ) * 2) * ((((2 * 4 - 1 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (42 : ℚ) * ((240 : ℚ) * (240 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_3_eq, crankMoment_2_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (42) (by norm_num)]; ring
  have ht3 : ((34560 : ℚ) * 2) • ((((2 * 4 - 1).choose (2 * 3 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 3 - 1) * crankMoment (4 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (240) (p3zMul (sigP3Z 5) mP3Z_1)) * partGF := by
    have hsc : ((34560 : ℚ) * 2) * ((((2 * 4 - 1 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (240 : ℚ) * ((504 : ℚ) * (12 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_5_eq, crankMoment_1_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (240) (by norm_num)]; ring
  have ht4 : ((34560 : ℚ) * 2) • ((((2 * 4 - 1).choose (2 * 4 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 4 - 1) * crankMoment (4 - 4))) =
      evalP3 E2 E4 E6 (p3zScale (144) (p3zMul (sigP3Z 7) mP3Z_0)) * partGF := by
    have hsc : ((34560 : ℚ) * 2) * ((((2 * 4 - 1 : ℕ).choose (2 * 4 - 1 : ℕ) : ℕ) : ℚ)) = (144 : ℚ) * ((480 : ℚ) * (1 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_7_eq, crankMoment_0_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (144) (by norm_num)]; ring
  rw [ht1, ht2, ht3, ht4]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) mChk_4_eq
  dsimp only [mChk_4_L, mChk_4_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (1) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]
private def mChk_5_L : P3Z := p3zScale (5) mP3Z_5
private def mChk_5_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (11) (p3zMul (sigP3Z 1) mP3Z_4)) (p3zScale (88) (p3zMul (sigP3Z 3) mP3Z_3))) (p3zScale (1056) (p3zMul (sigP3Z 5) mP3Z_2))) (p3zScale (6336) (p3zMul (sigP3Z 7) mP3Z_1))) (p3zScale (3840) (p3zMul (sigP3Z 9) mP3Z_0))
omit [Fact Prem] in
private lemma mChk_5_eq : mChk_5_L = mChk_5_R := by decide
lemma crankMoment_5_p3 : (101376 : ℚ) • crankMoment 5 = evalP3 E2 E4 E6 mP3Z_5 * partGF := by
  apply smul_cancel_q (c := (5 : ℚ)) (by norm_num)
  rw [smul_smul, show (5 : ℚ) * (101376 : ℚ) = (506880 : ℚ) by norm_num]
  have hrec := congrArg ((506880 : ℚ) • ·) (crankMoment_rec 5 (by omega))
  rw [hrec, smul_smul, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 5)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hterms : ∀ (c s1 s2 : ℚ) (f g : PowerSeries ℚ),
      (c * (s1 * s2)) • (f * g) = c • ((s1 • f) * (s2 • g)) := fun c s1 s2 f g => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have ht1 : ((506880 : ℚ) * 2) • ((((2 * 5 - 1).choose (2 * 1 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 1 - 1) * crankMoment (5 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (11) (p3zMul (sigP3Z 1) mP3Z_4)) * partGF := by
    have hsc : ((506880 : ℚ) * 2) * ((((2 * 5 - 1 : ℕ).choose (2 * 1 - 1 : ℕ) : ℕ) : ℚ)) = (11 : ℚ) * ((24 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_1_eq, crankMoment_4_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (11) (by norm_num)]; ring
  have ht2 : ((506880 : ℚ) * 2) • ((((2 * 5 - 1).choose (2 * 2 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 2 - 1) * crankMoment (5 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (88) (p3zMul (sigP3Z 3) mP3Z_3)) * partGF := by
    have hsc : ((506880 : ℚ) * 2) * ((((2 * 5 - 1 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (88 : ℚ) * ((240 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_3_eq, crankMoment_3_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (88) (by norm_num)]; ring
  have ht3 : ((506880 : ℚ) * 2) • ((((2 * 5 - 1).choose (2 * 3 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 3 - 1) * crankMoment (5 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (1056) (p3zMul (sigP3Z 5) mP3Z_2)) * partGF := by
    have hsc : ((506880 : ℚ) * 2) * ((((2 * 5 - 1 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (1056 : ℚ) * ((504 : ℚ) * (240 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_5_eq, crankMoment_2_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (1056) (by norm_num)]; ring
  have ht4 : ((506880 : ℚ) * 2) • ((((2 * 5 - 1).choose (2 * 4 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 4 - 1) * crankMoment (5 - 4))) =
      evalP3 E2 E4 E6 (p3zScale (6336) (p3zMul (sigP3Z 7) mP3Z_1)) * partGF := by
    have hsc : ((506880 : ℚ) * 2) * ((((2 * 5 - 1 : ℕ).choose (2 * 4 - 1 : ℕ) : ℕ) : ℚ)) = (6336 : ℚ) * ((480 : ℚ) * (12 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_7_eq, crankMoment_1_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (6336) (by norm_num)]; ring
  have ht5 : ((506880 : ℚ) * 2) • ((((2 * 5 - 1).choose (2 * 5 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 5 - 1) * crankMoment (5 - 5))) =
      evalP3 E2 E4 E6 (p3zScale (3840) (p3zMul (sigP3Z 9) mP3Z_0)) * partGF := by
    have hsc : ((506880 : ℚ) * 2) * ((((2 * 5 - 1 : ℕ).choose (2 * 5 - 1 : ℕ) : ℕ) : ℚ)) = (3840 : ℚ) * ((264 : ℚ) * (1 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_9_eq, crankMoment_0_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (3840) (by norm_num)]; ring
  rw [ht1, ht2, ht3, ht4, ht5]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) mChk_5_eq
  dsimp only [mChk_5_L, mChk_5_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (5) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]
private def mChk_6_L : P3Z := p3zScale (1) mP3Z_6
private def mChk_6_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (455) (p3zMul (sigP3Z 1) mP3Z_5)) (p3zScale (2002) (p3zMul (sigP3Z 3) mP3Z_4))) (p3zScale (22880) (p3zMul (sigP3Z 5) mP3Z_3))) (p3zScale (288288) (p3zMul (sigP3Z 7) mP3Z_2))) (p3zScale (1747200) (p3zMul (sigP3Z 9) mP3Z_1))) (p3zScale (1536) (p3zMul (sigP3Z 11) mP3Z_0))
omit [Fact Prem] in
private lemma mChk_6_eq : mChk_6_L = mChk_6_R := by decide
lemma crankMoment_6_p3 : (50319360 : ℚ) • crankMoment 6 = evalP3 E2 E4 E6 mP3Z_6 * partGF := by
  apply smul_cancel_q (c := (1 : ℚ)) (by norm_num)
  rw [smul_smul, show (1 : ℚ) * (50319360 : ℚ) = (50319360 : ℚ) by norm_num]
  have hrec := congrArg ((50319360 : ℚ) • ·) (crankMoment_rec 6 (by omega))
  rw [hrec, smul_smul, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 6)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 5)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hterms : ∀ (c s1 s2 : ℚ) (f g : PowerSeries ℚ),
      (c * (s1 * s2)) • (f * g) = c • ((s1 • f) * (s2 • g)) := fun c s1 s2 f g => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have ht1 : ((50319360 : ℚ) * 2) • ((((2 * 6 - 1).choose (2 * 1 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 1 - 1) * crankMoment (6 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (455) (p3zMul (sigP3Z 1) mP3Z_5)) * partGF := by
    have hsc : ((50319360 : ℚ) * 2) * ((((2 * 6 - 1 : ℕ).choose (2 * 1 - 1 : ℕ) : ℕ) : ℚ)) = (455 : ℚ) * ((24 : ℚ) * (101376 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_1_eq, crankMoment_5_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (455) (by norm_num)]; ring
  have ht2 : ((50319360 : ℚ) * 2) • ((((2 * 6 - 1).choose (2 * 2 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 2 - 1) * crankMoment (6 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (2002) (p3zMul (sigP3Z 3) mP3Z_4)) * partGF := by
    have hsc : ((50319360 : ℚ) * 2) * ((((2 * 6 - 1 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (2002 : ℚ) * ((240 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_3_eq, crankMoment_4_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (2002) (by norm_num)]; ring
  have ht3 : ((50319360 : ℚ) * 2) • ((((2 * 6 - 1).choose (2 * 3 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 3 - 1) * crankMoment (6 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (22880) (p3zMul (sigP3Z 5) mP3Z_3)) * partGF := by
    have hsc : ((50319360 : ℚ) * 2) * ((((2 * 6 - 1 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (22880 : ℚ) * ((504 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_5_eq, crankMoment_3_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (22880) (by norm_num)]; ring
  have ht4 : ((50319360 : ℚ) * 2) • ((((2 * 6 - 1).choose (2 * 4 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 4 - 1) * crankMoment (6 - 4))) =
      evalP3 E2 E4 E6 (p3zScale (288288) (p3zMul (sigP3Z 7) mP3Z_2)) * partGF := by
    have hsc : ((50319360 : ℚ) * 2) * ((((2 * 6 - 1 : ℕ).choose (2 * 4 - 1 : ℕ) : ℕ) : ℚ)) = (288288 : ℚ) * ((480 : ℚ) * (240 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_7_eq, crankMoment_2_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (288288) (by norm_num)]; ring
  have ht5 : ((50319360 : ℚ) * 2) • ((((2 * 6 - 1).choose (2 * 5 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 5 - 1) * crankMoment (6 - 5))) =
      evalP3 E2 E4 E6 (p3zScale (1747200) (p3zMul (sigP3Z 9) mP3Z_1)) * partGF := by
    have hsc : ((50319360 : ℚ) * 2) * ((((2 * 6 - 1 : ℕ).choose (2 * 5 - 1 : ℕ) : ℕ) : ℚ)) = (1747200 : ℚ) * ((264 : ℚ) * (12 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_9_eq, crankMoment_1_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (1747200) (by norm_num)]; ring
  have ht6 : ((50319360 : ℚ) * 2) • ((((2 * 6 - 1).choose (2 * 6 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 6 - 1) * crankMoment (6 - 6))) =
      evalP3 E2 E4 E6 (p3zScale (1536) (p3zMul (sigP3Z 11) mP3Z_0)) * partGF := by
    have hsc : ((50319360 : ℚ) * 2) * ((((2 * 6 - 1 : ℕ).choose (2 * 6 - 1 : ℕ) : ℕ) : ℚ)) = (1536 : ℚ) * ((65520 : ℚ) * (1 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_11_eq, crankMoment_0_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (1536) (by norm_num)]; ring
  rw [ht1, ht2, ht3, ht4, ht5, ht6]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) mChk_6_eq
  dsimp only [mChk_6_L, mChk_6_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (1) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]
private def mChk_7_L : P3Z := p3zScale (7) mP3Z_7
private def mChk_7_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (1) (p3zMul (sigP3Z 1) mP3Z_6)) (p3zScale (1092) (p3zMul (sigP3Z 3) mP3Z_5))) (p3zScale (6864) (p3zMul (sigP3Z 5) mP3Z_4))) (p3zScale (82368) (p3zMul (sigP3Z 7) mP3Z_3))) (p3zScale (1048320) (p3zMul (sigP3Z 9) mP3Z_2))) (p3zScale (9216) (p3zMul (sigP3Z 11) mP3Z_1))) (p3zScale (3870720) (p3zMul (sigP3Z 13) mP3Z_0))
omit [Fact Prem] in
private lemma mChk_7_eq : mChk_7_L = mChk_7_R := by decide
lemma crankMoment_7_p3 : (6635520 : ℚ) • crankMoment 7 = evalP3 E2 E4 E6 mP3Z_7 * partGF := by
  apply smul_cancel_q (c := (7 : ℚ)) (by norm_num)
  rw [smul_smul, show (7 : ℚ) * (6635520 : ℚ) = (46448640 : ℚ) by norm_num]
  have hrec := congrArg ((46448640 : ℚ) • ·) (crankMoment_rec 7 (by omega))
  rw [hrec, smul_smul, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 7)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 6)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 5)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hterms : ∀ (c s1 s2 : ℚ) (f g : PowerSeries ℚ),
      (c * (s1 * s2)) • (f * g) = c • ((s1 • f) * (s2 • g)) := fun c s1 s2 f g => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have ht1 : ((46448640 : ℚ) * 2) • ((((2 * 7 - 1).choose (2 * 1 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 1 - 1) * crankMoment (7 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (sigP3Z 1) mP3Z_6)) * partGF := by
    have hsc : ((46448640 : ℚ) * 2) * ((((2 * 7 - 1 : ℕ).choose (2 * 1 - 1 : ℕ) : ℕ) : ℚ)) = (1 : ℚ) * ((24 : ℚ) * (50319360 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_1_eq, crankMoment_6_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (1) (by norm_num)]; ring
  have ht2 : ((46448640 : ℚ) * 2) • ((((2 * 7 - 1).choose (2 * 2 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 2 - 1) * crankMoment (7 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (1092) (p3zMul (sigP3Z 3) mP3Z_5)) * partGF := by
    have hsc : ((46448640 : ℚ) * 2) * ((((2 * 7 - 1 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (1092 : ℚ) * ((240 : ℚ) * (101376 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_3_eq, crankMoment_5_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (1092) (by norm_num)]; ring
  have ht3 : ((46448640 : ℚ) * 2) • ((((2 * 7 - 1).choose (2 * 3 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 3 - 1) * crankMoment (7 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (6864) (p3zMul (sigP3Z 5) mP3Z_4)) * partGF := by
    have hsc : ((46448640 : ℚ) * 2) * ((((2 * 7 - 1 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (6864 : ℚ) * ((504 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_5_eq, crankMoment_4_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (6864) (by norm_num)]; ring
  have ht4 : ((46448640 : ℚ) * 2) • ((((2 * 7 - 1).choose (2 * 4 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 4 - 1) * crankMoment (7 - 4))) =
      evalP3 E2 E4 E6 (p3zScale (82368) (p3zMul (sigP3Z 7) mP3Z_3)) * partGF := by
    have hsc : ((46448640 : ℚ) * 2) * ((((2 * 7 - 1 : ℕ).choose (2 * 4 - 1 : ℕ) : ℕ) : ℚ)) = (82368 : ℚ) * ((480 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_7_eq, crankMoment_3_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (82368) (by norm_num)]; ring
  have ht5 : ((46448640 : ℚ) * 2) • ((((2 * 7 - 1).choose (2 * 5 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 5 - 1) * crankMoment (7 - 5))) =
      evalP3 E2 E4 E6 (p3zScale (1048320) (p3zMul (sigP3Z 9) mP3Z_2)) * partGF := by
    have hsc : ((46448640 : ℚ) * 2) * ((((2 * 7 - 1 : ℕ).choose (2 * 5 - 1 : ℕ) : ℕ) : ℚ)) = (1048320 : ℚ) * ((264 : ℚ) * (240 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_9_eq, crankMoment_2_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (1048320) (by norm_num)]; ring
  have ht6 : ((46448640 : ℚ) * 2) • ((((2 * 7 - 1).choose (2 * 6 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 6 - 1) * crankMoment (7 - 6))) =
      evalP3 E2 E4 E6 (p3zScale (9216) (p3zMul (sigP3Z 11) mP3Z_1)) * partGF := by
    have hsc : ((46448640 : ℚ) * 2) * ((((2 * 7 - 1 : ℕ).choose (2 * 6 - 1 : ℕ) : ℕ) : ℚ)) = (9216 : ℚ) * ((65520 : ℚ) * (12 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_11_eq, crankMoment_1_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (9216) (by norm_num)]; ring
  have ht7 : ((46448640 : ℚ) * 2) • ((((2 * 7 - 1).choose (2 * 7 - 1) : ℕ) : ℚ) • (sigmaPS (2 * 7 - 1) * crankMoment (7 - 7))) =
      evalP3 E2 E4 E6 (p3zScale (3870720) (p3zMul (sigP3Z 13) mP3Z_0)) * partGF := by
    have hsc : ((46448640 : ℚ) * 2) * ((((2 * 7 - 1 : ℕ).choose (2 * 7 - 1 : ℕ) : ℕ) : ℚ)) = (3870720 : ℚ) * ((24 : ℚ) * (1 : ℚ)) := by norm_num [Nat.choose]
    rw [smul_smul, hsc]; simp only [Nat.reduceMul, Nat.reduceSub]; rw [
      hterms, sigmaPS_13_eq, crankMoment_0_p3, evalP3_scale, evalP3_mul, ← mul_assoc, smul_eq_intCast_mul _ (3870720) (by norm_num)]; ring
  rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) mChk_7_eq
  dsimp only [mChk_7_L, mChk_7_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (7) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]
private def c3Chk_2_L : P3Z := p3zScale (3) c3P3Z_2
private def c3Chk_2_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_2)) (p3zScale (10) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_1))) (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_0))) (p3zScale (10) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_1))) (p3zScale (10) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_0))) (p3zScale (1) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_0))
omit [Fact Prem] in
private lemma c3Chk_2_eq : c3Chk_2_L = c3Chk_2_R := by decide
lemma C3_moment_2_p3 : (80 : ℚ) • C3_moment 2 = evalP3 E2 E4 E6 c3P3Z_2 * partGF := by
  apply smul_cancel_q (c := (3 : ℚ)) (by norm_num)
  rw [smul_smul, show (3 : ℚ) * (80 : ℚ) = (240 : ℚ) by norm_num]
  have hrec := congrArg ((240 : ℚ) • ·) (C3_moment_eq 2)
  rw [hrec, ← mul_smul_comm, Finset.smul_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.smul_sum,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, mul_add]
  have h3 : ∀ (c s1 s2 s3 : ℚ) (f1 f2 f3 : PowerSeries ℚ),
      eulerProd ^ 2 * ((c * (s1 * s2 * s3)) • (f1 * f2 * f3)) =
      c • (eulerProd ^ 2 * ((s1 • f1) * (s2 • f2) * (s3 • f3))) := fun c s1 s2 s3 f1 f2 f3 => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have htr : ∀ (q : ℚ) (c : ℤ), q = (c : ℚ) → ∀ (p1 p2 p3 : P3Z),
      q • (eulerProd ^ 2 * ((evalP3 E2 E4 E6 p1 * partGF) * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF))) =
      evalP3 E2 E4 E6 (p3zScale c (p3zMul (p3zMul p1 p2) p3)) * partGF := fun q c hq p1 p2 p3 => by
    rw [evalP3_scale, evalP3_mul, evalP3_mul, smul_eq_intCast_mul q c hq]
    calc (c : PowerSeries ℚ) * (eulerProd ^ 2 * (evalP3 E2 E4 E6 p1 * partGF * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF)))
        = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * (eulerProd ^ 2 * (partGF * partGF * partGF)) := by ring
      _ = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * partGF := by rw [euler2_partGF3]
  have hc0 : eulerProd ^ 2 * ((240 : ℚ) • ((((4 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 0 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_2)) * partGF := by
    have hsc : (240 : ℚ) * (((4 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (1 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_0 mP3Z_2
  have hc1 : eulerProd ^ 2 * ((240 : ℚ) • ((((4 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 1 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (10) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_1)) * partGF := by
    have hsc : (240 : ℚ) * (((4 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (10 : ℚ) * ((1 : ℚ) * (12 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3]; exact htr (10) (10) (by norm_num) mP3Z_0 mP3Z_1 mP3Z_1
  have hc2 : eulerProd ^ 2 * ((240 : ℚ) • ((((4 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 2 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_0)) * partGF := by
    have hsc : (240 : ℚ) * (((4 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (240 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_2 mP3Z_0
  have hc3 : eulerProd ^ 2 * ((240 : ℚ) • ((((4 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 0 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (10) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_1)) * partGF := by
    have hsc : (240 : ℚ) * (((4 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (10 : ℚ) * ((12 : ℚ) * (1 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3]; exact htr (10) (10) (by norm_num) mP3Z_1 mP3Z_0 mP3Z_1
  have hc4 : eulerProd ^ 2 * ((240 : ℚ) • ((((4 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 1 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (10) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_0)) * partGF := by
    have hsc : (240 : ℚ) * (((4 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (10 : ℚ) * ((12 : ℚ) * (12 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3]; exact htr (10) (10) (by norm_num) mP3Z_1 mP3Z_1 mP3Z_0
  have hc5 : eulerProd ^ 2 * ((240 : ℚ) • ((((4 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 0 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_0)) * partGF := by
    have hsc : (240 : ℚ) * (((4 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((240 : ℚ) * (1 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3]; exact htr (1) (1) (by norm_num) mP3Z_2 mP3Z_0 mP3Z_0
  simp only [Nat.reduceSub, Nat.reduceMul]
  rw [hc0, hc1, hc2, hc3, hc4, hc5]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) c3Chk_2_eq
  dsimp only [c3Chk_2_L, c3Chk_2_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (3) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]; abel
private def c3Chk_3_L : P3Z := p3zScale (3) c3P3Z_3
private def c3Chk_3_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_3)) (p3zScale (21) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_2))) (p3zScale (21) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_1))) (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_0))) (p3zScale (21) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_2))) (p3zScale (210) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_1))) (p3zScale (21) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_0))) (p3zScale (21) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_1))) (p3zScale (21) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_0))) (p3zScale (1) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_0))
omit [Fact Prem] in
private lemma c3Chk_3_eq : c3Chk_3_L = c3Chk_3_R := by decide
lemma C3_moment_3_p3 : (1344 : ℚ) • C3_moment 3 = evalP3 E2 E4 E6 c3P3Z_3 * partGF := by
  apply smul_cancel_q (c := (3 : ℚ)) (by norm_num)
  rw [smul_smul, show (3 : ℚ) * (1344 : ℚ) = (4032 : ℚ) by norm_num]
  have hrec := congrArg ((4032 : ℚ) • ·) (C3_moment_eq 3)
  rw [hrec, ← mul_smul_comm, Finset.smul_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.smul_sum,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, mul_add]
  have h3 : ∀ (c s1 s2 s3 : ℚ) (f1 f2 f3 : PowerSeries ℚ),
      eulerProd ^ 2 * ((c * (s1 * s2 * s3)) • (f1 * f2 * f3)) =
      c • (eulerProd ^ 2 * ((s1 • f1) * (s2 • f2) * (s3 • f3))) := fun c s1 s2 s3 f1 f2 f3 => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have htr : ∀ (q : ℚ) (c : ℤ), q = (c : ℚ) → ∀ (p1 p2 p3 : P3Z),
      q • (eulerProd ^ 2 * ((evalP3 E2 E4 E6 p1 * partGF) * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF))) =
      evalP3 E2 E4 E6 (p3zScale c (p3zMul (p3zMul p1 p2) p3)) * partGF := fun q c hq p1 p2 p3 => by
    rw [evalP3_scale, evalP3_mul, evalP3_mul, smul_eq_intCast_mul q c hq]
    calc (c : PowerSeries ℚ) * (eulerProd ^ 2 * (evalP3 E2 E4 E6 p1 * partGF * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF)))
        = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * (eulerProd ^ 2 * (partGF * partGF * partGF)) := by ring
      _ = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * partGF := by rw [euler2_partGF3]
  have hc0 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 0 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_3)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (1 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_0 mP3Z_3
  have hc1 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 1 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (21) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_2)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (21 : ℚ) * ((1 : ℚ) * (12 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (21) (21) (by norm_num) mP3Z_0 mP3Z_1 mP3Z_2
  have hc2 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 2 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (21) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_1)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (21 : ℚ) * ((1 : ℚ) * (240 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (21) (21) (by norm_num) mP3Z_0 mP3Z_2 mP3Z_1
  have hc3 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 3 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_0)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (4032 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_3 mP3Z_0
  have hc4 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 0 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (21) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_2)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (21 : ℚ) * ((12 : ℚ) * (1 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (21) (21) (by norm_num) mP3Z_1 mP3Z_0 mP3Z_2
  have hc5 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 1 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (210) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_1)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (210 : ℚ) * ((12 : ℚ) * (12 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3]; exact htr (210) (210) (by norm_num) mP3Z_1 mP3Z_1 mP3Z_1
  have hc6 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 2 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (21) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_0)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (21 : ℚ) * ((12 : ℚ) * (240 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (21) (21) (by norm_num) mP3Z_1 mP3Z_2 mP3Z_0
  have hc7 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 0 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (21) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_1)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (21 : ℚ) * ((240 : ℚ) * (1 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (21) (21) (by norm_num) mP3Z_2 mP3Z_0 mP3Z_1
  have hc8 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 1 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (21) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_0)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (21 : ℚ) * ((240 : ℚ) * (12 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (21) (21) (by norm_num) mP3Z_2 mP3Z_1 mP3Z_0
  have hc9 : eulerProd ^ 2 * ((4032 : ℚ) • ((((6 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 0 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_0)) * partGF := by
    have hsc : (4032 : ℚ) * (((6 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((4032 : ℚ) * (1 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3]; exact htr (1) (1) (by norm_num) mP3Z_3 mP3Z_0 mP3Z_0
  simp only [Nat.reduceSub, Nat.reduceMul]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) c3Chk_3_eq
  dsimp only [c3Chk_3_L, c3Chk_3_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (3) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]; abel
private def c3Chk_4_L : P3Z := p3zScale (9) c3P3Z_4
private def c3Chk_4_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_4)) (p3zScale (20) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_3))) (p3zScale (42) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_2))) (p3zScale (20) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_1))) (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_4) mP3Z_0))) (p3zScale (20) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_3))) (p3zScale (420) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_2))) (p3zScale (420) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_1))) (p3zScale (20) (p3zMul (p3zMul mP3Z_1 mP3Z_3) mP3Z_0))) (p3zScale (42) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_2))) (p3zScale (420) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_1))) (p3zScale (42) (p3zMul (p3zMul mP3Z_2 mP3Z_2) mP3Z_0))) (p3zScale (20) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_1))) (p3zScale (20) (p3zMul (p3zMul mP3Z_3 mP3Z_1) mP3Z_0))) (p3zScale (1) (p3zMul (p3zMul mP3Z_4 mP3Z_0) mP3Z_0))
omit [Fact Prem] in
private lemma c3Chk_4_eq : c3Chk_4_L = c3Chk_4_R := by decide
lemma C3_moment_4_p3 : (3840 : ℚ) • C3_moment 4 = evalP3 E2 E4 E6 c3P3Z_4 * partGF := by
  apply smul_cancel_q (c := (9 : ℚ)) (by norm_num)
  rw [smul_smul, show (9 : ℚ) * (3840 : ℚ) = (34560 : ℚ) by norm_num]
  have hrec := congrArg ((34560 : ℚ) • ·) (C3_moment_eq 4)
  rw [hrec, ← mul_smul_comm, Finset.smul_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.smul_sum,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, mul_add]
  have h3 : ∀ (c s1 s2 s3 : ℚ) (f1 f2 f3 : PowerSeries ℚ),
      eulerProd ^ 2 * ((c * (s1 * s2 * s3)) • (f1 * f2 * f3)) =
      c • (eulerProd ^ 2 * ((s1 • f1) * (s2 • f2) * (s3 • f3))) := fun c s1 s2 s3 f1 f2 f3 => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have htr : ∀ (q : ℚ) (c : ℤ), q = (c : ℚ) → ∀ (p1 p2 p3 : P3Z),
      q • (eulerProd ^ 2 * ((evalP3 E2 E4 E6 p1 * partGF) * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF))) =
      evalP3 E2 E4 E6 (p3zScale c (p3zMul (p3zMul p1 p2) p3)) * partGF := fun q c hq p1 p2 p3 => by
    rw [evalP3_scale, evalP3_mul, evalP3_mul, smul_eq_intCast_mul q c hq]
    calc (c : PowerSeries ℚ) * (eulerProd ^ 2 * (evalP3 E2 E4 E6 p1 * partGF * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF)))
        = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * (eulerProd ^ 2 * (partGF * partGF * partGF)) := by ring
      _ = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * partGF := by rw [euler2_partGF3]
  have hc0 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 0 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_4)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (1 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_4_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_0 mP3Z_4
  have hc1 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 1 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (20) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_3)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (20 : ℚ) * ((1 : ℚ) * (12 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (20) (20) (by norm_num) mP3Z_0 mP3Z_1 mP3Z_3
  have hc2 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 2 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (42) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_2)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (42 : ℚ) * ((1 : ℚ) * (240 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3]; exact htr (42) (42) (by norm_num) mP3Z_0 mP3Z_2 mP3Z_2
  have hc3 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 3 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (20) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_1)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (20 : ℚ) * ((1 : ℚ) * (4032 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (20) (20) (by norm_num) mP3Z_0 mP3Z_3 mP3Z_1
  have hc4 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 4 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_4) mP3Z_0)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (34560 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_4_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_4 mP3Z_0
  have hc5 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 0 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (20) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_3)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (20 : ℚ) * ((12 : ℚ) * (1 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (20) (20) (by norm_num) mP3Z_1 mP3Z_0 mP3Z_3
  have hc6 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 1 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (420) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_2)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (420 : ℚ) * ((12 : ℚ) * (12 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (420) (420) (by norm_num) mP3Z_1 mP3Z_1 mP3Z_2
  have hc7 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 2 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (420) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_1)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (420 : ℚ) * ((12 : ℚ) * (240 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (420) (420) (by norm_num) mP3Z_1 mP3Z_2 mP3Z_1
  have hc8 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 3 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (20) (p3zMul (p3zMul mP3Z_1 mP3Z_3) mP3Z_0)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (20 : ℚ) * ((12 : ℚ) * (4032 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (20) (20) (by norm_num) mP3Z_1 mP3Z_3 mP3Z_0
  have hc9 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 0 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (42) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_2)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (42 : ℚ) * ((240 : ℚ) * (1 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3]; exact htr (42) (42) (by norm_num) mP3Z_2 mP3Z_0 mP3Z_2
  have hc10 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 1 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (420) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_1)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (420 : ℚ) * ((240 : ℚ) * (12 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (420) (420) (by norm_num) mP3Z_2 mP3Z_1 mP3Z_1
  have hc11 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 2 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (42) (p3zMul (p3zMul mP3Z_2 mP3Z_2) mP3Z_0)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (42 : ℚ) * ((240 : ℚ) * (240 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3]; exact htr (42) (42) (by norm_num) mP3Z_2 mP3Z_2 mP3Z_0
  have hc12 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 0 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (20) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_1)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (20 : ℚ) * ((4032 : ℚ) * (1 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (20) (20) (by norm_num) mP3Z_3 mP3Z_0 mP3Z_1
  have hc13 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 1 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (20) (p3zMul (p3zMul mP3Z_3 mP3Z_1) mP3Z_0)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (20 : ℚ) * ((4032 : ℚ) * (12 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (20) (20) (by norm_num) mP3Z_3 mP3Z_1 mP3Z_0
  have hc14 : eulerProd ^ 2 * ((34560 : ℚ) • ((((8 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 0 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_4 mP3Z_0) mP3Z_0)) * partGF := by
    have hsc : (34560 : ℚ) * (((8 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((34560 : ℚ) * (1 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_4_p3]; exact htr (1) (1) (by norm_num) mP3Z_4 mP3Z_0 mP3Z_0
  simp only [Nat.reduceSub, Nat.reduceMul]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) c3Chk_4_eq
  dsimp only [c3Chk_4_L, c3Chk_4_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (9) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]; abel
private def c3Chk_5_L : P3Z := p3zScale (9) c3P3Z_5
private def c3Chk_5_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_5)) (p3zScale (11) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_4))) (p3zScale (22) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_3))) (p3zScale (22) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_2))) (p3zScale (11) (p3zMul (p3zMul mP3Z_0 mP3Z_4) mP3Z_1))) (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_5) mP3Z_0))) (p3zScale (11) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_4))) (p3zScale (220) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_3))) (p3zScale (462) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_2))) (p3zScale (220) (p3zMul (p3zMul mP3Z_1 mP3Z_3) mP3Z_1))) (p3zScale (11) (p3zMul (p3zMul mP3Z_1 mP3Z_4) mP3Z_0))) (p3zScale (22) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_3))) (p3zScale (462) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_2))) (p3zScale (462) (p3zMul (p3zMul mP3Z_2 mP3Z_2) mP3Z_1))) (p3zScale (22) (p3zMul (p3zMul mP3Z_2 mP3Z_3) mP3Z_0))) (p3zScale (22) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_2))) (p3zScale (220) (p3zMul (p3zMul mP3Z_3 mP3Z_1) mP3Z_1))) (p3zScale (22) (p3zMul (p3zMul mP3Z_3 mP3Z_2) mP3Z_0))) (p3zScale (11) (p3zMul (p3zMul mP3Z_4 mP3Z_0) mP3Z_1))) (p3zScale (11) (p3zMul (p3zMul mP3Z_4 mP3Z_1) mP3Z_0))) (p3zScale (1) (p3zMul (p3zMul mP3Z_5 mP3Z_0) mP3Z_0))
omit [Fact Prem] in
private lemma c3Chk_5_eq : c3Chk_5_L = c3Chk_5_R := by decide
lemma C3_moment_5_p3 : (11264 : ℚ) • C3_moment 5 = evalP3 E2 E4 E6 c3P3Z_5 * partGF := by
  apply smul_cancel_q (c := (9 : ℚ)) (by norm_num)
  rw [smul_smul, show (9 : ℚ) * (11264 : ℚ) = (101376 : ℚ) by norm_num]
  have hrec := congrArg ((101376 : ℚ) • ·) (C3_moment_eq 5)
  rw [hrec, ← mul_smul_comm, Finset.smul_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.smul_sum,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, mul_add]
  have h3 : ∀ (c s1 s2 s3 : ℚ) (f1 f2 f3 : PowerSeries ℚ),
      eulerProd ^ 2 * ((c * (s1 * s2 * s3)) • (f1 * f2 * f3)) =
      c • (eulerProd ^ 2 * ((s1 • f1) * (s2 • f2) * (s3 • f3))) := fun c s1 s2 s3 f1 f2 f3 => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have htr : ∀ (q : ℚ) (c : ℤ), q = (c : ℚ) → ∀ (p1 p2 p3 : P3Z),
      q • (eulerProd ^ 2 * ((evalP3 E2 E4 E6 p1 * partGF) * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF))) =
      evalP3 E2 E4 E6 (p3zScale c (p3zMul (p3zMul p1 p2) p3)) * partGF := fun q c hq p1 p2 p3 => by
    rw [evalP3_scale, evalP3_mul, evalP3_mul, smul_eq_intCast_mul q c hq]
    calc (c : PowerSeries ℚ) * (eulerProd ^ 2 * (evalP3 E2 E4 E6 p1 * partGF * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF)))
        = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * (eulerProd ^ 2 * (partGF * partGF * partGF)) := by ring
      _ = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * partGF := by rw [euler2_partGF3]
  have hc0 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 0 * crankMoment 5))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_5)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (1 : ℚ) * (101376 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_5_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_0 mP3Z_5
  have hc1 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 1 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (11) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_4)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (11 : ℚ) * ((1 : ℚ) * (12 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_4_p3]; exact htr (11) (11) (by norm_num) mP3Z_0 mP3Z_1 mP3Z_4
  have hc2 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 2 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (22) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_3)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (22 : ℚ) * ((1 : ℚ) * (240 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (22) (22) (by norm_num) mP3Z_0 mP3Z_2 mP3Z_3
  have hc3 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 3 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (22) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_2)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (22 : ℚ) * ((1 : ℚ) * (4032 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (22) (22) (by norm_num) mP3Z_0 mP3Z_3 mP3Z_2
  have hc4 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 4 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (11) (p3zMul (p3zMul mP3Z_0 mP3Z_4) mP3Z_1)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (11 : ℚ) * ((1 : ℚ) * (34560 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_4_p3]; exact htr (11) (11) (by norm_num) mP3Z_0 mP3Z_4 mP3Z_1
  have hc5 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 5 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_5) mP3Z_0)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (101376 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_5_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_5 mP3Z_0
  have hc6 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 0 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (11) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_4)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (11 : ℚ) * ((12 : ℚ) * (1 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_4_p3]; exact htr (11) (11) (by norm_num) mP3Z_1 mP3Z_0 mP3Z_4
  have hc7 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 1 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (220) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_3)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (220 : ℚ) * ((12 : ℚ) * (12 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (220) (220) (by norm_num) mP3Z_1 mP3Z_1 mP3Z_3
  have hc8 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 2 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (462) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_2)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (462 : ℚ) * ((12 : ℚ) * (240 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (462) (462) (by norm_num) mP3Z_1 mP3Z_2 mP3Z_2
  have hc9 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 3 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (220) (p3zMul (p3zMul mP3Z_1 mP3Z_3) mP3Z_1)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (220 : ℚ) * ((12 : ℚ) * (4032 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (220) (220) (by norm_num) mP3Z_1 mP3Z_3 mP3Z_1
  have hc10 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 4 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (11) (p3zMul (p3zMul mP3Z_1 mP3Z_4) mP3Z_0)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (11 : ℚ) * ((12 : ℚ) * (34560 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_4_p3]; exact htr (11) (11) (by norm_num) mP3Z_1 mP3Z_4 mP3Z_0
  have hc11 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 0 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (22) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_3)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (22 : ℚ) * ((240 : ℚ) * (1 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (22) (22) (by norm_num) mP3Z_2 mP3Z_0 mP3Z_3
  have hc12 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 1 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (462) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_2)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (462 : ℚ) * ((240 : ℚ) * (12 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (462) (462) (by norm_num) mP3Z_2 mP3Z_1 mP3Z_2
  have hc13 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 2 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (462) (p3zMul (p3zMul mP3Z_2 mP3Z_2) mP3Z_1)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (462 : ℚ) * ((240 : ℚ) * (240 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3]; exact htr (462) (462) (by norm_num) mP3Z_2 mP3Z_2 mP3Z_1
  have hc14 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 3 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (22) (p3zMul (p3zMul mP3Z_2 mP3Z_3) mP3Z_0)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (22 : ℚ) * ((240 : ℚ) * (4032 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (22) (22) (by norm_num) mP3Z_2 mP3Z_3 mP3Z_0
  have hc15 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 0 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (22) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_2)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (22 : ℚ) * ((4032 : ℚ) * (1 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (22) (22) (by norm_num) mP3Z_3 mP3Z_0 mP3Z_2
  have hc16 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 1 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (220) (p3zMul (p3zMul mP3Z_3 mP3Z_1) mP3Z_1)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (220 : ℚ) * ((4032 : ℚ) * (12 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (220) (220) (by norm_num) mP3Z_3 mP3Z_1 mP3Z_1
  have hc17 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 2 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (22) (p3zMul (p3zMul mP3Z_3 mP3Z_2) mP3Z_0)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (22 : ℚ) * ((4032 : ℚ) * (240 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (22) (22) (by norm_num) mP3Z_3 mP3Z_2 mP3Z_0
  have hc18 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 0 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (11) (p3zMul (p3zMul mP3Z_4 mP3Z_0) mP3Z_1)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (11 : ℚ) * ((34560 : ℚ) * (1 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_4_p3]; exact htr (11) (11) (by norm_num) mP3Z_4 mP3Z_0 mP3Z_1
  have hc19 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 1 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (11) (p3zMul (p3zMul mP3Z_4 mP3Z_1) mP3Z_0)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (11 : ℚ) * ((34560 : ℚ) * (12 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_4_p3]; exact htr (11) (11) (by norm_num) mP3Z_4 mP3Z_1 mP3Z_0
  have hc20 : eulerProd ^ 2 * ((101376 : ℚ) • ((((10 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 5 * crankMoment 0 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_5 mP3Z_0) mP3Z_0)) * partGF := by
    have hsc : (101376 : ℚ) * (((10 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((101376 : ℚ) * (1 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_5_p3]; exact htr (1) (1) (by norm_num) mP3Z_5 mP3Z_0 mP3Z_0
  simp only [Nat.reduceSub, Nat.reduceMul]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) c3Chk_5_eq
  dsimp only [c3Chk_5_L, c3Chk_5_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (9) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]; abel
private def c3Chk_6_L : P3Z := p3zScale (9) c3P3Z_6
private def c3Chk_6_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_6)) (p3zScale (2730) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_5))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_4))) (p3zScale (2860) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_3))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_0 mP3Z_4) mP3Z_2))) (p3zScale (2730) (p3zMul (p3zMul mP3Z_0 mP3Z_5) mP3Z_1))) (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_6) mP3Z_0))) (p3zScale (2730) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_5))) (p3zScale (30030) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_4))) (p3zScale (60060) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_3))) (p3zScale (60060) (p3zMul (p3zMul mP3Z_1 mP3Z_3) mP3Z_2))) (p3zScale (30030) (p3zMul (p3zMul mP3Z_1 mP3Z_4) mP3Z_1))) (p3zScale (2730) (p3zMul (p3zMul mP3Z_1 mP3Z_5) mP3Z_0))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_4))) (p3zScale (60060) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_3))) (p3zScale (126126) (p3zMul (p3zMul mP3Z_2 mP3Z_2) mP3Z_2))) (p3zScale (60060) (p3zMul (p3zMul mP3Z_2 mP3Z_3) mP3Z_1))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_2 mP3Z_4) mP3Z_0))) (p3zScale (2860) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_3))) (p3zScale (60060) (p3zMul (p3zMul mP3Z_3 mP3Z_1) mP3Z_2))) (p3zScale (60060) (p3zMul (p3zMul mP3Z_3 mP3Z_2) mP3Z_1))) (p3zScale (2860) (p3zMul (p3zMul mP3Z_3 mP3Z_3) mP3Z_0))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_4 mP3Z_0) mP3Z_2))) (p3zScale (30030) (p3zMul (p3zMul mP3Z_4 mP3Z_1) mP3Z_1))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_4 mP3Z_2) mP3Z_0))) (p3zScale (2730) (p3zMul (p3zMul mP3Z_5 mP3Z_0) mP3Z_1))) (p3zScale (2730) (p3zMul (p3zMul mP3Z_5 mP3Z_1) mP3Z_0))) (p3zScale (1) (p3zMul (p3zMul mP3Z_6 mP3Z_0) mP3Z_0))
omit [Fact Prem] in
private lemma c3Chk_6_eq : c3Chk_6_L = c3Chk_6_R := by decide
lemma C3_moment_6_p3 : (5591040 : ℚ) • C3_moment 6 = evalP3 E2 E4 E6 c3P3Z_6 * partGF := by
  apply smul_cancel_q (c := (9 : ℚ)) (by norm_num)
  rw [smul_smul, show (9 : ℚ) * (5591040 : ℚ) = (50319360 : ℚ) by norm_num]
  have hrec := congrArg ((50319360 : ℚ) • ·) (C3_moment_eq 6)
  rw [hrec, ← mul_smul_comm, Finset.smul_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.smul_sum,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, mul_add]
  have h3 : ∀ (c s1 s2 s3 : ℚ) (f1 f2 f3 : PowerSeries ℚ),
      eulerProd ^ 2 * ((c * (s1 * s2 * s3)) • (f1 * f2 * f3)) =
      c • (eulerProd ^ 2 * ((s1 • f1) * (s2 • f2) * (s3 • f3))) := fun c s1 s2 s3 f1 f2 f3 => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have htr : ∀ (q : ℚ) (c : ℤ), q = (c : ℚ) → ∀ (p1 p2 p3 : P3Z),
      q • (eulerProd ^ 2 * ((evalP3 E2 E4 E6 p1 * partGF) * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF))) =
      evalP3 E2 E4 E6 (p3zScale c (p3zMul (p3zMul p1 p2) p3)) * partGF := fun q c hq p1 p2 p3 => by
    rw [evalP3_scale, evalP3_mul, evalP3_mul, smul_eq_intCast_mul q c hq]
    calc (c : PowerSeries ℚ) * (eulerProd ^ 2 * (evalP3 E2 E4 E6 p1 * partGF * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF)))
        = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * (eulerProd ^ 2 * (partGF * partGF * partGF)) := by ring
      _ = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * partGF := by rw [euler2_partGF3]
  have hc0 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 0 * crankMoment 6))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_6)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (1 : ℚ) * (50319360 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_6_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_0 mP3Z_6
  have hc1 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 1 * crankMoment 5))) =
      evalP3 E2 E4 E6 (p3zScale (2730) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_5)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) = (2730 : ℚ) * ((1 : ℚ) * (12 : ℚ) * (101376 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_5_p3]; exact htr (2730) (2730) (by norm_num) mP3Z_0 mP3Z_1 mP3Z_5
  have hc2 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 2 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_4)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((1 : ℚ) * (240 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_0 mP3Z_2 mP3Z_4
  have hc3 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 3 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (2860) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_3)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (2860 : ℚ) * ((1 : ℚ) * (4032 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3]; exact htr (2860) (2860) (by norm_num) mP3Z_0 mP3Z_3 mP3Z_3
  have hc4 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 4 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_0 mP3Z_4) mP3Z_2)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((1 : ℚ) * (34560 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_0 mP3Z_4 mP3Z_2
  have hc5 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 5 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (2730) (p3zMul (p3zMul mP3Z_0 mP3Z_5) mP3Z_1)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (2730 : ℚ) * ((1 : ℚ) * (101376 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_5_p3]; exact htr (2730) (2730) (by norm_num) mP3Z_0 mP3Z_5 mP3Z_1
  have hc6 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 6 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_6) mP3Z_0)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (50319360 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_6_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_6 mP3Z_0
  have hc7 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 0 * crankMoment 5))) =
      evalP3 E2 E4 E6 (p3zScale (2730) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_5)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) = (2730 : ℚ) * ((12 : ℚ) * (1 : ℚ) * (101376 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_5_p3]; exact htr (2730) (2730) (by norm_num) mP3Z_1 mP3Z_0 mP3Z_5
  have hc8 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 1 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (30030) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_4)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (30030 : ℚ) * ((12 : ℚ) * (12 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_4_p3]; exact htr (30030) (30030) (by norm_num) mP3Z_1 mP3Z_1 mP3Z_4
  have hc9 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 2 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (60060) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_3)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (60060 : ℚ) * ((12 : ℚ) * (240 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (60060) (60060) (by norm_num) mP3Z_1 mP3Z_2 mP3Z_3
  have hc10 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 3 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (60060) (p3zMul (p3zMul mP3Z_1 mP3Z_3) mP3Z_2)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (60060 : ℚ) * ((12 : ℚ) * (4032 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (60060) (60060) (by norm_num) mP3Z_1 mP3Z_3 mP3Z_2
  have hc11 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 4 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (30030) (p3zMul (p3zMul mP3Z_1 mP3Z_4) mP3Z_1)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (30030 : ℚ) * ((12 : ℚ) * (34560 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_4_p3]; exact htr (30030) (30030) (by norm_num) mP3Z_1 mP3Z_4 mP3Z_1
  have hc12 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 5 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (2730) (p3zMul (p3zMul mP3Z_1 mP3Z_5) mP3Z_0)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (2730 : ℚ) * ((12 : ℚ) * (101376 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_5_p3]; exact htr (2730) (2730) (by norm_num) mP3Z_1 mP3Z_5 mP3Z_0
  have hc13 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 0 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_4)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((240 : ℚ) * (1 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_2 mP3Z_0 mP3Z_4
  have hc14 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 1 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (60060) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_3)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (60060 : ℚ) * ((240 : ℚ) * (12 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (60060) (60060) (by norm_num) mP3Z_2 mP3Z_1 mP3Z_3
  have hc15 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 2 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (126126) (p3zMul (p3zMul mP3Z_2 mP3Z_2) mP3Z_2)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (126126 : ℚ) * ((240 : ℚ) * (240 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_2_p3]; exact htr (126126) (126126) (by norm_num) mP3Z_2 mP3Z_2 mP3Z_2
  have hc16 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 3 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (60060) (p3zMul (p3zMul mP3Z_2 mP3Z_3) mP3Z_1)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (60060 : ℚ) * ((240 : ℚ) * (4032 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (60060) (60060) (by norm_num) mP3Z_2 mP3Z_3 mP3Z_1
  have hc17 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 4 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_2 mP3Z_4) mP3Z_0)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((240 : ℚ) * (34560 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_2 mP3Z_4 mP3Z_0
  have hc18 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 0 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (2860) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_3)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (2860 : ℚ) * ((4032 : ℚ) * (1 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3]; exact htr (2860) (2860) (by norm_num) mP3Z_3 mP3Z_0 mP3Z_3
  have hc19 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 1 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (60060) (p3zMul (p3zMul mP3Z_3 mP3Z_1) mP3Z_2)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (60060 : ℚ) * ((4032 : ℚ) * (12 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (60060) (60060) (by norm_num) mP3Z_3 mP3Z_1 mP3Z_2
  have hc20 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 2 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (60060) (p3zMul (p3zMul mP3Z_3 mP3Z_2) mP3Z_1)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (60060 : ℚ) * ((4032 : ℚ) * (240 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (60060) (60060) (by norm_num) mP3Z_3 mP3Z_2 mP3Z_1
  have hc21 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 3 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (2860) (p3zMul (p3zMul mP3Z_3 mP3Z_3) mP3Z_0)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (2860 : ℚ) * ((4032 : ℚ) * (4032 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3]; exact htr (2860) (2860) (by norm_num) mP3Z_3 mP3Z_3 mP3Z_0
  have hc22 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 0 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_4 mP3Z_0) mP3Z_2)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((34560 : ℚ) * (1 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_4 mP3Z_0 mP3Z_2
  have hc23 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 1 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (30030) (p3zMul (p3zMul mP3Z_4 mP3Z_1) mP3Z_1)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (30030 : ℚ) * ((34560 : ℚ) * (12 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_4_p3]; exact htr (30030) (30030) (by norm_num) mP3Z_4 mP3Z_1 mP3Z_1
  have hc24 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 2 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_4 mP3Z_2) mP3Z_0)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((34560 : ℚ) * (240 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_4 mP3Z_2 mP3Z_0
  have hc25 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 5 * crankMoment 0 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (2730) (p3zMul (p3zMul mP3Z_5 mP3Z_0) mP3Z_1)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (2730 : ℚ) * ((101376 : ℚ) * (1 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_5_p3]; exact htr (2730) (2730) (by norm_num) mP3Z_5 mP3Z_0 mP3Z_1
  have hc26 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 5 * crankMoment 1 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (2730) (p3zMul (p3zMul mP3Z_5 mP3Z_1) mP3Z_0)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (2730 : ℚ) * ((101376 : ℚ) * (12 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_5_p3]; exact htr (2730) (2730) (by norm_num) mP3Z_5 mP3Z_1 mP3Z_0
  have hc27 : eulerProd ^ 2 * ((50319360 : ℚ) • ((((12 : ℕ).factorial : ℚ) / (((12 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 6 * crankMoment 0 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_6 mP3Z_0) mP3Z_0)) * partGF := by
    have hsc : (50319360 : ℚ) * (((12 : ℕ).factorial : ℚ) / (((12 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((50319360 : ℚ) * (1 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_6_p3]; exact htr (1) (1) (by norm_num) mP3Z_6 mP3Z_0 mP3Z_0
  simp only [Nat.reduceSub, Nat.reduceMul]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) c3Chk_6_eq
  dsimp only [c3Chk_6_L, c3Chk_6_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (9) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]; abel
private def c3Chk_7_L : P3Z := p3zScale (27) c3P3Z_7
private def c3Chk_7_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_7)) (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_6))) (p3zScale (273) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_5))) (p3zScale (143) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_4))) (p3zScale (143) (p3zMul (p3zMul mP3Z_0 mP3Z_4) mP3Z_3))) (p3zScale (273) (p3zMul (p3zMul mP3Z_0 mP3Z_5) mP3Z_2))) (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_6) mP3Z_1))) (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_7) mP3Z_0))) (p3zScale (1) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_6))) (p3zScale (2730) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_5))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_4))) (p3zScale (2860) (p3zMul (p3zMul mP3Z_1 mP3Z_3) mP3Z_3))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_1 mP3Z_4) mP3Z_2))) (p3zScale (2730) (p3zMul (p3zMul mP3Z_1 mP3Z_5) mP3Z_1))) (p3zScale (1) (p3zMul (p3zMul mP3Z_1 mP3Z_6) mP3Z_0))) (p3zScale (273) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_5))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_4))) (p3zScale (6006) (p3zMul (p3zMul mP3Z_2 mP3Z_2) mP3Z_3))) (p3zScale (6006) (p3zMul (p3zMul mP3Z_2 mP3Z_3) mP3Z_2))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_2 mP3Z_4) mP3Z_1))) (p3zScale (273) (p3zMul (p3zMul mP3Z_2 mP3Z_5) mP3Z_0))) (p3zScale (143) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_4))) (p3zScale (2860) (p3zMul (p3zMul mP3Z_3 mP3Z_1) mP3Z_3))) (p3zScale (6006) (p3zMul (p3zMul mP3Z_3 mP3Z_2) mP3Z_2))) (p3zScale (2860) (p3zMul (p3zMul mP3Z_3 mP3Z_3) mP3Z_1))) (p3zScale (143) (p3zMul (p3zMul mP3Z_3 mP3Z_4) mP3Z_0))) (p3zScale (143) (p3zMul (p3zMul mP3Z_4 mP3Z_0) mP3Z_3))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_4 mP3Z_1) mP3Z_2))) (p3zScale (3003) (p3zMul (p3zMul mP3Z_4 mP3Z_2) mP3Z_1))) (p3zScale (143) (p3zMul (p3zMul mP3Z_4 mP3Z_3) mP3Z_0))) (p3zScale (273) (p3zMul (p3zMul mP3Z_5 mP3Z_0) mP3Z_2))) (p3zScale (2730) (p3zMul (p3zMul mP3Z_5 mP3Z_1) mP3Z_1))) (p3zScale (273) (p3zMul (p3zMul mP3Z_5 mP3Z_2) mP3Z_0))) (p3zScale (1) (p3zMul (p3zMul mP3Z_6 mP3Z_0) mP3Z_1))) (p3zScale (1) (p3zMul (p3zMul mP3Z_6 mP3Z_1) mP3Z_0))) (p3zScale (1) (p3zMul (p3zMul mP3Z_7 mP3Z_0) mP3Z_0))
set_option maxHeartbeats 1600000 in
omit [Fact Prem] in
private lemma c3Chk_7_eq : c3Chk_7_L = c3Chk_7_R := by decide
lemma C3_moment_7_p3 : (245760 : ℚ) • C3_moment 7 = evalP3 E2 E4 E6 c3P3Z_7 * partGF := by
  apply smul_cancel_q (c := (27 : ℚ)) (by norm_num)
  rw [smul_smul, show (27 : ℚ) * (245760 : ℚ) = (6635520 : ℚ) by norm_num]
  have hrec := congrArg ((6635520 : ℚ) • ·) (C3_moment_eq 7)
  rw [hrec, ← mul_smul_comm, Finset.smul_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.smul_sum,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, mul_add]
  have h3 : ∀ (c s1 s2 s3 : ℚ) (f1 f2 f3 : PowerSeries ℚ),
      eulerProd ^ 2 * ((c * (s1 * s2 * s3)) • (f1 * f2 * f3)) =
      c • (eulerProd ^ 2 * ((s1 • f1) * (s2 • f2) * (s3 • f3))) := fun c s1 s2 s3 f1 f2 f3 => by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have htr : ∀ (q : ℚ) (c : ℤ), q = (c : ℚ) → ∀ (p1 p2 p3 : P3Z),
      q • (eulerProd ^ 2 * ((evalP3 E2 E4 E6 p1 * partGF) * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF))) =
      evalP3 E2 E4 E6 (p3zScale c (p3zMul (p3zMul p1 p2) p3)) * partGF := fun q c hq p1 p2 p3 => by
    rw [evalP3_scale, evalP3_mul, evalP3_mul, smul_eq_intCast_mul q c hq]
    calc (c : PowerSeries ℚ) * (eulerProd ^ 2 * (evalP3 E2 E4 E6 p1 * partGF * (evalP3 E2 E4 E6 p2 * partGF) * (evalP3 E2 E4 E6 p3 * partGF)))
        = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * (eulerProd ^ 2 * (partGF * partGF * partGF)) := by ring
      _ = (c : PowerSeries ℚ) * (evalP3 E2 E4 E6 p1 * evalP3 E2 E4 E6 p2 * evalP3 E2 E4 E6 p3) * partGF := by rw [euler2_partGF3]
  have hc0 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((14 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 0 * crankMoment 7))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_0) mP3Z_7)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((14 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (1 : ℚ) * (6635520 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_7_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_0 mP3Z_7
  have hc1 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 1 * crankMoment 6))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_1) mP3Z_6)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (12 : ℚ) * (50319360 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_6_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_1 mP3Z_6
  have hc2 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 2 * crankMoment 5))) =
      evalP3 E2 E4 E6 (p3zScale (273) (p3zMul (p3zMul mP3Z_0 mP3Z_2) mP3Z_5)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) = (273 : ℚ) * ((1 : ℚ) * (240 : ℚ) * (101376 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_5_p3]; exact htr (273) (273) (by norm_num) mP3Z_0 mP3Z_2 mP3Z_5
  have hc3 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 3 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (143) (p3zMul (p3zMul mP3Z_0 mP3Z_3) mP3Z_4)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (143 : ℚ) * ((1 : ℚ) * (4032 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3, crankMoment_4_p3]; exact htr (143) (143) (by norm_num) mP3Z_0 mP3Z_3 mP3Z_4
  have hc4 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 4 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (143) (p3zMul (p3zMul mP3Z_0 mP3Z_4) mP3Z_3)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (143 : ℚ) * ((1 : ℚ) * (34560 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3, crankMoment_4_p3]; exact htr (143) (143) (by norm_num) mP3Z_0 mP3Z_4 mP3Z_3
  have hc5 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 5 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (273) (p3zMul (p3zMul mP3Z_0 mP3Z_5) mP3Z_2)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (273 : ℚ) * ((1 : ℚ) * (101376 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_5_p3]; exact htr (273) (273) (by norm_num) mP3Z_0 mP3Z_5 mP3Z_2
  have hc6 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 6 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_6) mP3Z_1)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (50319360 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_6_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_6 mP3Z_1
  have hc7 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((14 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 0 * crankMoment 7 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_0 mP3Z_7) mP3Z_0)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((0 : ℕ).factorial : ℚ) * ((14 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((1 : ℚ) * (6635520 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_7_p3]; exact htr (1) (1) (by norm_num) mP3Z_0 mP3Z_7 mP3Z_0
  have hc8 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 0 * crankMoment 6))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_1 mP3Z_0) mP3Z_6)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((12 : ℚ) * (1 : ℚ) * (50319360 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_6_p3]; exact htr (1) (1) (by norm_num) mP3Z_1 mP3Z_0 mP3Z_6
  have hc9 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 1 * crankMoment 5))) =
      evalP3 E2 E4 E6 (p3zScale (2730) (p3zMul (p3zMul mP3Z_1 mP3Z_1) mP3Z_5)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) = (2730 : ℚ) * ((12 : ℚ) * (12 : ℚ) * (101376 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_5_p3]; exact htr (2730) (2730) (by norm_num) mP3Z_1 mP3Z_1 mP3Z_5
  have hc10 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 2 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_1 mP3Z_2) mP3Z_4)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((12 : ℚ) * (240 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_1 mP3Z_2 mP3Z_4
  have hc11 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 3 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (2860) (p3zMul (p3zMul mP3Z_1 mP3Z_3) mP3Z_3)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (2860 : ℚ) * ((12 : ℚ) * (4032 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (2860) (2860) (by norm_num) mP3Z_1 mP3Z_3 mP3Z_3
  have hc12 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 4 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_1 mP3Z_4) mP3Z_2)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((12 : ℚ) * (34560 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_1 mP3Z_4 mP3Z_2
  have hc13 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 5 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (2730) (p3zMul (p3zMul mP3Z_1 mP3Z_5) mP3Z_1)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (2730 : ℚ) * ((12 : ℚ) * (101376 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_5_p3]; exact htr (2730) (2730) (by norm_num) mP3Z_1 mP3Z_5 mP3Z_1
  have hc14 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 1 * crankMoment 6 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_1 mP3Z_6) mP3Z_0)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((2 : ℕ).factorial : ℚ) * ((12 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((12 : ℚ) * (50319360 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_6_p3]; exact htr (1) (1) (by norm_num) mP3Z_1 mP3Z_6 mP3Z_0
  have hc15 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 0 * crankMoment 5))) =
      evalP3 E2 E4 E6 (p3zScale (273) (p3zMul (p3zMul mP3Z_2 mP3Z_0) mP3Z_5)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ))) = (273 : ℚ) * ((240 : ℚ) * (1 : ℚ) * (101376 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_5_p3]; exact htr (273) (273) (by norm_num) mP3Z_2 mP3Z_0 mP3Z_5
  have hc16 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 1 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_2 mP3Z_1) mP3Z_4)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((240 : ℚ) * (12 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_2 mP3Z_1 mP3Z_4
  have hc17 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 2 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (6006) (p3zMul (p3zMul mP3Z_2 mP3Z_2) mP3Z_3)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (6006 : ℚ) * ((240 : ℚ) * (240 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (6006) (6006) (by norm_num) mP3Z_2 mP3Z_2 mP3Z_3
  have hc18 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 3 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (6006) (p3zMul (p3zMul mP3Z_2 mP3Z_3) mP3Z_2)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (6006 : ℚ) * ((240 : ℚ) * (4032 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (6006) (6006) (by norm_num) mP3Z_2 mP3Z_3 mP3Z_2
  have hc19 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 4 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_2 mP3Z_4) mP3Z_1)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((240 : ℚ) * (34560 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_2 mP3Z_4 mP3Z_1
  have hc20 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 2 * crankMoment 5 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (273) (p3zMul (p3zMul mP3Z_2 mP3Z_5) mP3Z_0)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((4 : ℕ).factorial : ℚ) * ((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (273 : ℚ) * ((240 : ℚ) * (101376 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_5_p3]; exact htr (273) (273) (by norm_num) mP3Z_2 mP3Z_5 mP3Z_0
  have hc21 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 0 * crankMoment 4))) =
      evalP3 E2 E4 E6 (p3zScale (143) (p3zMul (p3zMul mP3Z_3 mP3Z_0) mP3Z_4)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ))) = (143 : ℚ) * ((4032 : ℚ) * (1 : ℚ) * (34560 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3, crankMoment_4_p3]; exact htr (143) (143) (by norm_num) mP3Z_3 mP3Z_0 mP3Z_4
  have hc22 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 1 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (2860) (p3zMul (p3zMul mP3Z_3 mP3Z_1) mP3Z_3)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (2860 : ℚ) * ((4032 : ℚ) * (12 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (2860) (2860) (by norm_num) mP3Z_3 mP3Z_1 mP3Z_3
  have hc23 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 2 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (6006) (p3zMul (p3zMul mP3Z_3 mP3Z_2) mP3Z_2)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (6006 : ℚ) * ((4032 : ℚ) * (240 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_2_p3, crankMoment_3_p3]; exact htr (6006) (6006) (by norm_num) mP3Z_3 mP3Z_2 mP3Z_2
  have hc24 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 3 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (2860) (p3zMul (p3zMul mP3Z_3 mP3Z_3) mP3Z_1)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (2860 : ℚ) * ((4032 : ℚ) * (4032 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_3_p3]; exact htr (2860) (2860) (by norm_num) mP3Z_3 mP3Z_3 mP3Z_1
  have hc25 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 3 * crankMoment 4 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (143) (p3zMul (p3zMul mP3Z_3 mP3Z_4) mP3Z_0)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((6 : ℕ).factorial : ℚ) * ((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (143 : ℚ) * ((4032 : ℚ) * (34560 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3, crankMoment_4_p3]; exact htr (143) (143) (by norm_num) mP3Z_3 mP3Z_4 mP3Z_0
  have hc26 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 0 * crankMoment 3))) =
      evalP3 E2 E4 E6 (p3zScale (143) (p3zMul (p3zMul mP3Z_4 mP3Z_0) mP3Z_3)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ))) = (143 : ℚ) * ((34560 : ℚ) * (1 : ℚ) * (4032 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3, crankMoment_4_p3]; exact htr (143) (143) (by norm_num) mP3Z_4 mP3Z_0 mP3Z_3
  have hc27 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 1 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_4 mP3Z_1) mP3Z_2)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((34560 : ℚ) * (12 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_4 mP3Z_1 mP3Z_2
  have hc28 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 2 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (3003) (p3zMul (p3zMul mP3Z_4 mP3Z_2) mP3Z_1)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (3003 : ℚ) * ((34560 : ℚ) * (240 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_2_p3, crankMoment_4_p3]; exact htr (3003) (3003) (by norm_num) mP3Z_4 mP3Z_2 mP3Z_1
  have hc29 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 4 * crankMoment 3 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (143) (p3zMul (p3zMul mP3Z_4 mP3Z_3) mP3Z_0)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((8 : ℕ).factorial : ℚ) * ((6 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (143 : ℚ) * ((34560 : ℚ) * (4032 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_3_p3, crankMoment_4_p3]; exact htr (143) (143) (by norm_num) mP3Z_4 mP3Z_3 mP3Z_0
  have hc30 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) • (crankMoment 5 * crankMoment 0 * crankMoment 2))) =
      evalP3 E2 E4 E6 (p3zScale (273) (p3zMul (p3zMul mP3Z_5 mP3Z_0) mP3Z_2)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ))) = (273 : ℚ) * ((101376 : ℚ) * (1 : ℚ) * (240 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_5_p3]; exact htr (273) (273) (by norm_num) mP3Z_5 mP3Z_0 mP3Z_2
  have hc31 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 5 * crankMoment 1 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (2730) (p3zMul (p3zMul mP3Z_5 mP3Z_1) mP3Z_1)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (2730 : ℚ) * ((101376 : ℚ) * (12 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_1_p3, crankMoment_5_p3]; exact htr (2730) (2730) (by norm_num) mP3Z_5 mP3Z_1 mP3Z_1
  have hc32 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 5 * crankMoment 2 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (273) (p3zMul (p3zMul mP3Z_5 mP3Z_2) mP3Z_0)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((10 : ℕ).factorial : ℚ) * ((4 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (273 : ℚ) * ((101376 : ℚ) * (240 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_2_p3, crankMoment_5_p3]; exact htr (273) (273) (by norm_num) mP3Z_5 mP3Z_2 mP3Z_0
  have hc33 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((12 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) • (crankMoment 6 * crankMoment 0 * crankMoment 1))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_6 mP3Z_0) mP3Z_1)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((12 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((50319360 : ℚ) * (1 : ℚ) * (12 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_6_p3]; exact htr (1) (1) (by norm_num) mP3Z_6 mP3Z_0 mP3Z_1
  have hc34 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((12 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 6 * crankMoment 1 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_6 mP3Z_1) mP3Z_0)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((12 : ℕ).factorial : ℚ) * ((2 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((50319360 : ℚ) * (12 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_1_p3, crankMoment_6_p3]; exact htr (1) (1) (by norm_num) mP3Z_6 mP3Z_1 mP3Z_0
  have hc35 : eulerProd ^ 2 * ((6635520 : ℚ) • ((((14 : ℕ).factorial : ℚ) / (((14 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) • (crankMoment 7 * crankMoment 0 * crankMoment 0))) =
      evalP3 E2 E4 E6 (p3zScale (1) (p3zMul (p3zMul mP3Z_7 mP3Z_0) mP3Z_0)) * partGF := by
    have hsc : (6635520 : ℚ) * (((14 : ℕ).factorial : ℚ) / (((14 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ) * ((0 : ℕ).factorial : ℚ))) = (1 : ℚ) * ((6635520 : ℚ) * (1 : ℚ) * (1 : ℚ)) := by norm_num [Nat.factorial]
    rw [smul_smul, hsc,
      h3, crankMoment_0_p3, crankMoment_7_p3]; exact htr (1) (1) (by norm_num) mP3Z_7 mP3Z_0 mP3Z_0
  simp only [Nat.reduceSub, Nat.reduceMul]
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) c3Chk_7_eq
  dsimp only [c3Chk_7_L, c3Chk_7_R] at hev
  simp only [evalP3_add, evalP3_scale, evalP3_mul] at hev ⊢
  conv_rhs => rw [smul_eq_intCast_mul _ (27) (by norm_num), ← mul_assoc, hev]
  simp only [add_mul, mul_assoc]; abel
omit [Fact Prem] in
private lemma deltaPS_iter_smul (r : ℕ) (c : ℚ) (f : PowerSeries ℚ) :
    deltaPS^[r] (c • f) = c • deltaPS^[r] f := by
  induction r with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, deltaPS_smul]
omit [Fact Prem] in
private lemma deltaPS_iter_add (r : ℕ) (f g : PowerSeries ℚ) :
    deltaPS^[r] (f + g) = deltaPS^[r] f + deltaPS^[r] g := by
  induction r with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, deltaPS_add]
omit [Fact Prem] in
lemma rankMoment_0_p3 : (1 : ℚ) • rankMoment 0 = evalP3 E2 E4 E6 nP3Z_0 * partGF := by
  simp [rankMoment_zero, nP3Z_0, evalP3]
omit [Fact Prem] in
lemma rankMoment_1_p3 : (1 : ℚ) • rankMoment 1 = evalP3 E2 E4 E6 nP3Z_1 * partGF + rankMoment 1 := by
  simp [nP3Z_1, evalP3]
private def nChk_2_L : P3Z := p3zScale (3) nP3Z_2
private def nChk_2_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zScale (3) c3P3Z_2) (p3zScale (-360) (p3zDeltaP24 nP3Z_1))) (p3zScale (-60) (p3zDeltaP24 nP3Z_0))) (p3zScale (720) nP3Z_1)
omit [Fact Prem] in
private lemma nChk_2_eq : nChk_2_L = nChk_2_R := by decide
lemma rankMoment_2_p3 : (240 : ℚ) • rankMoment 2 = evalP3 E2 E4 E6 nP3Z_2 * partGF + (240 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
  apply smul_cancel_q (c := (3 : ℚ)) (by norm_num)
  rw [smul_smul, show (3 : ℚ) * (240 : ℚ) = (240 : ℚ) * (((2 - 1 : ℕ) : ℚ) * (2 * ((2 : ℕ) : ℚ) - 1)) by norm_num]
  have hrec := congrArg ((240 : ℚ) • ·) (rankMoment_rec 2 (by omega))
  rw [smul_smul] at hrec; rw [hrec, smul_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  rw [Finset.Icc_self, Finset.sum_singleton]
  have hC3 : (240 : ℚ) • C3_moment 2 = evalP3 E2 E4 E6 (p3zScale (3) c3P3Z_2) * partGF := by
    rw [show (240 : ℚ) = (3 : ℚ) * (80 : ℚ) by norm_num, ← smul_smul,
      C3_moment_2_p3, evalP3_scale, smul_eq_intCast_mul _ (3) (by norm_num), mul_assoc]
  have hd1 : (240 : ℚ) • ((6 * (((2 * 2).choose (2 * 1) : ℕ) : ℚ)) • deltaPS (rankMoment (2 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (360) (p3zDeltaP24 nP3Z_1)) * partGF + (8640 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (240 : ℚ) * (6 * ((((2 * 2 : ℕ).choose (2 * 1 : ℕ) : ℕ) : ℚ))) = (8640 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 2 - 1 = 1 by omega]
    rw [nP3Z_1, show p3zDeltaP24 [] = [] from rfl, p3zScale_nil, evalP3, zero_mul, zero_add, one_smul, Function.iterate_one]
  have hd2 : (240 : ℚ) • ((6 * (((2 * 2).choose (2 * 2) : ℕ) : ℚ)) • deltaPS (rankMoment (2 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (60) (p3zDeltaP24 nP3Z_0)) * partGF := by
    have hsc : (240 : ℚ) * (6 * ((((2 * 2 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ))) = (60 : ℚ) * 24 := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 2 - 2 = 0 by omega,
      ← smul_smul, show rankMoment 0 = evalP3 E2 E4 E6 nP3Z_0 * partGF by simpa using rankMoment_0_p3,
      evalP3_deltaP24, evalP3_scale, smul_eq_intCast_mul _ (60) (by norm_num), mul_assoc]
  have hn2 : (240 : ℚ) • (((((2 * 2).choose (2 * 2) : ℕ) : ℚ) - (((2 * 2).choose (2 * 2 - 1) : ℕ) : ℚ)) • rankMoment (2 - 2 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-720) nP3Z_1) * partGF + (-720 : ℚ) • (rankMoment 1) := by
    have hsc : (240 : ℚ) * ((((2 * 2 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ) - (((2 * 2 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (-720 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 2 - 2 + 1 = 1 by omega]
    rw [nP3Z_1, p3zScale_nil, evalP3, zero_mul, zero_add]
  rw [hC3, hd1, hd2, hn2]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) nChk_2_eq
  dsimp only [nChk_2_L, nChk_2_R] at hev
  simp only [evalP3_add, evalP3_scale] at hev ⊢
  conv_rhs => rw [smul_add, smul_smul, smul_eq_intCast_mul _ (3) (by norm_num), ← mul_assoc]
  have hN2 : (720 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) =
      -((8640 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1))) - ((-720 : ℚ) • (rankMoment 1)) := by
    simp only [smul_add, ← C_mul_eq_smul]; norm_num; simp only [map_ofNat]; ring
  conv_rhs => rw [show (3 : ℚ) * (240 : ℚ) = (720 : ℚ) by norm_num, hN2, hev]
  simp only [add_mul, Int.cast_neg, Int.cast_ofNat]; ring
private def nChk_3_L : P3Z := p3zScale (20) nP3Z_3
private def nChk_3_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (1) c3P3Z_3) (p3zScale (-21) (p3zDeltaP24 nP3Z_2))) (p3zScale (-5040) (p3zDeltaP24 nP3Z_1))) (p3zScale (-336) (p3zDeltaP24 nP3Z_0))) (p3zScale (28) nP3Z_2)) (p3zScale (6720) nP3Z_1)
omit [Fact Prem] in
private lemma nChk_3_eq : nChk_3_L = nChk_3_R := by decide
lemma rankMoment_3_p3 : (672 : ℚ) • rankMoment 3 = evalP3 E2 E4 E6 nP3Z_3 * partGF + (672 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
  apply smul_cancel_q (c := (20 : ℚ)) (by norm_num)
  rw [smul_smul, show (20 : ℚ) * (672 : ℚ) = (1344 : ℚ) * (((3 - 1 : ℕ) : ℚ) * (2 * ((3 : ℕ) : ℚ) - 1)) by norm_num]
  have hrec := congrArg ((1344 : ℚ) • ·) (rankMoment_rec 3 (by omega))
  rw [smul_smul] at hrec; rw [hrec, smul_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 3)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  have hC3 : (1344 : ℚ) • C3_moment 3 = evalP3 E2 E4 E6 (p3zScale (1) c3P3Z_3) * partGF := by
    rw [show (1344 : ℚ) = (1 : ℚ) * (1344 : ℚ) by norm_num, ← smul_smul,
      C3_moment_3_p3, evalP3_scale, smul_eq_intCast_mul _ (1) (by norm_num), mul_assoc]
  have hd1 : (1344 : ℚ) • ((6 * (((2 * 3).choose (2 * 1) : ℕ) : ℚ)) • deltaPS (rankMoment (3 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (21) (p3zDeltaP24 nP3Z_2)) * partGF + (120960 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
    have hsc : (1344 : ℚ) * (6 * ((((2 * 3 : ℕ).choose (2 * 1 : ℕ) : ℕ) : ℚ))) = (120960 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 3 - 1 = 2 by omega]
    have hdm := congrArg deltaPS rankMoment_2_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((21 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (21 : ℚ) * 24 * (240 : ℚ) = (120960 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (21 : ℚ) * 24 * (240 : ℚ) = (120960 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (21) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd2 : (1344 : ℚ) • ((6 * (((2 * 3).choose (2 * 2) : ℕ) : ℚ)) • deltaPS (rankMoment (3 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (5040) (p3zDeltaP24 nP3Z_1)) * partGF + (120960 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (1344 : ℚ) * (6 * ((((2 * 3 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ))) = (120960 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 3 - 2 = 1 by omega]
    rw [nP3Z_1, show p3zDeltaP24 [] = [] from rfl, p3zScale_nil, evalP3, zero_mul, zero_add, one_smul, Function.iterate_one]
  have hd3 : (1344 : ℚ) • ((6 * (((2 * 3).choose (2 * 3) : ℕ) : ℚ)) • deltaPS (rankMoment (3 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (336) (p3zDeltaP24 nP3Z_0)) * partGF := by
    have hsc : (1344 : ℚ) * (6 * ((((2 * 3 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ))) = (336 : ℚ) * 24 := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 3 - 3 = 0 by omega,
      ← smul_smul, show rankMoment 0 = evalP3 E2 E4 E6 nP3Z_0 * partGF by simpa using rankMoment_0_p3,
      evalP3_deltaP24, evalP3_scale, smul_eq_intCast_mul _ (336) (by norm_num), mul_assoc]
  have hn2 : (1344 : ℚ) • (((((2 * 3).choose (2 * 2) : ℕ) : ℚ) - (((2 * 3).choose (2 * 2 - 1) : ℕ) : ℚ)) • rankMoment (3 - 2 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-28) nP3Z_2) * partGF + (-6720 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (1344 : ℚ) * ((((2 * 3 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ) - (((2 * 3 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (-28 : ℚ) * (240 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 3 - 2 + 1 = 2 by omega,
      ← smul_smul, rankMoment_2_p3, smul_add, smul_smul,
      show (-28 : ℚ) * (240 : ℚ) = (-6720 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (-28) (by norm_num), mul_assoc]
  have hn3 : (1344 : ℚ) • (((((2 * 3).choose (2 * 3) : ℕ) : ℚ) - (((2 * 3).choose (2 * 3 - 1) : ℕ) : ℚ)) • rankMoment (3 - 3 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-6720) nP3Z_1) * partGF + (-6720 : ℚ) • (rankMoment 1) := by
    have hsc : (1344 : ℚ) * ((((2 * 3 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ) - (((2 * 3 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (-6720 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 3 - 3 + 1 = 1 by omega]
    rw [nP3Z_1, p3zScale_nil, evalP3, zero_mul, zero_add]
  rw [hC3, hd1, hd2, hd3, hn2, hn3]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) nChk_3_eq
  dsimp only [nChk_3_L, nChk_3_R] at hev
  simp only [evalP3_add, evalP3_scale] at hev ⊢
  conv_rhs => rw [smul_add, smul_smul, smul_eq_intCast_mul _ (20) (by norm_num), ← mul_assoc]
  have hN2 : (13440 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) =
      -((120960 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) + (120960 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1))) - ((-6720 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) + (-6720 : ℚ) • (rankMoment 1)) := by
    simp only [smul_add, ← C_mul_eq_smul]; norm_num; simp only [map_ofNat]; ring
  conv_rhs => rw [show (20 : ℚ) * (672 : ℚ) = (13440 : ℚ) by norm_num, hN2, hev]
  simp only [add_mul, Int.cast_neg, Int.cast_ofNat]; ring
private def nChk_4_L : P3Z := p3zScale (21) nP3Z_4
private def nChk_4_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (3) c3P3Z_4) (p3zScale (-120) (p3zDeltaP24 nP3Z_3))) (p3zScale (-840) (p3zDeltaP24 nP3Z_2))) (p3zScale (-80640) (p3zDeltaP24 nP3Z_1))) (p3zScale (-2880) (p3zDeltaP24 nP3Z_0))) (p3zScale (-240) nP3Z_3)) (p3zScale (1344) nP3Z_2)) (p3zScale (80640) nP3Z_1)
omit [Fact Prem] in
private lemma nChk_4_eq : nChk_4_L = nChk_4_R := by decide
lemma rankMoment_4_p3 : (11520 : ℚ) • rankMoment 4 = evalP3 E2 E4 E6 nP3Z_4 * partGF + (11520 : ℚ) • (rankMoment 1 + (-36 : ℚ) • deltaPS^[1] (rankMoment 1) + (360 : ℚ) • deltaPS^[2] (rankMoment 1) + (-864 : ℚ) • deltaPS^[3] (rankMoment 1)) := by
  apply smul_cancel_q (c := (21 : ℚ)) (by norm_num)
  rw [smul_smul, show (21 : ℚ) * (11520 : ℚ) = (11520 : ℚ) * (((4 - 1 : ℕ) : ℚ) * (2 * ((4 : ℕ) : ℚ) - 1)) by norm_num]
  have hrec := congrArg ((11520 : ℚ) • ·) (rankMoment_rec 4 (by omega))
  rw [smul_smul] at hrec; rw [hrec, smul_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 3)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  have hC3 : (11520 : ℚ) • C3_moment 4 = evalP3 E2 E4 E6 (p3zScale (3) c3P3Z_4) * partGF := by
    rw [show (11520 : ℚ) = (3 : ℚ) * (3840 : ℚ) by norm_num, ← smul_smul,
      C3_moment_4_p3, evalP3_scale, smul_eq_intCast_mul _ (3) (by norm_num), mul_assoc]
  have hd1 : (11520 : ℚ) • ((6 * (((2 * 4).choose (2 * 1) : ℕ) : ℚ)) • deltaPS (rankMoment (4 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (120) (p3zDeltaP24 nP3Z_3)) * partGF + (1935360 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-24 : ℚ) • deltaPS^[2] (rankMoment 1) + (108 : ℚ) • deltaPS^[3] (rankMoment 1)) := by
    have hsc : (11520 : ℚ) * (6 * ((((2 * 4 : ℕ).choose (2 * 1 : ℕ) : ℕ) : ℚ))) = (1935360 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 4 - 1 = 3 by omega]
    have hdm := congrArg deltaPS rankMoment_3_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((120 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (120 : ℚ) * 24 * (672 : ℚ) = (1935360 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (120 : ℚ) * 24 * (672 : ℚ) = (1935360 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (120) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd2 : (11520 : ℚ) • ((6 * (((2 * 4).choose (2 * 2) : ℕ) : ℚ)) • deltaPS (rankMoment (4 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (840) (p3zDeltaP24 nP3Z_2)) * partGF + (4838400 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
    have hsc : (11520 : ℚ) * (6 * ((((2 * 4 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ))) = (4838400 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 4 - 2 = 2 by omega]
    have hdm := congrArg deltaPS rankMoment_2_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((840 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (840 : ℚ) * 24 * (240 : ℚ) = (4838400 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (840 : ℚ) * 24 * (240 : ℚ) = (4838400 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (840) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd3 : (11520 : ℚ) • ((6 * (((2 * 4).choose (2 * 3) : ℕ) : ℚ)) • deltaPS (rankMoment (4 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (80640) (p3zDeltaP24 nP3Z_1)) * partGF + (1935360 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (11520 : ℚ) * (6 * ((((2 * 4 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ))) = (1935360 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 4 - 3 = 1 by omega]
    rw [nP3Z_1, show p3zDeltaP24 [] = [] from rfl, p3zScale_nil, evalP3, zero_mul, zero_add, one_smul, Function.iterate_one]
  have hd4 : (11520 : ℚ) • ((6 * (((2 * 4).choose (2 * 4) : ℕ) : ℚ)) • deltaPS (rankMoment (4 - 4))) =
      evalP3 E2 E4 E6 (p3zScale (2880) (p3zDeltaP24 nP3Z_0)) * partGF := by
    have hsc : (11520 : ℚ) * (6 * ((((2 * 4 : ℕ).choose (2 * 4 : ℕ) : ℕ) : ℚ))) = (2880 : ℚ) * 24 := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 4 - 4 = 0 by omega,
      ← smul_smul, show rankMoment 0 = evalP3 E2 E4 E6 nP3Z_0 * partGF by simpa using rankMoment_0_p3,
      evalP3_deltaP24, evalP3_scale, smul_eq_intCast_mul _ (2880) (by norm_num), mul_assoc]
  have hn2 : (11520 : ℚ) • (((((2 * 4).choose (2 * 2) : ℕ) : ℚ) - (((2 * 4).choose (2 * 2 - 1) : ℕ) : ℚ)) • rankMoment (4 - 2 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (240) nP3Z_3) * partGF + (161280 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
    have hsc : (11520 : ℚ) * ((((2 * 4 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ) - (((2 * 4 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (240 : ℚ) * (672 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 4 - 2 + 1 = 3 by omega,
      ← smul_smul, rankMoment_3_p3, smul_add, smul_smul,
      show (240 : ℚ) * (672 : ℚ) = (161280 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (240) (by norm_num), mul_assoc]
  have hn3 : (11520 : ℚ) • (((((2 * 4).choose (2 * 3) : ℕ) : ℚ) - (((2 * 4).choose (2 * 3 - 1) : ℕ) : ℚ)) • rankMoment (4 - 3 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-1344) nP3Z_2) * partGF + (-322560 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (11520 : ℚ) * ((((2 * 4 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ) - (((2 * 4 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (-1344 : ℚ) * (240 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 4 - 3 + 1 = 2 by omega,
      ← smul_smul, rankMoment_2_p3, smul_add, smul_smul,
      show (-1344 : ℚ) * (240 : ℚ) = (-322560 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (-1344) (by norm_num), mul_assoc]
  have hn4 : (11520 : ℚ) • (((((2 * 4).choose (2 * 4) : ℕ) : ℚ) - (((2 * 4).choose (2 * 4 - 1) : ℕ) : ℚ)) • rankMoment (4 - 4 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-80640) nP3Z_1) * partGF + (-80640 : ℚ) • (rankMoment 1) := by
    have hsc : (11520 : ℚ) * ((((2 * 4 : ℕ).choose (2 * 4 : ℕ) : ℕ) : ℚ) - (((2 * 4 : ℕ).choose (2 * 4 - 1 : ℕ) : ℕ) : ℚ)) = (-80640 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 4 - 4 + 1 = 1 by omega]
    rw [nP3Z_1, p3zScale_nil, evalP3, zero_mul, zero_add]
  rw [hC3, hd1, hd2, hd3, hd4, hn2, hn3, hn4]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) nChk_4_eq
  dsimp only [nChk_4_L, nChk_4_R] at hev
  simp only [evalP3_add, evalP3_scale] at hev ⊢
  conv_rhs => rw [smul_add, smul_smul, smul_eq_intCast_mul _ (21) (by norm_num), ← mul_assoc]
  have hN2 : (241920 : ℚ) • (rankMoment 1 + (-36 : ℚ) • deltaPS^[1] (rankMoment 1) + (360 : ℚ) • deltaPS^[2] (rankMoment 1) + (-864 : ℚ) • deltaPS^[3] (rankMoment 1)) =
      -((1935360 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-24 : ℚ) • deltaPS^[2] (rankMoment 1) + (108 : ℚ) • deltaPS^[3] (rankMoment 1)) + (4838400 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) + (1935360 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1))) - ((161280 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) + (-322560 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) + (-80640 : ℚ) • (rankMoment 1)) := by
    simp only [smul_add, ← C_mul_eq_smul]; norm_num; simp only [map_ofNat]; ring
  conv_rhs => rw [show (21 : ℚ) * (11520 : ℚ) = (241920 : ℚ) by norm_num, hN2, hev]
  simp only [add_mul, Int.cast_neg, Int.cast_ofNat]; ring
private def nChk_5_L : P3Z := p3zScale (144) nP3Z_5
private def nChk_5_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (3) c3P3Z_5) (p3zScale (-33) (p3zDeltaP24 nP3Z_4))) (p3zScale (-2640) (p3zDeltaP24 nP3Z_3))) (p3zScale (-7392) (p3zDeltaP24 nP3Z_2))) (p3zScale (-380160) (p3zDeltaP24 nP3Z_1))) (p3zScale (-8448) (p3zDeltaP24 nP3Z_0))) (p3zScale (-264) nP3Z_4)) (p3zScale (2112) nP3Z_3)) (p3zScale (10560) nP3Z_2)) (p3zScale (304128) nP3Z_1)
omit [Fact Prem] in
private lemma nChk_5_eq : nChk_5_L = nChk_5_R := by decide
lemma rankMoment_5_p3 : (8448 : ℚ) • rankMoment 5 = evalP3 E2 E4 E6 nP3Z_5 * partGF + (8448 : ℚ) • (rankMoment 1 + (-48 : ℚ) • deltaPS^[1] (rankMoment 1) + (756 : ℚ) • deltaPS^[2] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[3] (rankMoment 1) + (6480 : ℚ) • deltaPS^[4] (rankMoment 1)) := by
  apply smul_cancel_q (c := (144 : ℚ)) (by norm_num)
  rw [smul_smul, show (144 : ℚ) * (8448 : ℚ) = (33792 : ℚ) * (((5 - 1 : ℕ) : ℚ) * (2 * ((5 : ℕ) : ℚ) - 1)) by norm_num]
  have hrec := congrArg ((33792 : ℚ) • ·) (rankMoment_rec 5 (by omega))
  rw [smul_smul] at hrec; rw [hrec, smul_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 5)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 5)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 3)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  have hC3 : (33792 : ℚ) • C3_moment 5 = evalP3 E2 E4 E6 (p3zScale (3) c3P3Z_5) * partGF := by
    rw [show (33792 : ℚ) = (3 : ℚ) * (11264 : ℚ) by norm_num, ← smul_smul,
      C3_moment_5_p3, evalP3_scale, smul_eq_intCast_mul _ (3) (by norm_num), mul_assoc]
  have hd1 : (33792 : ℚ) • ((6 * (((2 * 5).choose (2 * 1) : ℕ) : ℚ)) • deltaPS (rankMoment (5 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (33) (p3zDeltaP24 nP3Z_4)) * partGF + (9123840 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-36 : ℚ) • deltaPS^[2] (rankMoment 1) + (360 : ℚ) • deltaPS^[3] (rankMoment 1) + (-864 : ℚ) • deltaPS^[4] (rankMoment 1)) := by
    have hsc : (33792 : ℚ) * (6 * ((((2 * 5 : ℕ).choose (2 * 1 : ℕ) : ℕ) : ℚ))) = (9123840 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 5 - 1 = 4 by omega]
    have hdm := congrArg deltaPS rankMoment_4_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((33 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (33 : ℚ) * 24 * (11520 : ℚ) = (9123840 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (33 : ℚ) * 24 * (11520 : ℚ) = (9123840 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (33) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd2 : (33792 : ℚ) • ((6 * (((2 * 5).choose (2 * 2) : ℕ) : ℚ)) • deltaPS (rankMoment (5 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (2640) (p3zDeltaP24 nP3Z_3)) * partGF + (42577920 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-24 : ℚ) • deltaPS^[2] (rankMoment 1) + (108 : ℚ) • deltaPS^[3] (rankMoment 1)) := by
    have hsc : (33792 : ℚ) * (6 * ((((2 * 5 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ))) = (42577920 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 5 - 2 = 3 by omega]
    have hdm := congrArg deltaPS rankMoment_3_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((2640 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (2640 : ℚ) * 24 * (672 : ℚ) = (42577920 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (2640 : ℚ) * 24 * (672 : ℚ) = (42577920 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (2640) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd3 : (33792 : ℚ) • ((6 * (((2 * 5).choose (2 * 3) : ℕ) : ℚ)) • deltaPS (rankMoment (5 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (7392) (p3zDeltaP24 nP3Z_2)) * partGF + (42577920 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
    have hsc : (33792 : ℚ) * (6 * ((((2 * 5 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ))) = (42577920 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 5 - 3 = 2 by omega]
    have hdm := congrArg deltaPS rankMoment_2_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((7392 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (7392 : ℚ) * 24 * (240 : ℚ) = (42577920 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (7392 : ℚ) * 24 * (240 : ℚ) = (42577920 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (7392) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd4 : (33792 : ℚ) • ((6 * (((2 * 5).choose (2 * 4) : ℕ) : ℚ)) • deltaPS (rankMoment (5 - 4))) =
      evalP3 E2 E4 E6 (p3zScale (380160) (p3zDeltaP24 nP3Z_1)) * partGF + (9123840 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (33792 : ℚ) * (6 * ((((2 * 5 : ℕ).choose (2 * 4 : ℕ) : ℕ) : ℚ))) = (9123840 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 5 - 4 = 1 by omega]
    rw [nP3Z_1, show p3zDeltaP24 [] = [] from rfl, p3zScale_nil, evalP3, zero_mul, zero_add, one_smul, Function.iterate_one]
  have hd5 : (33792 : ℚ) • ((6 * (((2 * 5).choose (2 * 5) : ℕ) : ℚ)) • deltaPS (rankMoment (5 - 5))) =
      evalP3 E2 E4 E6 (p3zScale (8448) (p3zDeltaP24 nP3Z_0)) * partGF := by
    have hsc : (33792 : ℚ) * (6 * ((((2 * 5 : ℕ).choose (2 * 5 : ℕ) : ℕ) : ℚ))) = (8448 : ℚ) * 24 := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 5 - 5 = 0 by omega,
      ← smul_smul, show rankMoment 0 = evalP3 E2 E4 E6 nP3Z_0 * partGF by simpa using rankMoment_0_p3,
      evalP3_deltaP24, evalP3_scale, smul_eq_intCast_mul _ (8448) (by norm_num), mul_assoc]
  have hn2 : (33792 : ℚ) • (((((2 * 5).choose (2 * 2) : ℕ) : ℚ) - (((2 * 5).choose (2 * 2 - 1) : ℕ) : ℚ)) • rankMoment (5 - 2 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (264) nP3Z_4) * partGF + (3041280 : ℚ) • (rankMoment 1 + (-36 : ℚ) • deltaPS^[1] (rankMoment 1) + (360 : ℚ) • deltaPS^[2] (rankMoment 1) + (-864 : ℚ) • deltaPS^[3] (rankMoment 1)) := by
    have hsc : (33792 : ℚ) * ((((2 * 5 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ) - (((2 * 5 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (264 : ℚ) * (11520 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 5 - 2 + 1 = 4 by omega,
      ← smul_smul, rankMoment_4_p3, smul_add, smul_smul,
      show (264 : ℚ) * (11520 : ℚ) = (3041280 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (264) (by norm_num), mul_assoc]
  have hn3 : (33792 : ℚ) • (((((2 * 5).choose (2 * 3) : ℕ) : ℚ) - (((2 * 5).choose (2 * 3 - 1) : ℕ) : ℚ)) • rankMoment (5 - 3 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-2112) nP3Z_3) * partGF + (-1419264 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
    have hsc : (33792 : ℚ) * ((((2 * 5 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ) - (((2 * 5 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (-2112 : ℚ) * (672 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 5 - 3 + 1 = 3 by omega,
      ← smul_smul, rankMoment_3_p3, smul_add, smul_smul,
      show (-2112 : ℚ) * (672 : ℚ) = (-1419264 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (-2112) (by norm_num), mul_assoc]
  have hn4 : (33792 : ℚ) • (((((2 * 5).choose (2 * 4) : ℕ) : ℚ) - (((2 * 5).choose (2 * 4 - 1) : ℕ) : ℚ)) • rankMoment (5 - 4 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-10560) nP3Z_2) * partGF + (-2534400 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (33792 : ℚ) * ((((2 * 5 : ℕ).choose (2 * 4 : ℕ) : ℕ) : ℚ) - (((2 * 5 : ℕ).choose (2 * 4 - 1 : ℕ) : ℕ) : ℚ)) = (-10560 : ℚ) * (240 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 5 - 4 + 1 = 2 by omega,
      ← smul_smul, rankMoment_2_p3, smul_add, smul_smul,
      show (-10560 : ℚ) * (240 : ℚ) = (-2534400 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (-10560) (by norm_num), mul_assoc]
  have hn5 : (33792 : ℚ) • (((((2 * 5).choose (2 * 5) : ℕ) : ℚ) - (((2 * 5).choose (2 * 5 - 1) : ℕ) : ℚ)) • rankMoment (5 - 5 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-304128) nP3Z_1) * partGF + (-304128 : ℚ) • (rankMoment 1) := by
    have hsc : (33792 : ℚ) * ((((2 * 5 : ℕ).choose (2 * 5 : ℕ) : ℕ) : ℚ) - (((2 * 5 : ℕ).choose (2 * 5 - 1 : ℕ) : ℕ) : ℚ)) = (-304128 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 5 - 5 + 1 = 1 by omega]
    rw [nP3Z_1, p3zScale_nil, evalP3, zero_mul, zero_add]
  rw [hC3, hd1, hd2, hd3, hd4, hd5, hn2, hn3, hn4, hn5]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) nChk_5_eq
  dsimp only [nChk_5_L, nChk_5_R] at hev
  simp only [evalP3_add, evalP3_scale] at hev ⊢
  conv_rhs => rw [smul_add, smul_smul, smul_eq_intCast_mul _ (144) (by norm_num), ← mul_assoc]
  have hN2 : (1216512 : ℚ) • (rankMoment 1 + (-48 : ℚ) • deltaPS^[1] (rankMoment 1) + (756 : ℚ) • deltaPS^[2] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[3] (rankMoment 1) + (6480 : ℚ) • deltaPS^[4] (rankMoment 1)) =
      -((9123840 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-36 : ℚ) • deltaPS^[2] (rankMoment 1) + (360 : ℚ) • deltaPS^[3] (rankMoment 1) + (-864 : ℚ) • deltaPS^[4] (rankMoment 1)) + (42577920 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-24 : ℚ) • deltaPS^[2] (rankMoment 1) + (108 : ℚ) • deltaPS^[3] (rankMoment 1)) + (42577920 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) + (9123840 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1))) - ((3041280 : ℚ) • (rankMoment 1 + (-36 : ℚ) • deltaPS^[1] (rankMoment 1) + (360 : ℚ) • deltaPS^[2] (rankMoment 1) + (-864 : ℚ) • deltaPS^[3] (rankMoment 1)) + (-1419264 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) + (-2534400 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) + (-304128 : ℚ) • (rankMoment 1)) := by
    simp only [smul_add, ← C_mul_eq_smul]; norm_num; simp only [map_ofNat]; ring
  conv_rhs => rw [show (144 : ℚ) * (8448 : ℚ) = (1216512 : ℚ) by norm_num, hN2, hev]
  simp only [add_mul, Int.cast_neg, Int.cast_ofNat]; ring
private def nChk_6_L : P3Z := p3zScale (55) nP3Z_6
private def nChk_6_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (1) c3P3Z_6) (p3zScale (-10920) (p3zDeltaP24 nP3Z_5))) (p3zScale (-60060) (p3zDeltaP24 nP3Z_4))) (p3zScale (-1921920) (p3zDeltaP24 nP3Z_3))) (p3zScale (-2882880) (p3zDeltaP24 nP3Z_2))) (p3zScale (-92252160) (p3zDeltaP24 nP3Z_1))) (p3zScale (-1397760) (p3zDeltaP24 nP3Z_0))) (p3zScale (-182000) nP3Z_5)) (p3zScale (-64064) nP3Z_4)) (p3zScale (2471040) nP3Z_3)) (p3zScale (3587584) nP3Z_2)) (p3zScale (61501440) nP3Z_1)
omit [Fact Prem] in
private lemma nChk_6_eq : nChk_6_L = nChk_6_R := by decide
lemma rankMoment_6_p3 : (5591040 : ℚ) • rankMoment 6 = evalP3 E2 E4 E6 nP3Z_6 * partGF + (5591040 : ℚ) • (rankMoment 1 + (-60 : ℚ) • deltaPS^[1] (rankMoment 1) + (1296 : ℚ) • deltaPS^[2] (rankMoment 1) + (-12096 : ℚ) • deltaPS^[3] (rankMoment 1) + (45360 : ℚ) • deltaPS^[4] (rankMoment 1) + (-46656 : ℚ) • deltaPS^[5] (rankMoment 1)) := by
  apply smul_cancel_q (c := (55 : ℚ)) (by norm_num)
  rw [smul_smul, show (55 : ℚ) * (5591040 : ℚ) = (5591040 : ℚ) * (((6 - 1 : ℕ) : ℚ) * (2 * ((6 : ℕ) : ℚ) - 1)) by norm_num]
  have hrec := congrArg ((5591040 : ℚ) • ·) (rankMoment_rec 6 (by omega))
  rw [smul_smul] at hrec; rw [hrec, smul_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 6)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 5)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 6)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 5)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 3)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  have hC3 : (5591040 : ℚ) • C3_moment 6 = evalP3 E2 E4 E6 (p3zScale (1) c3P3Z_6) * partGF := by
    rw [show (5591040 : ℚ) = (1 : ℚ) * (5591040 : ℚ) by norm_num, ← smul_smul,
      C3_moment_6_p3, evalP3_scale, smul_eq_intCast_mul _ (1) (by norm_num), mul_assoc]
  have hd1 : (5591040 : ℚ) • ((6 * (((2 * 6).choose (2 * 1) : ℕ) : ℚ)) • deltaPS (rankMoment (6 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (10920) (p3zDeltaP24 nP3Z_5)) * partGF + (2214051840 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-48 : ℚ) • deltaPS^[2] (rankMoment 1) + (756 : ℚ) • deltaPS^[3] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[4] (rankMoment 1) + (6480 : ℚ) • deltaPS^[5] (rankMoment 1)) := by
    have hsc : (5591040 : ℚ) * (6 * ((((2 * 6 : ℕ).choose (2 * 1 : ℕ) : ℕ) : ℚ))) = (2214051840 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 1 = 5 by omega]
    have hdm := congrArg deltaPS rankMoment_5_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((10920 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (10920 : ℚ) * 24 * (8448 : ℚ) = (2214051840 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (10920 : ℚ) * 24 * (8448 : ℚ) = (2214051840 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (10920) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd2 : (5591040 : ℚ) • ((6 * (((2 * 6).choose (2 * 2) : ℕ) : ℚ)) • deltaPS (rankMoment (6 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (60060) (p3zDeltaP24 nP3Z_4)) * partGF + (16605388800 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-36 : ℚ) • deltaPS^[2] (rankMoment 1) + (360 : ℚ) • deltaPS^[3] (rankMoment 1) + (-864 : ℚ) • deltaPS^[4] (rankMoment 1)) := by
    have hsc : (5591040 : ℚ) * (6 * ((((2 * 6 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ))) = (16605388800 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 2 = 4 by omega]
    have hdm := congrArg deltaPS rankMoment_4_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((60060 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (60060 : ℚ) * 24 * (11520 : ℚ) = (16605388800 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (60060 : ℚ) * 24 * (11520 : ℚ) = (16605388800 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (60060) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd3 : (5591040 : ℚ) • ((6 * (((2 * 6).choose (2 * 3) : ℕ) : ℚ)) • deltaPS (rankMoment (6 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (1921920) (p3zDeltaP24 nP3Z_3)) * partGF + (30996725760 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-24 : ℚ) • deltaPS^[2] (rankMoment 1) + (108 : ℚ) • deltaPS^[3] (rankMoment 1)) := by
    have hsc : (5591040 : ℚ) * (6 * ((((2 * 6 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ))) = (30996725760 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 3 = 3 by omega]
    have hdm := congrArg deltaPS rankMoment_3_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((1921920 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (1921920 : ℚ) * 24 * (672 : ℚ) = (30996725760 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (1921920 : ℚ) * 24 * (672 : ℚ) = (30996725760 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (1921920) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd4 : (5591040 : ℚ) • ((6 * (((2 * 6).choose (2 * 4) : ℕ) : ℚ)) • deltaPS (rankMoment (6 - 4))) =
      evalP3 E2 E4 E6 (p3zScale (2882880) (p3zDeltaP24 nP3Z_2)) * partGF + (16605388800 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
    have hsc : (5591040 : ℚ) * (6 * ((((2 * 6 : ℕ).choose (2 * 4 : ℕ) : ℕ) : ℚ))) = (16605388800 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 4 = 2 by omega]
    have hdm := congrArg deltaPS rankMoment_2_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((2882880 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (2882880 : ℚ) * 24 * (240 : ℚ) = (16605388800 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (2882880 : ℚ) * 24 * (240 : ℚ) = (16605388800 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (2882880) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd5 : (5591040 : ℚ) • ((6 * (((2 * 6).choose (2 * 5) : ℕ) : ℚ)) • deltaPS (rankMoment (6 - 5))) =
      evalP3 E2 E4 E6 (p3zScale (92252160) (p3zDeltaP24 nP3Z_1)) * partGF + (2214051840 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (5591040 : ℚ) * (6 * ((((2 * 6 : ℕ).choose (2 * 5 : ℕ) : ℕ) : ℚ))) = (2214051840 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 5 = 1 by omega]
    rw [nP3Z_1, show p3zDeltaP24 [] = [] from rfl, p3zScale_nil, evalP3, zero_mul, zero_add, one_smul, Function.iterate_one]
  have hd6 : (5591040 : ℚ) • ((6 * (((2 * 6).choose (2 * 6) : ℕ) : ℚ)) • deltaPS (rankMoment (6 - 6))) =
      evalP3 E2 E4 E6 (p3zScale (1397760) (p3zDeltaP24 nP3Z_0)) * partGF := by
    have hsc : (5591040 : ℚ) * (6 * ((((2 * 6 : ℕ).choose (2 * 6 : ℕ) : ℕ) : ℚ))) = (1397760 : ℚ) * 24 := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 6 = 0 by omega,
      ← smul_smul, show rankMoment 0 = evalP3 E2 E4 E6 nP3Z_0 * partGF by simpa using rankMoment_0_p3,
      evalP3_deltaP24, evalP3_scale, smul_eq_intCast_mul _ (1397760) (by norm_num), mul_assoc]
  have hn2 : (5591040 : ℚ) • (((((2 * 6).choose (2 * 2) : ℕ) : ℚ) - (((2 * 6).choose (2 * 2 - 1) : ℕ) : ℚ)) • rankMoment (6 - 2 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (182000) nP3Z_5) * partGF + (1537536000 : ℚ) • (rankMoment 1 + (-48 : ℚ) • deltaPS^[1] (rankMoment 1) + (756 : ℚ) • deltaPS^[2] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[3] (rankMoment 1) + (6480 : ℚ) • deltaPS^[4] (rankMoment 1)) := by
    have hsc : (5591040 : ℚ) * ((((2 * 6 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ) - (((2 * 6 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (182000 : ℚ) * (8448 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 2 + 1 = 5 by omega,
      ← smul_smul, rankMoment_5_p3, smul_add, smul_smul,
      show (182000 : ℚ) * (8448 : ℚ) = (1537536000 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (182000) (by norm_num), mul_assoc]
  have hn3 : (5591040 : ℚ) • (((((2 * 6).choose (2 * 3) : ℕ) : ℚ) - (((2 * 6).choose (2 * 3 - 1) : ℕ) : ℚ)) • rankMoment (6 - 3 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (64064) nP3Z_4) * partGF + (738017280 : ℚ) • (rankMoment 1 + (-36 : ℚ) • deltaPS^[1] (rankMoment 1) + (360 : ℚ) • deltaPS^[2] (rankMoment 1) + (-864 : ℚ) • deltaPS^[3] (rankMoment 1)) := by
    have hsc : (5591040 : ℚ) * ((((2 * 6 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ) - (((2 * 6 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (64064 : ℚ) * (11520 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 3 + 1 = 4 by omega,
      ← smul_smul, rankMoment_4_p3, smul_add, smul_smul,
      show (64064 : ℚ) * (11520 : ℚ) = (738017280 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (64064) (by norm_num), mul_assoc]
  have hn4 : (5591040 : ℚ) • (((((2 * 6).choose (2 * 4) : ℕ) : ℚ) - (((2 * 6).choose (2 * 4 - 1) : ℕ) : ℚ)) • rankMoment (6 - 4 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-2471040) nP3Z_3) * partGF + (-1660538880 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
    have hsc : (5591040 : ℚ) * ((((2 * 6 : ℕ).choose (2 * 4 : ℕ) : ℕ) : ℚ) - (((2 * 6 : ℕ).choose (2 * 4 - 1 : ℕ) : ℕ) : ℚ)) = (-2471040 : ℚ) * (672 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 4 + 1 = 3 by omega,
      ← smul_smul, rankMoment_3_p3, smul_add, smul_smul,
      show (-2471040 : ℚ) * (672 : ℚ) = (-1660538880 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (-2471040) (by norm_num), mul_assoc]
  have hn5 : (5591040 : ℚ) • (((((2 * 6).choose (2 * 5) : ℕ) : ℚ) - (((2 * 6).choose (2 * 5 - 1) : ℕ) : ℚ)) • rankMoment (6 - 5 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-3587584) nP3Z_2) * partGF + (-861020160 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (5591040 : ℚ) * ((((2 * 6 : ℕ).choose (2 * 5 : ℕ) : ℕ) : ℚ) - (((2 * 6 : ℕ).choose (2 * 5 - 1 : ℕ) : ℕ) : ℚ)) = (-3587584 : ℚ) * (240 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 5 + 1 = 2 by omega,
      ← smul_smul, rankMoment_2_p3, smul_add, smul_smul,
      show (-3587584 : ℚ) * (240 : ℚ) = (-861020160 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (-3587584) (by norm_num), mul_assoc]
  have hn6 : (5591040 : ℚ) • (((((2 * 6).choose (2 * 6) : ℕ) : ℚ) - (((2 * 6).choose (2 * 6 - 1) : ℕ) : ℚ)) • rankMoment (6 - 6 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-61501440) nP3Z_1) * partGF + (-61501440 : ℚ) • (rankMoment 1) := by
    have hsc : (5591040 : ℚ) * ((((2 * 6 : ℕ).choose (2 * 6 : ℕ) : ℕ) : ℚ) - (((2 * 6 : ℕ).choose (2 * 6 - 1 : ℕ) : ℕ) : ℚ)) = (-61501440 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 6 - 6 + 1 = 1 by omega]
    rw [nP3Z_1, p3zScale_nil, evalP3, zero_mul, zero_add]
  rw [hC3, hd1, hd2, hd3, hd4, hd5, hd6, hn2, hn3, hn4, hn5, hn6]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) nChk_6_eq
  dsimp only [nChk_6_L, nChk_6_R] at hev
  simp only [evalP3_add, evalP3_scale] at hev ⊢
  conv_rhs => rw [smul_add, smul_smul, smul_eq_intCast_mul _ (55) (by norm_num), ← mul_assoc]
  have hN2 : (307507200 : ℚ) • (rankMoment 1 + (-60 : ℚ) • deltaPS^[1] (rankMoment 1) + (1296 : ℚ) • deltaPS^[2] (rankMoment 1) + (-12096 : ℚ) • deltaPS^[3] (rankMoment 1) + (45360 : ℚ) • deltaPS^[4] (rankMoment 1) + (-46656 : ℚ) • deltaPS^[5] (rankMoment 1)) =
      -((2214051840 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-48 : ℚ) • deltaPS^[2] (rankMoment 1) + (756 : ℚ) • deltaPS^[3] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[4] (rankMoment 1) + (6480 : ℚ) • deltaPS^[5] (rankMoment 1)) + (16605388800 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-36 : ℚ) • deltaPS^[2] (rankMoment 1) + (360 : ℚ) • deltaPS^[3] (rankMoment 1) + (-864 : ℚ) • deltaPS^[4] (rankMoment 1)) + (30996725760 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-24 : ℚ) • deltaPS^[2] (rankMoment 1) + (108 : ℚ) • deltaPS^[3] (rankMoment 1)) + (16605388800 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) + (2214051840 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1))) - ((1537536000 : ℚ) • (rankMoment 1 + (-48 : ℚ) • deltaPS^[1] (rankMoment 1) + (756 : ℚ) • deltaPS^[2] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[3] (rankMoment 1) + (6480 : ℚ) • deltaPS^[4] (rankMoment 1)) + (738017280 : ℚ) • (rankMoment 1 + (-36 : ℚ) • deltaPS^[1] (rankMoment 1) + (360 : ℚ) • deltaPS^[2] (rankMoment 1) + (-864 : ℚ) • deltaPS^[3] (rankMoment 1)) + (-1660538880 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) + (-861020160 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) + (-61501440 : ℚ) • (rankMoment 1)) := by
    simp only [smul_add, ← C_mul_eq_smul]; norm_num; simp only [map_ofNat]; ring
  conv_rhs => rw [show (55 : ℚ) * (5591040 : ℚ) = (307507200 : ℚ) by norm_num, hN2, hev]
  simp only [add_mul, Int.cast_neg, Int.cast_ofNat]; ring
private def nChk_7_L : P3Z := p3zScale (156) nP3Z_7
private def nChk_7_R : P3Z := p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zAdd (p3zScale (3) c3P3Z_7) (p3zScale (-3) (p3zDeltaP24 nP3Z_6))) (p3zScale (-21840) (p3zDeltaP24 nP3Z_5))) (p3zScale (-48048) (p3zDeltaP24 nP3Z_4))) (p3zScale (-823680) (p3zDeltaP24 nP3Z_3))) (p3zScale (-768768) (p3zDeltaP24 nP3Z_2))) (p3zScale (-16773120) (p3zDeltaP24 nP3Z_1))) (p3zScale (-184320) (p3zDeltaP24 nP3Z_0))) (p3zScale (-84) nP3Z_6)) (p3zScale (-87360) nP3Z_5)) (p3zScale (27456) nP3Z_4)) (p3zScale (1098240) nP3Z_3)) (p3zScale (838656) nP3Z_2)) (p3zScale (9584640) nP3Z_1)
omit [Fact Prem] in
private lemma nChk_7_eq : nChk_7_L = nChk_7_R := by decide
lemma rankMoment_7_p3 : (368640 : ℚ) • rankMoment 7 = evalP3 E2 E4 E6 nP3Z_7 * partGF + (368640 : ℚ) • (rankMoment 1 + (-72 : ℚ) • deltaPS^[1] (rankMoment 1) + (1980 : ℚ) • deltaPS^[2] (rankMoment 1) + (-25920 : ℚ) • deltaPS^[3] (rankMoment 1) + (163296 : ℚ) • deltaPS^[4] (rankMoment 1) + (-435456 : ℚ) • deltaPS^[5] (rankMoment 1) + (326592 : ℚ) • deltaPS^[6] (rankMoment 1)) := by
  apply smul_cancel_q (c := (156 : ℚ)) (by norm_num)
  rw [smul_smul, show (156 : ℚ) * (368640 : ℚ) = (737280 : ℚ) * (((7 - 1 : ℕ) : ℚ) * (2 * ((7 : ℕ) : ℚ) - 1)) by norm_num]
  have hrec := congrArg ((737280 : ℚ) • ·) (rankMoment_rec 7 (by omega))
  rw [smul_smul] at hrec; rw [hrec, smul_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 7)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 6)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 5)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 3)]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 7)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 6)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 5)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 4)]
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 3)]
  rw [Finset.Icc_self, Finset.sum_singleton]; simp only [Nat.reduceAdd]
  have hC3 : (737280 : ℚ) • C3_moment 7 = evalP3 E2 E4 E6 (p3zScale (3) c3P3Z_7) * partGF := by
    rw [show (737280 : ℚ) = (3 : ℚ) * (245760 : ℚ) by norm_num, ← smul_smul,
      C3_moment_7_p3, evalP3_scale, smul_eq_intCast_mul _ (3) (by norm_num), mul_assoc]
  have hd1 : (737280 : ℚ) • ((6 * (((2 * 7).choose (2 * 1) : ℕ) : ℚ)) • deltaPS (rankMoment (7 - 1))) =
      evalP3 E2 E4 E6 (p3zScale (3) (p3zDeltaP24 nP3Z_6)) * partGF + (402554880 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-60 : ℚ) • deltaPS^[2] (rankMoment 1) + (1296 : ℚ) • deltaPS^[3] (rankMoment 1) + (-12096 : ℚ) • deltaPS^[4] (rankMoment 1) + (45360 : ℚ) • deltaPS^[5] (rankMoment 1) + (-46656 : ℚ) • deltaPS^[6] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * (6 * ((((2 * 7 : ℕ).choose (2 * 1 : ℕ) : ℕ) : ℚ))) = (402554880 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 1 = 6 by omega]
    have hdm := congrArg deltaPS rankMoment_6_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((3 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (3 : ℚ) * 24 * (5591040 : ℚ) = (402554880 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (3 : ℚ) * 24 * (5591040 : ℚ) = (402554880 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (3) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd2 : (737280 : ℚ) • ((6 * (((2 * 7).choose (2 * 2) : ℕ) : ℚ)) • deltaPS (rankMoment (7 - 2))) =
      evalP3 E2 E4 E6 (p3zScale (21840) (p3zDeltaP24 nP3Z_5)) * partGF + (4428103680 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-48 : ℚ) • deltaPS^[2] (rankMoment 1) + (756 : ℚ) • deltaPS^[3] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[4] (rankMoment 1) + (6480 : ℚ) • deltaPS^[5] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * (6 * ((((2 * 7 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ))) = (4428103680 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 2 = 5 by omega]
    have hdm := congrArg deltaPS rankMoment_5_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((21840 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (21840 : ℚ) * 24 * (8448 : ℚ) = (4428103680 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (21840 : ℚ) * 24 * (8448 : ℚ) = (4428103680 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (21840) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd3 : (737280 : ℚ) • ((6 * (((2 * 7).choose (2 * 3) : ℕ) : ℚ)) • deltaPS (rankMoment (7 - 3))) =
      evalP3 E2 E4 E6 (p3zScale (48048) (p3zDeltaP24 nP3Z_4)) * partGF + (13284311040 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-36 : ℚ) • deltaPS^[2] (rankMoment 1) + (360 : ℚ) • deltaPS^[3] (rankMoment 1) + (-864 : ℚ) • deltaPS^[4] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * (6 * ((((2 * 7 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ))) = (13284311040 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 3 = 4 by omega]
    have hdm := congrArg deltaPS rankMoment_4_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((48048 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (48048 : ℚ) * 24 * (11520 : ℚ) = (13284311040 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (48048 : ℚ) * 24 * (11520 : ℚ) = (13284311040 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (48048) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd4 : (737280 : ℚ) • ((6 * (((2 * 7).choose (2 * 4) : ℕ) : ℚ)) • deltaPS (rankMoment (7 - 4))) =
      evalP3 E2 E4 E6 (p3zScale (823680) (p3zDeltaP24 nP3Z_3)) * partGF + (13284311040 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-24 : ℚ) • deltaPS^[2] (rankMoment 1) + (108 : ℚ) • deltaPS^[3] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * (6 * ((((2 * 7 : ℕ).choose (2 * 4 : ℕ) : ℕ) : ℚ))) = (13284311040 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 4 = 3 by omega]
    have hdm := congrArg deltaPS rankMoment_3_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((823680 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (823680 : ℚ) * 24 * (672 : ℚ) = (13284311040 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (823680 : ℚ) * 24 * (672 : ℚ) = (13284311040 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (823680) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd5 : (737280 : ℚ) • ((6 * (((2 * 7).choose (2 * 5) : ℕ) : ℚ)) • deltaPS (rankMoment (7 - 5))) =
      evalP3 E2 E4 E6 (p3zScale (768768) (p3zDeltaP24 nP3Z_2)) * partGF + (4428103680 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * (6 * ((((2 * 7 : ℕ).choose (2 * 5 : ℕ) : ℕ) : ℚ))) = (4428103680 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 5 = 2 by omega]
    have hdm := congrArg deltaPS rankMoment_2_p3
    rw [deltaPS_smul, deltaPS_add, deltaPS_smul] at hdm
    have hdm2 := congrArg ((768768 : ℚ) • ·) (congrArg ((24 : ℚ) • ·) hdm)
    rw [smul_smul, smul_smul, show (768768 : ℚ) * 24 * (240 : ℚ) = (4428103680 : ℚ) by norm_num,
      smul_add, evalP3_deltaP24, smul_add, smul_smul, smul_smul,
      show (768768 : ℚ) * 24 * (240 : ℚ) = (4428103680 : ℚ) by norm_num] at hdm2
    rw [hdm2, evalP3_scale, smul_eq_intCast_mul _ (768768) (by norm_num), mul_assoc]
    congr 2; simp only [deltaPS_add, deltaPS_smul, Function.iterate_succ_apply', Function.iterate_zero, id_eq, one_smul]
  have hd6 : (737280 : ℚ) • ((6 * (((2 * 7).choose (2 * 6) : ℕ) : ℚ)) • deltaPS (rankMoment (7 - 6))) =
      evalP3 E2 E4 E6 (p3zScale (16773120) (p3zDeltaP24 nP3Z_1)) * partGF + (402554880 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * (6 * ((((2 * 7 : ℕ).choose (2 * 6 : ℕ) : ℕ) : ℚ))) = (402554880 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 6 = 1 by omega]
    rw [nP3Z_1, show p3zDeltaP24 [] = [] from rfl, p3zScale_nil, evalP3, zero_mul, zero_add, one_smul, Function.iterate_one]
  have hd7 : (737280 : ℚ) • ((6 * (((2 * 7).choose (2 * 7) : ℕ) : ℚ)) • deltaPS (rankMoment (7 - 7))) =
      evalP3 E2 E4 E6 (p3zScale (184320) (p3zDeltaP24 nP3Z_0)) * partGF := by
    have hsc : (737280 : ℚ) * (6 * ((((2 * 7 : ℕ).choose (2 * 7 : ℕ) : ℕ) : ℚ))) = (184320 : ℚ) * 24 := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 7 = 0 by omega,
      ← smul_smul, show rankMoment 0 = evalP3 E2 E4 E6 nP3Z_0 * partGF by simpa using rankMoment_0_p3,
      evalP3_deltaP24, evalP3_scale, smul_eq_intCast_mul _ (184320) (by norm_num), mul_assoc]
  have hn2 : (737280 : ℚ) • (((((2 * 7).choose (2 * 2) : ℕ) : ℚ) - (((2 * 7).choose (2 * 2 - 1) : ℕ) : ℚ)) • rankMoment (7 - 2 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (84) nP3Z_6) * partGF + (469647360 : ℚ) • (rankMoment 1 + (-60 : ℚ) • deltaPS^[1] (rankMoment 1) + (1296 : ℚ) • deltaPS^[2] (rankMoment 1) + (-12096 : ℚ) • deltaPS^[3] (rankMoment 1) + (45360 : ℚ) • deltaPS^[4] (rankMoment 1) + (-46656 : ℚ) • deltaPS^[5] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * ((((2 * 7 : ℕ).choose (2 * 2 : ℕ) : ℕ) : ℚ) - (((2 * 7 : ℕ).choose (2 * 2 - 1 : ℕ) : ℕ) : ℚ)) = (84 : ℚ) * (5591040 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 2 + 1 = 6 by omega,
      ← smul_smul, rankMoment_6_p3, smul_add, smul_smul,
      show (84 : ℚ) * (5591040 : ℚ) = (469647360 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (84) (by norm_num), mul_assoc]
  have hn3 : (737280 : ℚ) • (((((2 * 7).choose (2 * 3) : ℕ) : ℚ) - (((2 * 7).choose (2 * 3 - 1) : ℕ) : ℚ)) • rankMoment (7 - 3 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (87360) nP3Z_5) * partGF + (738017280 : ℚ) • (rankMoment 1 + (-48 : ℚ) • deltaPS^[1] (rankMoment 1) + (756 : ℚ) • deltaPS^[2] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[3] (rankMoment 1) + (6480 : ℚ) • deltaPS^[4] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * ((((2 * 7 : ℕ).choose (2 * 3 : ℕ) : ℕ) : ℚ) - (((2 * 7 : ℕ).choose (2 * 3 - 1 : ℕ) : ℕ) : ℚ)) = (87360 : ℚ) * (8448 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 3 + 1 = 5 by omega,
      ← smul_smul, rankMoment_5_p3, smul_add, smul_smul,
      show (87360 : ℚ) * (8448 : ℚ) = (738017280 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (87360) (by norm_num), mul_assoc]
  have hn4 : (737280 : ℚ) • (((((2 * 7).choose (2 * 4) : ℕ) : ℚ) - (((2 * 7).choose (2 * 4 - 1) : ℕ) : ℚ)) • rankMoment (7 - 4 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-27456) nP3Z_4) * partGF + (-316293120 : ℚ) • (rankMoment 1 + (-36 : ℚ) • deltaPS^[1] (rankMoment 1) + (360 : ℚ) • deltaPS^[2] (rankMoment 1) + (-864 : ℚ) • deltaPS^[3] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * ((((2 * 7 : ℕ).choose (2 * 4 : ℕ) : ℕ) : ℚ) - (((2 * 7 : ℕ).choose (2 * 4 - 1 : ℕ) : ℕ) : ℚ)) = (-27456 : ℚ) * (11520 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 4 + 1 = 4 by omega,
      ← smul_smul, rankMoment_4_p3, smul_add, smul_smul,
      show (-27456 : ℚ) * (11520 : ℚ) = (-316293120 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (-27456) (by norm_num), mul_assoc]
  have hn5 : (737280 : ℚ) • (((((2 * 7).choose (2 * 5) : ℕ) : ℚ) - (((2 * 7).choose (2 * 5 - 1) : ℕ) : ℚ)) • rankMoment (7 - 5 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-1098240) nP3Z_3) * partGF + (-738017280 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * ((((2 * 7 : ℕ).choose (2 * 5 : ℕ) : ℕ) : ℚ) - (((2 * 7 : ℕ).choose (2 * 5 - 1 : ℕ) : ℕ) : ℚ)) = (-1098240 : ℚ) * (672 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 5 + 1 = 3 by omega,
      ← smul_smul, rankMoment_3_p3, smul_add, smul_smul,
      show (-1098240 : ℚ) * (672 : ℚ) = (-738017280 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (-1098240) (by norm_num), mul_assoc]
  have hn6 : (737280 : ℚ) • (((((2 * 7).choose (2 * 6) : ℕ) : ℚ) - (((2 * 7).choose (2 * 6 - 1) : ℕ) : ℚ)) • rankMoment (7 - 6 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-838656) nP3Z_2) * partGF + (-201277440 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) := by
    have hsc : (737280 : ℚ) * ((((2 * 7 : ℕ).choose (2 * 6 : ℕ) : ℕ) : ℚ) - (((2 * 7 : ℕ).choose (2 * 6 - 1 : ℕ) : ℕ) : ℚ)) = (-838656 : ℚ) * (240 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 6 + 1 = 2 by omega,
      ← smul_smul, rankMoment_2_p3, smul_add, smul_smul,
      show (-838656 : ℚ) * (240 : ℚ) = (-201277440 : ℚ) by norm_num,
      evalP3_scale, smul_eq_intCast_mul _ (-838656) (by norm_num), mul_assoc]
  have hn7 : (737280 : ℚ) • (((((2 * 7).choose (2 * 7) : ℕ) : ℚ) - (((2 * 7).choose (2 * 7 - 1) : ℕ) : ℚ)) • rankMoment (7 - 7 + 1)) =
      evalP3 E2 E4 E6 (p3zScale (-9584640) nP3Z_1) * partGF + (-9584640 : ℚ) • (rankMoment 1) := by
    have hsc : (737280 : ℚ) * ((((2 * 7 : ℕ).choose (2 * 7 : ℕ) : ℕ) : ℚ) - (((2 * 7 : ℕ).choose (2 * 7 - 1 : ℕ) : ℕ) : ℚ)) = (-9584640 : ℚ) := by norm_num [Nat.choose]
    rw [smul_smul, hsc, show 7 - 7 + 1 = 1 by omega]
    rw [nP3Z_1, p3zScale_nil, evalP3, zero_mul, zero_add]
  rw [hC3, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hn2, hn3, hn4, hn5, hn6, hn7]
  have hev := congrArg (fun p => evalP3 E2 E4 E6 p * partGF) nChk_7_eq
  dsimp only [nChk_7_L, nChk_7_R] at hev
  simp only [evalP3_add, evalP3_scale] at hev ⊢
  conv_rhs => rw [smul_add, smul_smul, smul_eq_intCast_mul _ (156) (by norm_num), ← mul_assoc]
  have hN2 : (57507840 : ℚ) • (rankMoment 1 + (-72 : ℚ) • deltaPS^[1] (rankMoment 1) + (1980 : ℚ) • deltaPS^[2] (rankMoment 1) + (-25920 : ℚ) • deltaPS^[3] (rankMoment 1) + (163296 : ℚ) • deltaPS^[4] (rankMoment 1) + (-435456 : ℚ) • deltaPS^[5] (rankMoment 1) + (326592 : ℚ) • deltaPS^[6] (rankMoment 1)) =
      -((402554880 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-60 : ℚ) • deltaPS^[2] (rankMoment 1) + (1296 : ℚ) • deltaPS^[3] (rankMoment 1) + (-12096 : ℚ) • deltaPS^[4] (rankMoment 1) + (45360 : ℚ) • deltaPS^[5] (rankMoment 1) + (-46656 : ℚ) • deltaPS^[6] (rankMoment 1)) + (4428103680 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-48 : ℚ) • deltaPS^[2] (rankMoment 1) + (756 : ℚ) • deltaPS^[3] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[4] (rankMoment 1) + (6480 : ℚ) • deltaPS^[5] (rankMoment 1)) + (13284311040 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-36 : ℚ) • deltaPS^[2] (rankMoment 1) + (360 : ℚ) • deltaPS^[3] (rankMoment 1) + (-864 : ℚ) • deltaPS^[4] (rankMoment 1)) + (13284311040 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-24 : ℚ) • deltaPS^[2] (rankMoment 1) + (108 : ℚ) • deltaPS^[3] (rankMoment 1)) + (4428103680 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1) + (-12 : ℚ) • deltaPS^[2] (rankMoment 1)) + (402554880 : ℚ) • ((1 : ℚ) • deltaPS^[1] (rankMoment 1))) - ((469647360 : ℚ) • (rankMoment 1 + (-60 : ℚ) • deltaPS^[1] (rankMoment 1) + (1296 : ℚ) • deltaPS^[2] (rankMoment 1) + (-12096 : ℚ) • deltaPS^[3] (rankMoment 1) + (45360 : ℚ) • deltaPS^[4] (rankMoment 1) + (-46656 : ℚ) • deltaPS^[5] (rankMoment 1)) + (738017280 : ℚ) • (rankMoment 1 + (-48 : ℚ) • deltaPS^[1] (rankMoment 1) + (756 : ℚ) • deltaPS^[2] (rankMoment 1) + (-4320 : ℚ) • deltaPS^[3] (rankMoment 1) + (6480 : ℚ) • deltaPS^[4] (rankMoment 1)) + (-316293120 : ℚ) • (rankMoment 1 + (-36 : ℚ) • deltaPS^[1] (rankMoment 1) + (360 : ℚ) • deltaPS^[2] (rankMoment 1) + (-864 : ℚ) • deltaPS^[3] (rankMoment 1)) + (-738017280 : ℚ) • (rankMoment 1 + (-24 : ℚ) • deltaPS^[1] (rankMoment 1) + (108 : ℚ) • deltaPS^[2] (rankMoment 1)) + (-201277440 : ℚ) • (rankMoment 1 + (-12 : ℚ) • deltaPS^[1] (rankMoment 1)) + (-9584640 : ℚ) • (rankMoment 1)) := by
    simp only [smul_add, ← C_mul_eq_smul]; norm_num; simp only [map_ofNat]; ring
  conv_rhs => rw [show (156 : ℚ) * (368640 : ℚ) = (57507840 : ℚ) by norm_num, hN2, hev]
  simp only [add_mul, Int.cast_neg, Int.cast_ofNat]; ring

lemma ramanujan_E2Z : (12 : ℤ) • deltaPS E2Z = E2Z ^ 2 - E4Z :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, map_deltaPS, toQ_E2Z, map_sub, map_pow, toQ_E2Z, toQ_E4Z,
      ← ramanujan_E2, ← C_mul_eq_smul, C_ofNat 12, Int.cast_ofNat])
lemma ramanujan_E4Z : (3 : ℤ) • deltaPS E4Z = E2Z * E4Z - E6Z :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, map_deltaPS, toQ_E4Z, map_sub, map_mul, toQ_E2Z, toQ_E4Z, toQ_E6Z,
      ← ramanujan_E4, ← C_mul_eq_smul, C_ofNat 3, Int.cast_ofNat])
lemma ramanujan_E6Z : (2 : ℤ) • deltaPS E6Z = E2Z * E6Z - E4Z ^ 2 :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, map_deltaPS, toQ_E6Z, map_sub, map_mul, map_pow, toQ_E2Z, toQ_E6Z, toQ_E4Z,
      ← ramanujan_E6, ← C_mul_eq_smul, C_ofNat 2, Int.cast_ofNat])
lemma E8Z_eq : E8Z = E4Z ^ 2 :=
  toQ_injective (by rw [toQ_E8Z, map_pow, toQ_E4Z]; exact E8_eq)
lemma E10Z_eq : E10Z = E4Z * E6Z :=
  toQ_injective (by rw [toQ_E10Z, map_mul, toQ_E4Z, toQ_E6Z]; exact E10_eq)
lemma E12Z_691_eq : E12Z_691 = (441 : ℤ) • E4Z ^ 3 + (250 : ℤ) • E6Z ^ 2 :=
  toQ_injective (by
    rw [toQ_E12Z_691, E12_eq, map_add, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_mul,
      map_intCast, map_intCast, map_pow, map_pow, toQ_E4Z, toQ_E6Z, ← C_mul_eq_smul, ← C_mul_eq_smul, C_ofNat 441, C_ofNat 250]
    simp)
lemma E14Z_eq : E14Z = E4Z ^ 2 * E6Z :=
  toQ_injective (by rw [toQ_E14Z, map_mul, map_pow, toQ_E4Z, toQ_E6Z]; exact E14_eq)
lemma DeltaPSZ_eq : (1728 : ℤ) • DeltaPSZ = E4Z ^ 3 - E6Z ^ 2 :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, toQ_DeltaPSZ, map_sub, map_pow, map_pow, toQ_E4Z, toQ_E6Z,
      ← DeltaPS_eq, ← C_mul_eq_smul, C_ofNat 1728, Int.cast_ofNat])
lemma deltaPS_DeltaPSZ : deltaPS DeltaPSZ = E2Z * DeltaPSZ :=
  toQ_injective (by rw [map_deltaPS, toQ_DeltaPSZ, map_mul, toQ_E2Z, toQ_DeltaPSZ]; exact deltaPS_DeltaPS)
lemma crankMomentZ_1_eq : (12 : ℤ) • crankMomentZ 1 = evalP3 E2Z E4Z E6Z mP3Z_1 * partGFZ :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, toQ_crankMomentZ 1 (by omega), map_mul, toQ_evalP3Z, toQ_partGFZ,
      ← crankMoment_1_p3, ← C_mul_eq_smul, C_ofNat 12, Int.cast_ofNat])
lemma crankMomentZ_2_eq : (240 : ℤ) • crankMomentZ 2 = evalP3 E2Z E4Z E6Z mP3Z_2 * partGFZ :=
  toQ_injective (by
    rw [zsmul_eq_mul, map_mul, map_intCast, toQ_crankMomentZ 2 (by omega), map_mul, toQ_evalP3Z, toQ_partGFZ,
      ← crankMoment_2_p3, ← C_mul_eq_smul, C_ofNat 240, Int.cast_ofNat])
lemma rankMomentZ_2_eq : (240 : ℤ) • rankMomentZ 2 = evalP3 E2Z E4Z E6Z nP3Z_2 * partGFZ + (240 : ℤ) • (rankMomentZ 1 + (-12 : ℤ) • deltaPS^[1] (rankMomentZ 1)) := by
  apply toQ_injective
  have hiter : ∀ r, toQ (deltaPS^[r] (rankMomentZ 1)) = deltaPS^[r] (rankMoment 1) := fun r => by
    induction r with
    | zero => exact toQ_rankMomentZ 1
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_deltaPS, ih]
  have h := rankMoment_2_p3
  simp only [zsmul_eq_mul, map_add, map_mul, map_intCast, toQ_rankMomentZ, toQ_evalP3Z, toQ_partGFZ, hiter]
  simp only [← C_mul_eq_smul, map_neg, map_ofNat] at h
  simpa [Int.cast_ofNat, Int.cast_neg, neg_mul] using h
lemma rankMomentZ_3_eq : (672 : ℤ) • rankMomentZ 3 = evalP3 E2Z E4Z E6Z nP3Z_3 * partGFZ + (672 : ℤ) • (rankMomentZ 1 + (-24 : ℤ) • deltaPS^[1] (rankMomentZ 1) + (108 : ℤ) • deltaPS^[2] (rankMomentZ 1)) := by
  apply toQ_injective
  have hiter : ∀ r, toQ (deltaPS^[r] (rankMomentZ 1)) = deltaPS^[r] (rankMoment 1) := fun r => by
    induction r with
    | zero => exact toQ_rankMomentZ 1
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_deltaPS, ih]
  have h := rankMoment_3_p3
  simp only [zsmul_eq_mul, map_add, map_mul, map_intCast, toQ_rankMomentZ, toQ_evalP3Z, toQ_partGFZ, hiter]
  simp only [← C_mul_eq_smul, map_neg, map_ofNat] at h
  simpa [Int.cast_ofNat, Int.cast_neg, neg_mul] using h
lemma rankMomentZ_4_eq : (11520 : ℤ) • rankMomentZ 4 = evalP3 E2Z E4Z E6Z nP3Z_4 * partGFZ + (11520 : ℤ) • (rankMomentZ 1 + (-36 : ℤ) • deltaPS^[1] (rankMomentZ 1) + (360 : ℤ) • deltaPS^[2] (rankMomentZ 1) + (-864 : ℤ) • deltaPS^[3] (rankMomentZ 1)) := by
  apply toQ_injective
  have hiter : ∀ r, toQ (deltaPS^[r] (rankMomentZ 1)) = deltaPS^[r] (rankMoment 1) := fun r => by
    induction r with
    | zero => exact toQ_rankMomentZ 1
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_deltaPS, ih]
  have h := rankMoment_4_p3
  simp only [zsmul_eq_mul, map_add, map_mul, map_intCast, toQ_rankMomentZ, toQ_evalP3Z, toQ_partGFZ, hiter]
  simp only [← C_mul_eq_smul, map_neg, map_ofNat] at h
  simpa [Int.cast_ofNat, Int.cast_neg, neg_mul] using h
lemma rankMomentZ_7_eq : (368640 : ℤ) • rankMomentZ 7 = evalP3 E2Z E4Z E6Z nP3Z_7 * partGFZ + (368640 : ℤ) • (rankMomentZ 1 + (-72 : ℤ) • deltaPS^[1] (rankMomentZ 1) + (1980 : ℤ) • deltaPS^[2] (rankMomentZ 1) + (-25920 : ℤ) • deltaPS^[3] (rankMomentZ 1) + (163296 : ℤ) • deltaPS^[4] (rankMomentZ 1) + (-435456 : ℤ) • deltaPS^[5] (rankMomentZ 1) + (326592 : ℤ) • deltaPS^[6] (rankMomentZ 1)) := by
  apply toQ_injective
  have hiter : ∀ r, toQ (deltaPS^[r] (rankMomentZ 1)) = deltaPS^[r] (rankMoment 1) := fun r => by
    induction r with
    | zero => exact toQ_rankMomentZ 1
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_deltaPS, ih]
  have h := rankMoment_7_p3
  simp only [zsmul_eq_mul, map_add, map_mul, map_intCast, toQ_rankMomentZ, toQ_evalP3Z, toQ_partGFZ, hiter]
  simp only [← C_mul_eq_smul, map_neg, map_ofNat] at h
  simpa [Int.cast_ofNat, Int.cast_neg, neg_mul] using h

private lemma mod13_setup :
    let e2 := redP 13 E2Z; let e4 := redP 13 E4Z; let e6 := redP 13 E6Z; let d := redP 13 DeltaPSZ
    e2 = e4 ^ 2 * e6 ∧
    e4 ^ 3 = evalL d [1, 5] ∧
    e6 ^ 2 = evalL d [1, 6] ∧
    deltaPS e4 = PowerSeries.C (6 : ZMod 13) * d * e6 ∧
    deltaPS e6 = PowerSeries.C (3 : ZMod 13) * d * e4 ^ 2 ∧
    deltaPS d = e4 ^ 2 * e6 * d ∧
    PowerSeries.X ^ 7 * redP 13 partGFZ * (redP 13 (eulerProd (K := ℤ)) ^ 13) ^ 13 = d ^ 7 := by
  set e2 := redP 13 E2Z; set e4 := redP 13 E4Z; set e6 := redP 13 E6Z; set d := redP 13 DeltaPSZ
  have he2 : e2 = e4 ^ 2 * e6 := by
    have h14 := congrArg (redP 13) E14Z_eq
    rw [map_mul, map_pow] at h14
    have h14' : redP 13 E14Z = e2 := by
      simp only [E14Z, e2, E2Z, map_sub, map_one, zsmul_eq_mul, map_mul, sigmaPSZ_fermat_mod (p := 13)]
    exact h14'.symm.trans h14
  have hD : d = e6 ^ 2 - e4 ^ 3 := by
    have h := congrArg (redP 13) DeltaPSZ_eq
    rw [zsmul_eq_mul, map_mul, map_intCast, map_sub, map_pow, map_pow] at h
    change ((1728 : ℤ) : PowerSeries (ZMod 13)) * d = e4 ^ 3 - e6 ^ 2 at h
    rw [show ((1728 : ℤ) : PowerSeries (ZMod 13)) = -1 by
      simpa using zmod_intCast_eq (p := 13) 1728 (-1) (by decide)] at h
    linear_combination -h
  have h12 : (2 : PowerSeries (ZMod 13)) = -e4 ^ 3 + PowerSeries.C (3 : ZMod 13) * e6 ^ 2 := by
    have h := congrArg (redP 13) E12Z_691_eq
    rw [map_add, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast, map_pow, map_pow] at h
    have hL : redP 13 E12Z_691 = 2 := by
      have : redP 13 E12Z_691 = ((691 : ℤ) : PowerSeries (ZMod 13)) + ((65520 : ℤ) : PowerSeries (ZMod 13)) * redP 13 (sigmaPSZ 11) := by
        simp [E12Z_691, zsmul_eq_mul, map_ofNat, Int.cast_ofNat]
      rw [show ((65520 : ℤ) : PowerSeries (ZMod 13)) = 0 by simpa using zmod_intCast_eq (p := 13) 65520 0 (by decide),
        show ((691 : ℤ) : PowerSeries (ZMod 13)) = 2 by simpa using zmod_intCast_eq (p := 13) 691 2 (by decide)] at this
      simpa using this
    rw [hL, show ((441 : ℤ) : PowerSeries (ZMod 13)) = -1 by
      simpa using zmod_intCast_eq (p := 13) 441 (-1) (by decide),
      zmod_C_intCast_eq 250 (3 : ZMod 13) (by decide)] at h
    simpa using h
  have he62 : e6 ^ 2 = evalL d [1, 6] := by
    have hsub : PowerSeries.C (2 : ZMod 13) * e6 ^ 2 = PowerSeries.C (2 : ZMod 13) - d := by
      have hC2 : PowerSeries.C (2 : ZMod 13) = 2 := map_ofNat _ 2
      have hC3 : PowerSeries.C (3 : ZMod 13) = 3 := map_ofNat _ 3
      rw [hC3] at h12; rw [hC2]; linear_combination hD - h12
    have hm := congrArg (PowerSeries.C (7 : ZMod 13) * ·) hsub
    rw [← mul_assoc, ← map_mul, show (7 : ZMod 13) * 2 = 1 by decide, map_one, one_mul,
      mul_sub, ← map_mul, show (7 : ZMod 13) * 2 = 1 by decide, map_one] at hm
    rw [hm]; simp only [evalL, map_one, mul_zero, add_zero]
    rw [sub_eq_add_neg, show -(PowerSeries.C (7 : ZMod 13) * d) = d * PowerSeries.C (6 : ZMod 13) by
      rw [← neg_mul, zmod_C_neg_eq (p := 13) 7 6 (by decide), mul_comm]]
  have he43 : e4 ^ 3 = evalL d [1, 5] := by
    have h : e4 ^ 3 = e6 ^ 2 - d := by linear_combination hD
    rw [h, he62]; simp only [evalL, map_one, mul_zero, add_zero]
    have h5 : PowerSeries.C (6 : ZMod 13) - 1 = PowerSeries.C (5 : ZMod 13) := by rw [← map_one (PowerSeries.C (R := ZMod 13)), ← map_sub]; rfl
    linear_combination d * h5
  have hde4 : deltaPS e4 = PowerSeries.C (6 : ZMod 13) * d * e6 := by
    have h := congrArg (redP 13) ramanujan_E4Z
    rw [zsmul_eq_mul, map_mul, map_intCast, map_deltaPS, map_sub, map_mul] at h
    change ((3 : ℤ) : PowerSeries (ZMod 13)) * deltaPS e4 = e2 * e4 - e6 at h
    have hm := congrArg (PowerSeries.C (9 : ZMod 13) * ·) h
    rw [← mul_assoc, show PowerSeries.C (9 : ZMod 13) * ((3 : ℤ) : PowerSeries (ZMod 13)) = 1 by
      exact zmod_C_mul_intCast_one _ _ (by decide), one_mul, he2] at hm
    rw [hm, show e4 ^ 2 * e6 * e4 - e6 = (e4 ^ 3 - 1) * e6 by ring, he43]
    simp only [evalL, map_one, mul_zero, add_zero, add_sub_cancel_left]
    rw [show PowerSeries.C (9 : ZMod 13) * (d * PowerSeries.C (5 : ZMod 13) * e6) =
        (PowerSeries.C (9 : ZMod 13) * PowerSeries.C (5 : ZMod 13)) * d * e6 by ring, ← map_mul,
      show (9 : ZMod 13) * 5 = 6 by decide]
  have hde6 : deltaPS e6 = PowerSeries.C (3 : ZMod 13) * d * e4 ^ 2 := by
    have h := congrArg (redP 13) ramanujan_E6Z
    rw [zsmul_eq_mul, map_mul, map_intCast, map_deltaPS, map_sub, map_mul, map_pow] at h
    change ((2 : ℤ) : PowerSeries (ZMod 13)) * deltaPS e6 = e2 * e6 - e4 ^ 2 at h
    have hm := congrArg (PowerSeries.C (7 : ZMod 13) * ·) h
    rw [← mul_assoc, show PowerSeries.C (7 : ZMod 13) * ((2 : ℤ) : PowerSeries (ZMod 13)) = 1 by
      exact zmod_C_mul_intCast_one _ _ (by decide), one_mul, he2] at hm
    rw [hm, show e4 ^ 2 * e6 * e6 - e4 ^ 2 = (e6 ^ 2 - 1) * e4 ^ 2 by ring, he62]
    simp only [evalL, map_one, mul_zero, add_zero, add_sub_cancel_left]
    rw [show PowerSeries.C (7 : ZMod 13) * (d * PowerSeries.C (6 : ZMod 13) * e4 ^ 2) =
        (PowerSeries.C (7 : ZMod 13) * PowerSeries.C (6 : ZMod 13)) * d * e4 ^ 2 by ring, ← map_mul,
      show (7 : ZMod 13) * 6 = 3 by decide]
  have hdd : deltaPS d = e4 ^ 2 * e6 * d := by
    have h := congrArg (redP 13) deltaPS_DeltaPSZ
    rw [map_deltaPS, map_mul] at h
    change deltaPS d = e2 * d at h; rwa [he2] at h
  have hW : PowerSeries.X ^ 7 * redP 13 partGFZ * (redP 13 (eulerProd (K := ℤ)) ^ 13) ^ 13 = d ^ 7 := by
    have heu : redP 13 (eulerProd (K := ℤ)) * redP 13 partGFZ = 1 := by
      have := congrArg (redP 13) eulerProdZ_mul_partGFZ; simpa using this
    have hD7 : d ^ 7 = PowerSeries.X ^ 7 * redP 13 (eulerProd (K := ℤ)) ^ 168 := by
      simp [d, DeltaPSZ, PowerSeries.map_X]; ring
    rw [hD7]
    calc PowerSeries.X ^ 7 * redP 13 partGFZ * (redP 13 (eulerProd (K := ℤ)) ^ 13) ^ 13
        = PowerSeries.X ^ 7 * redP 13 (eulerProd (K := ℤ)) ^ 168 * (redP 13 (eulerProd (K := ℤ)) * redP 13 partGFZ) := by ring
      _ = PowerSeries.X ^ 7 * redP 13 (eulerProd (K := ℤ)) ^ 168 := by rw [heu, mul_one]
  exact ⟨he2, he43, he62, hde4, hde6, hdd, hW⟩
omit [Fact Prem] in
private lemma map_deltaPS_iter13 (r : ℕ) (g : PowerSeries ℤ) :
    redP 13 (deltaPS^[r] g) = deltaPS^[r] (redP 13 g) := by
  induction r with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_deltaPS, ih]
private lemma mod13_scale_eq {D : ℤ} {inv : ZMod 13} (hinv : inv * (D : ZMod 13) = 1)
    {P : P3Z} {Q : R13} (hQ : Q = r13Scale inv (p3zMod13 P))
    {f rhs : PowerSeries ℤ}
    (heq : D • f = evalP3 E2Z E4Z E6Z P * partGFZ + D • rhs) :
    redP 13 f = r13Eval (redP 13 E4Z) (redP 13 E6Z) (redP 13 DeltaPSZ) Q * redP 13 partGFZ + redP 13 rhs := by
  rcases mod13_setup with ⟨he2, he43, he62, _, _, _, _⟩
  have h := congrArg (redP 13) heq
  rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_add, map_mul, map_mul, map_intCast, evalP3_map] at h
  rw [he2, evalP3_mod13 he43 he62] at h
  have hm := congrArg (PowerSeries.C inv * ·) h
  have hi : PowerSeries.C inv * ((D : ℤ) : PowerSeries (ZMod 13)) = 1 := zmod_C_mul_intCast_one inv D hinv
  rw [← mul_assoc, hi, one_mul, mul_add, ← mul_assoc (PowerSeries.C inv) ((D : ℤ) : PowerSeries (ZMod 13)), hi, one_mul,
    ← mul_assoc, ← r13Eval_scale, ← hQ] at hm
  exact hm
private lemma rankMoment_2_mod13 :
    redP 13 (rankMomentZ 2) = r13Eval (redP 13 E4Z) (redP 13 E6Z) (redP 13 DeltaPSZ) N2_13 * redP 13 partGFZ + (redP 13 (rankMomentZ 1) + PowerSeries.C (1 : ZMod 13) * deltaPS^[1] (redP 13 (rankMomentZ 1))) := by
  rw [mod13_scale_eq (inv := (11 : ZMod 13)) (by decide) rfl rankMomentZ_2_eq]
  congr 1
  generalize rankMomentZ 1 = g
  simp only [map_add, zsmul_eq_mul, map_mul, map_intCast, map_deltaPS_iter13]
  rw [zmod_C_intCast_eq (-12) (1 : ZMod 13) (by decide)]
private lemma rankMoment_3_mod13 :
    redP 13 (rankMomentZ 3) = r13Eval (redP 13 E4Z) (redP 13 E6Z) (redP 13 DeltaPSZ) N3_13 * redP 13 partGFZ + (redP 13 (rankMomentZ 1) + PowerSeries.C (2 : ZMod 13) * deltaPS^[1] (redP 13 (rankMomentZ 1)) + PowerSeries.C (4 : ZMod 13) * deltaPS^[2] (redP 13 (rankMomentZ 1))) := by
  rw [mod13_scale_eq (inv := (3 : ZMod 13)) (by decide) rfl rankMomentZ_3_eq]
  congr 1
  generalize rankMomentZ 1 = g
  simp only [map_add, zsmul_eq_mul, map_mul, map_intCast, map_deltaPS_iter13]
  rw [zmod_C_intCast_eq (-24) (2 : ZMod 13) (by decide), zmod_C_intCast_eq (108) (4 : ZMod 13) (by decide)]
private lemma rankMoment_4_mod13 :
    redP 13 (rankMomentZ 4) = r13Eval (redP 13 E4Z) (redP 13 E6Z) (redP 13 DeltaPSZ) N4_13 * redP 13 partGFZ + (redP 13 (rankMomentZ 1) + PowerSeries.C (3 : ZMod 13) * deltaPS^[1] (redP 13 (rankMomentZ 1)) + PowerSeries.C (9 : ZMod 13) * deltaPS^[2] (redP 13 (rankMomentZ 1)) + PowerSeries.C (7 : ZMod 13) * deltaPS^[3] (redP 13 (rankMomentZ 1))) := by
  rw [mod13_scale_eq (inv := (7 : ZMod 13)) (by decide) rfl rankMomentZ_4_eq]
  congr 1
  generalize rankMomentZ 1 = g
  simp only [map_add, zsmul_eq_mul, map_mul, map_intCast, map_deltaPS_iter13]
  rw [zmod_C_intCast_eq (-36) (3 : ZMod 13) (by decide), zmod_C_intCast_eq (360) (9 : ZMod 13) (by decide), zmod_C_intCast_eq (-864) (7 : ZMod 13) (by decide)]
private lemma rankMoment_7_mod13 :
    redP 13 (rankMomentZ 7) = r13Eval (redP 13 E4Z) (redP 13 E6Z) (redP 13 DeltaPSZ) N7_13 * redP 13 partGFZ + (redP 13 (rankMomentZ 1) + PowerSeries.C (6 : ZMod 13) * deltaPS^[1] (redP 13 (rankMomentZ 1)) + PowerSeries.C (4 : ZMod 13) * deltaPS^[2] (redP 13 (rankMomentZ 1)) + PowerSeries.C (2 : ZMod 13) * deltaPS^[3] (redP 13 (rankMomentZ 1)) + PowerSeries.C (3 : ZMod 13) * deltaPS^[4] (redP 13 (rankMomentZ 1)) + PowerSeries.C (5 : ZMod 13) * deltaPS^[5] (redP 13 (rankMomentZ 1)) + PowerSeries.C (6 : ZMod 13) * deltaPS^[6] (redP 13 (rankMomentZ 1))) := by
  rw [mod13_scale_eq (inv := (12 : ZMod 13)) (by decide) rfl rankMomentZ_7_eq]
  congr 1
  generalize rankMomentZ 1 = g
  simp only [map_add, zsmul_eq_mul, map_mul, map_intCast, map_deltaPS_iter13]
  rw [zmod_C_intCast_eq (-72) (6 : ZMod 13) (by decide), zmod_C_intCast_eq (1980) (4 : ZMod 13) (by decide), zmod_C_intCast_eq (-25920) (2 : ZMod 13) (by decide), zmod_C_intCast_eq (163296) (3 : ZMod 13) (by decide), zmod_C_intCast_eq (-435456) (5 : ZMod 13) (by decide), zmod_C_intCast_eq (326592) (6 : ZMod 13) (by decide)]
omit [Fact Prem] in
private lemma NT_mod13_sum (a n : ℕ) (ha : 1 ≤ a) :
    PowerSeries.coeff n (redP 13 (rankMomentZ a)) =
      -(2 : ZMod 13) *
        ((1 : ZMod 13) ^ (2 * a - 1) * ↑(NT 1 13 n - NT 12 13 n) +
        ((2 : ZMod 13) ^ (2 * a - 1) * ↑(NT 2 13 n - NT 11 13 n) +
        ((3 : ZMod 13) ^ (2 * a - 1) * ↑(NT 3 13 n - NT 10 13 n) +
        ((4 : ZMod 13) ^ (2 * a - 1) * ↑(NT 4 13 n - NT 9 13 n) +
        ((5 : ZMod 13) ^ (2 * a - 1) * ↑(NT 5 13 n - NT 8 13 n) +
         (6 : ZMod 13) ^ (2 * a - 1) * ↑(NT 6 13 n - NT 7 13 n)))))) := by
  have h := (ZMod.intCast_eq_intCast_iff _ _ _).2 (NT_odd_moment_mod 13 a n ⟨6, rfl⟩ ha)
  rw [show (13 - 1) / 2 = 6 by decide, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.reduceSub,
    Int.cast_mul, Int.cast_ofNat] at h
  rw [redP, PowerSeries.coeff_map, rankMomentZ, PowerSeries.coeff_mk]
  simp only [eq_intCast, Int.cast_sum, Int.cast_pow]
  simp only [Int.cast_neg, Int.cast_sum, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h
  have hneg := congrArg (- ·) h; rw [neg_neg] at hneg; linear_combination -hneg
theorem con131 (n : ℕ) :
    NT 1 13 (13 * n + 1) - NT 12 13 (13 * n + 1) + NT 2 13 (13 * n + 1) - NT 11 13 (13 * n + 1)
      + 6 * NT 3 13 (13 * n + 1) - 6 * NT 10 13 (13 * n + 1) + 3 * NT 6 13 (13 * n + 1)
      - 3 * NT 7 13 (13 * n + 1) ≡ 0 [ZMOD 13] := by
  rcases mod13_setup with ⟨_, he43, he62, hde4, hde6, hdd, hW⟩
  set e4 := redP 13 E4Z; set e6 := redP 13 E6Z; set d := redP 13 DeltaPSZ
  set P131 := r13Add N2_13 (r13Add (r13Scale 12 N3_13) (r13Scale 2 N4_13))
  set Ppart := r13Eval e4 e6 d P131 * redP 13 partGFZ
  have hP0 : ∀ m, PowerSeries.coeff (13 * m + 1) Ppart = 0 := by
    have hT : PowerSeries.X ^ 7 * Ppart * (redP 13 (eulerProd (K := ℤ)) ^ 13) ^ 13 =
        deltaPS (r13Eval e4 e6 d G131) - PowerSeries.C (8 : ZMod 13) * r13Eval e4 e6 d G131 := by
      have hchk := congrArg (r13Eval e4 e6 d) mod13_con131_chk
      rw [r13Eval_add, ← r13Eval_delta he43 he62 hde4 hde6 hdd, r13Eval_scale,
        show PowerSeries.C (5 : ZMod 13) = -PowerSeries.C (8 : ZMod 13) by rw [← map_neg]; rfl,
        neg_mul, ← sub_eq_add_neg, T131, r13Eval_mulD7] at hchk
      rw [hchk]; dsimp only [Ppart, P131]
      calc PowerSeries.X ^ 7 * (r13Eval e4 e6 d (r13Add N2_13 (r13Add (r13Scale 12 N3_13) (r13Scale 2 N4_13))) * redP 13 partGFZ) * (redP 13 (eulerProd (K := ℤ)) ^ 13) ^ 13
          = (PowerSeries.X ^ 7 * redP 13 partGFZ * (redP 13 (eulerProd (K := ℤ)) ^ 13) ^ 13) * r13Eval e4 e6 d (r13Add N2_13 (r13Add (r13Scale 12 N3_13) (r13Scale 2 N4_13))) := by ring
        _ = d ^ 7 * r13Eval e4 e6 d (r13Add N2_13 (r13Add (r13Scale 12 N3_13) (r13Scale 2 N4_13))) := by rw [hW]
    have hg0 : PowerSeries.constantCoeff (redP 13 (eulerProd (K := ℤ)) ^ 13) = 1 := constantCoeff_redP_eulerProd_pow 13
    have h0 := coeff_prog_eq_zero_of_mul_pow_prime hg0 (r := 8) (by omega) (fun m => by
      rw [hT]; exact coeff_deltaPS_sub_eq_zero (8 : ZMod 13) _ (by rw [zmod_prog_cast]; rfl))
    intro m
    have hc := coeff_mul_X_pow 7 (13 * m + 1) Ppart
    rw [← hc, show 13 * m + 1 + 7 = 13 * m + 8 by omega]
    exact h0 m
  set F := PowerSeries.C (4 : ZMod 13) * redP 13 (rankMomentZ 1) + redP 13 (rankMomentZ 2) +
    PowerSeries.C (12 : ZMod 13) * redP 13 (rankMomentZ 3) + PowerSeries.C (2 : ZMod 13) * redP 13 (rankMomentZ 4)
  have hF0 : PowerSeries.coeff (13 * n + 1) F = 0 := by
    have hdec : F = Ppart + (PowerSeries.C (6 : ZMod 13) * redP 13 (rankMomentZ 1) +
        PowerSeries.C (5 : ZMod 13) * deltaPS^[1] (redP 13 (rankMomentZ 1)) +
        PowerSeries.C (1 : ZMod 13) * deltaPS^[2] (redP 13 (rankMomentZ 1)) +
        PowerSeries.C (1 : ZMod 13) * deltaPS^[3] (redP 13 (rankMomentZ 1))) := by
      dsimp only [F, Ppart, P131]
      rw [rankMoment_2_mod13, rankMoment_3_mod13, rankMoment_4_mod13,
        r13Eval_add, r13Eval_add, r13Eval_scale, r13Eval_scale]
      have hC : ∀ a b : ZMod 13, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) := fun a b => (map_mul _ a b).symm
      have hCa : ∀ a b : ZMod 13, PowerSeries.C a + PowerSeries.C b = PowerSeries.C (a + b) := fun a b => (map_add _ a b).symm
      set N1 := redP 13 (rankMomentZ 1)
      have h1 : PowerSeries.C (4 : ZMod 13) + 1 + PowerSeries.C (12 : ZMod 13) * 1 + PowerSeries.C (2 : ZMod 13) * 1 = PowerSeries.C (6 : ZMod 13) := by
        rw [← map_one (PowerSeries.C (R := ZMod 13))]; simp only [hC, hCa]; rfl
      have h2 : PowerSeries.C (1 : ZMod 13) + PowerSeries.C (12 : ZMod 13) * PowerSeries.C (2 : ZMod 13) +
          PowerSeries.C (2 : ZMod 13) * PowerSeries.C (3 : ZMod 13) = PowerSeries.C (5 : ZMod 13) := by simp only [hC, hCa]; rfl
      have h3 : PowerSeries.C (12 : ZMod 13) * PowerSeries.C (4 : ZMod 13) +
          PowerSeries.C (2 : ZMod 13) * PowerSeries.C (9 : ZMod 13) = PowerSeries.C (1 : ZMod 13) := by simp only [hC, hCa]; rfl
      have h4 : PowerSeries.C (2 : ZMod 13) * PowerSeries.C (7 : ZMod 13) = PowerSeries.C (1 : ZMod 13) := by simp only [hC]; rfl
      linear_combination N1 * h1 + deltaPS^[1] N1 * h2 + deltaPS^[2] N1 * h3 + deltaPS^[3] N1 * h4
    rw [hdec, map_add, hP0 n, zero_add]
    simp only [map_add, PowerSeries.coeff_C_mul, deltaPS_iter_coeff, Nat.cast_add, Nat.cast_mul,
      CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one]
    have : ((6 : ZMod 13) + 5 * 1 ^ 1 + 1 * 1 ^ 2 + 1 * 1 ^ 3) = 0 := by decide
    linear_combination PowerSeries.coeff (13 * n + 1) (redP 13 (rankMomentZ 1)) * this
  apply intModEq_of_zmod
  dsimp only [F] at hF0
  simp only [map_add, PowerSeries.coeff_C_mul] at hF0
  rw [NT_mod13_sum 1 _ (by omega), NT_mod13_sum 2 _ (by omega), NT_mod13_sum 3 _ (by omega), NT_mod13_sum 4 _ (by omega)] at hF0
  have hlin : (4 : ZMod 13) * (-(2 : ZMod 13) *
      ((1 : ZMod 13) ^ 1 * ↑(NT 1 13 (13 * n + 1) - NT 12 13 (13 * n + 1)) +
      ((2 : ZMod 13) ^ 1 * ↑(NT 2 13 (13 * n + 1) - NT 11 13 (13 * n + 1)) +
      ((3 : ZMod 13) ^ 1 * ↑(NT 3 13 (13 * n + 1) - NT 10 13 (13 * n + 1)) +
      ((4 : ZMod 13) ^ 1 * ↑(NT 4 13 (13 * n + 1) - NT 9 13 (13 * n + 1)) +
      ((5 : ZMod 13) ^ 1 * ↑(NT 5 13 (13 * n + 1) - NT 8 13 (13 * n + 1)) +
       (6 : ZMod 13) ^ 1 * ↑(NT 6 13 (13 * n + 1) - NT 7 13 (13 * n + 1)))))))) +
      (-(2 : ZMod 13) *
      ((1 : ZMod 13) ^ 3 * ↑(NT 1 13 (13 * n + 1) - NT 12 13 (13 * n + 1)) +
      ((2 : ZMod 13) ^ 3 * ↑(NT 2 13 (13 * n + 1) - NT 11 13 (13 * n + 1)) +
      ((3 : ZMod 13) ^ 3 * ↑(NT 3 13 (13 * n + 1) - NT 10 13 (13 * n + 1)) +
      ((4 : ZMod 13) ^ 3 * ↑(NT 4 13 (13 * n + 1) - NT 9 13 (13 * n + 1)) +
      ((5 : ZMod 13) ^ 3 * ↑(NT 5 13 (13 * n + 1) - NT 8 13 (13 * n + 1)) +
       (6 : ZMod 13) ^ 3 * ↑(NT 6 13 (13 * n + 1) - NT 7 13 (13 * n + 1)))))))) +
      (12 : ZMod 13) * (-(2 : ZMod 13) *
      ((1 : ZMod 13) ^ 5 * ↑(NT 1 13 (13 * n + 1) - NT 12 13 (13 * n + 1)) +
      ((2 : ZMod 13) ^ 5 * ↑(NT 2 13 (13 * n + 1) - NT 11 13 (13 * n + 1)) +
      ((3 : ZMod 13) ^ 5 * ↑(NT 3 13 (13 * n + 1) - NT 10 13 (13 * n + 1)) +
      ((4 : ZMod 13) ^ 5 * ↑(NT 4 13 (13 * n + 1) - NT 9 13 (13 * n + 1)) +
      ((5 : ZMod 13) ^ 5 * ↑(NT 5 13 (13 * n + 1) - NT 8 13 (13 * n + 1)) +
       (6 : ZMod 13) ^ 5 * ↑(NT 6 13 (13 * n + 1) - NT 7 13 (13 * n + 1)))))))) +
      (2 : ZMod 13) * (-(2 : ZMod 13) *
      ((1 : ZMod 13) ^ 7 * ↑(NT 1 13 (13 * n + 1) - NT 12 13 (13 * n + 1)) +
      ((2 : ZMod 13) ^ 7 * ↑(NT 2 13 (13 * n + 1) - NT 11 13 (13 * n + 1)) +
      ((3 : ZMod 13) ^ 7 * ↑(NT 3 13 (13 * n + 1) - NT 10 13 (13 * n + 1)) +
      ((4 : ZMod 13) ^ 7 * ↑(NT 4 13 (13 * n + 1) - NT 9 13 (13 * n + 1)) +
      ((5 : ZMod 13) ^ 7 * ↑(NT 5 13 (13 * n + 1) - NT 8 13 (13 * n + 1)) +
       (6 : ZMod 13) ^ 7 * ↑(NT 6 13 (13 * n + 1) - NT 7 13 (13 * n + 1)))))))) =
      ((NT 1 13 (13 * n + 1) - NT 12 13 (13 * n + 1) + NT 2 13 (13 * n + 1) - NT 11 13 (13 * n + 1)
        + 6 * NT 3 13 (13 * n + 1) - 6 * NT 10 13 (13 * n + 1) + 3 * NT 6 13 (13 * n + 1)
        - 3 * NT 7 13 (13 * n + 1) : ℤ) : ZMod 13) := by
    have hc1 : (4 : ZMod 13) * (-2) * 1 ^ 1 + (-2) * 1 ^ 3 + 12 * (-2) * 1 ^ 5 + 2 * (-2) * 1 ^ 7 = 1 := by decide
    have hc2 : (4 : ZMod 13) * (-2) * 2 ^ 1 + (-2) * 2 ^ 3 + 12 * (-2) * 2 ^ 5 + 2 * (-2) * 2 ^ 7 = 1 := by decide
    have hc3 : (4 : ZMod 13) * (-2) * 3 ^ 1 + (-2) * 3 ^ 3 + 12 * (-2) * 3 ^ 5 + 2 * (-2) * 3 ^ 7 = 6 := by decide
    have hc4 : (4 : ZMod 13) * (-2) * 4 ^ 1 + (-2) * 4 ^ 3 + 12 * (-2) * 4 ^ 5 + 2 * (-2) * 4 ^ 7 = 0 := by decide
    have hc5 : (4 : ZMod 13) * (-2) * 5 ^ 1 + (-2) * 5 ^ 3 + 12 * (-2) * 5 ^ 5 + 2 * (-2) * 5 ^ 7 = 0 := by decide
    have hc6 : (4 : ZMod 13) * (-2) * 6 ^ 1 + (-2) * 6 ^ 3 + 12 * (-2) * 6 ^ 5 + 2 * (-2) * 6 ^ 7 = 3 := by decide
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination ((NT 1 13 (13 * n + 1) : ZMod 13) - NT 12 13 (13 * n + 1)) * hc1 +
      ((NT 2 13 (13 * n + 1) : ZMod 13) - NT 11 13 (13 * n + 1)) * hc2 +
      ((NT 3 13 (13 * n + 1) : ZMod 13) - NT 10 13 (13 * n + 1)) * hc3 +
      ((NT 4 13 (13 * n + 1) : ZMod 13) - NT 9 13 (13 * n + 1)) * hc4 +
      ((NT 5 13 (13 * n + 1) : ZMod 13) - NT 8 13 (13 * n + 1)) * hc5 +
      ((NT 6 13 (13 * n + 1) : ZMod 13) - NT 7 13 (13 * n + 1)) * hc6
  rw [← hlin]; exact hF0
theorem con133 (n : ℕ) :
    NT 1 13 (13 * n + 3) - NT 12 13 (13 * n + 3) + 3 * NT 3 13 (13 * n + 3) - 3 * NT 10 13 (13 * n + 3)
      - 4 * NT 4 13 (13 * n + 3) + 4 * NT 9 13 (13 * n + 3) + NT 5 13 (13 * n + 3)
      - NT 8 13 (13 * n + 3) - 2 * NT 6 13 (13 * n + 3) + 2 * NT 7 13 (13 * n + 3) ≡ 0 [ZMOD 13] := by
  rcases mod13_setup with ⟨_, he43, he62, hde4, hde6, hdd, hW⟩
  set e4 := redP 13 E4Z; set e6 := redP 13 E6Z; set d := redP 13 DeltaPSZ
  have hfermat : redP 13 (rankMomentZ 7) = redP 13 (rankMomentZ 1) := by
    ext m
    simp only [redP, PowerSeries.coeff_map, rankMomentZ, PowerSeries.coeff_mk,
      eq_intCast, Int.cast_sum, Int.cast_pow]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc (rank p : ZMod 13) ^ 14 = (rank p : ZMod 13) ^ 13 * (rank p : ZMod 13) := by ring
      _ = (rank p : ZMod 13) * (rank p : ZMod 13) := by rw [ZMod.pow_card]
      _ = (rank p : ZMod 13) ^ 2 := by ring
  set P133 := r13Add (r13Scale 3 N2_13) (r13Add N3_13 (r13Add (r13Scale 2 N4_13) (r13Scale 4 N7_13)))
  set Ppart := r13Eval e4 e6 d P133 * redP 13 partGFZ
  have hP0 : ∀ m, PowerSeries.coeff (13 * m + 3) Ppart = 0 := by
    have hT : PowerSeries.X ^ 7 * Ppart * (redP 13 (eulerProd (K := ℤ)) ^ 13) ^ 13 =
        deltaPS (r13Eval e4 e6 d G133) - PowerSeries.C (10 : ZMod 13) * r13Eval e4 e6 d G133 := by
      have hchk := congrArg (r13Eval e4 e6 d) mod13_con133_chk
      rw [r13Eval_add, ← r13Eval_delta he43 he62 hde4 hde6 hdd, r13Eval_scale,
        show PowerSeries.C (3 : ZMod 13) = -PowerSeries.C (10 : ZMod 13) by rw [← map_neg]; rfl,
        neg_mul, ← sub_eq_add_neg, T133, r13Eval_mulD7] at hchk
      rw [hchk]; dsimp only [Ppart, P133]
      calc PowerSeries.X ^ 7 * (r13Eval e4 e6 d (r13Add (r13Scale 3 N2_13) (r13Add N3_13 (r13Add (r13Scale 2 N4_13) (r13Scale 4 N7_13)))) * redP 13 partGFZ) * (redP 13 (eulerProd (K := ℤ)) ^ 13) ^ 13
          = (PowerSeries.X ^ 7 * redP 13 partGFZ * (redP 13 (eulerProd (K := ℤ)) ^ 13) ^ 13) * r13Eval e4 e6 d (r13Add (r13Scale 3 N2_13) (r13Add N3_13 (r13Add (r13Scale 2 N4_13) (r13Scale 4 N7_13)))) := by ring
        _ = d ^ 7 * r13Eval e4 e6 d (r13Add (r13Scale 3 N2_13) (r13Add N3_13 (r13Add (r13Scale 2 N4_13) (r13Scale 4 N7_13)))) := by rw [hW]
    have hg0 : PowerSeries.constantCoeff (redP 13 (eulerProd (K := ℤ)) ^ 13) = 1 := constantCoeff_redP_eulerProd_pow 13
    have h0 := coeff_prog_eq_zero_of_mul_pow_prime hg0 (r := 10) (by omega) (fun m => by
      rw [hT]; exact coeff_deltaPS_sub_eq_zero (10 : ZMod 13) _ (by rw [zmod_prog_cast]; rfl))
    intro m
    have hc := coeff_mul_X_pow 7 (13 * m + 3) Ppart
    rw [← hc, show 13 * m + 3 + 7 = 13 * m + 10 by omega]
    exact h0 m
  set F := PowerSeries.C (3 : ZMod 13) * redP 13 (rankMomentZ 2) + redP 13 (rankMomentZ 3) +
    PowerSeries.C (2 : ZMod 13) * redP 13 (rankMomentZ 4)
  have hF0 : PowerSeries.coeff (13 * n + 3) F = 0 := by
    have hF_eq : F = F + PowerSeries.C (4 : ZMod 13) * (redP 13 (rankMomentZ 7) - redP 13 (rankMomentZ 1)) := by
      rw [hfermat, sub_self, mul_zero, add_zero]
    have hdec : F = Ppart + (
        PowerSeries.C (6 : ZMod 13) * redP 13 (rankMomentZ 1) +
        PowerSeries.C (9 : ZMod 13) * deltaPS^[1] (redP 13 (rankMomentZ 1)) +
        PowerSeries.C (12 : ZMod 13) * deltaPS^[2] (redP 13 (rankMomentZ 1)) +
        PowerSeries.C (9 : ZMod 13) * deltaPS^[3] (redP 13 (rankMomentZ 1)) +
        PowerSeries.C (12 : ZMod 13) * deltaPS^[4] (redP 13 (rankMomentZ 1)) +
        PowerSeries.C (7 : ZMod 13) * deltaPS^[5] (redP 13 (rankMomentZ 1)) +
        PowerSeries.C (11 : ZMod 13) * deltaPS^[6] (redP 13 (rankMomentZ 1))) := by
      rw [hF_eq]; dsimp only [F, Ppart, P133]
      rw [rankMoment_2_mod13, rankMoment_3_mod13, rankMoment_4_mod13, rankMoment_7_mod13,
        r13Eval_add, r13Eval_add, r13Eval_add, r13Eval_scale, r13Eval_scale, r13Eval_scale]
      have hC : ∀ a b : ZMod 13, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) := fun a b => (map_mul _ a b).symm
      have hCa : ∀ a b : ZMod 13, PowerSeries.C a + PowerSeries.C b = PowerSeries.C (a + b) := fun a b => (map_add _ a b).symm
      have hCs : ∀ a b : ZMod 13, PowerSeries.C a - PowerSeries.C b = PowerSeries.C (a - b) := fun a b => (map_sub _ a b).symm
      set N1 := redP 13 (rankMomentZ 1)
      have h0 : PowerSeries.C (3 : ZMod 13) * 1 + 1 + PowerSeries.C (2 : ZMod 13) * 1 +
          PowerSeries.C (4 : ZMod 13) * 1 - PowerSeries.C (4 : ZMod 13) * 1 = PowerSeries.C (6 : ZMod 13) := by
        rw [← map_one (PowerSeries.C (R := ZMod 13))]; simp only [hC, hCa, hCs]; rfl
      have h1 : PowerSeries.C (3 : ZMod 13) * PowerSeries.C (1 : ZMod 13) + PowerSeries.C (2 : ZMod 13) +
          PowerSeries.C (2 : ZMod 13) * PowerSeries.C (3 : ZMod 13) +
          PowerSeries.C (4 : ZMod 13) * PowerSeries.C (6 : ZMod 13) = PowerSeries.C (9 : ZMod 13) := by simp only [hC, hCa]; rfl
      have h2 : PowerSeries.C (4 : ZMod 13) + PowerSeries.C (2 : ZMod 13) * PowerSeries.C (9 : ZMod 13) +
          PowerSeries.C (4 : ZMod 13) * PowerSeries.C (4 : ZMod 13) = PowerSeries.C (12 : ZMod 13) := by simp only [hC, hCa]; rfl
      have h3 : PowerSeries.C (2 : ZMod 13) * PowerSeries.C (7 : ZMod 13) +
          PowerSeries.C (4 : ZMod 13) * PowerSeries.C (2 : ZMod 13) = PowerSeries.C (9 : ZMod 13) := by simp only [hC, hCa]; rfl
      have h4 : PowerSeries.C (4 : ZMod 13) * PowerSeries.C (3 : ZMod 13) = PowerSeries.C (12 : ZMod 13) := by simp only [hC]; rfl
      have h5 : PowerSeries.C (4 : ZMod 13) * PowerSeries.C (5 : ZMod 13) = PowerSeries.C (7 : ZMod 13) := by simp only [hC]; rfl
      have h6 : PowerSeries.C (4 : ZMod 13) * PowerSeries.C (6 : ZMod 13) = PowerSeries.C (11 : ZMod 13) := by simp only [hC]; rfl
      linear_combination N1 * h0 + deltaPS^[1] N1 * h1 + deltaPS^[2] N1 * h2 + deltaPS^[3] N1 * h3 +
        deltaPS^[4] N1 * h4 + deltaPS^[5] N1 * h5 + deltaPS^[6] N1 * h6
    rw [hdec, map_add, hP0 n, zero_add]
    simp only [map_add, PowerSeries.coeff_C_mul, deltaPS_iter_coeff, Nat.cast_add, Nat.cast_mul,
      CharP.cast_eq_zero, zero_mul, zero_add]
    have : ((6 : ZMod 13) + 9 * 3 ^ 1 + 12 * 3 ^ 2 + 9 * 3 ^ 3 + 12 * 3 ^ 4 + 7 * 3 ^ 5 + 11 * 3 ^ 6) = 0 := by decide
    linear_combination PowerSeries.coeff (13 * n + 3) (redP 13 (rankMomentZ 1)) * this
  apply intModEq_of_zmod
  dsimp only [F] at hF0
  simp only [map_add, PowerSeries.coeff_C_mul] at hF0
  rw [NT_mod13_sum 2 _ (by omega), NT_mod13_sum 3 _ (by omega), NT_mod13_sum 4 _ (by omega)] at hF0
  have hlin : (3 : ZMod 13) * (-(2 : ZMod 13) *
      ((1 : ZMod 13) ^ 3 * ↑(NT 1 13 (13 * n + 3) - NT 12 13 (13 * n + 3)) +
      ((2 : ZMod 13) ^ 3 * ↑(NT 2 13 (13 * n + 3) - NT 11 13 (13 * n + 3)) +
      ((3 : ZMod 13) ^ 3 * ↑(NT 3 13 (13 * n + 3) - NT 10 13 (13 * n + 3)) +
      ((4 : ZMod 13) ^ 3 * ↑(NT 4 13 (13 * n + 3) - NT 9 13 (13 * n + 3)) +
      ((5 : ZMod 13) ^ 3 * ↑(NT 5 13 (13 * n + 3) - NT 8 13 (13 * n + 3)) +
       (6 : ZMod 13) ^ 3 * ↑(NT 6 13 (13 * n + 3) - NT 7 13 (13 * n + 3)))))))) +
      (-(2 : ZMod 13) *
      ((1 : ZMod 13) ^ 5 * ↑(NT 1 13 (13 * n + 3) - NT 12 13 (13 * n + 3)) +
      ((2 : ZMod 13) ^ 5 * ↑(NT 2 13 (13 * n + 3) - NT 11 13 (13 * n + 3)) +
      ((3 : ZMod 13) ^ 5 * ↑(NT 3 13 (13 * n + 3) - NT 10 13 (13 * n + 3)) +
      ((4 : ZMod 13) ^ 5 * ↑(NT 4 13 (13 * n + 3) - NT 9 13 (13 * n + 3)) +
      ((5 : ZMod 13) ^ 5 * ↑(NT 5 13 (13 * n + 3) - NT 8 13 (13 * n + 3)) +
       (6 : ZMod 13) ^ 5 * ↑(NT 6 13 (13 * n + 3) - NT 7 13 (13 * n + 3)))))))) +
      (2 : ZMod 13) * (-(2 : ZMod 13) *
      ((1 : ZMod 13) ^ 7 * ↑(NT 1 13 (13 * n + 3) - NT 12 13 (13 * n + 3)) +
      ((2 : ZMod 13) ^ 7 * ↑(NT 2 13 (13 * n + 3) - NT 11 13 (13 * n + 3)) +
      ((3 : ZMod 13) ^ 7 * ↑(NT 3 13 (13 * n + 3) - NT 10 13 (13 * n + 3)) +
      ((4 : ZMod 13) ^ 7 * ↑(NT 4 13 (13 * n + 3) - NT 9 13 (13 * n + 3)) +
      ((5 : ZMod 13) ^ 7 * ↑(NT 5 13 (13 * n + 3) - NT 8 13 (13 * n + 3)) +
       (6 : ZMod 13) ^ 7 * ↑(NT 6 13 (13 * n + 3) - NT 7 13 (13 * n + 3)))))))) =
      ((NT 1 13 (13 * n + 3) - NT 12 13 (13 * n + 3) + 3 * NT 3 13 (13 * n + 3) - 3 * NT 10 13 (13 * n + 3)
        - 4 * NT 4 13 (13 * n + 3) + 4 * NT 9 13 (13 * n + 3) + NT 5 13 (13 * n + 3)
        - NT 8 13 (13 * n + 3) - 2 * NT 6 13 (13 * n + 3) + 2 * NT 7 13 (13 * n + 3) : ℤ) : ZMod 13) := by
    have hc1 : (3 : ZMod 13) * (-2) * 1 ^ 3 + (-2) * 1 ^ 5 + 2 * (-2) * 1 ^ 7 = 1 := by decide
    have hc2 : (3 : ZMod 13) * (-2) * 2 ^ 3 + (-2) * 2 ^ 5 + 2 * (-2) * 2 ^ 7 = 0 := by decide
    have hc3 : (3 : ZMod 13) * (-2) * 3 ^ 3 + (-2) * 3 ^ 5 + 2 * (-2) * 3 ^ 7 = 3 := by decide
    have hc4 : (3 : ZMod 13) * (-2) * 4 ^ 3 + (-2) * 4 ^ 5 + 2 * (-2) * 4 ^ 7 = -4 := by decide
    have hc5 : (3 : ZMod 13) * (-2) * 5 ^ 3 + (-2) * 5 ^ 5 + 2 * (-2) * 5 ^ 7 = 1 := by decide
    have hc6 : (3 : ZMod 13) * (-2) * 6 ^ 3 + (-2) * 6 ^ 5 + 2 * (-2) * 6 ^ 7 = -2 := by decide
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination ((NT 1 13 (13 * n + 3) : ZMod 13) - NT 12 13 (13 * n + 3)) * hc1 +
      ((NT 2 13 (13 * n + 3) : ZMod 13) - NT 11 13 (13 * n + 3)) * hc2 +
      ((NT 3 13 (13 * n + 3) : ZMod 13) - NT 10 13 (13 * n + 3)) * hc3 +
      ((NT 4 13 (13 * n + 3) : ZMod 13) - NT 9 13 (13 * n + 3)) * hc4 +
      ((NT 5 13 (13 * n + 3) : ZMod 13) - NT 8 13 (13 * n + 3)) * hc5 +
      ((NT 6 13 (13 * n + 3) : ZMod 13) - NT 7 13 (13 * n + 3)) * hc6
  rw [← hlin]; exact hF0

end WithPrem
end LeafModP


theorem OMA.solution : OMA.R_arxiv_2005_01272_R2_H1_R1.H4 := by
  intro h
  have : Fact LeafModP.Prem := ⟨h⟩
  intro n
  refine ⟨?_, ?_⟩
  · have h1 := LeafModP.con131 n; convert h1 using 1; ring
  · have h2 := LeafModP.con133 n; convert h2 using 1; ring
