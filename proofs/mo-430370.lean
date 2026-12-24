import OMAStatements.S_mo_430370
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set Filter Metric

namespace OMA.X126W2B
open OMA.S_mo_430370

noncomputable def lev (p : ℝ) (k : ℤ) : ℤ := ⌊p * k⌋

noncomputable def idx {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) : (Fin d → ℤ) × ℤ :=
  (fun j => ⌊z.1 j * (2:ℝ) ^ k⌋, ⌊z.2 * (2:ℝ) ^ (lev p k)⌋)

theorem floor_coarse (y : ℝ) (e : ℤ) (n : ℕ) (N : ℤ) :
    N ≤ ⌊y * (2:ℝ) ^ e⌋ ↔ N * 2 ^ n ≤ ⌊y * (2:ℝ) ^ (e + n)⌋ := by
  rw [Int.le_floor, Int.le_floor, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]
  push_cast
  rw [← mul_assoc, mul_le_mul_iff_of_pos_right (by positivity)]

theorem floor_det (y y' : ℝ) (e e' : ℤ) (h : e ≤ e')
    (hy : ⌊y * (2:ℝ) ^ e'⌋ = ⌊y' * (2:ℝ) ^ e'⌋) : ⌊y * (2:ℝ) ^ e⌋ = ⌊y' * (2:ℝ) ^ e⌋ := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  have he : e' = e + n := by omega
  subst he
  apply le_antisymm
  · rw [floor_coarse y' e n, ← hy, ← floor_coarse]
  · rw [floor_coarse y e n, hy, ← floor_coarse]

theorem lev_mono {p : ℝ} (hp : 0 ≤ p) {k l : ℤ} (h : k ≤ l) : lev p k ≤ lev p l :=
  Int.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hp)

theorem idx_mono {d : ℕ} {p : ℝ} (hp : 0 ≤ p) {k l : ℤ} (h : k ≤ l) {z w : SpaceTime d}
    (hzw : idx p l w = idx p l z) : idx p k w = idx p k z := by
  simp only [idx, Prod.mk.injEq] at hzw ⊢
  refine ⟨funext fun j => floor_det _ _ _ _ h (congrFun hzw.1 j),
    floor_det _ _ _ _ (lev_mono hp h) hzw.2⟩

def cell {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) : Set (SpaceTime d) :=
  {w | idx p k w = idx p k z}

theorem mem_cell_self {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) : z ∈ cell p k z := rfl

theorem cell_nest {d : ℕ} {p : ℝ} (hp : 0 ≤ p) {k l : ℤ} (h : k ≤ l) {z w : SpaceTime d}
    (hne : (cell p k z ∩ cell p l w).Nonempty) : cell p l w ⊆ cell p k z := by
  obtain ⟨u, hu1, hu2⟩ := hne
  intro v hv
  simp only [cell, Set.mem_ofPred_eq] at *
  rw [idx_mono hp h hv, ← idx_mono hp h hu2, hu1]

theorem cell_eq_of_mem {d : ℕ} {p : ℝ} {k : ℤ} {z w : SpaceTime d} (h : w ∈ cell p k z) :
    cell p k w = cell p k z := by
  ext v; simp only [cell, Set.mem_ofPred_eq] at *; rw [h]

noncomputable def cyl {d : ℕ} (p : ℝ) (k : ℤ) (m : (Fin d → ℤ) × ℤ) : AnisoCylinder d where
  x0 := fun j => m.1 j * (2:ℝ) ^ (-k)
  t0 := m.2 * (2:ℝ) ^ (-lev p k)
  rx := (2:ℝ) ^ (-k)
  rt := (2:ℝ) ^ (-lev p k)
  rx_pos := by positivity
  rt_pos := by positivity

theorem floor_iff (y : ℝ) (k M : ℤ) :
    ⌊y * (2:ℝ) ^ k⌋ = M ↔ y ∈ Ico (M * (2:ℝ) ^ (-k)) (M * (2:ℝ) ^ (-k) + (2:ℝ) ^ (-k)) := by
  have ha : (0:ℝ) < (2:ℝ) ^ k := by positivity
  have hb : (0:ℝ) < (2:ℝ) ^ (-k) := by positivity
  have hab : (2:ℝ) ^ k * (2:ℝ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; simp
  have hy : y * 2 ^ k * 2 ^ (-k) = y := by rw [mul_assoc, hab, mul_one]
  have hM : (M:ℝ) * 2 ^ (-k) * 2 ^ k = M := by rw [mul_assoc, mul_comm (2 ^ (-k) : ℝ), hab, mul_one]
  have hb1 : (2:ℝ) ^ (-k) * 2 ^ k = 1 := by rw [mul_comm, hab]
  rw [Int.floor_eq_iff, mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := mul_le_mul_of_nonneg_right h1 hb.le
    have e2 := mul_lt_mul_of_pos_right h2 hb
    rw [hy] at e1 e2
    refine ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have e1 := mul_le_mul_of_nonneg_right h1 ha.le
    have e2 := mul_lt_mul_of_pos_right h2 ha
    rw [hM] at e1
    rw [add_mul, hM, hb1] at e2
    refine ⟨by linarith, by linarith⟩

theorem mem_cyl {d : ℕ} (p : ℝ) (k : ℤ) (m : (Fin d → ℤ) × ℤ) (w : SpaceTime d) :
    w ∈ (cyl p k m).toSet ↔ idx p k w = m := by
  simp only [AnisoCylinder.toSet, cyl, mem_prod, Set.mem_pi, mem_univ, idx, forall_const]
  rw [Prod.ext_iff, funext_iff]
  simp only [floor_iff]

theorem cell_eq_cyl {d : ℕ} (p : ℝ) (k : ℤ) (z : SpaceTime d) :
    cell p k z = (cyl p k (idx p k z)).toSet := by
  ext w; rw [mem_cyl]; rfl

theorem measurableSet_toSet {d : ℕ} (Q : AnisoCylinder d) : MeasurableSet Q.toSet :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).prod measurableSet_Ico

theorem volume_toSet {d : ℕ} (Q : AnisoCylinder d) :
    volume Q.toSet = ENNReal.ofReal (Q.rx ^ d * Q.rt) := by
  rw [AnisoCylinder.toSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_Ico,
    Real.volume_Ico]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_mul (pow_nonneg Q.rx_pos.le _), ENNReal.ofReal_pow Q.rx_pos.le]

theorem volume_real_toSet {d : ℕ} (Q : AnisoCylinder d) :
    volume.real Q.toSet = Q.rx ^ d * Q.rt := by
  rw [measureReal_def, volume_toSet, ENNReal.toReal_ofReal]
  exact mul_nonneg (pow_nonneg Q.rx_pos.le _) Q.rt_pos.le

theorem volume_real_pos {d : ℕ} (Q : AnisoCylinder d) : 0 < volume.real Q.toSet := by
  rw [volume_real_toSet]; exact mul_pos (pow_pos Q.rx_pos _) Q.rt_pos

theorem interior_nonempty {d : ℕ} (Q : AnisoCylinder d) : (interior Q.toSet).Nonempty := by
  have ho : IsOpen ((Set.pi univ (fun j : Fin d => Ioo (Q.x0 j) (Q.x0 j + Q.rx))) ×ˢ
      Ioo Q.t0 (Q.t0 + Q.rt)) :=
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).prod isOpen_Ioo
  refine ⟨(fun j => Q.x0 j + Q.rx / 2, Q.t0 + Q.rt / 2), interior_maximal ?_ ho ?_⟩
  · exact prod_mono (pi_mono fun _ _ => Ioo_subset_Ico_self) Ioo_subset_Ico_self
  · have := Q.rx_pos; have := Q.rt_pos
    simp only [mem_prod, Set.mem_pi, mem_univ, mem_Ioo, forall_const]
    exact ⟨fun _ => ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end OMA.X126W2B

namespace OMA.X126W2B
open OMA.S_mo_430370

theorem cell_subset_ball {d : ℕ} {p : ℝ} (k : ℤ) (z : SpaceTime d) {ε : ℝ}
    (h1 : (2:ℝ) ^ (-k) ≤ ε) (h2 : (2:ℝ) ^ (-lev p k) ≤ ε) : cell p k z ⊆ closedBall z ε := by
  intro w hw
  have hz : z ∈ (cyl p k (idx p k z)).toSet := (mem_cyl _ _ _ _).2 rfl
  have hw' : w ∈ (cyl p k (idx p k z)).toSet := (mem_cyl _ _ _ _).2 hw
  simp only [AnisoCylinder.toSet, cyl, mem_prod, Set.mem_pi, mem_univ, forall_const,
    mem_Ico] at hz hw'
  obtain ⟨hz1, hz2, hz3⟩ := hz
  obtain ⟨hw1, hw2, hw3⟩ := hw'
  rw [mem_closedBall, Prod.dist_eq, max_le_iff]
  have hε : 0 ≤ ε := le_trans (by positivity) h1
  refine ⟨(dist_pi_le_iff hε).2 fun j => ?_, ?_⟩
  · rw [Real.dist_eq, abs_le]
    have := hz1 j; have := hw1 j
    constructor <;> linarith [(hz1 j).1, (hz1 j).2, (hw1 j).1, (hw1 j).2]
  · rw [Real.dist_eq, abs_le]; constructor <;> linarith

theorem exists_fine (p : ℝ) (hp : 0 < p) (K : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, K ≤ k ∧ (2:ℝ) ^ (-k) ≤ ε ∧ (2:ℝ) ^ (-lev p k) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
  have hn' : (2:ℝ) ^ (-(n:ℤ)) ≤ ε := by
    rw [zpow_neg, zpow_natCast, ← one_div, ← one_div_pow]; exact hn.le
  set k : ℤ := max K (max n ⌈(n:ℝ) / p⌉) with hk
  have hk1 := le_max_left (n:ℤ) ⌈(n:ℝ) / p⌉
  have hk2 := le_max_right (n:ℤ) ⌈(n:ℝ) / p⌉
  have hk3 := le_max_right K (max (n:ℤ) ⌈(n:ℝ) / p⌉)
  refine ⟨k, le_max_left _ _, ?_, ?_⟩
  · exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hn'
  · refine le_trans (zpow_le_zpow_right₀ (by norm_num) ?_) hn'
    have hc : (n:ℝ) / p ≤ (k:ℝ) := by
      have := Int.le_ceil ((n:ℝ) / p)
      have h' : ((⌈(n:ℝ) / p⌉ : ℤ) : ℝ) ≤ (k:ℝ) := by exact_mod_cast le_trans hk2 hk3
      linarith
    have : (n:ℤ) ≤ lev p k := by
      rw [lev, Int.le_floor]
      rw [div_le_iff₀ hp] at hc
      push_cast; linarith
    omega

theorem covering_aux {d : ℕ} (p : ℝ) (hp : 0 < p) (K : ℤ) (s : Set (SpaceTime d))
    (f : SpaceTime d → Set (Set (SpaceTime d)))
    (h1 : ∀ x ∈ s, f x ⊆ {t | ∃ k, K ≤ k ∧ t = cell p k x})
    (h2 : ∀ x ∈ s, ∀ ε > (0:ℝ), ∃ t ∈ f x, t ⊆ closedBall x ε) :
    ∃ t : Set (SpaceTime d × Set (SpaceTime d)), (∀ q ∈ t, q.1 ∈ s) ∧
      (t.PairwiseDisjoint fun q ↦ q.2) ∧
      (∀ q ∈ t, q.2 ∈ f q.1) ∧ volume (s \ ⋃ q ∈ t, q.2) = 0 := by
  classical
  have hex : ∀ x ∈ s, ∃ n : ℕ, cell p (K + n) x ∈ f x := by
    intro x hx
    obtain ⟨t, ht, -⟩ := h2 x hx 1 one_pos
    obtain ⟨k, hk, rfl⟩ := h1 x hx ht
    refine ⟨(k - K).toNat, ?_⟩
    rwa [show K + ((k - K).toNat : ℤ) = k by omega]
  let lv : SpaceTime d → ℤ := fun x => if hx : x ∈ s then K + Nat.find (hex x hx) else K
  let C : SpaceTime d → Set (SpaceTime d) := fun x => cell p (lv x) x
  have hlvK : ∀ x, K ≤ lv x := by
    intro x; simp only [lv]; split_ifs <;> omega
  have hCf : ∀ x ∈ s, C x ∈ f x := by
    intro x hx; simp only [C, lv, dif_pos hx]; exact Nat.find_spec (hex x hx)
  have hex2 : ∀ x ∈ s, ∃ n : ℕ, ∃ y ∈ s, x ∈ C y ∧ lv y = K + n := by
    intro x hx
    exact ⟨(lv x - K).toNat, x, hx, mem_cell_self _ _ _, by have := hlvK x; omega⟩
  let top0 : SpaceTime d → SpaceTime d := fun x =>
    if hx : x ∈ s then (Nat.find_spec (hex2 x hx)).choose else x
  have htop0 : ∀ x ∈ s, top0 x ∈ s ∧ x ∈ C (top0 x) ∧
      ∀ w ∈ s, x ∈ C w → lv (top0 x) ≤ lv w := by
    intro x hx
    have hs := (Nat.find_spec (hex2 x hx)).choose_spec
    simp only [top0, dif_pos hx]
    refine ⟨hs.1, hs.2.1, fun w hw hxw => ?_⟩
    rw [hs.2.2]
    have := Nat.find_min' (hex2 x hx) (m := (lv w - K).toNat)
      ⟨w, hw, hxw, by have := hlvK w; omega⟩
    have := hlvK w
    omega
  have hmax : ∀ x ∈ s, ∀ w ∈ s, (C (top0 x) ∩ C w).Nonempty → C w ⊆ C (top0 x) := by
    intro x hx w hw hne
    obtain ⟨hy, hxy, hmin⟩ := htop0 x hx
    have hle : lv (top0 x) ≤ lv w := by
      by_cases hl : lv w ≤ lv (top0 x)
      · have hsub : C (top0 x) ⊆ C w := cell_nest hp.le hl (by rwa [inter_comm] at hne)
        exact hmin w hw (hsub hxy)
      · omega
    exact cell_nest hp.le hle hne
  let rep : Set (SpaceTime d) → SpaceTime d := fun M =>
    if h : ∃ y ∈ s, C y = M then h.choose else 0
  have hrep : ∀ y ∈ s, rep (C y) ∈ s ∧ C (rep (C y)) = C y := by
    intro y hy
    have h : ∃ y' ∈ s, C y' = C y := ⟨y, hy, rfl⟩
    simp only [rep, dif_pos h]
    exact h.choose_spec
  let top : SpaceTime d → SpaceTime d := fun x => rep (C (top0 x))
  have htop : ∀ x ∈ s, top x ∈ s ∧ C (top x) = C (top0 x) := fun x hx =>
    hrep _ (htop0 x hx).1
  refine ⟨{q | ∃ x ∈ s, q = (top x, C (top x))}, ?_, ?_, ?_, ?_⟩
  · rintro q ⟨x, hx, rfl⟩; exact (htop x hx).1
  · rintro q ⟨x, hx, rfl⟩ q' ⟨x', hx', rfl⟩ hne
    simp only [Function.onFun]
    by_cases heq : C (top x) = C (top x')
    · exfalso; apply hne
      have : top x = top x' := by
        simp only [top]; rw [← (htop x hx).2, ← (htop x' hx').2, heq]
      rw [this]
    · rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hc
      have hc' := Set.nonempty_iff_ne_empty.2 hc
      rw [(htop x hx).2, (htop x' hx').2] at hc' heq
      apply heq
      apply Subset.antisymm
      · exact hmax x' hx' _ (htop0 x hx).1 (by rwa [inter_comm] at hc')
      · exact hmax x hx _ (htop0 x' hx').1 hc'
  · rintro q ⟨x, hx, rfl⟩; exact hCf _ (htop x hx).1
  · have : s \ ⋃ q ∈ {q | ∃ x ∈ s, q = (top x, C (top x))}, q.2 = ∅ := by
      rw [Set.sdiff_eq_empty]
      intro x hx
      simp only [mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨(top x, C (top x)), ⟨x, hx, rfl⟩, ?_⟩
      rw [(htop x hx).2]; exact (htop0 x hx).2.1
    rw [this, measure_empty]

noncomputable def VF (d : ℕ) (p : ℝ) (hp : 0 < p) (K : ℤ) :
    VitaliFamily (volume : Measure (SpaceTime d)) where
  setsAt z := {s | ∃ k, K ≤ k ∧ s = cell p k z}
  measurableSet := by
    rintro z s ⟨k, -, rfl⟩; rw [cell_eq_cyl]; exact measurableSet_toSet _
  nonempty_interior := by
    rintro z s ⟨k, -, rfl⟩; rw [cell_eq_cyl]; exact interior_nonempty _
  nontrivial := by
    intro z ε hε
    obtain ⟨k, hK, h1, h2⟩ := exists_fine p hp K hε
    exact ⟨_, ⟨k, hK, rfl⟩, cell_subset_ball k z h1 h2⟩
  covering := covering_aux p hp K

theorem diff_ae {d : ℕ} (p : ℝ) (hp : 0 < p) (K : ℤ) (α : ℝ) (f : SpaceTime d → ℝ)
    (hf : Integrable f volume) :
    ∀ᵐ z ∂volume, (∀ k, K ≤ k → ∫ w in cell p k z, |f w| ≤ α * volume.real (cell p k z)) →
      |f z| ≤ α := by
  have h := (VF d p hp K).ae_tendsto_average (f := fun w => |f w|) hf.abs.locallyIntegrable
  filter_upwards [h] with z hz hall
  apply le_of_tendsto hz
  filter_upwards [(VF d p hp K).eventually_filterAt_mem_setsAt z] with a ha
  obtain ⟨k, hk, rfl⟩ := ha
  rw [setAverage_eq, smul_eq_mul]
  have hpos : 0 < volume.real (cell p k z) := by rw [cell_eq_cyl]; exact volume_real_pos _
  rw [inv_mul_le_iff₀ hpos, mul_comm]
  exact hall k hk

end OMA.X126W2B

namespace OMA.X126W2B
open OMA.S_mo_430370

theorem shape (p : ℝ) (k : ℤ) :
    ((2:ℝ) ^ (-k)) ^ p ≤ (2:ℝ) ^ (-lev p k) ∧ (2:ℝ) ^ (-lev p k) ≤ 2 * ((2:ℝ) ^ (-k)) ^ p := by
  rw [← Real.rpow_intCast 2 (-k), ← Real.rpow_intCast 2 (-lev p k),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h1 := Int.floor_le (p * k)
  have h2 := Int.sub_one_lt_floor (p * k)
  rw [← lev] at h1 h2
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  · rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith

theorem exact_cyl {d : ℕ} {p : ℝ} (hp : 0 < p) (Q : AnisoCylinder d)
    (h1 : Q.rx ^ p ≤ Q.rt) (h2 : Q.rt ≤ 2 * Q.rx ^ p) :
    ∃ Q_exact : AnisoCylinder d,
      Q_exact.rt = Q_exact.rx ^ p ∧
      Q.toSet ⊆ Q_exact.toSet ∧
      volume.real Q_exact.toSet ≤ (2 : ℝ) ^ ((d : ℝ) / p + 1) * volume.real Q.toSet := by
  have hx := Q.rx_pos
  have ht := Q.rt_pos
  have hp' : p ≠ 0 := hp.ne'
  set R := Q.rt ^ p⁻¹ with hR
  have hRpos : 0 < R := Real.rpow_pos_of_pos ht _
  have hRx : Q.rx ≤ R := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hx.le p) h1 (inv_nonneg.2 hp.le)
    rwa [Real.rpow_rpow_inv hx.le hp'] at this
  have hR2 : R ≤ (2:ℝ) ^ p⁻¹ * Q.rx := by
    have := Real.rpow_le_rpow ht.le h2 (inv_nonneg.2 hp.le)
    rwa [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx.le p),
      Real.rpow_rpow_inv hx.le hp'] at this
  refine ⟨⟨Q.x0, Q.t0, R, Q.rt, hRpos, ht⟩, ?_, ?_, ?_⟩
  · simp only [hR]; rw [Real.rpow_inv_rpow ht.le hp']
  · exact prod_mono (pi_mono fun _ _ => Ico_subset_Ico le_rfl (by simp only; linarith)) le_rfl
  · rw [volume_real_toSet, volume_real_toSet]
    simp only
    have e1 : R ^ d ≤ ((2:ℝ) ^ p⁻¹ * Q.rx) ^ d := pow_le_pow_left₀ hRpos.le hR2 d
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) p⁻¹ d] at e1
    have e2 : (2:ℝ) ^ (p⁻¹ * d) ≤ (2:ℝ) ^ ((d:ℝ) / p + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_eq_inv_mul]; linarith)
    have e3 : 0 ≤ Q.rx ^ d := pow_nonneg hx.le d
    have e4 := ht.le
    calc R ^ d * Q.rt ≤ (2:ℝ) ^ (p⁻¹ * d) * Q.rx ^ d * Q.rt := by gcongr
      _ ≤ (2:ℝ) ^ ((d:ℝ) / p + 1) * Q.rx ^ d * Q.rt := by gcongr
      _ = _ := by ring

theorem vol_cyl {d : ℕ} (p : ℝ) (k : ℤ) (m : (Fin d → ℤ) × ℤ) :
    volume.real (cyl p k m).toSet = ((2:ℝ) ^ (-k)) ^ d * (2:ℝ) ^ (-lev p k) :=
  volume_real_toSet _

theorem lev_step {p : ℝ} (k : ℤ) : lev p k - lev p (k - 1) ≤ (⌊p⌋₊ : ℤ) + 1 := by
  have h1 := Int.floor_le (p * k)
  have h2 := Int.sub_one_lt_floor (p * ((k - 1 : ℤ) : ℝ))
  have h3 := Nat.lt_floor_add_one p
  rw [← lev] at h1 h2
  have : ((lev p k - lev p (k - 1) : ℤ) : ℝ) < (((⌊p⌋₊ : ℤ) + 2 : ℤ) : ℝ) := by
    push_cast at h2 ⊢; nlinarith
  have := Int.cast_lt.1 this
  omega

theorem vol_ratio {d : ℕ} {p : ℝ} (hp : 0 < p) (k : ℤ) (m m' : (Fin d → ℤ) × ℤ) :
    volume.real (cyl p (k - 1) m').toSet ≤
      (2:ℝ) ^ (d + ⌊p⌋₊ + 1) * volume.real (cyl p k m).toSet := by
  rw [vol_cyl, vol_cyl]
  have e1 : (2:ℝ) ^ (-(k - 1)) = 2 * (2:ℝ) ^ (-k) := by
    rw [show -(k - 1) = 1 + -k by ring, zpow_add₀ (by norm_num), zpow_one]
  have e2 : (2:ℝ) ^ (-lev p (k - 1)) = (2:ℝ) ^ (lev p k - lev p (k - 1)) * (2:ℝ) ^ (-lev p k) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  have e3 : (2:ℝ) ^ (lev p k - lev p (k - 1)) ≤ (2:ℝ) ^ (⌊p⌋₊ + 1) := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; exact lev_step k)
  rw [e1, e2, mul_pow, pow_add, pow_add]
  have : 0 ≤ ((2:ℝ) ^ (-k)) ^ d := by positivity
  have : 0 ≤ (2:ℝ) ^ (-lev p k) := by positivity
  calc (2:ℝ) ^ d * ((2:ℝ) ^ (-k)) ^ d * ((2:ℝ) ^ (lev p k - lev p (k - 1)) * (2:ℝ) ^ (-lev p k))
      ≤ (2:ℝ) ^ d * ((2:ℝ) ^ (-k)) ^ d * ((2:ℝ) ^ (⌊p⌋₊ + 1) * (2:ℝ) ^ (-lev p k)) := by gcongr
    _ = _ := by ring

theorem exists_K {d : ℕ} (hd : 0 < d) {p α : ℝ} (hp : 0 < p) (hα : 0 < α) (c : ℝ) :
    ∃ K : ℤ, ∀ m : (Fin d → ℤ) × ℤ, c ≤ α * volume.real (cyl p K m).toSet := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c / α) (by norm_num : (1:ℝ) < 2)
  refine ⟨-(n:ℤ), fun m => ?_⟩
  rw [vol_cyl, neg_neg, zpow_natCast]
  have hl : lev p (-(n:ℤ)) ≤ 0 := by
    have h := Int.floor_le (p * ((-(n:ℤ) : ℤ) : ℝ))
    have h' : p * ((-(n:ℤ) : ℤ) : ℝ) ≤ 0 := by
      push_cast; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have : ((lev p (-(n:ℤ)) : ℤ) : ℝ) ≤ 0 := by rw [lev]; linarith
    exact_mod_cast this
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (-lev p (-(n:ℤ))) := one_le_zpow₀ (by norm_num) (by omega)
  have h2 : (2:ℝ) ^ n ≤ ((2:ℝ) ^ n) ^ d := le_self_pow₀ (one_le_pow₀ (by norm_num)) hd.ne'
  have h3 : c < α * 2 ^ n := by rwa [div_lt_iff₀ hα, mul_comm] at hn
  have h4 : (0:ℝ) ≤ 2 ^ n := by positivity
  calc c ≤ α * 2 ^ n := h3.le
    _ ≤ α * (((2:ℝ) ^ n) ^ d * (2:ℝ) ^ (-lev p (-(n:ℤ)))) := by
      gcongr; nlinarith

end OMA.X126W2B

namespace OMA.X126W2B
open OMA.S_mo_430370

def Sel {d : ℕ} (p α : ℝ) (f : SpaceTime d → ℝ) (K k : ℤ) (m : (Fin d → ℤ) × ℤ) : Prop :=
  K ≤ k ∧ α * volume.real (cyl p k m).toSet < ∫ w in (cyl p k m).toSet, |f w|

def Good {d : ℕ} (p α : ℝ) (f : SpaceTime d → ℝ) (K k : ℤ) (z : SpaceTime d) : Prop :=
  Sel p α f K k (idx p k z) ∧ ∀ k', K ≤ k' → k' < k → ¬ Sel p α f K k' (idx p k' z)

abbrev Ix {d : ℕ} (p α : ℝ) (f : SpaceTime d → ℝ) (K : ℤ) : Type :=
  {c : ℤ × ((Fin d → ℤ) × ℤ) // ∃ z, idx p c.1 z = c.2 ∧ Good p α f K c.1 z}

theorem good_congr {d : ℕ} {p α : ℝ} (hp : 0 ≤ p) {f : SpaceTime d → ℝ} {K k : ℤ}
    {z w : SpaceTime d} (h : idx p k z = idx p k w) (hg : Good p α f K k z) :
    Good p α f K k w := by
  refine ⟨by rw [← h]; exact hg.1, fun k' hK hk => ?_⟩
  rw [← idx_mono hp hk.le h]
  exact hg.2 k' hK hk

theorem mem_good {d : ℕ} {p α : ℝ} (hp : 0 ≤ p) {f : SpaceTime d → ℝ} {K : ℤ}
    (c : Ix p α f K) {u : SpaceTime d} (hu : u ∈ (cyl p c.1.1 c.1.2).toSet) :
    Good p α f K c.1.1 u := by
  obtain ⟨z, hz, hg⟩ := c.2
  rw [mem_cyl] at hu
  exact good_congr hp (hz.trans hu.symm) hg

theorem ix_disjoint {d : ℕ} {p α : ℝ} (hp : 0 ≤ p) {f : SpaceTime d → ℝ} {K : ℤ} :
    Pairwise (fun i j : Ix p α f K =>
      Disjoint (cyl p i.1.1 i.1.2).toSet (cyl p j.1.1 j.1.2).toSet) := by
  intro c c' hne
  rw [Set.disjoint_left]
  intro u hu hu'
  have g1 := mem_good hp c hu
  have g2 := mem_good hp c' hu'
  rw [mem_cyl] at hu hu'
  rcases lt_trichotomy c.1.1 c'.1.1 with h | h | h
  · exact g2.2 _ g1.1.1 h g1.1
  · apply hne
    apply Subtype.ext
    apply Prod.ext h
    rw [← hu, ← hu', h]
  · exact g1.2 _ g2.1.1 h g2.1

theorem ix_cover {d : ℕ} {p α : ℝ} {f : SpaceTime d → ℝ} {K : ℤ} (z : SpaceTime d)
    (hz : ∃ k, K ≤ k ∧ Sel p α f K k (idx p k z)) :
    ∃ c : Ix p α f K, z ∈ (cyl p c.1.1 c.1.2).toSet := by
  classical
  obtain ⟨k, hk, hs⟩ := hz
  have hex : ∃ n : ℕ, Sel p α f K (K + n) (idx p (K + n) z) :=
    ⟨(k - K).toNat, by rwa [show K + ((k - K).toNat : ℤ) = k by omega]⟩
  refine ⟨⟨(K + Nat.find hex, idx p (K + Nat.find hex) z), z, rfl, Nat.find_spec hex,
    fun k' hK hk' hs' => ?_⟩, (mem_cyl _ _ _ _).2 rfl⟩
  have := Nat.find_min' hex (m := (k' - K).toNat)
    (by rwa [show K + ((k' - K).toNat : ℤ) = k' by omega])
  simp only at hk'
  omega

theorem ix_upper {d : ℕ} {p α : ℝ} (hp : 0 < p) {f : SpaceTime d → ℝ}
    (hf : Integrable f volume) {K : ℤ}
    (hK : ∀ m, ¬ Sel p α f K K m) (c : Ix p α f K) :
    ∫ w in (cyl p c.1.1 c.1.2).toSet, |f w| ≤
      (2 : ℝ) ^ (d + Nat.floor p + 1) * α * volume.real (cyl p c.1.1 c.1.2).toSet := by
  obtain ⟨z, hz, hg⟩ := c.2
  have hKk : K ≤ c.1.1 := hg.1.1
  have hne : c.1.1 ≠ K := by
    intro h; have := hg.1; rw [h] at this; exact hK _ this
  have hp1 := hg.2 (c.1.1 - 1) (by omega) (by omega)
  have hP : ∫ w in (cyl p (c.1.1 - 1) (idx p (c.1.1 - 1) z)).toSet, |f w| ≤
      α * volume.real (cyl p (c.1.1 - 1) (idx p (c.1.1 - 1) z)).toSet := by
    simp only [Sel, not_and, not_lt] at hp1; exact hp1 (by omega)
  have hsub : (cyl p c.1.1 c.1.2).toSet ⊆ (cyl p (c.1.1 - 1) (idx p (c.1.1 - 1) z)).toSet := by
    rw [← hz, ← cell_eq_cyl, ← cell_eq_cyl]
    intro w hw
    exact idx_mono hp.le (by omega) hw
  have hα : 0 ≤ α := by
    by_contra hneg
    have h0 := hg.1.2
    have : 0 ≤ ∫ w in (cyl p c.1.1 c.1.2).toSet, |f w| :=
      integral_nonneg fun _ => abs_nonneg _
    have : 0 ≤ ∫ w in (cyl p (c.1.1 - 1) (idx p (c.1.1 - 1) z)).toSet, |f w| :=
      integral_nonneg fun _ => abs_nonneg _
    have hv := volume_real_pos (cyl p (c.1.1 - 1) (idx p (c.1.1 - 1) z))
    nlinarith
  calc ∫ w in (cyl p c.1.1 c.1.2).toSet, |f w|
      ≤ ∫ w in (cyl p (c.1.1 - 1) (idx p (c.1.1 - 1) z)).toSet, |f w| :=
        setIntegral_mono_set hf.abs.integrableOn
          (Eventually.of_forall fun _ => abs_nonneg _) hsub.eventuallyLE
    _ ≤ α * volume.real (cyl p (c.1.1 - 1) (idx p (c.1.1 - 1) z)).toSet := hP
    _ ≤ α * ((2 : ℝ) ^ (d + Nat.floor p + 1) * volume.real (cyl p c.1.1 c.1.2).toSet) := by
        gcongr; exact vol_ratio hp _ _ _
    _ = _ := by ring

end OMA.X126W2B

namespace OMA.X126W2B
open OMA.S_mo_430370

theorem solves : type_of% @OMA.S_mo_430370.main := by
  intro d p α hd hp hα f hf
  obtain ⟨K, hK0⟩ := exists_K hd hp hα (∫ z, |f z|)
  have hK : ∀ m, ¬ Sel p α f K K m := by
    intro m hs
    have h1 := hs.2
    have h2 : ∫ w in (cyl p K m).toSet, |f w| ≤ ∫ z, |f z| :=
      setIntegral_le_integral hf.abs (Eventually.of_forall fun _ => abs_nonneg _)
    linarith [hK0 m]
  let Q : Ix p α f K → AnisoCylinder d := fun c => cyl p c.1.1 c.1.2
  let avg : Ix p α f K → ℝ := fun c =>
    (∫ w in (Q c).toSet, f w) / volume.real (Q c).toSet
  let b : Ix p α f K → SpaceTime d → ℝ := fun c =>
    (Q c).toSet.indicator (fun w => f w - avg c)
  let g : SpaceTime d → ℝ := fun z => f z - ∑' c, b c z
  have hdisj : Pairwise (fun i j => Disjoint (Q i).toSet (Q j).toSet) := ix_disjoint hp.le
  have hmeas : ∀ c, MeasurableSet (Q c).toSet := fun c => measurableSet_toSet _
  have hUmeas : MeasurableSet (⋃ c, (Q c).toSet) := MeasurableSet.iUnion hmeas
  have hfin : ∀ c, volume (Q c).toSet ≠ ⊤ := fun c => by
    rw [volume_toSet]; exact ENNReal.ofReal_ne_top
  have hvpos : ∀ c, 0 < volume.real (Q c).toSet := fun c => volume_real_pos _
  have hsum_on : ∀ c z, z ∈ (Q c).toSet → ∑' c', b c' z = f z - avg c := by
    intro c z hz
    rw [tsum_eq_single c]
    · exact indicator_of_mem hz _
    · intro c' hc'
      exact indicator_of_notMem (Set.disjoint_left.1 (hdisj hc'.symm) hz) _
  have hsum_off : ∀ z, z ∉ ⋃ c, (Q c).toSet → ∑' c', b c' z = 0 := by
    intro z hz
    have : ∀ c, b c z = 0 := fun c =>
      indicator_of_notMem (fun h => hz (mem_iUnion.2 ⟨c, h⟩)) _
    simp [this]
  have hg_on : ∀ c z, z ∈ (Q c).toSet → g z = avg c := by
    intro c z hz; simp only [g]; rw [hsum_on c z hz]; ring
  have hg_off : ∀ z, z ∉ ⋃ c, (Q c).toSet → g z = f z := by
    intro z hz; simp only [g]; rw [hsum_off z hz]; ring
  have havg : ∀ c, |avg c| * volume.real (Q c).toSet ≤ ∫ w in (Q c).toSet, |f w| := by
    intro c
    simp only [avg]
    rw [abs_div, abs_of_pos (hvpos c), div_mul_cancel₀ _ (hvpos c).ne']
    exact abs_integral_le_integral_abs
  have hupper := ix_upper hp hf hK
  have hlow : ∀ c, α * volume.real (Q c).toSet < ∫ w in (Q c).toSet, |f w| := by
    intro c
    obtain ⟨z, hz, hg⟩ := c.2
    have := hg.1.2
    rw [hz] at this
    exact this
  have hC1 : (1:ℝ) ≤ (2:ℝ) ^ (d + Nat.floor p + 1) := one_le_pow₀ (by norm_num)
  have hgm : AEStronglyMeasurable g volume := by
    let S : Option (Ix p α f K) → Set (SpaceTime d) := fun o =>
      match o with
      | none => (⋃ c, (Q c).toSet)ᶜ
      | some c => (Q c).toSet
    have hcov : (⋃ o, S o) = univ := by
      apply eq_univ_of_forall
      intro z
      by_cases hz : z ∈ ⋃ c, (Q c).toSet
      · obtain ⟨c, hc⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨some c, hc⟩
      · exact mem_iUnion.2 ⟨none, hz⟩
    rw [← Measure.restrict_univ (μ := volume), ← hcov, aestronglyMeasurable_iUnion_iff]
    rintro (_ | c)
    · refine hf.aestronglyMeasurable.restrict.congr ?_
      exact ae_restrict_of_forall_mem hUmeas.compl fun z hz => (hg_off z hz).symm
    · refine (aestronglyMeasurable_const (b := avg c)).congr ?_
      exact ae_restrict_of_forall_mem (hmeas c) fun z hz => (hg_on c z hz).symm
  have hQlin : ∀ c, ∫⁻ z in (Q c).toSet, ‖g z‖ₑ ≤ ∫⁻ z in (Q c).toSet, ‖f z‖ₑ := by
    intro c
    rw [setLIntegral_congr_fun (hmeas c) (fun z hz => by rw [hg_on c z hz]), setLIntegral_const,
      ← ofReal_integral_norm_eq_lintegral_enorm hf.integrableOn, Real.enorm_eq_ofReal_abs,
      ← ofReal_measureReal (hfin c), ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa [Real.norm_eq_abs] using havg c
  have hlin : ∫⁻ z, ‖g z‖ₑ ≤ ∫⁻ z, ‖f z‖ₑ := by
    rw [← lintegral_add_compl _ hUmeas, ← lintegral_add_compl (fun z => ‖f z‖ₑ) hUmeas,
      lintegral_iUnion hmeas hdisj, lintegral_iUnion hmeas hdisj,
      setLIntegral_congr_fun hUmeas.compl (fun z hz => by rw [hg_off z hz])]
    exact add_le_add (ENNReal.tsum_le_tsum hQlin) le_rfl
  have hgi : Integrable g volume := ⟨hgm, lt_of_le_of_lt hlin hf.2⟩
  have hfnorm := integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable
  have hgnorm := integral_norm_eq_lintegral_enorm hgm
  simp only [Real.norm_eq_abs] at hfnorm hgnorm
  have hUint : ∫ z in ⋃ c, (Q c).toSet, |f z| = ∑' c, ∫ z in (Q c).toSet, |f z| :=
    integral_iUnion hmeas hdisj hf.abs.integrableOn
  have hsumm : Summable fun c => ∫ z in (Q c).toSet, |f z| :=
    (hasSum_integral_iUnion hmeas hdisj hf.abs.integrableOn).summable
  have hUle : ∫ z in ⋃ c, (Q c).toSet, |f z| ≤ ∫ z, |f z| :=
    setIntegral_le_integral hf.abs (Eventually.of_forall fun _ => abs_nonneg _)
  have hbint : ∀ c, Integrable (b c) volume := fun c =>
    (hf.integrableOn.sub (integrableOn_const (hfin c))).integrable_indicator (hmeas c)
  have hbabs : ∀ c, ∫ z, |b c z| ≤ 2 * ∫ z in (Q c).toSet, |f z| := by
    intro c
    have e : (fun z => |b c z|) = (Q c).toSet.indicator (fun z => |f z - avg c|) := by
      funext z; by_cases hz : z ∈ (Q c).toSet <;> simp [b, hz]
    rw [e, integral_indicator (hmeas c)]
    have hi1 : IntegrableOn (fun z => |f z - avg c|) (Q c).toSet :=
      (hf.integrableOn.sub (integrableOn_const (hfin c))).abs
    have hi2 : IntegrableOn (fun z => |f z| + |avg c|) (Q c).toSet :=
      hf.integrableOn.abs.add (integrableOn_const (hfin c))
    calc ∫ z in (Q c).toSet, |f z - avg c|
        ≤ ∫ z in (Q c).toSet, (|f z| + |avg c|) :=
          integral_mono hi1 hi2 fun z => abs_sub _ _
      _ = (∫ z in (Q c).toSet, |f z|) + volume.real (Q c).toSet * |avg c| := by
          rw [integral_add hf.integrableOn.abs (integrableOn_const (hfin c)), setIntegral_const,
            smul_eq_mul]
      _ ≤ 2 * ∫ z in (Q c).toSet, |f z| := by
          linarith [havg c, mul_comm (volume.real (Q c).toSet) |avg c|]
  have hmainU : ENNReal.ofReal α * volume (⋃ c, (Q c).toSet) ≤ ENNReal.ofReal (∫ z, |f z|) := by
    rw [measure_iUnion hdisj hmeas, ← ENNReal.tsum_mul_left]
    calc ∑' c, ENNReal.ofReal α * volume (Q c).toSet
        ≤ ∑' c, ∫⁻ z in (Q c).toSet, ‖f z‖ₑ := by
          gcongr with c
          rw [← ofReal_measureReal (hfin c), ← ENNReal.ofReal_mul hα.le,
            ← ofReal_integral_norm_eq_lintegral_enorm hf.integrableOn]
          apply ENNReal.ofReal_le_ofReal
          simpa [Real.norm_eq_abs] using (hlow c).le
      _ = ∫⁻ z in ⋃ c, (Q c).toSet, ‖f z‖ₑ := (lintegral_iUnion hmeas hdisj _).symm
      _ ≤ ∫⁻ z, ‖f z‖ₑ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ z, |f z|) := by
          rw [← ofReal_integral_norm_eq_lintegral_enorm hf]; simp [Real.norm_eq_abs]
  refine ⟨Ix p α f K, inferInstance, Q, g, b, hdisj, fun c => ?_, fun c => ?_, fun z => ?_, hgi,
    ?_, ?_, fun c => ?_, hbint, fun c => ?_, fun c => ⟨hlow c, hupper c⟩, hbabs, ?_, ?_⟩
  · exact shape p c.1.1
  · exact exact_cyl hp (Q c) (shape p c.1.1).1 (shape p c.1.1).2
  · simp only [g]; ring
  · filter_upwards [diff_ae p hp K α f hf] with z hz
    by_cases hU : z ∈ ⋃ c, (Q c).toSet
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hU
      rw [hg_on c z hc]
      have h1 := havg c
      have h2 := hupper c
      have h3 := hvpos c
      have : |avg c| * volume.real (Q c).toSet ≤
          (2 : ℝ) ^ (d + Nat.floor p + 1) * α * volume.real (Q c).toSet := le_trans h1 h2
      exact le_of_mul_le_mul_right this h3
    · rw [hg_off z hU]
      have : |f z| ≤ α := by
        apply hz
        intro k hk
        by_contra hlt
        push Not at hlt
        obtain ⟨c, hc⟩ := ix_cover (f := f) (α := α) (K := K) (p := p) z
          ⟨k, hk, hk, by rw [← cell_eq_cyl]; exact hlt⟩
        exact hU (mem_iUnion.2 ⟨c, hc⟩)
      nlinarith
  · rw [hgnorm, hfnorm]
    exact ENNReal.toReal_mono hf.2.ne hlin
  · exact Set.support_indicator_subset
  · simp only [b]
    rw [integral_indicator (hmeas c), integral_sub hf.integrableOn (integrableOn_const (hfin c)),
      setIntegral_const, smul_eq_mul]
    simp only [avg]
    rw [mul_div_cancel₀ _ (hvpos c).ne', sub_self]
  · refine tsum_le_of_sum_le' (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
      fun F => ?_
    calc ∑ c ∈ F, ∫ z, |b c z| ≤ ∑ c ∈ F, 2 * ∫ z in (Q c).toSet, |f z| :=
          Finset.sum_le_sum fun c _ => hbabs c
      _ = 2 * ∑ c ∈ F, ∫ z in (Q c).toSet, |f z| := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑' c, ∫ z in (Q c).toSet, |f z| := by
          gcongr
          exact hsumm.sum_le_tsum F (fun c _ => integral_nonneg fun _ => abs_nonneg _)
      _ ≤ 2 * ∫ z, |f z| := by rw [← hUint]; linarith
  · rw [ENNReal.ofReal_div_of_pos hα,
      ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hα)) (Or.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact hmainU

end OMA.X126W2B

theorem OMA.solution : type_of% @OMA.S_mo_430370.main := OMA.X126W2B.solves
