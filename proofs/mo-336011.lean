import OMAStatements.S_mo_336011

open Set

namespace OMA.S_mo_336011

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem min_eq_of_witness {h : ℝ → ℝ} {u v x s : ℝ}
    (hs : s ∈ Icc u v) (he : h s = x) (hl : ∀ w ∈ Icc u v, x ≤ h w) :
    heightMin h u v = x := by
  exact (show IsLeast (h '' Icc u v) x from
    ⟨⟨s, hs, he⟩, by rintro _ ⟨w, hw, rfl⟩; exact hl w hw⟩).csInf_eq

private theorem minimum {h : ℝ → ℝ} (hc : Continuous h) {u v : ℝ} (huv : u ≤ v) :
    (∃ s ∈ Icc u v, h s = heightMin h u v) ∧
      (∀ s ∈ Icc u v, heightMin h u v ≤ h s) := by
  obtain ⟨s, hs, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨u, left_mem_Icc.mpr huv⟩ hc.continuousOn
  have H : heightMin h u v = h s := min_eq_of_witness hs rfl (fun w hw => hmin hw)
  rw [H]
  exact ⟨⟨s, hs, rfl⟩, fun w hw => hmin hw⟩

private theorem min_congr {h g : ℝ → ℝ} {u v : ℝ} (he : EqOn h g (Icc u v)) :
    heightMin h u v = heightMin g u v := by
  unfold heightMin
  rw [he.image_eq]

private theorem min_mono_interval {h : ℝ → ℝ} (hc : Continuous h)
    {u v a b : ℝ} (ha : u ≤ a) (hb : b ≤ v) (hab : a ≤ b) :
    heightMin h u v ≤ heightMin h a b := by
  obtain ⟨s, hs, he⟩ := (minimum hc hab).1
  rw [← he]
  exact (minimum hc (ha.trans (hab.trans hb))).2 s ⟨ha.trans hs.1, hs.2.trans hb⟩

private theorem min_same (h : ℝ → ℝ) (t : ℝ) : heightMin h t t = h t := by
  simp [heightMin]

/-- A level between the suffix minimum and the endpoint has a last crossing.
At that crossing the height and the suffix minimum both equal the level. -/
private theorem last_level {h : ℝ → ℝ} (hc : Continuous h) {t x : ℝ}
    (ht : t ≤ 1) (hl : heightMin h t 1 ≤ x) (hx : x ≤ h 1) :
    ∃ s ∈ Icc t 1, h s = x ∧ heightMin h s 1 = x := by
  obtain ⟨w, hw, hwx⟩ := (minimum hc ht).1
  have hex : (Icc t 1 ∩ h ⁻¹' {x}).Nonempty := by
    obtain ⟨s, hs, he⟩ :=
      intermediate_value_Icc hw.2 hc.continuousOn
        (show x ∈ Icc (h w) (h 1) from ⟨hwx ▸ hl, hx⟩)
    exact ⟨s, ⟨hw.1.trans hs.1, hs.2⟩, he⟩
  obtain ⟨s, hs, hgreat⟩ :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage hc)).exists_isGreatest hex
  have he : h s = x := hs.2
  refine ⟨s, hs.1, he, min_eq_of_witness (left_mem_Icc.mpr hs.1.2) he ?_⟩
  intro v hv
  by_contra! hbad
  obtain ⟨r, hr, hre⟩ :=
    intermediate_value_Icc hv.2 hc.continuousOn
      (show x ∈ Icc (h v) (h 1) from ⟨hbad.le, hx⟩)
  have hrs : r ≤ s := hgreat (show r ∈ Icc t 1 ∩ h ⁻¹' {x} from
    ⟨⟨hs.1.1.trans (hv.1.trans hr.1), hr.2⟩, hre⟩)
  have hvr : v = r := le_antisymm hr.1 (hrs.trans hv.1)
  exact hbad.ne (hvr ▸ hre)

private theorem min_reverse {h : ℝ → ℝ} {u v : ℝ} :
    heightMin (fun s => h (1-s)) u v = heightMin h (1-v) (1-u) := by
  unfold heightMin
  congr 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨1-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    change h (1 - (1-s)) = h s
    rw [sub_sub_cancel]

private theorem first_level {h : ℝ → ℝ} (hc : Continuous h) {t x : ℝ}
    (ht : 0 ≤ t) (hl : heightMin h 0 t ≤ x) (hx : x ≤ h 0) :
    ∃ s ∈ Icc 0 t, h s = x ∧ heightMin h 0 s = x := by
  have he : heightMin (fun s => h (1-s)) (1-t) 1 = heightMin h 0 t := by
    rw [min_reverse, sub_self, sub_sub_cancel]
  obtain ⟨s, hs, hsx, hm⟩ := last_level (hc.comp (by fun_prop : Continuous (fun s : ℝ => 1-s)))
    (t := 1-t) (x := x) (by linarith) (he ▸ hl) (by simpa using hx)
  refine ⟨1-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hsx, ?_⟩
  change heightMin (fun v => h (1-v)) s 1 = x at hm
  rwa [min_reverse, sub_self] at hm

private theorem future_after {h : ℝ → ℝ} (hc : Continuous h) {t m k : ℝ}
    (ht : t ≤ 1) (hk : m + k ≤ h 1) :
    heightMin (fun s => h s - 2 * min k (heightMin h s 1 - m)) t 1 =
      max (m-k) (heightMin h t 1 - 2*k) := by
  let r := heightMin h t 1
  let x := max r (m+k)
  have hr : r ≤ h 1 := (minimum hc ht).2 1 (right_mem_Icc.mpr ht)
  obtain ⟨s, hs, hse, hsm⟩ := last_level hc ht (le_max_left r (m+k)) (max_le hr hk)
  have hxm : m+k ≤ x := le_max_right r (m+k)
  apply min_eq_of_witness hs
  · rw [hse, hsm, min_eq_left (show k ≤ x-m by linarith)]
    rcases le_total r (m+k) with h | h
    · rw [max_eq_right h, max_eq_left (show r - 2*k ≤ m-k by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (show m-k ≤ r - 2*k by linarith)]
  · intro w hw
    have hwl := (minimum hc hw.2).2 w (left_mem_Icc.mpr hw.2)
    have hwr := min_mono_interval hc hw.1 (le_refl (1 : ℝ)) hw.2
    apply max_le
    · linarith [min_le_left k (heightMin h w 1 - m), min_le_right k (heightMin h w 1 - m)]
    · linarith [min_le_left k (heightMin h w 1 - m)]

private theorem past_after {h : ℝ → ℝ} (hc : Continuous h) {t m k : ℝ}
    (ht : 0 ≤ t) (hk : m + k ≤ h 0) :
    heightMin (fun s => h s + 2 * max 0 (k + m - heightMin h 0 s)) 0 t =
      max (m+k) (heightMin h 0 t) := by
  let r := heightMin h 0 t
  let x := max (m+k) r
  have hr : r ≤ h 0 := (minimum hc ht).2 0 (left_mem_Icc.mpr ht)
  obtain ⟨s, hs, hse, hsm⟩ := first_level hc ht (le_max_right (m+k) r) (max_le hk hr)
  have hxm : m+k ≤ x := le_max_left (m+k) r
  apply min_eq_of_witness hs
  · rw [hse, hsm, max_eq_left (show k + m - x ≤ 0 by linarith)]
    ring
  · intro w hw
    have hwl := (minimum hc hw.1).2 w (right_mem_Icc.mpr hw.1)
    have hwr := min_mono_interval hc (le_refl (0 : ℝ)) hw.2 hw.1
    apply max_le
    · linarith [le_max_left 0 (k + m - heightMin h 0 w),
        le_max_right 0 (k + m - heightMin h 0 w)]
    · linarith [le_max_left 0 (k + m - heightMin h 0 w)]

private theorem step_min (k x : ℝ) :
    min k x + min 1 (max 0 (x-k)) = min (k+1) x := by
  rcases le_total x k with h | h
  · rw [min_eq_right h, max_eq_left (by linarith : x-k ≤ 0), min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      min_eq_right (by linarith : x ≤ k+1)]
    ring
  · rw [min_eq_left h, max_eq_right (by linarith : 0 ≤ x-k)]
    rcases le_total x (k+1) with hl | hl
    · rw [min_eq_right hl, min_eq_right (by linarith : x-k ≤ 1)]
      ring
    · rw [min_eq_left hl, min_eq_left (by linarith : 1 ≤ x-k)]

private theorem step_max (k x : ℝ) :
    max 0 (k-x) + max 0 (1+k-max k x) = max 0 (k+1-x) := by
  rcases le_total x k with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : 0 ≤ k-x),
      max_eq_right (by linarith : 0 ≤ 1+k-k),
      max_eq_right (by linarith : 0 ≤ k+1-x)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith : k-x ≤ 0), zero_add]
    rw [add_comm 1 k]

private theorem lower_formula (c : V →ₗ[ℝ] ℝ) (α : V) (p : ℝ → V)
    (hcα : c α = 2) (hc : Continuous (c ∘ p)) :
    ∀ k : ℕ, heightMin (c ∘ p) 0 1 + (k : ℝ) ≤ c (p 1) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        (((lower c α)^[k] p) t) =
          p t - min (k : ℝ) (heightMin (c ∘ p) t 1 - heightMin (c ∘ p) 0 1) • α := by
  let h := c ∘ p
  let m := heightMin h 0 1
  intro k
  induction k with
  | zero =>
    intro hk t ht
    have hr := min_mono_interval hc ht.1 (le_refl (1 : ℝ)) ht.2
    simp [min_eq_left (sub_nonneg.mpr hr)]
  | succ k ih =>
    intro hk t ht
    have hk₀ : m + (k : ℝ) ≤ h 1 := by
      change m + ((k+1 : ℕ) : ℝ) ≤ h 1 at hk
      push_cast at hk
      linarith
    let q := (lower c α)^[k] p
    have hprofile (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        heightMin (c ∘ q) u 1 = max (m-k) (heightMin h u 1 - 2*k) := by
      rw [min_congr (g := fun s => h s - 2 * min (k : ℝ) (heightMin h s 1 - m))
        (fun s hs => by
          change c (q s) = _
          rw [show q s = _ from ih hk₀ s ⟨hu.1.trans hs.1, hs.2⟩]
          simp [h, m, hcα, mul_comm])]
      exact future_after hc hu.2 hk₀
    have hm : heightMin (c ∘ q) 0 1 = m-k := by
      rw [hprofile 0 (by norm_num)]
      change max (m-(k:ℝ)) (m-2*k) = _
      rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    have hcoef :
        min 1 (heightMin (c ∘ q) t 1 - heightMin (c ∘ q) 0 1) =
          min 1 (max 0 (heightMin h t 1-m-k)) := by
      rw [hm, hprofile t ht]
      congr 1
      rcases le_total (heightMin h t 1 - 2*(k:ℝ)) (m-k) with hl | hl
      · rw [max_eq_left hl, sub_self, max_eq_left (by linarith)]
      · rw [max_eq_right hl, max_eq_right (by linarith)]
        ring
    rw [Function.iterate_succ_apply']
    change lower c α q t = _
    unfold lower
    rw [hcoef, show q t = _ from ih hk₀ t ht, sub_sub, ← add_smul]
    change p t - (min (k : ℝ) (heightMin h t 1-m) +
      min 1 (max 0 (heightMin h t 1-m-k))) • α = _
    rw [step_min]
    push_cast
    rfl

private theorem raise_formula (c : V →ₗ[ℝ] ℝ) (α : V) (p : ℝ → V)
    (hcα : c α = 2) (hc : Continuous (c ∘ p)) :
    ∀ k : ℕ, heightMin (c ∘ p) 0 1 + (k : ℝ) ≤ c (p 0) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        (((raise c α)^[k] p) t) =
          p t + max 0 ((k : ℝ) + heightMin (c ∘ p) 0 1 - heightMin (c ∘ p) 0 t) • α := by
  let h := c ∘ p
  let m := heightMin h 0 1
  intro k
  induction k with
  | zero =>
    intro hk t ht
    have hr := min_mono_interval hc (le_refl (0 : ℝ)) ht.2 ht.1
    simp [max_eq_left (sub_nonpos.mpr hr)]
  | succ k ih =>
    intro hk t ht
    have hk₀ : m + (k : ℝ) ≤ h 0 := by
      change m + ((k+1 : ℕ) : ℝ) ≤ h 0 at hk
      push_cast at hk
      linarith
    let q := (raise c α)^[k] p
    have hprofile (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        heightMin (c ∘ q) 0 u = max (m+k) (heightMin h 0 u) := by
      rw [min_congr (g := fun s => h s + 2 * max 0 ((k : ℝ) + m - heightMin h 0 s))
        (fun s hs => by
          change c (q s) = _
          rw [show q s = _ from ih hk₀ s ⟨hs.1, hs.2.trans hu.2⟩]
          simp [h, m, hcα, mul_comm])]
      exact past_after hc hu.1 hk₀
    have hm : heightMin (c ∘ q) 0 1 = m+k := by
      rw [hprofile 1 (by norm_num)]
      change max (m+(k:ℝ)) m = _
      rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    rw [Function.iterate_succ_apply']
    change raise c α q t = _
    unfold raise
    rw [hm, hprofile t ht, show q t = _ from ih hk₀ t ht, add_assoc, ← add_smul]
    have he := step_max (m + (k:ℝ)) (heightMin h 0 t)
    have hsum : m + (k:ℝ) + 1 = ((k+1 : ℕ) : ℝ) + m := by
      push_cast
      ring
    rw [hsum] at he
    change p t + (max 0 ((k:ℝ) + m - heightMin h 0 t) +
      max 0 (1 + (m + k) - max (m + k) (heightMin h 0 t))) • α =
        p t + max 0 (((k+1 : ℕ) : ℝ) + m - heightMin h 0 t) • α
    rw [show (k:ℝ) + m = m + k by ring, he]

private theorem general_formula (c : V →ₗ[ℝ] ℝ) (α : V) (p : ℝ → V) (z : ℤ)
    (ha : c α = 2) (hp : p 0 = 0) (hc : Continuous (c ∘ p)) (he : c (p 1) = (z : ℝ)) :
    (∀ j : ℕ, j < z.natAbs →
      if 0 ≤ z then
        1 ≤ c (((lower c α)^[j] p) 1) - heightMin (c ∘ ((lower c α)^[j] p)) 0 1
      else heightMin (c ∘ ((raise c α)^[j] p)) 0 1 ≤ -1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      reflect c α z p t = p t + correction z (heightMin (c ∘ p) 0 1)
        (heightMin (c ∘ p) t 1) (heightMin (c ∘ p) 0 t) • α := by
  let h := c ∘ p
  let m := heightMin h 0 1
  have hzero : h 0 = 0 := by simp [h, hp]
  have hend : h 1 = (z : ℝ) := he
  have hm : m ≤ 0 := by
    rw [← hzero]
    exact (minimum hc (by norm_num : (0 : ℝ) ≤ 1)).2 0 (by norm_num)
  by_cases hz : 0 ≤ z
  · have hcast : (z.natAbs : ℝ) = (z : ℝ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun q : ℤ => (q : ℝ)) (show (z.natAbs : ℤ) = z by omega)
    have hvalid : m + (z.natAbs : ℝ) ≤ h 1 := by linarith
    constructor
    · intro j hj
      simp only [if_pos hz]
      have hj' : (j : ℝ) + 1 ≤ (z.natAbs : ℝ) := by exact_mod_cast (show j+1 ≤ z.natAbs from hj)
      have hjv : m + (j : ℝ) ≤ h 1 := by linarith
      have hprofile :
          heightMin (c ∘ ((lower c α)^[j] p)) 0 1 = m-j := by
        rw [min_congr (g := fun s => h s - 2 * min (j : ℝ) (heightMin h s 1 - m))
          (fun s hs => by
            change c (((lower c α)^[j] p) s) = _
            rw [lower_formula c α p ha hc j hjv s hs]
            simp [h, m, ha, mul_comm])]
        rw [future_after hc (by norm_num : (0 : ℝ) ≤ 1) hjv]
        change max (m-(j:ℝ)) (m-2*j) = _
        rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) j])]
      rw [hprofile, lower_formula c α p ha hc j hjv 1 (by norm_num)]
      simp only [map_sub, map_smul, smul_eq_mul, ha, min_same]
      change 1 ≤ h 1 - min (j : ℝ) (h 1 - m) * 2 - (m-j)
      linarith [min_le_left (j : ℝ) (h 1-m)]
    · intro t ht
      rw [reflect, if_pos hz, lower_formula c α p ha hc z.natAbs hvalid t ht, correction,
        if_pos hz, hcast, neg_smul, sub_eq_add_neg]
  · have hcast : (z.natAbs : ℝ) = -(z : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using
        congrArg (fun q : ℤ => (q : ℝ)) (show (z.natAbs : ℤ) = -z by omega)
    have hm' : m ≤ h 1 := (minimum hc (by norm_num : (0 : ℝ) ≤ 1)).2 1 (by norm_num)
    have hvalid : m + (z.natAbs : ℝ) ≤ h 0 := by linarith
    constructor
    · intro j hj
      simp only [if_neg hz]
      have hj' : (j : ℝ) + 1 ≤ (z.natAbs : ℝ) := by exact_mod_cast (show j+1 ≤ z.natAbs from hj)
      have hjv : m + (j : ℝ) ≤ h 0 := by linarith
      rw [min_congr (g := fun s => h s + 2 * max 0 ((j : ℝ) + m - heightMin h 0 s))
        (fun s hs => by
          change c (((raise c α)^[j] p) s) = _
          rw [raise_formula c α p ha hc j hjv s hs]
          simp [h, m, ha, mul_comm])]
      rw [past_after hc (by norm_num : (0 : ℝ) ≤ 1) hjv]
      change max (m+(j:ℝ)) m ≤ -1
      exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
    · intro t ht
      rw [reflect, if_neg hz, raise_formula c α p ha hc z.natAbs hvalid t ht, correction,
        if_neg hz, hcast]

private theorem dog_left (a b t : ℝ) (ht : t ≤ 1/2) :
    dogHeight a b t = 2*t*a := by
  simp [dogHeight, min_eq_right (by linarith : 2*t ≤ 1),
    max_eq_left (by linarith : 2*t-1 ≤ 0)]

private theorem dog_right (a b t : ℝ) (ht : 1/2 ≤ t) :
    dogHeight a b t = a + (2*t-1)*b := by
  simp [dogHeight, min_eq_left (by linarith : 1 ≤ 2*t),
    max_eq_right (by linarith : 0 ≤ 2*t-1)]

private theorem dog_minimum (a b u v : ℝ) (huv : u ≤ v) :
    heightMin (dogHeight a b) u v = dogMin a b u v := by
  have hbend : dogHeight a b (1/2) = a := by
    rw [dog_left a b _ le_rfl]
    ring
  have hlow (s : ℝ) (hs : s ∈ Icc u v) : dogMin a b u v ≤ dogHeight a b s := by
    have hleft : dogMin a b u v ≤ dogHeight a b u := min_le_left _ _
    have hright : dogMin a b u v ≤ dogHeight a b v :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hb (h₁ : u ≤ 1/2) (h₂ : 1/2 ≤ v) : dogMin a b u v ≤ a := by
      unfold dogMin
      rw [if_pos ⟨h₁, h₂⟩]
      exact (min_le_right _ _).trans (min_le_right _ _)
    by_cases hs₀ : s ≤ 1/2
    · rw [dog_left a b s hs₀]
      by_cases ha : 0 ≤ a
      · rw [dog_left a b u (hs.1.trans hs₀)] at hleft
        exact hleft.trans (mul_le_mul_of_nonneg_right (by linarith [hs.1]) ha)
      · by_cases hv : v ≤ 1/2
        · rw [dog_left a b v hv] at hright
          exact hright.trans (mul_le_mul_of_nonpos_right (by linarith [hs.2]) (le_of_not_ge ha))
        · have hh := mul_le_mul_of_nonpos_right (show 2*s ≤ 2*(1/2) by linarith) (le_of_not_ge ha)
          have hba := hb (hs.1.trans hs₀) (le_of_not_ge hv)
          linarith
    · have hs₁ : 1/2 ≤ s := le_of_not_ge hs₀
      rw [dog_right a b s hs₁]
      by_cases hpos : 0 ≤ b
      · by_cases hu : 1/2 ≤ u
        · rw [dog_right a b u hu] at hleft
          have hh := mul_le_mul_of_nonneg_right (show 2*u-1 ≤ 2*s-1 by linarith [hs.1]) hpos
          linarith
        · have hba := hb (le_of_not_ge hu) (hs₁.trans hs.2)
          linarith [mul_nonneg (show 0 ≤ 2*s-1 by linarith) hpos]
      · rw [dog_right a b v (hs₁.trans hs.2)] at hright
        have hh := mul_le_mul_of_nonpos_right (show 2*s-1 ≤ 2*v-1 by linarith [hs.2])
          (le_of_not_ge hpos)
        linarith
  have hbdd : BddBelow (dogHeight a b '' Icc u v) := by
    refine ⟨dogMin a b u v, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hlow s hs
  apply le_antisymm
  · unfold dogMin heightMin
    have hu := csInf_le hbdd (mem_image_of_mem (dogHeight a b) (left_mem_Icc.mpr huv))
    have hv := csInf_le hbdd (mem_image_of_mem (dogHeight a b) (right_mem_Icc.mpr huv))
    refine le_min hu (le_min hv ?_)
    split_ifs with hb
    · calc
        _ ≤ dogHeight a b (1/2) := csInf_le hbdd
          (mem_image_of_mem (dogHeight a b) (show 1/2 ∈ Icc u v from hb))
        _ = a := hbend
    · exact hv
  · unfold heightMin
    apply le_csInf ⟨_, mem_image_of_mem (dogHeight a b) (left_mem_Icc.mpr huv)⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hlow s hs

end OMA.S_mo_336011

open OMA.S_mo_336011

theorem OMA.solution : type_of% @OMA.S_mo_336011.main := by
  refine ⟨general_formula, ?_⟩
  intro c α lam μ z ha he t ht
  have hh : c ∘ dogleg lam μ = dogHeight (c lam) (c μ) := by
    funext s
    simp [dogleg, dogHeight]
  have hp : dogleg lam μ 0 = 0 := by norm_num [dogleg]
  have hend : c (dogleg lam μ 1) = (z : ℝ) := by
    simpa only [dogleg, map_add, map_smul, smul_eq_mul, show min (1 : ℝ) (2*1) = 1 by norm_num,
      show max (0 : ℝ) (2*1-1) = 1 by norm_num, one_mul] using he
  have hcont : Continuous (c ∘ dogleg lam μ) := by
    rw [hh]
    unfold dogHeight
    fun_prop
  have h := (general_formula c α (dogleg lam μ) z ha hp hcont hend).2 t ht
  rw [hh, dog_minimum _ _ _ _ (by norm_num), dog_minimum _ _ _ _ ht.1,
    dog_minimum _ _ _ _ ht.2] at h
  exact h
