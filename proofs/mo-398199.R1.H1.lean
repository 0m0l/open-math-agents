import OMAReductions.R_mo_398199_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_398199
open DihedralGroup

private theorem padGenerators {G : Type} [Group G] {a b : ℕ} (hab : a ≤ b)
    (ha : GeneratedBy G a) : GeneratedBy G b := by
  obtain ⟨s, hs⟩ := ha
  let t : Fin b → G := fun i => if h : i.val < a then s ⟨i.val, h⟩ else 1
  refine ⟨t, top_unique ?_⟩
  rw [← hs]
  apply Subgroup.closure_mono
  rintro g ⟨i, rfl⟩
  exact ⟨Fin.castLE hab i, by simp [t, i.isLt]⟩

private theorem cyclicOfSmall {G : Type} [Group G] {k : ℕ} (hk : k < 2)
    (h : GeneratedBy G k) : IsCyclic G := by
  obtain ⟨s, hs⟩ := padGenerators (show k ≤ 1 by omega) h
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨s 0, top_unique ?_⟩
  rw [← hs, Subgroup.closure_le]
  rintro g ⟨i, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  exact Subgroup.mem_zpowers _

private theorem notCyclicDouble {G : Type} [Group G] (m l : G)
    (χ : G →* Multiplicative ℤ) (hm : χ m = Multiplicative.ofAdd 1) (hl : χ l = 1)
    (n : ℤ) (hn : n ≠ 0) : ¬ IsCyclic (DoubleGroup m l n) := by
  let d := (4 * n - 1).natAbs
  have hd : 2 < d := by
    dsimp [d]
    by_cases hs : 0 ≤ 4 * n - 1
    · have h := Int.natAbs_of_nonneg hs
      omega
    · have h := Int.ofNat_natAbs_of_nonpos (show 4 * n - 1 ≤ 0 by omega)
      omega
  have hcast : ((4 * n - 1 : ℤ) : ZMod d) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((4 * n - 1).natAbs : ℤ) ∣ 4 * n - 1
    exact Int.natAbs_dvd.mpr (dvd_refl _)
  have hmod : 4 * (n : ZMod d) - 1 = 0 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using hcast
  let u : G →* DihedralGroup d := (zpowersHom _ (r (-2))).comp χ
  have hu : u m = r (-2) := by simp [u, hm]
  have ht : u (l * m ^ (-n)) = r (2 * (n : ZMod d)) := by
    rw [map_mul, map_zpow, hu, show u l = 1 by simp [u, hl], one_mul, r_zpow, Int.cast_neg]
    congr 1
    ring
  let f : Fin 2 → DihedralGroup d := fun i => if i = 0 then sr 0 else sr 1
  let F : Joined G →* DihedralGroup d := Monoid.Coprod.lift u (FreeGroup.lift f)
  let x : Joined G := Monoid.Coprod.inr (FreeGroup.of (0 : Fin 2))
  let y : Joined G := Monoid.Coprod.inr (FreeGroup.of (1 : Fin 2))
  have hx : F x = sr 0 := by simp [F, x, f]
  have hy : F y = sr 1 := by simp [F, y, f]
  let c := y * x⁻¹ * y⁻¹
  let μ := c * x
  let t : Joined G := Monoid.Coprod.inl (l * m ^ (-n))
  have hc : F c = sr 2 := by
    simp only [c, map_mul, map_inv, hx, hy, inv_sr, sr_mul_sr, r_mul_sr, sr.injEq]
    ring
  have hμ : F μ = r (-2) := by
    simp [μ, map_mul, hc, hx, sr_mul_sr]
  have hFt : F t = r (2 * (n : ZMod d)) := ht
  have hFm : F (Monoid.Coprod.inl m) = r (-2) := hu
  have hker : Subgroup.normalClosure (Relators m l n) ≤ F.ker := by
    apply Subgroup.normalClosure_le_normal
    intro z hz
    change z ∈ ({μ * (Monoid.Coprod.inl m)⁻¹, t * y * t⁻¹ * x⁻¹,
      t * (μ * y⁻¹) * t⁻¹ * c⁻¹} : Set (Joined G)) at hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · change F (μ * (Monoid.Coprod.inl m)⁻¹) = 1
      simp [map_mul, map_inv, hμ, hFm]
    · change F (t * y * t⁻¹ * x⁻¹) = 1
      simp only [map_mul, map_inv, hx, hy, hFt, inv_r, inv_sr,
        r_mul_sr, sr_mul_r, sr_mul_sr, one_def, r.injEq]
      linear_combination hmod
    · change F (t * (μ * y⁻¹) * t⁻¹ * c⁻¹) = 1
      simp only [map_mul, map_inv, hμ, hy, hc, hFt, inv_r, inv_sr,
        r_mul_sr, sr_mul_r, sr_mul_sr, one_def, r.injEq]
      linear_combination hmod
  let q : DoubleGroup m l n →* DihedralGroup d := QuotientGroup.lift _ F hker
  intro hcyc
  let _ : IsCyclic (DoubleGroup m l n) := hcyc
  have hcomm := congrArg q (mul_comm' (QuotientGroup.mk x : DoubleGroup m l n)
    (QuotientGroup.mk y : DoubleGroup m l n))
  have hq (w : Joined G) : q (QuotientGroup.mk w) = F w := rfl
  simp only [map_mul, hq, hx, hy, sr_mul_sr, r.injEq, sub_zero, zero_sub] at hcomm
  have htwo : (2 : ZMod d) = 0 := by linear_combination hcomm
  have hdiv : (d : ℤ) ∣ (2 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 d).mp (by simpa using htwo)
  have hdiv' : d ∣ 2 := by exact_mod_cast hdiv
  exact (not_le_of_gt hd) (Nat.le_of_dvd (by decide) hdiv')

theorem OMA.solution : OMA.R_mo_398199_R1.H1 := by
  intro e he p hnc m l hp htwo hχ n hn k hk
  obtain ⟨χ, hm, hl⟩ := hχ
  have h : 2 ≤ k := by
    by_contra! hsmall
    exact notCyclicDouble m l χ hm hl n hn (cyclicOfSmall hsmall hk)
  exact padGenerators h htwo
