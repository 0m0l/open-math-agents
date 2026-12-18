import OMAStatements.S_arxiv_2311_10069

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Matolcsi–Ruzsa–Varga–Zsámboki Conjecture 1 (`arxiv-2311.10069`)

We prove unconditionally:
1. LP weak duality: if every independent subset of `S` has cardinality at most `α > 0`,
   then `S.card / α ≤ fracChrom S`.
2. Coloring upper bound: if `S` admits a proper `k`-coloring, then `fracChrom S ≤ k`.
3. No `K_4` occurs in the planar unit-distance graph.
4. No 5-wheel `W_5` occurs in the planar unit-distance graph.
5. Every planar unit-distance graph on at most `6` vertices is 3-colorable, hence has
   `fracChrom S ≤ 3 < 4`.

The remaining problem is split into three hypotheses:
- `H1`: there exists a finite planar unit-distance graph `S` with `7 / 2 ≤ fracChrom S`
  (eliminating all upper bounds `b < 7 / 2`, proved in `R1.H1` via the Moser spindle).
- `H2`: for every `b ∈ [7 / 2, 4)`, there exists `S` with `b < fracChrom S`
  (the Matolcsi–Ruzsa–Varga–Zsámboki lower bound `χ_f(ℝ²) ≥ 4`).
- `H3`: every finite planar unit-distance graph `S` with `|S| ≥ 7` satisfies `fracChrom S < 4`.
-/

namespace OMA.R_arxiv_2311_10069_R1

open OMA.S_arxiv_2311_10069

lemma dist_sq_eq_coords (x y : P) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma dist_eq_one_iff (x y : P) :
    dist x y = 1 ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
  rw [← dist_sq_eq_coords]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    nlinarith [dist_nonneg (x := x) (y := y)]

/-- LP weak duality: an independence-number upper bound `α > 0` yields `|S| / α ≤ χ_f(S)`. -/
theorem card_div_le_fracChrom (S : Finset P) (α : ℕ) (hα : 0 < α)
    (hI : ∀ I ∈ S.powerset, Indep I → I.card ≤ α) :
    (S.card : ℝ) / (α : ℝ) ≤ fracChrom S := by
  classical
  unfold fracChrom
  apply le_csInf
  · refine ⟨∑ I ∈ S.powerset, (if I.card = 1 then (1 : ℝ) else 0),
      fun I => if I.card = 1 then (1 : ℝ) else 0, ?_, ?_, ?_, rfl⟩
    · intro I
      dsimp only
      split_ifs <;> norm_num
    · intro I _ hw
      have hcard : I.card = 1 := by
        by_contra hne
        exact hw (if_neg hne)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      intro x hx y hy
      rw [Finset.mem_singleton] at hx hy
      subst hx; subst hy
      rw [dist_self]
      norm_num
    · intro v hv
      have hmem : ({v} : Finset P) ∈ S.powerset.filter (fun I => v ∈ I) := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.singleton_subset_iff.mpr hv, Finset.mem_singleton_self v⟩
      have hle := Finset.single_le_sum (f := fun I : Finset P => if I.card = 1 then (1 : ℝ) else 0)
        (fun I _ => by split_ifs <;> norm_num) hmem
      simpa using hle
  · rintro t ⟨w, hw0, hwI, hwcov, rfl⟩
    have hαpos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr hα
    rw [div_le_iff₀ hαpos]
    have h1 : (S.card : ℝ) ≤ ∑ v ∈ S, ∑ I ∈ S.powerset.filter (fun I => v ∈ I), w I := by
      calc (S.card : ℝ) = ∑ _v ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ v ∈ S, ∑ I ∈ S.powerset.filter (fun I => v ∈ I), w I :=
          Finset.sum_le_sum fun v hv => hwcov v hv
    have h2 : (∑ v ∈ S, ∑ I ∈ S.powerset.filter (fun I => v ∈ I), w I) =
        ∑ I ∈ S.powerset, (I.card : ℝ) * w I := by
      trans (∑ v ∈ S, ∑ I ∈ S.powerset, if v ∈ I then w I else 0)
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I hI_mem => ?_
        have hsub : I ⊆ S := Finset.mem_powerset.mp hI_mem
        rw [← Finset.sum_filter]
        have hfilt : S.filter (fun v => v ∈ I) = I := by
          ext v
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ I ∈ S.powerset, (I.card : ℝ) * w I) ≤
        ∑ I ∈ S.powerset, (α : ℝ) * w I := by
      refine Finset.sum_le_sum fun I hI_mem => ?_
      by_cases hwz : w I = 0
      · simp [hwz]
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hI I hI_mem (hwI I hI_mem hwz))) (hw0 I)
    have h4 : (∑ I ∈ S.powerset, (α : ℝ) * w I) = (∑ I ∈ S.powerset, w I) * (α : ℝ) := by
      rw [← Finset.mul_sum, mul_comm]
    linarith

/-- Coloring upper bound: a proper `k`-coloring of `S` yields `χ_f(S) ≤ k`. -/
theorem fracChrom_le_of_coloring (S : Finset P) (k : ℕ) (c : P → Fin k)
    (hc : ∀ x ∈ S, ∀ y ∈ S, dist x y = 1 → c x ≠ c y) :
    fracChrom S ≤ (k : ℝ) := by
  classical
  unfold fracChrom
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro t ⟨w, hw0, _, _, rfl⟩
    exact Finset.sum_nonneg fun I _ => hw0 I
  · let cls : Fin k → Finset P := fun a => S.filter (fun x => c x = a)
    let w : Finset P → ℝ := fun I =>
      (((Finset.univ : Finset (Fin k)).filter (fun a => cls a = I)).card : ℝ)
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro I
      exact Nat.cast_nonneg _
    · intro I _ hw
      have hcard_pos : 0 < ((Finset.univ : Finset (Fin k)).filter (fun a => cls a = I)).card := by
        by_contra hle
        have hzero : ((Finset.univ : Finset (Fin k)).filter (fun a => cls a = I)).card = 0 := by
          omega
        exact hw (by simp [w, hzero])
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_pos
      have hcls : cls a = I := (Finset.mem_filter.mp ha).2
      intro x hx y hy hdist
      rw [← hcls] at hx hy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      exact hc x hx'.1 y hy'.1 hdist (hx'.2.trans hy'.2.symm)
    · intro v hv
      have hmem : cls (c v) ∈ S.powerset.filter (fun I => v ∈ I) := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.filter_subset _ S, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
      have h1le : (1 : ℝ) ≤ w (cls (c v)) := by
        have hcv : c v ∈ (Finset.univ : Finset (Fin k)).filter (fun a => cls a = cls (c v)) := by
          simp
        have hpos : 1 ≤ ((Finset.univ : Finset (Fin k)).filter (fun a => cls a = cls (c v))).card :=
          Finset.card_pos.mpr ⟨c v, hcv⟩
        simp only [w]
        exact_mod_cast hpos
      exact h1le.trans (Finset.single_le_sum (f := w) (fun I _ => Nat.cast_nonneg _) hmem)
    · have hsum : (∑ I ∈ S.powerset, w I) = (k : ℝ) := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin k))) (t := S.powerset) (g := cls)
          (f := fun _ => (1 : ℝ))
          (fun a _ => Finset.mem_powerset.mpr (Finset.filter_subset _ S))
        have hlhs : (∑ I ∈ S.powerset, w I) =
            ∑ I ∈ S.powerset, ∑ _a ∈ Finset.univ.filter (fun a => cls a = I), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          simp [w]
        rw [hlhs, hfib]
        simp
      exact hsum.symm

/-- No `K_4` occurs in the planar unit-distance graph. -/
theorem no_K4 (p : Fin 4 → P)
    (h : ∀ i j : Fin 4, i ≠ j → dist (p i) (p j) = 1) : False := by
  let x1 : ℝ := p 1 0 - p 0 0
  let y1 : ℝ := p 1 1 - p 0 1
  let x2 : ℝ := p 2 0 - p 0 0
  let y2 : ℝ := p 2 1 - p 0 1
  let x3 : ℝ := p 3 0 - p 0 0
  let y3 : ℝ := p 3 1 - p 0 1
  have h1 : x1 ^ 2 + y1 ^ 2 = 1 := (dist_eq_one_iff (p 1) (p 0)).mp (h 1 0 (by decide))
  have h2 : x2 ^ 2 + y2 ^ 2 = 1 := (dist_eq_one_iff (p 2) (p 0)).mp (h 2 0 (by decide))
  have h3 : x3 ^ 2 + y3 ^ 2 = 1 := (dist_eq_one_iff (p 3) (p 0)).mp (h 3 0 (by decide))
  have h12 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = 1 := by
    have := (dist_eq_one_iff (p 1) (p 2)).mp (h 1 2 (by decide))
    have hx : x1 - x2 = p 1 0 - p 2 0 := by simp [x1, x2]
    have hy : y1 - y2 = p 1 1 - p 2 1 := by simp [y1, y2]
    rw [hx, hy]; exact this
  have h13 : (x1 - x3) ^ 2 + (y1 - y3) ^ 2 = 1 := by
    have := (dist_eq_one_iff (p 1) (p 3)).mp (h 1 3 (by decide))
    have hx : x1 - x3 = p 1 0 - p 3 0 := by simp [x1, x3]
    have hy : y1 - y3 = p 1 1 - p 3 1 := by simp [y1, y3]
    rw [hx, hy]; exact this
  have h23 : (x2 - x3) ^ 2 + (y2 - y3) ^ 2 = 1 := by
    have := (dist_eq_one_iff (p 2) (p 3)).mp (h 2 3 (by decide))
    have hx : x2 - x3 = p 2 0 - p 3 0 := by simp [x2, x3]
    have hy : y2 - y3 = p 2 1 - p 3 1 := by simp [y2, y3]
    rw [hx, hy]; exact this
  have d12 : x1 * x2 + y1 * y2 = 1 / 2 := by linarith
  have d13 : x1 * x3 + y1 * y3 = 1 / 2 := by linarith
  have d23 : x2 * x3 + y2 * y3 = 1 / 2 := by linarith
  let a : ℝ := x2 * y3 - y2 * x3
  let b : ℝ := x3 * y1 - y3 * x1
  let c : ℝ := x1 * y2 - y1 * x2
  have hx0 : a * x1 + b * x2 + c * x3 = 0 := by simp only [a, b, c]; ring
  have hy0 : a * y1 + b * y2 + c * y3 = 0 := by simp only [a, b, c]; ring
  have hquad :
      (a * x1 + b * x2 + c * x3) ^ 2 + (a * y1 + b * y2 + c * y3) ^ 2 =
        a ^ 2 * (x1 ^ 2 + y1 ^ 2) + b ^ 2 * (x2 ^ 2 + y2 ^ 2) + c ^ 2 * (x3 ^ 2 + y3 ^ 2) +
          2 * a * b * (x1 * x2 + y1 * y2) + 2 * a * c * (x1 * x3 + y1 * y3) +
          2 * b * c * (x2 * x3 + y2 * y3) := by ring
  rw [hx0, hy0, h1, h2, h3, d12, d13, d23] at hquad
  have hlag : c ^ 2 + (x1 * x2 + y1 * y2) ^ 2 = (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) := by
    simp only [c]; ring
  rw [d12, h1, h2] at hlag
  have hsum : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c) =
      (a + b + c) ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 := by ring
  have hzero : a ^ 2 + b ^ 2 + c ^ 2 + a * b + a * c + b * c = 0 := by linarith [hquad]
  have hc2 : c ^ 2 = 3 / 4 := by linarith [hlag]
  linarith [sq_nonneg (a + b + c), sq_nonneg a, sq_nonneg b]

/-- No 5-wheel `W_5` occurs in the planar unit-distance graph. -/
theorem no_W5 (o : P) (p : Fin 5 → P)
    (ho : ∀ i : Fin 5, dist o (p i) = 1)
    (hp : ∀ i : Fin 5, dist (p i) (p (i + 1)) = 1) : False := by
  let z : Fin 5 → ℂ := fun i => ⟨p i 0 - o 0, p i 1 - o 1⟩
  have hznorm : ∀ i : Fin 5, Complex.normSq (z i) = 1 := by
    intro i
    have h := (dist_eq_one_iff (p i) o).mp (by rw [dist_comm]; exact ho i)
    simp only [z, Complex.normSq_mk]
    nlinarith
  have hzne : ∀ i : Fin 5, z i ≠ 0 := by
    intro i hz0
    have := hznorm i
    rw [hz0, map_zero] at this
    norm_num at this
  have hdiff : ∀ i : Fin 5, Complex.normSq (z (i + 1) - z i) = 1 := by
    intro i
    have h := (dist_eq_one_iff (p (i + 1)) (p i)).mp (by rw [dist_comm]; exact hp i)
    have hre : (z (i + 1) - z i).re = p (i + 1) 0 - p i 0 := by simp [z]
    have him : (z (i + 1) - z i).im = p (i + 1) 1 - p i 1 := by simp [z]
    rw [Complex.normSq_apply, hre, him]
    nlinarith
  let w : Fin 5 → ℂ := fun i => z (i + 1) / z i
  have hw3 : ∀ i : Fin 5, w i ^ 3 = -1 := by
    intro i
    have hwn : Complex.normSq (w i) = 1 := by
      simp only [w, map_div₀, hznorm, div_one]
    have hwn1 : Complex.normSq (w i - 1) = 1 := by
      have hsub : w i - 1 = (z (i + 1) - z i) / z i := by
        simp only [w]
        field_simp [hzne i]
      rw [hsub, map_div₀, hdiff i, hznorm i, div_one]
    rw [Complex.normSq_apply] at hwn hwn1
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hwn1
    have hre : (w i).re = 1 / 2 := by linarith
    have him : (w i).im * (w i).im = 3 / 4 := by nlinarith
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.one_re]
      have hre_id : ((w i).re * (w i).re - (w i).im * (w i).im) * (w i).re -
          ((w i).re * (w i).im + (w i).im * (w i).re) * (w i).im =
          (w i).re * ((w i).re * (w i).re - 3 * ((w i).im * (w i).im)) := by ring
      rw [hre_id, hre, him]
      ring
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
        Complex.neg_im, Complex.one_im, neg_zero]
      have him_id : ((w i).re * (w i).re - (w i).im * (w i).im) * (w i).im +
          ((w i).re * (w i).im + (w i).im * (w i).re) * (w i).re =
          (w i).im * (3 * ((w i).re * (w i).re) - (w i).im * (w i).im) := by ring
      rw [him_id, hre, him]
      ring
  have hprod : w 0 * w 1 * w 2 * w 3 * w 4 = 1 := by
    simp only [w]
    have h41 : (4 : Fin 5) + 1 = 0 := by decide
    have h01 : (0 : Fin 5) + 1 = 1 := by decide
    have h11 : (1 : Fin 5) + 1 = 2 := by decide
    have h21 : (2 : Fin 5) + 1 = 3 := by decide
    have h31 : (3 : Fin 5) + 1 = 4 := by decide
    rw [h01, h11, h21, h31, h41]
    field_simp [hzne 0, hzne 1, hzne 2, hzne 3, hzne 4]
  have hcube : (w 0 * w 1 * w 2 * w 3 * w 4) ^ 3 = -1 := by
    calc (w 0 * w 1 * w 2 * w 3 * w 4) ^ 3
        = w 0 ^ 3 * w 1 ^ 3 * w 2 ^ 3 * w 3 ^ 3 * w 4 ^ 3 := by ring
      _ = (-1) * (-1) * (-1) * (-1) * (-1) := by rw [hw3 0, hw3 1, hw3 2, hw3 3, hw3 4]
      _ = -1 := by norm_num
  rw [hprod, one_pow] at hcube
  norm_num at hcube

private lemma two_colorable_fin4_of_no_K3 (H : SimpleGraph (Fin 4))
    (hK3 : ∀ a b c : Fin 4, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) :
    ∃ c : Fin 4 → Fin 2, ∀ u v, H.Adj u v → c u ≠ c v := by
  classical
  by_cases hedge : ∃ a b : Fin 4, H.Adj a b
  · obtain ⟨a, b, hab⟩ := hedge
    have hab_ne : a ≠ b := H.ne_of_adj hab
    have hrest_card : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a)]
      decide
    obtain ⟨c, d, hcd_ne, hrest⟩ := Finset.card_eq_two.mp hrest_card
    have hc_mem : c ∈ (Finset.univ.erase a).erase b := by rw [hrest]; simp
    have hd_mem : d ∈ (Finset.univ.erase a).erase b := by rw [hrest]; simp
    have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
    have hdb : d ≠ b := (Finset.mem_erase.mp hd_mem).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).1
    have hall : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        · have hx : x ∈ (Finset.univ.erase a).erase b :=
            Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
          rw [hrest, Finset.mem_insert, Finset.mem_singleton] at hx
          exact Or.inr (Or.inr hx)
    let col : Fin 2 → Fin 2 → Fin 4 → Fin 2 := fun fc fd x =>
      if x = a then 0 else if x = b then 1 else if x = c then fc else fd
    have hcheck : ∀ fc fd : Fin 2,
        (H.Adj a c → (0 : Fin 2) ≠ fc) → (H.Adj b c → (1 : Fin 2) ≠ fc) →
        (H.Adj a d → (0 : Fin 2) ≠ fd) → (H.Adj b d → (1 : Fin 2) ≠ fd) →
        (H.Adj c d → fc ≠ fd) →
        ∀ u v, H.Adj u v → col fc fd u ≠ col fc fd v := by
      intro fc fd hac hbc had hbd hcd u v huv
      have hne : u ≠ v := H.ne_of_adj huv
      rcases hall u with rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · simp [col, hab_ne.symm]
      · simp [col, hca, hcb]; exact hac huv
      · simp [col, hda, hdb, hcd_ne.symm]; exact had huv
      · simp [col, hab_ne.symm]
      · exact absurd rfl hne
      · simp [col, hab_ne.symm, hca, hcb]; exact hbc huv
      · simp [col, hab_ne.symm, hda, hdb, hcd_ne.symm]; exact hbd huv
      · simp [col, hca, hcb]; exact (hac (H.symm.symm _ _ huv)).symm
      · simp [col, hab_ne.symm, hca, hcb]; exact (hbc (H.symm.symm _ _ huv)).symm
      · exact absurd rfl hne
      · simp [col, hca, hcb, hda, hdb, hcd_ne.symm]; exact hcd huv
      · simp [col, hda, hdb, hcd_ne.symm]; exact (had (H.symm.symm _ _ huv)).symm
      · simp [col, hab_ne.symm, hda, hdb, hcd_ne.symm]; exact (hbd (H.symm.symm _ _ huv)).symm
      · simp [col, hca, hcb, hda, hdb, hcd_ne.symm]; exact (hcd (H.symm.symm _ _ huv)).symm
      · exact absurd rfl hne
    by_cases hcd : H.Adj c d
    · by_cases hac : H.Adj a c
      · refine ⟨col 1 0, hcheck 1 0 (fun _ => by decide) ?_ ?_ (fun _ => by decide) (fun _ => by decide)⟩
        · intro hbc; exact False.elim (hK3 a b c ⟨hab, hbc, H.symm.symm _ _ hac⟩)
        · intro had; exact False.elim (hK3 a c d ⟨hac, hcd, H.symm.symm _ _ had⟩)
      · by_cases hbc : H.Adj b c
        · refine ⟨col 0 1, hcheck 0 1 (fun h => False.elim (hac h)) (fun _ => by decide)
            (fun _ => by decide) ?_ (fun _ => by decide)⟩
          intro hbd; exact False.elim (hK3 b c d ⟨hbc, hcd, H.symm.symm _ _ hbd⟩)
        · by_cases had : H.Adj a d
          · refine ⟨col 0 1, hcheck 0 1 (fun h => False.elim (hac h))
              (fun h => False.elim (hbc h)) (fun _ => by decide) ?_ (fun _ => by decide)⟩
            intro hbd; exact False.elim (hK3 a b d ⟨hab, hbd, H.symm.symm _ _ had⟩)
          · refine ⟨col 1 0, hcheck 1 0 (fun _ => by decide) (fun h => False.elim (hbc h))
              (fun h => False.elim (had h)) (fun _ => by decide) (fun _ => by decide)⟩
    · refine ⟨col (if H.Adj a c then 1 else 0) (if H.Adj a d then 1 else 0),
        hcheck _ _ ?_ ?_ ?_ ?_ (fun h => False.elim (hcd h))⟩
      · intro hac; simp [hac]
      · intro hbc
        have hac : ¬ H.Adj a c := fun h => hK3 a b c ⟨hab, hbc, H.symm.symm _ _ h⟩
        simp [hac]
      · intro had; simp [had]
      · intro hbd
        have had : ¬ H.Adj a d := fun h => hK3 a b d ⟨hab, hbd, H.symm.symm _ _ h⟩
        simp [had]
  · refine ⟨fun _ => 0, fun u v huv => False.elim (hedge ⟨u, v, huv⟩)⟩

private lemma two_colorable_fin5_of_no_K3_no_C5 (H : SimpleGraph (Fin 5))
    (hK3 : ∀ a b c : Fin 5, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a))
    (hC5 : ∀ f : Fin 5 → Fin 5, ¬ ∀ i : Fin 5, H.Adj (f i) (f (i + 1))) :
    ∃ c : Fin 5 → Fin 2, ∀ u v, H.Adj u v → c u ≠ c v := by
  classical
  by_cases hdeg3 : ∃ u : Fin 5, 3 ≤ H.degree u
  · obtain ⟨u, hu⟩ := hdeg3
    let N := H.neighborFinset u
    have hNindep : ∀ x ∈ N, ∀ y ∈ N, ¬ H.Adj x y := by
      intro x hx y hy hxy
      exact hK3 u x y ⟨(H.mem_neighborFinset u x).mp hx, hxy,
        H.symm.symm _ _ ((H.mem_neighborFinset u y).mp hy)⟩
    have huN : u ∉ N := by simp [N]
    let c : Fin 5 → Fin 2 := fun x => if x ∈ N then 1 else 0
    have houtside_indep : ∀ x ∉ N, ∀ y ∉ N, ¬ H.Adj x y := by
      intro x hx y hy hxy
      have hne : x ≠ y := H.ne_of_adj hxy
      have hle4 : (insert u N).card ≤ 5 := Finset.card_le_univ _
      have hcard_uN : (insert u N).card = H.degree u + 1 := by
        rw [Finset.card_insert_of_notMem huN, SimpleGraph.card_neighborFinset_eq_degree]
      by_cases hxu : x = u
      · subst hxu
        exact hy ((H.mem_neighborFinset x y).mpr hxy)
      · by_cases hyu : y = u
        · subst hyu
          exact hx ((H.mem_neighborFinset y x).mpr (H.symm.symm _ _ hxy))
        · have hsub : insert x (insert y (insert u N)) ⊆ Finset.univ := Finset.subset_univ _
          have hx_not : x ∉ insert y (insert u N) := by simp [hne, hxu, hx]
          have hy_not : y ∉ insert u N := by simp [hyu, hy]
          have hbig : (insert x (insert y (insert u N))).card = H.degree u + 3 := by
            rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not, hcard_uN]
          have h5 : (insert x (insert y (insert u N))).card ≤ 5 := by
            simpa using Finset.card_le_card hsub
          omega
    refine ⟨c, fun x y hxy => ?_⟩
    by_cases hx : x ∈ N <;> by_cases hy : y ∈ N
    · exact False.elim (hNindep x hx y hy hxy)
    · simp [c, hx, hy]
    · simp [c, hx, hy]
    · exact False.elim (houtside_indep x hx y hy hxy)
  · push Not at hdeg3
    by_cases hdeg1 : ∃ u : Fin 5, H.degree u ≤ 1
    · obtain ⟨u, hu⟩ := hdeg1
      let e : Fin 4 ≃ {x : Fin 5 // x ≠ u} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
      let H' : SimpleGraph (Fin 4) := H.comap (fun i => (e i).val)
      have hK3' : ∀ a b c : Fin 4, ¬ (H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj c a) :=
        fun a b c h => hK3 _ _ _ h
      obtain ⟨c', hc'⟩ := two_colorable_fin4_of_no_K3 H' hK3'
      let col_u : Fin 2 :=
        if h : ∃ w : Fin 5, H.Adj u w then
          let w := Classical.choose h
          have hw : w ≠ u := (H.ne_of_adj (Classical.choose_spec h)).symm
          1 - c' (e.symm ⟨w, hw⟩)
        else 0
      let c : Fin 5 → Fin 2 := fun x =>
        if hx : x = u then col_u else c' (e.symm ⟨x, hx⟩)
      refine ⟨c, fun x y hxy => ?_⟩
      by_cases hxu : x = u
      · subst hxu
        have hyu : y ≠ x := (H.ne_of_adj hxy).symm
        have hex : ∃ w : Fin 5, H.Adj x w := ⟨y, hxy⟩
        have hw_eq : Classical.choose hex = y := by
          have h1 : Classical.choose hex ∈ H.neighborFinset x :=
            (H.mem_neighborFinset x _).mpr (Classical.choose_spec hex)
          have h2 : y ∈ H.neighborFinset x := (H.mem_neighborFinset x y).mpr hxy
          have hcard : (H.neighborFinset x).card ≤ 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hu
          exact Finset.card_le_one.mp hcard _ h1 _ h2
        simp only [c, dif_pos rfl, dif_neg hyu, col_u, dif_pos hex]
        have heq : e.symm ⟨Classical.choose hex, (H.ne_of_adj (Classical.choose_spec hex)).symm⟩ =
            e.symm ⟨y, hyu⟩ := by congr 1; exact Subtype.ext hw_eq
        rw [heq]
        have hne_fin2 : ∀ a : Fin 2, 1 - a ≠ a := by decide
        exact hne_fin2 _
      · by_cases hyu : y = u
        · subst hyu
          have hxy' : H.Adj y x := H.symm.symm _ _ hxy
          have hex : ∃ w : Fin 5, H.Adj y w := ⟨x, hxy'⟩
          have hw_eq : Classical.choose hex = x := by
            have h1 : Classical.choose hex ∈ H.neighborFinset y :=
              (H.mem_neighborFinset y _).mpr (Classical.choose_spec hex)
            have h2 : x ∈ H.neighborFinset y := (H.mem_neighborFinset y x).mpr hxy'
            have hcard : (H.neighborFinset y).card ≤ 1 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hu
            exact Finset.card_le_one.mp hcard _ h1 _ h2
          simp only [c, dif_neg hxu, dif_pos rfl, col_u, dif_pos hex]
          have heq : e.symm ⟨Classical.choose hex, (H.ne_of_adj (Classical.choose_spec hex)).symm⟩ =
              e.symm ⟨x, hxu⟩ := by congr 1; exact Subtype.ext hw_eq
          rw [heq]
          have hne_fin2 : ∀ a : Fin 2, a ≠ 1 - a := by decide
          exact hne_fin2 _
        · simp only [c, dif_neg hxu, dif_neg hyu]
          apply hc'
          show H.Adj (e (e.symm ⟨x, hxu⟩)).val (e (e.symm ⟨y, hyu⟩)).val
          simpa using hxy
    · push Not at hdeg1
      have hdeg2 : ∀ v : Fin 5, (H.neighborFinset v).card = 2 := by
        intro v
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        have h1 := hdeg1 v
        have h2 := hdeg3 v
        omega
      obtain ⟨v1, v4, hv14, hN0⟩ := Finset.card_eq_two.mp (hdeg2 0)
      have h01 : H.Adj 0 v1 := (H.mem_neighborFinset 0 v1).mp (by rw [hN0]; simp)
      have h04 : H.Adj 0 v4 := (H.mem_neighborFinset 0 v4).mp (by rw [hN0]; simp)
      have h14_nadj : ¬ H.Adj v1 v4 := fun h => hK3 0 v1 v4 ⟨h01, h, H.symm.symm _ _ h04⟩
      have h0_mem_N1 : (0 : Fin 5) ∈ H.neighborFinset v1 := (H.mem_neighborFinset v1 0).mpr (H.symm.symm _ _ h01)
      have hN1_erase : ((H.neighborFinset v1).erase 0).card = 1 := by
        rw [Finset.card_erase_of_mem h0_mem_N1, hdeg2 v1]
      obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp hN1_erase
      have hv2_mem : v2 ∈ (H.neighborFinset v1).erase 0 := by rw [hv2_eq]; simp
      have hv20 : v2 ≠ 0 := (Finset.mem_erase.mp hv2_mem).1
      have h12 : H.Adj v1 v2 := (H.mem_neighborFinset v1 v2).mp (Finset.mem_erase.mp hv2_mem).2
      have hv24 : v2 ≠ v4 := fun h => h14_nadj (h ▸ h12)
      have h0_mem_N4 : (0 : Fin 5) ∈ H.neighborFinset v4 := (H.mem_neighborFinset v4 0).mpr (H.symm.symm _ _ h04)
      have hN4_erase : ((H.neighborFinset v4).erase 0).card = 1 := by
        rw [Finset.card_erase_of_mem h0_mem_N4, hdeg2 v4]
      obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hN4_erase
      have hv3_mem : v3 ∈ (H.neighborFinset v4).erase 0 := by rw [hv3_eq]; simp
      have hv30 : v3 ≠ 0 := (Finset.mem_erase.mp hv3_mem).1
      have h43 : H.Adj v4 v3 := (H.mem_neighborFinset v4 v3).mp (Finset.mem_erase.mp hv3_mem).2
      have hv31 : v3 ≠ v1 := fun h => h14_nadj (H.symm.symm _ _ (h ▸ h43))
      have hv23 : v2 ≠ v3 := by
        intro h23
        subst h23
        have hfour_lt : ({(0 : Fin 5), v1, v4, v2} : Finset (Fin 5)).card ≤ 4 := by
          calc ({(0 : Fin 5), v1, v4, v2} : Finset (Fin 5)).card
              ≤ ({v1, v4, v2} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({v4, v2} : Finset (Fin 5)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ ≤ ({v2} : Finset (Fin 5)).card + 1 + 1 + 1 :=
                Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
            _ = 4 := by simp
        have hne_univ : ({(0 : Fin 5), v1, v4, v2} : Finset (Fin 5)) ≠ Finset.univ := by
          intro heq
          have : (Finset.univ : Finset (Fin 5)).card ≤ 4 := heq ▸ hfour_lt
          simp at this
        have hsub : (Finset.univ \ {(0 : Fin 5), v1, v4, v2}).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hsub
          exact hne_univ (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
        obtain ⟨w, hw⟩ := hsub
        have hw_not : w ∉ ({(0 : Fin 5), v1, v4, v2} : Finset (Fin 5)) := (Finset.mem_sdiff.mp hw).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
        obtain ⟨hw0, hw1, hw4, hw2⟩ := hw_not
        have hN2_sub : ({v1, v4} : Finset (Fin 5)) ⊆ H.neighborFinset v2 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact (H.mem_neighborFinset v2 v1).mpr (H.symm.symm _ _ h12)
          · rw [hx]; exact (H.mem_neighborFinset v2 v4).mpr (H.symm.symm _ _ h43)
        have hN2_eq : H.neighborFinset v2 = {v1, v4} :=
          (Finset.eq_of_subset_of_card_le hN2_sub (by rw [hdeg2 v2, Finset.card_pair hv14])).symm
        have hNw_pos : 0 < (H.neighborFinset w).card := by rw [hdeg2 w]; norm_num
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hNw_pos
        have hwz : H.Adj w z := (H.mem_neighborFinset w z).mp hz
        have hzw_ne : z ≠ w := (H.ne_of_adj hwz).symm
        have hz_not0 : z ≠ 0 := by
          intro h; rw [h] at hwz
          have : w ∈ H.neighborFinset 0 := (H.mem_neighborFinset 0 w).mpr (H.symm.symm _ _ hwz)
          rw [hN0, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
        have hz_not1 : z ≠ v1 := by
          intro h; rw [h] at hwz
          have : w ∈ (H.neighborFinset v1).erase 0 :=
            Finset.mem_erase.mpr ⟨hw0, (H.mem_neighborFinset v1 w).mpr (H.symm.symm _ _ hwz)⟩
          rw [hv2_eq, Finset.mem_singleton] at this
          exact hw2 this
        have hz_not4 : z ≠ v4 := by
          intro h; rw [h] at hwz
          have : w ∈ (H.neighborFinset v4).erase 0 :=
            Finset.mem_erase.mpr ⟨hw0, (H.mem_neighborFinset v4 w).mpr (H.symm.symm _ _ hwz)⟩
          rw [hv3_eq, Finset.mem_singleton] at this
          exact hw2 this
        have hz_not2 : z ≠ v2 := by
          intro h; rw [h] at hwz
          have : w ∈ H.neighborFinset v2 := (H.mem_neighborFinset v2 w).mpr (H.symm.symm _ _ hwz)
          rw [hN2_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
        have hfive : ({(0 : Fin 5), v1, v4, v2, w} : Finset (Fin 5)).card = 5 := by
          have hv10 : v1 ≠ 0 := (H.ne_of_adj h01).symm
          have hv40 : v4 ≠ 0 := (H.ne_of_adj h04).symm
          have hv21 : v2 ≠ v1 := (H.ne_of_adj h12).symm
          rw [Finset.card_insert_of_notMem (by simp [hv10.symm, hv40.symm, hv20.symm, Ne.symm hw0]),
            Finset.card_insert_of_notMem (by simp [hv14, hv21.symm, Ne.symm hw1]),
            Finset.card_insert_of_notMem (by simp [hv24.symm, Ne.symm hw4]),
            Finset.card_pair (Ne.symm hw2)]
        have huniv : ({(0 : Fin 5), v1, v4, v2, w} : Finset (Fin 5)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hfive)
        have hzin : z ∈ ({(0 : Fin 5), v1, v4, v2, w} : Finset (Fin 5)) := by
          rw [huniv]; exact Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzin
        rcases hzin with rfl | rfl | rfl | rfl | rfl <;> contradiction
      have h23 : H.Adj v2 v3 := by
        have hv1_mem : v1 ∈ H.neighborFinset v2 := (H.mem_neighborFinset v2 v1).mpr (H.symm.symm _ _ h12)
        have hN2_erase : ((H.neighborFinset v2).erase v1).card = 1 := by
          rw [Finset.card_erase_of_mem hv1_mem, hdeg2 v2]
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hN2_erase
        have hu_mem : u ∈ (H.neighborFinset v2).erase v1 := by rw [hu_eq]; simp
        have hu1 : u ≠ v1 := (Finset.mem_erase.mp hu_mem).1
        have h2u : H.Adj v2 u := (H.mem_neighborFinset v2 u).mp (Finset.mem_erase.mp hu_mem).2
        have hu2 : u ≠ v2 := (H.ne_of_adj h2u).symm
        have hu0 : u ≠ 0 := by
          intro h; subst h
          have : v2 ∈ H.neighborFinset 0 := (H.mem_neighborFinset 0 v2).mpr (H.symm.symm _ _ h2u)
          rw [hN0, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact (H.ne_of_adj h12) h.symm
          · exact hv24 h
        have hu4 : u ≠ v4 := by
          intro h; rw [h] at h2u
          have : v2 ∈ (H.neighborFinset v4).erase 0 :=
            Finset.mem_erase.mpr ⟨hv20, (H.mem_neighborFinset v4 v2).mpr (H.symm.symm _ _ h2u)⟩
          rw [hv3_eq, Finset.mem_singleton] at this
          exact hv23 this
        have hv10 : v1 ≠ 0 := (H.ne_of_adj h01).symm
        have hv40 : v4 ≠ 0 := (H.ne_of_adj h04).symm
        have hv21 : v2 ≠ v1 := (H.ne_of_adj h12).symm
        have hv34 : v3 ≠ v4 := (H.ne_of_adj h43).symm
        have hfive : ({(0 : Fin 5), v1, v2, v3, v4} : Finset (Fin 5)).card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hv10.symm, hv20.symm, hv30.symm, hv40.symm]),
            Finset.card_insert_of_notMem (by simp [hv21.symm, hv31.symm, hv14]),
            Finset.card_insert_of_notMem (by simp [hv23, hv24]),
            Finset.card_pair hv34]
        have huniv : ({(0 : Fin 5), v1, v2, v3, v4} : Finset (Fin 5)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hfive)
        have huin : u ∈ ({(0 : Fin 5), v1, v2, v3, v4} : Finset (Fin 5)) := by
          rw [huniv]; exact Finset.mem_univ u
        simp only [Finset.mem_insert, Finset.mem_singleton] at huin
        rcases huin with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hu0
        · exact absurd rfl hu1
        · exact absurd rfl hu2
        · exact h2u
        · exact absurd rfl hu4
      let f : Fin 5 → Fin 5 := ![0, v1, v2, v3, v4]
      apply False.elim (hC5 f ?_)
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h23
      · exact H.symm.symm _ _ h43
      · exact H.symm.symm _ _ h04

private lemma three_colorable_of_matching {G : SimpleGraph (Fin 6)}
    {a1 b1 a2 b2 a3 b3 : Fin 6}
    (h1 : ¬ G.Adj a1 b1) (h2 : ¬ G.Adj a2 b2) (h3 : ¬ G.Adj a3 b3)
    (hcover : ∀ x : Fin 6, x = a1 ∨ x = b1 ∨ x = a2 ∨ x = b2 ∨ x = a3 ∨ x = b3)
    (hdisj12 : a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2)
    (hdisj13 : a1 ≠ a3 ∧ a1 ≠ b3 ∧ b1 ≠ a3 ∧ b1 ≠ b3)
    (hdisj23 : a2 ≠ a3 ∧ a2 ≠ b3 ∧ b2 ≠ a3 ∧ b2 ≠ b3) :
    ∃ c : Fin 6 → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  let c : Fin 6 → Fin 3 := fun x =>
    if x = a1 ∨ x = b1 then 0 else if x = a2 ∨ x = b2 then 1 else 2
  have hc0 : ∀ x, c x = 0 ↔ x = a1 ∨ x = b1 := by
    intro x
    by_cases h : x = a1 ∨ x = b1
    · simp [c, h]
    · by_cases h' : x = a2 ∨ x = b2 <;> simp [c, h, h']
  have hc1 : ∀ x, c x = 1 ↔ x = a2 ∨ x = b2 := by
    intro x
    by_cases h : x = a1 ∨ x = b1
    · simp only [c, if_pos h]
      constructor
      · intro heq; norm_num at heq
      · rintro (rfl | rfl) <;> rcases h with h | h <;> simp_all
    · by_cases h' : x = a2 ∨ x = b2 <;> simp [c, h, h']
  have hc2 : ∀ x, c x = 2 ↔ x = a3 ∨ x = b3 := by
    intro x
    by_cases h : x = a1 ∨ x = b1
    · simp only [c, if_pos h]
      constructor
      · intro heq; exact absurd heq (by decide)
      · rintro (rfl | rfl) <;> rcases h with h | h <;> simp_all
    · by_cases h' : x = a2 ∨ x = b2
      · simp only [c, if_neg h, if_pos h']
        constructor
        · intro heq; exact absurd heq (by decide)
        · rintro (rfl | rfl) <;> rcases h' with h' | h' <;> simp_all
      · simp only [c, if_neg h, if_neg h', true_iff]
        rcases hcover x with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  refine ⟨c, fun u v huv hcol => ?_⟩
  have hne : u ≠ v := G.ne_of_adj huv
  have hcu_cases : c u = 0 ∨ c u = 1 ∨ c u = 2 := by
    generalize c u = k
    fin_cases k <;> simp
  rcases hcu_cases with hcu | hcu | hcu
  · have hu := (hc0 u).mp hcu
    have hv := (hc0 v).mp (hcol.symm.trans hcu)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hne rfl
    · exact h1 huv
    · exact h1 (G.symm.symm _ _ huv)
    · exact hne rfl
  · have hu := (hc1 u).mp hcu
    have hv := (hc1 v).mp (hcol.symm.trans hcu)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hne rfl
    · exact h2 huv
    · exact h2 (G.symm.symm _ _ huv)
    · exact hne rfl
  · have hu := (hc2 u).mp hcu
    have hv := (hc2 v).mp (hcol.symm.trans hcu)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hne rfl
    · exact h3 huv
    · exact h3 (G.symm.symm _ _ huv)
    · exact hne rfl

open Classical in
private lemma three_colorable_fin6_of_deg_three_four (G : SimpleGraph (Fin 6))
    (hdeg : ∀ v : Fin 6, 3 ≤ G.degree v ∧ G.degree v ≤ 4)
    (hK4 : ∀ f : Fin 4 → Fin 6, ¬ ∀ i j : Fin 4, i ≠ j → G.Adj (f i) (f j)) :
    ∃ c : Fin 6 → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v := by
  let H : SimpleGraph (Fin 6) := Gᶜ
  have hHdeg : ∀ v : Fin 6, 1 ≤ (H.neighborFinset v).card ∧ (H.neighborFinset v).card ≤ 2 := by
    intro v
    have hdisj : Disjoint (G.neighborFinset v) (H.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have hG := (G.mem_neighborFinset v w).mp h1
      have hH := (H.mem_neighborFinset v w).mp h2
      exact hH.2 hG
    have hunion : G.neighborFinset v ∪ H.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_univ, and_true, H, SimpleGraph.compl_adj]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact (G.ne_of_adj h).symm
        · exact hne.symm
      · intro hne
        by_cases hG : G.Adj v w
        · exact Or.inl hG
        · exact Or.inr ⟨hne.symm, hG⟩
    have hsum : (G.neighborFinset v).card + (H.neighborFinset v).card = 5 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_of_mem (Finset.mem_univ v)]
      decide
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hsum
    have ⟨hlo, hhi⟩ := hdeg v
    omega
  have hH_nadj_G : ∀ u v : Fin 6, H.Adj u v → ¬ G.Adj u v := fun _ _ h => h.2
  have hno_indep4 : ∀ a b c d : Fin 6,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ H.Adj a b → ¬ H.Adj a c → ¬ H.Adj a d → ¬ H.Adj b c → ¬ H.Adj b d → ¬ H.Adj c d →
      False := by
    intro a b c d hab hac had hbc hbd hcd nab nac nad nbc nbd ncd
    have toG : ∀ x y : Fin 6, x ≠ y → ¬ H.Adj x y → G.Adj x y := by
      intro x y hne nh
      by_contra ng
      exact nh ⟨hne, ng⟩
    apply hK4 ![a, b, c, d]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact toG a b hab nab
    · exact toG a c hac nac
    · exact toG a d had nad
    · exact toG b a hab.symm (fun h => nab (H.symm.symm _ _ h))
    · exact absurd rfl hij
    · exact toG b c hbc nbc
    · exact toG b d hbd nbd
    · exact toG c a hac.symm (fun h => nac (H.symm.symm _ _ h))
    · exact toG c b hbc.symm (fun h => nbc (H.symm.symm _ _ h))
    · exact absurd rfl hij
    · exact toG c d hcd ncd
    · exact toG d a had.symm (fun h => nad (H.symm.symm _ _ h))
    · exact toG d b hbd.symm (fun h => nbd (H.symm.symm _ _ h))
    · exact toG d c hcd.symm (fun h => ncd (H.symm.symm _ _ h))
    · exact absurd rfl hij
  by_cases htri : ∃ a b c : Fin 6, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a
  · obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
    have hab_ne : a ≠ b := H.ne_of_adj hab
    have hbc_ne : b ≠ c := H.ne_of_adj hbc
    have hca_ne : c ≠ a := H.ne_of_adj hca
    have hNa : H.neighborFinset a = {b, c} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (H.mem_neighborFinset a b).mpr hab
        · rw [hx]; exact (H.mem_neighborFinset a c).mpr (H.symm.symm _ _ hca)
      · rw [Finset.card_pair hbc_ne]; exact (hHdeg a).2
    have hNb : H.neighborFinset b = {a, c} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (H.mem_neighborFinset b a).mpr (H.symm.symm _ _ hab)
        · rw [hx]; exact (H.mem_neighborFinset b c).mpr hbc
      · rw [Finset.card_pair hca_ne.symm]; exact (hHdeg b).2
    have hNc : H.neighborFinset c = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (H.mem_neighborFinset c a).mpr hca
        · rw [hx]; exact (H.mem_neighborFinset c b).mpr (H.symm.symm _ _ hbc)
      · rw [Finset.card_pair hab_ne]; exact (hHdeg c).2
    let R : Finset (Fin 6) := Finset.univ \ {a, b, c}
    have hRcard : R.card = 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have h3 : ({a, b, c} : Finset (Fin 6)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]), Finset.card_pair hbc_ne]
      omega
    obtain ⟨d, hdR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    obtain ⟨e, heN⟩ := Finset.card_pos.mp (show 0 < (H.neighborFinset d).card by have := (hHdeg d).1; omega)
    have hde : H.Adj d e := (H.mem_neighborFinset d e).mp heN
    have hd_not : d ∉ ({a, b, c} : Finset (Fin 6)) := (Finset.mem_sdiff.mp hdR).2
    have he_not : e ∉ ({a, b, c} : Finset (Fin 6)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not ⊢
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [h] at hde
        have : d ∈ H.neighborFinset a := (H.mem_neighborFinset a d).mpr (H.symm.symm _ _ hde)
        rw [hNa, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> simp_all
      · intro h; rw [h] at hde
        have : d ∈ H.neighborFinset b := (H.mem_neighborFinset b d).mpr (H.symm.symm _ _ hde)
        rw [hNb, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> simp_all
      · intro h; rw [h] at hde
        have : d ∈ H.neighborFinset c := (H.mem_neighborFinset c d).mpr (H.symm.symm _ _ hde)
        rw [hNc, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> simp_all
    let col : Fin 6 → Fin 3 := fun x =>
      if x ∈ ({a, b, c} : Finset (Fin 6)) then 0
      else if x = d ∨ x = e then 1 else 2
    have hde_ne : d ≠ e := H.ne_of_adj hde
    have hR_erase : ((R.erase d).erase e).card = 1 := by
      have heR : e ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he_not⟩
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hde_ne.symm, heR⟩),
        Finset.card_erase_of_mem hdR, hRcard]
    obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hR_erase
    refine ⟨col, fun u v huv hcol => ?_⟩
    have hne : u ≠ v := G.ne_of_adj huv
    by_cases hu0 : u ∈ ({a, b, c} : Finset (Fin 6))
    · have hv0 : v ∈ ({a, b, c} : Finset (Fin 6)) := by
        by_contra hv0
        by_cases hv1 : v = d ∨ v = e
        · simp only [col, if_pos hu0, if_neg hv0, if_pos hv1] at hcol
          exact absurd hcol (by decide)
        · simp only [col, if_pos hu0, if_neg hv0, if_neg hv1] at hcol
          exact absurd hcol (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu0 hv0
      rcases hu0 with rfl | rfl | rfl <;> rcases hv0 with rfl | rfl | rfl
      · exact hne rfl
      · exact hH_nadj_G _ _ hab huv
      · exact hH_nadj_G _ _ (H.symm.symm _ _ hca) huv
      · exact hH_nadj_G _ _ (H.symm.symm _ _ hab) huv
      · exact hne rfl
      · exact hH_nadj_G _ _ hbc huv
      · exact hH_nadj_G _ _ hca huv
      · exact hH_nadj_G _ _ (H.symm.symm _ _ hbc) huv
      · exact hne rfl
    · by_cases hu1 : u = d ∨ u = e
      · have hv0 : v ∉ ({a, b, c} : Finset (Fin 6)) := by
          intro hv0
          simp only [col, if_neg hu0, if_pos hu1, if_pos hv0] at hcol
          exact absurd hcol (by decide)
        have hv1 : v = d ∨ v = e := by
          by_contra hv1
          simp only [col, if_neg hu0, if_pos hu1, if_neg hv0, if_neg hv1] at hcol
          exact absurd hcol (by decide)
        rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
        · exact hne rfl
        · exact hH_nadj_G _ _ hde huv
        · exact hH_nadj_G _ _ (H.symm.symm _ _ hde) huv
        · exact hne rfl
      · have hv0 : v ∉ ({a, b, c} : Finset (Fin 6)) := by
          intro hv0
          simp only [col, if_neg hu0, if_neg hu1, if_pos hv0] at hcol
          exact absurd hcol (by decide)
        have hv1 : ¬ (v = d ∨ v = e) := by
          intro hv1
          simp only [col, if_neg hu0, if_neg hu1, if_neg hv0, if_pos hv1] at hcol
          exact absurd hcol (by decide)
        have huf : u = f := by
          have : u ∈ (R.erase d).erase e := by
            simp only [Finset.mem_erase, R, Finset.mem_sdiff, Finset.mem_univ, true_and]
            push Not at hu1
            exact ⟨hu1.2, hu1.1, hu0⟩
          rw [hf_eq, Finset.mem_singleton] at this; exact this
        have hvf : v = f := by
          have : v ∈ (R.erase d).erase e := by
            simp only [Finset.mem_erase, R, Finset.mem_sdiff, Finset.mem_univ, true_and]
            push Not at hv1
            exact ⟨hv1.2, hv1.1, hv0⟩
          rw [hf_eq, Finset.mem_singleton] at this; exact this
        exact hne (huf.trans hvf.symm)
  · push Not at htri
    have hnotri : ∀ a b c : Fin 6, H.Adj a b → H.Adj b c → ¬ H.Adj c a :=
      fun a b c h1 h2 h3 => htri a b c h1 h2 h3
    by_cases hdeg1 : ∃ v0 : Fin 6, (H.neighborFinset v0).card = 1
    · obtain ⟨v0, hv0_deg⟩ := hdeg1
      obtain ⟨v1, hN0⟩ := Finset.card_eq_one.mp hv0_deg
      have h01 : H.Adj v0 v1 := (H.mem_neighborFinset v0 v1).mp (by rw [hN0]; simp)
      have hv01 : v0 ≠ v1 := H.ne_of_adj h01
      have hN0_only : ∀ x, H.Adj v0 x → x = v1 := by
        intro x hx
        have : x ∈ H.neighborFinset v0 := (H.mem_neighborFinset v0 x).mpr hx
        rw [hN0, Finset.mem_singleton] at this
        exact this
      have hv0_mem_N1 : v0 ∈ H.neighborFinset v1 := (H.mem_neighborFinset v1 v0).mpr (H.symm.symm _ _ h01)
      by_cases hv1_deg : (H.neighborFinset v1).card = 1
      · have hN1 : H.neighborFinset v1 = {v0} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hv0_mem_N1)
            (by rw [hv1_deg, Finset.card_singleton])).symm
        have hN1_only : ∀ x, H.Adj v1 x → x = v0 := by
          intro x hx
          have : x ∈ H.neighborFinset v1 := (H.mem_neighborFinset v1 x).mpr hx
          rw [hN1, Finset.mem_singleton] at this
          exact this
        let R : Finset (Fin 6) := Finset.univ \ {v0, v1}
        have hRcard : R.card = 4 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair hv01]
        obtain ⟨a, haR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        obtain ⟨b, hbN⟩ := Finset.card_pos.mp (show 0 < (H.neighborFinset a).card by have := (hHdeg a).1; omega)
        have hab : H.Adj a b := (H.mem_neighborFinset a b).mp hbN
        have hab_ne : a ≠ b := H.ne_of_adj hab
        have ha01 : a ≠ v0 ∧ a ≠ v1 := by
          have := (Finset.mem_sdiff.mp haR).2
          simpa [not_or] using this
        have hb01 : b ≠ v0 ∧ b ≠ v1 :=
          ⟨fun h => ha01.2 (hN0_only a (H.symm.symm _ _ (h ▸ hab))),
           fun h => ha01.1 (hN1_only a (H.symm.symm _ _ (h ▸ hab)))⟩
        have hbR : b ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by simp [hb01]⟩
        have hR2 : ((R.erase a).erase b).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab_ne.symm, hbR⟩),
            Finset.card_erase_of_mem haR, hRcard]
        obtain ⟨c, d, hcd_ne, hcd_eq⟩ := Finset.card_eq_two.mp hR2
        have hc_mem : c ∈ (R.erase a).erase b := by rw [hcd_eq]; simp
        have hd_mem : d ∈ (R.erase a).erase b := by rw [hcd_eq]; simp
        have hc_ne_b : c ≠ b := (Finset.mem_erase.mp hc_mem).1
        have hc_ne_a : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
        have hc01 : c ≠ v0 ∧ c ≠ v1 := by
          have := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).2).2
          simpa [not_or] using this
        have hd_ne_b : d ≠ b := (Finset.mem_erase.mp hd_mem).1
        have hd_ne_a : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).1
        have hd01 : d ≠ v0 ∧ d ≠ v1 := by
          have := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).2).2
          simpa [not_or] using this
        have hcover : ∀ x : Fin 6, x = v0 ∨ x = v1 ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
          intro x
          by_cases hx0 : x = v0
          · exact Or.inl hx0
          · by_cases hx1 : x = v1
            · exact Or.inr (Or.inl hx1)
            · by_cases hxa : x = a
              · exact Or.inr (Or.inr (Or.inl hxa))
              · by_cases hxb : x = b
                · exact Or.inr (Or.inr (Or.inr (Or.inl hxb)))
                · have hx : x ∈ (R.erase a).erase b := by
                    simp [R, hx0, hx1, hxa, hxb]
                  rw [hcd_eq, Finset.mem_insert, Finset.mem_singleton] at hx
                  exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
        by_cases hcd : H.Adj c d
        · exact three_colorable_of_matching (hH_nadj_G _ _ h01) (hH_nadj_G _ _ hab)
            (hH_nadj_G _ _ hcd) hcover
            ⟨ha01.1.symm, hb01.1.symm, ha01.2.symm, hb01.2.symm⟩
            ⟨hc01.1.symm, hd01.1.symm, hc01.2.symm, hd01.2.symm⟩
            ⟨hc_ne_a.symm, hd_ne_a.symm, hc_ne_b.symm, hd_ne_b.symm⟩
        · have hc_ab : H.Adj c a ∨ H.Adj c b := by
            obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (show 0 < (H.neighborFinset c).card by have := (hHdeg c).1; omega)
            have hcz : H.Adj c z := (H.mem_neighborFinset c z).mp hz
            rcases hcover z with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd (hN0_only c (H.symm.symm _ _ hcz)) hc01.2
            · exact absurd (hN1_only c (H.symm.symm _ _ hcz)) hc01.1
            · exact Or.inl hcz
            · exact Or.inr hcz
            · exact absurd rfl (H.ne_of_adj hcz)
            · exact absurd hcz hcd
          have hd_ab : H.Adj d a ∨ H.Adj d b := by
            obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (show 0 < (H.neighborFinset d).card by have := (hHdeg d).1; omega)
            have hdz : H.Adj d z := (H.mem_neighborFinset d z).mp hz
            rcases hcover z with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd (hN0_only d (H.symm.symm _ _ hdz)) hd01.2
            · exact absurd (hN1_only d (H.symm.symm _ _ hdz)) hd01.1
            · exact Or.inl hdz
            · exact Or.inr hdz
            · exact absurd (H.symm.symm _ _ hdz) hcd
            · exact absurd rfl (H.ne_of_adj hdz)
          rcases hc_ab with hca | hcb <;> rcases hd_ab with hda | hdb
          · exfalso
            have hsub : ({b, c, d} : Finset (Fin 6)) ⊆ H.neighborFinset a := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx | hx
              · rw [hx]; exact (H.mem_neighborFinset a b).mpr hab
              · rw [hx]; exact (H.mem_neighborFinset a c).mpr (H.symm.symm _ _ hca)
              · rw [hx]; exact (H.mem_neighborFinset a d).mpr (H.symm.symm _ _ hda)
            have h3 : ({b, c, d} : Finset (Fin 6)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hc_ne_b.symm, hd_ne_b.symm]),
                Finset.card_pair hcd_ne]
            have hle := Finset.card_le_card hsub
            have h2 := (hHdeg a).2
            omega
          · exact three_colorable_of_matching (hH_nadj_G _ _ h01) (hH_nadj_G _ _ hca)
              (hH_nadj_G _ _ hdb)
              (fun x => by rcases hcover x with h | h | h | h | h | h <;> simp [h])
              ⟨hc01.1.symm, ha01.1.symm, hc01.2.symm, ha01.2.symm⟩
              ⟨hd01.1.symm, hb01.1.symm, hd01.2.symm, hb01.2.symm⟩
              ⟨hcd_ne, hc_ne_b, hd_ne_a.symm, hab_ne⟩
          · exact three_colorable_of_matching (hH_nadj_G _ _ h01) (hH_nadj_G _ _ hcb)
              (hH_nadj_G _ _ hda)
              (fun x => by rcases hcover x with h | h | h | h | h | h <;> simp [h])
              ⟨hc01.1.symm, hb01.1.symm, hc01.2.symm, hb01.2.symm⟩
              ⟨hd01.1.symm, ha01.1.symm, hd01.2.symm, ha01.2.symm⟩
              ⟨hcd_ne, hc_ne_a, hd_ne_b.symm, hab_ne.symm⟩
          · exfalso
            have hsub : ({a, c, d} : Finset (Fin 6)) ⊆ H.neighborFinset b := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx | hx
              · rw [hx]; exact (H.mem_neighborFinset b a).mpr (H.symm.symm _ _ hab)
              · rw [hx]; exact (H.mem_neighborFinset b c).mpr (H.symm.symm _ _ hcb)
              · rw [hx]; exact (H.mem_neighborFinset b d).mpr (H.symm.symm _ _ hdb)
            have h3 : ({a, c, d} : Finset (Fin 6)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hc_ne_a.symm, hd_ne_a.symm]),
                Finset.card_pair hcd_ne]
            have hle := Finset.card_le_card hsub
            have h2 := (hHdeg b).2
            omega
      · have hv1_card2 : (H.neighborFinset v1).card = 2 := by
          have ⟨hlo, hhi⟩ := hHdeg v1; omega
        have hN1_erase : ((H.neighborFinset v1).erase v0).card = 1 := by
          rw [Finset.card_erase_of_mem hv0_mem_N1, hv1_card2]
        obtain ⟨v2, hv2_eq⟩ := Finset.card_eq_one.mp hN1_erase
        have hv2_mem : v2 ∈ (H.neighborFinset v1).erase v0 := by rw [hv2_eq]; simp
        have hv20 : v2 ≠ v0 := (Finset.mem_erase.mp hv2_mem).1
        have h12 : H.Adj v1 v2 := (H.mem_neighborFinset v1 v2).mp (Finset.mem_erase.mp hv2_mem).2
        have hv21 : v2 ≠ v1 := (H.ne_of_adj h12).symm
        have hN1_only : ∀ x, H.Adj v1 x → x = v0 ∨ x = v2 := by
          intro x hx
          by_cases hx0 : x = v0
          · exact Or.inl hx0
          · have : x ∈ (H.neighborFinset v1).erase v0 :=
              Finset.mem_erase.mpr ⟨hx0, (H.mem_neighborFinset v1 x).mpr hx⟩
            rw [hv2_eq, Finset.mem_singleton] at this
            exact Or.inr this
        let T : Finset (Fin 6) := Finset.univ \ {v0, v1, v2}
        have hTcard : T.card = 3 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          have h3 : ({v0, v1, v2} : Finset (Fin 6)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hv01, hv20.symm]), Finset.card_pair hv21.symm]
          omega
        have hv1_mem_N2 : v1 ∈ H.neighborFinset v2 := (H.mem_neighborFinset v2 v1).mpr (H.symm.symm _ _ h12)
        by_cases hv2_deg : (H.neighborFinset v2).card = 2
        · have hN2_erase : ((H.neighborFinset v2).erase v1).card = 1 := by
            rw [Finset.card_erase_of_mem hv1_mem_N2, hv2_deg]
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hN2_erase
          have ha_mem : a ∈ (H.neighborFinset v2).erase v1 := by rw [ha_eq]; simp
          have ha1 : a ≠ v1 := (Finset.mem_erase.mp ha_mem).1
          have h2a : H.Adj v2 a := (H.mem_neighborFinset v2 a).mp (Finset.mem_erase.mp ha_mem).2
          have ha2 : a ≠ v2 := (H.ne_of_adj h2a).symm
          have ha0 : a ≠ v0 := fun h => hv21 (hN0_only v2 (H.symm.symm _ _ (h ▸ h2a)))
          have haT : a ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simp [ha0, ha1, ha2]⟩
          have hN2_only : ∀ x, H.Adj v2 x → x = v1 ∨ x = a := by
            intro x hx
            by_cases hx1 : x = v1
            · exact Or.inl hx1
            · have : x ∈ (H.neighborFinset v2).erase v1 :=
                Finset.mem_erase.mpr ⟨hx1, (H.mem_neighborFinset v2 x).mpr hx⟩
              rw [ha_eq, Finset.mem_singleton] at this
              exact Or.inr this
          have hT2 : (T.erase a).card = 2 := by
            rw [Finset.card_erase_of_mem haT, hTcard]
          obtain ⟨b, c, hbc_ne, hbc_eq⟩ := Finset.card_eq_two.mp hT2
          have hb_mem : b ∈ T.erase a := by rw [hbc_eq]; simp
          have hc_mem : c ∈ T.erase a := by rw [hbc_eq]; simp
          have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
          have hca : c ≠ a := (Finset.mem_erase.mp hc_mem).1
          have hb012 : b ≠ v0 ∧ b ≠ v1 ∧ b ≠ v2 := by
            have := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb_mem).2).2
            simpa [not_or] using this
          have hc012 : c ≠ v0 ∧ c ≠ v1 ∧ c ≠ v2 := by
            have := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hc_mem).2).2
            simpa [not_or] using this
          have hcover : ∀ x : Fin 6, x = v0 ∨ x = v1 ∨ x = v2 ∨ x = a ∨ x = b ∨ x = c := by
            intro x
            by_cases hx0 : x = v0
            · exact Or.inl hx0
            · by_cases hx1 : x = v1
              · exact Or.inr (Or.inl hx1)
              · by_cases hx2 : x = v2
                · exact Or.inr (Or.inr (Or.inl hx2))
                · by_cases hxa : x = a
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hxa)))
                  · have hx : x ∈ T.erase a := by simp [T, hx0, hx1, hx2, hxa]
                    rw [hbc_eq, Finset.mem_insert, Finset.mem_singleton] at hx
                    exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
          by_cases hbc : H.Adj b c
          · exact three_colorable_of_matching (hH_nadj_G _ _ h01) (hH_nadj_G _ _ h2a)
              (hH_nadj_G _ _ hbc) hcover
              ⟨hv20.symm, ha0.symm, hv21.symm, ha1.symm⟩
              ⟨hb012.1.symm, hc012.1.symm, hb012.2.1.symm, hc012.2.1.symm⟩
              ⟨hb012.2.2.symm, hc012.2.2.symm, hba.symm, hca.symm⟩
          · exfalso
            have hba_adj : H.Adj b a := by
              obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (H.neighborFinset b).card by have := (hHdeg b).1; omega)
              have hbz : H.Adj b z := (H.mem_neighborFinset b z).mp hz
              rcases hcover z with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd (hN0_only b (H.symm.symm _ _ hbz)) hb012.2.1
              · rcases hN1_only b (H.symm.symm _ _ hbz) with h | h
                · exact absurd h hb012.1
                · exact absurd h hb012.2.2
              · rcases hN2_only b (H.symm.symm _ _ hbz) with h | h
                · exact absurd h hb012.2.1
                · exact absurd h hba
              · exact hbz
              · exact absurd rfl (H.ne_of_adj hbz)
              · exact absurd hbz hbc
            have hca_adj : H.Adj c a := by
              obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (H.neighborFinset c).card by have := (hHdeg c).1; omega)
              have hcz : H.Adj c z := (H.mem_neighborFinset c z).mp hz
              rcases hcover z with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd (hN0_only c (H.symm.symm _ _ hcz)) hc012.2.1
              · rcases hN1_only c (H.symm.symm _ _ hcz) with h | h
                · exact absurd h hc012.1
                · exact absurd h hc012.2.2
              · rcases hN2_only c (H.symm.symm _ _ hcz) with h | h
                · exact absurd h hc012.2.1
                · exact absurd h hca
              · exact hcz
              · exact absurd (H.symm.symm _ _ hcz) hbc
              · exact absurd rfl (H.ne_of_adj hcz)
            have hsub : ({v2, b, c} : Finset (Fin 6)) ⊆ H.neighborFinset a := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx | hx
              · rw [hx]; exact (H.mem_neighborFinset a v2).mpr (H.symm.symm _ _ h2a)
              · rw [hx]; exact (H.mem_neighborFinset a b).mpr (H.symm.symm _ _ hba_adj)
              · rw [hx]; exact (H.mem_neighborFinset a c).mpr (H.symm.symm _ _ hca_adj)
            have h3 : ({v2, b, c} : Finset (Fin 6)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hb012.2.2.symm, hc012.2.2.symm]),
                Finset.card_pair hbc_ne]
            have hle := Finset.card_le_card hsub
            have h2 := (hHdeg a).2
            omega
        · have hv2_card1 : (H.neighborFinset v2).card = 1 := by
            have ⟨hlo, hhi⟩ := hHdeg v2; omega
          have hN2 : H.neighborFinset v2 = {v1} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hv1_mem_N2)
              (by rw [hv2_card1, Finset.card_singleton])).symm
          have hN2_only : ∀ x, H.Adj v2 x → x = v1 := by
            intro x hx
            have : x ∈ H.neighborFinset v2 := (H.mem_neighborFinset v2 x).mpr hx
            rw [hN2, Finset.mem_singleton] at this
            exact this
          obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          have hT2 : (T.erase a).card = 2 := by rw [Finset.card_erase_of_mem haT, hTcard]
          obtain ⟨b, c, hbc_ne, hbc_eq⟩ := Finset.card_eq_two.mp hT2
          have hb_mem : b ∈ T.erase a := by rw [hbc_eq]; simp
          have hc_mem : c ∈ T.erase a := by rw [hbc_eq]; simp
          have hba : b ≠ a := (Finset.mem_erase.mp hb_mem).1
          have hca : c ≠ a := (Finset.mem_erase.mp hc_mem).1
          have hpair : ∃ x y : Fin 6, x ∈ T ∧ y ∈ T ∧ x ≠ y ∧ ¬ H.Adj x y := by
            by_cases hab : H.Adj a b
            · by_cases hbc : H.Adj b c
              · exact ⟨c, a, (Finset.mem_erase.mp hc_mem).2, haT, hca, hnotri a b c hab hbc⟩
              · exact ⟨b, c, (Finset.mem_erase.mp hb_mem).2, (Finset.mem_erase.mp hc_mem).2, hbc_ne, hbc⟩
            · exact ⟨a, b, haT, (Finset.mem_erase.mp hb_mem).2, hba.symm, hab⟩
          obtain ⟨x, y, hxT, hyT, hxy_ne, hxy_nadj⟩ := hpair
          have hx012 : x ≠ v0 ∧ x ≠ v1 ∧ x ≠ v2 := by
            have := (Finset.mem_sdiff.mp hxT).2; simpa [not_or] using this
          have hy012 : y ≠ v0 ∧ y ≠ v1 ∧ y ≠ v2 := by
            have := (Finset.mem_sdiff.mp hyT).2; simpa [not_or] using this
          exfalso
          exact hno_indep4 v0 v2 x y hv20.symm hx012.1.symm hy012.1.symm
            hx012.2.2.symm hy012.2.2.symm hxy_ne
            (fun h => hv21 (hN0_only v2 h))
            (fun h => hx012.2.1 (hN0_only x h))
            (fun h => hy012.2.1 (hN0_only y h))
            (fun h => hx012.2.1 (hN2_only x h))
            (fun h => hy012.2.1 (hN2_only y h))
            hxy_nadj
    · push Not at hdeg1
      have hdeg2 : ∀ v : Fin 6, (H.neighborFinset v).card = 2 := by
        intro v
        have ⟨hlo, hhi⟩ := hHdeg v
        have hne1 := hdeg1 v
        omega
      obtain ⟨v1, v2, hv12, hN0⟩ := Finset.card_eq_two.mp (hdeg2 0)
      have h01 : H.Adj 0 v1 := (H.mem_neighborFinset 0 v1).mp (by rw [hN0]; simp)
      have h02 : H.Adj 0 v2 := (H.mem_neighborFinset 0 v2).mp (by rw [hN0]; simp)
      have hv10 : v1 ≠ 0 := (H.ne_of_adj h01).symm
      have hv20 : v2 ≠ 0 := (H.ne_of_adj h02).symm
      have h12_nadj : ¬ H.Adj v1 v2 := fun h => hnotri 0 v1 v2 h01 h (H.symm.symm _ _ h02)
      have h0_mem_N1 : (0 : Fin 6) ∈ H.neighborFinset v1 :=
        (H.mem_neighborFinset v1 0).mpr (H.symm.symm _ _ h01)
      have hN1_erase : ((H.neighborFinset v1).erase 0).card = 1 := by
        rw [Finset.card_erase_of_mem h0_mem_N1, hdeg2 v1]
      obtain ⟨v3, hv3_eq⟩ := Finset.card_eq_one.mp hN1_erase
      have hv3_mem : v3 ∈ (H.neighborFinset v1).erase 0 := by rw [hv3_eq]; simp
      have hv30 : v3 ≠ 0 := (Finset.mem_erase.mp hv3_mem).1
      have h13 : H.Adj v1 v3 := (H.mem_neighborFinset v1 v3).mp (Finset.mem_erase.mp hv3_mem).2
      have hv31 : v3 ≠ v1 := (H.ne_of_adj h13).symm
      have hv32 : v3 ≠ v2 := fun h => h12_nadj (h ▸ h13)
      have hN0_only : ∀ x, H.Adj 0 x → x = v1 ∨ x = v2 := by
        intro x hx
        have : x ∈ H.neighborFinset 0 := (H.mem_neighborFinset 0 x).mpr hx
        rw [hN0, Finset.mem_insert, Finset.mem_singleton] at this
        exact this
      have hN1_only : ∀ x, H.Adj v1 x → x = 0 ∨ x = v3 := by
        intro x hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · have : x ∈ (H.neighborFinset v1).erase 0 :=
            Finset.mem_erase.mpr ⟨hx0, (H.mem_neighborFinset v1 x).mpr hx⟩
          rw [hv3_eq, Finset.mem_singleton] at this
          exact Or.inr this
      let R : Finset (Fin 6) := Finset.univ \ {0, v1, v2, v3}
      have hRcard : R.card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have h4 : ({(0 : Fin 6), v1, v2, v3} : Finset (Fin 6)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hv10.symm, hv20.symm, hv30.symm]),
            Finset.card_insert_of_notMem (by simp [hv12, hv31.symm]),
            Finset.card_pair hv32.symm]
        omega
      obtain ⟨u, w, huw_ne, hR_eq⟩ := Finset.card_eq_two.mp hRcard
      have hu_not : u ∉ ({(0 : Fin 6), v1, v2, v3} : Finset (Fin 6)) :=
        (Finset.mem_sdiff.mp (by rw [hR_eq]; simp : u ∈ R)).2
      have hw_not : w ∉ ({(0 : Fin 6), v1, v2, v3} : Finset (Fin 6)) :=
        (Finset.mem_sdiff.mp (by rw [hR_eq]; simp : w ∈ R)).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not hw_not
      have hcover : ∀ x : Fin 6, x = 0 ∨ x = v2 ∨ x = v1 ∨ x = v3 ∨ x = u ∨ x = w := by
        intro x
        by_cases hx : x ∈ ({(0 : Fin 6), v1, v2, v3} : Finset (Fin 6))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h | h | h <;> simp [h]
        · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hxR
          rcases hxR with h | h <;> simp [h]
      by_cases huw : H.Adj u w
      · exact three_colorable_of_matching (hH_nadj_G _ _ h02) (hH_nadj_G _ _ h13)
          (hH_nadj_G _ _ huw) hcover
          ⟨hv10.symm, hv30.symm, hv12.symm, hv32.symm⟩
          ⟨Ne.symm hu_not.1, Ne.symm hw_not.1, Ne.symm hu_not.2.2.1, Ne.symm hw_not.2.2.1⟩
          ⟨Ne.symm hu_not.2.1, Ne.symm hw_not.2.1, Ne.symm hu_not.2.2.2, Ne.symm hw_not.2.2.2⟩
      · exfalso
        have hNu_sub : H.neighborFinset u ⊆ {v2, v3} := by
          intro z hz
          have huz : H.Adj u z := (H.mem_neighborFinset u z).mp hz
          rcases hcover z with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hN0_only u (H.symm.symm _ _ huz) with h | h
            · exact absurd h hu_not.2.1
            · exact absurd h hu_not.2.2.1
          · simp
          · rcases hN1_only u (H.symm.symm _ _ huz) with h | h
            · exact absurd h hu_not.1
            · exact absurd h hu_not.2.2.2
          · simp
          · exact absurd rfl (H.ne_of_adj huz)
          · exact absurd huz huw
        have hNu_eq : H.neighborFinset u = {v2, v3} :=
          Finset.eq_of_subset_of_card_le hNu_sub (by rw [hdeg2 u, Finset.card_pair hv32.symm])
        have hNw_sub : H.neighborFinset w ⊆ {v2, v3} := by
          intro z hz
          have hwz : H.Adj w z := (H.mem_neighborFinset w z).mp hz
          rcases hcover z with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hN0_only w (H.symm.symm _ _ hwz) with h | h
            · exact absurd h hw_not.2.1
            · exact absurd h hw_not.2.2.1
          · simp
          · rcases hN1_only w (H.symm.symm _ _ hwz) with h | h
            · exact absurd h hw_not.1
            · exact absurd h hw_not.2.2.2
          · simp
          · exact absurd (H.symm.symm _ _ hwz) huw
          · exact absurd rfl (H.ne_of_adj hwz)
        have hNw_eq : H.neighborFinset w = {v2, v3} :=
          Finset.eq_of_subset_of_card_le hNw_sub (by rw [hdeg2 w, Finset.card_pair hv32.symm])
        have hsub : ({(0 : Fin 6), u, w} : Finset (Fin 6)) ⊆ H.neighborFinset v2 := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz
          · rw [hz]; exact (H.mem_neighborFinset v2 0).mpr (H.symm.symm _ _ h02)
          · rw [hz]; exact (H.mem_neighborFinset v2 u).mpr
              (H.symm.symm _ _ ((H.mem_neighborFinset u v2).mp (by rw [hNu_eq]; simp)))
          · rw [hz]; exact (H.mem_neighborFinset v2 w).mpr
              (H.symm.symm _ _ ((H.mem_neighborFinset w v2).mp (by rw [hNw_eq]; simp)))
        have h3 : ({(0 : Fin 6), u, w} : Finset (Fin 6)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm hu_not.1, Ne.symm hw_not.1]),
            Finset.card_pair huw_ne]
        have hle := Finset.card_le_card hsub
        have h2 := hdeg2 v2
        omega

open Classical in
private lemma three_colorable_fin6_aux :
    ∀ m : ℕ, ∀ G : SimpleGraph (Fin 6),
      (∀ f : Fin 4 → Fin 6, ¬ ∀ i j : Fin 4, i ≠ j → G.Adj (f i) (f j)) →
      (∀ (o : Fin 6) (f : Fin 5 → Fin 6), ¬ ((∀ i, G.Adj o (f i)) ∧ ∀ i, G.Adj (f i) (f (i + 1)))) →
      Set.ncard {p : Fin 6 × Fin 6 | G.Adj p.1 p.2} ≤ m →
      ∃ c : Fin 6 → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v := by
  intro m
  induction m with
  | zero =>
    intro G _ _ hm
    refine ⟨fun _ => 0, fun u v huv => ?_⟩
    have hpos : 0 < Set.ncard {p : Fin 6 × Fin 6 | G.Adj p.1 p.2} :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨(u, v), huv⟩
    omega
  | succ m ih =>
    intro G hK4 hW5 hm
    by_cases hlow : ∃ v : Fin 6, 0 < G.degree v ∧ G.degree v ≤ 2
    · obtain ⟨v, hvpos, hvle⟩ := hlow
      let G' : SimpleGraph (Fin 6) :=
        { Adj := fun x y => G.Adj x y ∧ x ≠ v ∧ y ≠ v
          symm := ⟨fun _ _ ⟨h, hx, hy⟩ => ⟨G.symm.symm _ _ h, hy, hx⟩⟩
          loopless := ⟨fun x ⟨h, _, _⟩ => G.loopless.irrefl x h⟩ }
      have hleG : ∀ x y, G'.Adj x y → G.Adj x y := fun _ _ h => h.1
      have hK4' : ∀ f : Fin 4 → Fin 6, ¬ ∀ i j : Fin 4, i ≠ j → G'.Adj (f i) (f j) :=
        fun f hf => hK4 f fun i j hij => hleG _ _ (hf i j hij)
      have hW5' : ∀ (o : Fin 6) (f : Fin 5 → Fin 6),
          ¬ ((∀ i, G'.Adj o (f i)) ∧ ∀ i, G'.Adj (f i) (f (i + 1))) :=
        fun o f ⟨h1, h2⟩ => hW5 o f ⟨fun i => hleG _ _ (h1 i), fun i => hleG _ _ (h2 i)⟩
      have hlt : Set.ncard {p : Fin 6 × Fin 6 | G'.Adj p.1 p.2} <
          Set.ncard {p : Fin 6 × Fin 6 | G.Adj p.1 p.2} := by
        apply Set.ncard_lt_ncard _ (Set.toFinite _)
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨fun p hp => hp.1, fun heq => ?_⟩
        obtain ⟨w, hw⟩ := Finset.card_pos.mp
          (show 0 < (G.neighborFinset v).card by rw [G.card_neighborFinset_eq_degree]; exact hvpos)
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        have hmem : (v, w) ∈ {p : Fin 6 × Fin 6 | G'.Adj p.1 p.2} := by
          rw [heq]; exact hvw
        exact hmem.2.1 rfl
      obtain ⟨c', hc'⟩ := ih G' hK4' hW5' (by omega)
      have hused_lt : ((G.neighborFinset v).image c').card < (Finset.univ : Finset (Fin 3)).card := by
        calc ((G.neighborFinset v).image c').card
            ≤ (G.neighborFinset v).card := Finset.card_image_le
          _ = G.degree v := G.card_neighborFinset_eq_degree v
          _ ≤ 2 := hvle
          _ < 3 := by norm_num
          _ = (Finset.univ : Finset (Fin 3)).card := by decide
      have hdiff_ne : (Finset.univ \ (G.neighborFinset v).image c').Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        have := Finset.card_le_card hsub
        omega
      obtain ⟨a, ha⟩ := hdiff_ne
      have ha_not : a ∉ (G.neighborFinset v).image c' := (Finset.mem_sdiff.mp ha).2
      refine ⟨Function.update c' v a, fun x y hxy => ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := (G.ne_of_adj hxy).symm
        simp only [Function.update_self, Function.update_of_ne hyv]
        intro heq
        apply ha_not
        exact Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy, heq.symm⟩
      · by_cases hyv : y = v
        · subst hyv
          simp only [Function.update_self, Function.update_of_ne hxv]
          intro heq
          apply ha_not
          exact Finset.mem_image.mpr ⟨x, (G.mem_neighborFinset y x).mpr (G.symm.symm _ _ hxy), heq⟩
        · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc' x y ⟨hxy, hxv, hyv⟩
    · push Not at hlow
      have hdeg03 : ∀ v : Fin 6, G.degree v = 0 ∨ 3 ≤ G.degree v := by
        intro v
        by_cases h0 : G.degree v = 0
        · exact Or.inl h0
        · exact Or.inr (by have := hlow v (by omega); omega)
      let A : Finset (Fin 6) := Finset.univ.filter (fun v => 0 < G.degree v)
      have hNsub : ∀ v ∈ A, G.neighborFinset v ⊆ A := by
        intro v _ w hw
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset w v).mpr (G.symm.symm _ _ hvw)⟩
      have hdeg_le_A : ∀ v ∈ A, G.degree v + 1 ≤ A.card := by
        intro v hv
        have hsub : insert v (G.neighborFinset v) ⊆ A :=
          Finset.insert_subset_iff.mpr ⟨hv, hNsub v hv⟩
        have hnot : v ∉ G.neighborFinset v := by simp
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree] at hcard
        exact hcard
      have hA_le : A.card ≤ 6 := by simpa using Finset.card_le_univ A
      by_cases hA0 : A.card = 0
      · refine ⟨fun _ => 0, fun u v huv => ?_⟩
        have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩⟩
        have : 0 < A.card := Finset.card_pos.mpr ⟨u, huA⟩
        omega
      · by_cases hA3 : A.card ≤ 3
        · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          have hpos : 0 < G.degree v := (Finset.mem_filter.mp hv).2
          have h3 : 3 ≤ G.degree v := by rcases hdeg03 v with h | h <;> omega
          have hle := hdeg_le_A v hv
          omega
        · by_cases hA4 : A.card = 4
          · exfalso
            let e : Fin 4 ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA4])).symm
            apply hK4 (fun i => (e i).val)
            intro i j hij
            have hiA : (e i).val ∈ A := (e i).property
            have hpos : 0 < G.degree (e i).val := (Finset.mem_filter.mp hiA).2
            have h3 : 3 ≤ G.degree (e i).val := by rcases hdeg03 (e i).val with h | h <;> omega
            have hsub : G.neighborFinset (e i).val ⊆ A.erase (e i).val := by
              intro w hw
              exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ w).mp hw)).symm,
                hNsub _ hiA hw⟩
            have heq : G.neighborFinset (e i).val = A.erase (e i).val :=
              Finset.eq_of_subset_of_card_le hsub (by
                rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hiA, hA4]
                omega)
            have hjmem : (e j).val ∈ A.erase (e i).val :=
              Finset.mem_erase.mpr ⟨fun h => hij (e.injective (Subtype.ext h)).symm, (e j).property⟩
            rw [← heq] at hjmem
            exact (G.mem_neighborFinset _ _).mp hjmem
          · by_cases hA5 : A.card = 5
            · have hex4 : ∃ v ∈ A, G.degree v = 4 := by
                by_contra hno4
                push Not at hno4
                have hall3 : ∀ v ∈ A, G.degree v = 3 := by
                  intro v hv
                  have hpos : 0 < G.degree v := (Finset.mem_filter.mp hv).2
                  have h3 : 3 ≤ G.degree v := by rcases hdeg03 v with h | h <;> omega
                  have hle := hdeg_le_A v hv
                  have hne4 := hno4 v hv
                  omega
                have hsumA : ∑ v ∈ A, G.degree v = 15 := by
                  rw [Finset.sum_congr rfl hall3, Finset.sum_const, hA5]
                  norm_num
                have hsum_all : ∑ v : Fin 6, G.degree v = ∑ v ∈ A, G.degree v := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ A) fun v _ hvA => ?_
                  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                    Nat.le_zero] at hvA
                  exact hvA
                have heven := G.sum_degrees_eq_twice_card_edges
                omega
              obtain ⟨v, hvA, hv4⟩ := hex4
              have hNv_eq : G.neighborFinset v = A.erase v := by
                refine Finset.eq_of_subset_of_card_le ?_ ?_
                · intro w hw
                  exact Finset.mem_erase.mpr
                    ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, hNsub v hvA hw⟩
                · rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hvA, hA5, hv4]
              let B : Finset (Fin 6) := A.erase v
              have hBcard : B.card = 4 := by rw [Finset.card_erase_of_mem hvA, hA5]
              let e : Fin 4 ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
              let H : SimpleGraph (Fin 4) := G.comap (fun i => (e i).val)
              have hK3H : ∀ a b c : Fin 4, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) := by
                intro a b c ⟨hab, hbc, hca⟩
                have hva : G.Adj v (e a).val := (G.mem_neighborFinset v _).mp (hNv_eq ▸ (e a).property)
                have hvb : G.Adj v (e b).val := (G.mem_neighborFinset v _).mp (hNv_eq ▸ (e b).property)
                have hvc : G.Adj v (e c).val := (G.mem_neighborFinset v _).mp (hNv_eq ▸ (e c).property)
                apply hK4 ![v, (e a).val, (e b).val, (e c).val]
                intro i j hij
                fin_cases i <;> fin_cases j
                · exact absurd rfl hij
                · exact hva
                · exact hvb
                · exact hvc
                · exact G.symm.symm _ _ hva
                · exact absurd rfl hij
                · exact hab
                · exact G.symm.symm _ _ hca
                · exact G.symm.symm _ _ hvb
                · exact G.symm.symm _ _ hab
                · exact absurd rfl hij
                · exact hbc
                · exact G.symm.symm _ _ hvc
                · exact hca
                · exact G.symm.symm _ _ hbc
                · exact absurd rfl hij
              obtain ⟨cB, hcB⟩ := two_colorable_fin4_of_no_K3 H hK3H
              let c : Fin 6 → Fin 3 := fun x =>
                if hx : x ∈ B then ⟨(cB (e.symm ⟨x, hx⟩)).val, by omega⟩ else 2
              refine ⟨c, fun x y hxy => ?_⟩
              have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩⟩
              have hyA : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset y x).mpr (G.symm.symm _ _ hxy)⟩⟩
              by_cases hxv : x = v
              · subst hxv
                have hyB : y ∈ B := Finset.mem_erase.mpr ⟨(G.ne_of_adj hxy).symm, hyA⟩
                have hxB : x ∉ B := Finset.notMem_erase x A
                simp only [c, dif_neg hxB, dif_pos hyB]
                intro heq
                have hval := congrArg Fin.val heq
                have hlt := (cB (e.symm ⟨y, hyB⟩)).isLt
                simp at hval
                omega
              · by_cases hyv : y = v
                · subst hyv
                  have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxv, hxA⟩
                  have hyB : y ∉ B := Finset.notMem_erase y A
                  simp only [c, dif_pos hxB, dif_neg hyB]
                  intro heq
                  have hval := congrArg Fin.val heq
                  have hlt := (cB (e.symm ⟨x, hxB⟩)).isLt
                  simp at hval
                  omega
                · have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxv, hxA⟩
                  have hyB : y ∈ B := Finset.mem_erase.mpr ⟨hyv, hyA⟩
                  simp only [c, dif_pos hxB, dif_pos hyB]
                  intro heq
                  have hval := congrArg Fin.val heq
                  simp at hval
                  apply hcB (e.symm ⟨x, hxB⟩) (e.symm ⟨y, hyB⟩)
                  · show G.Adj (e (e.symm ⟨x, hxB⟩)).val (e (e.symm ⟨y, hyB⟩)).val
                    simpa using hxy
                  · exact Fin.ext hval
            · have hA6 : A.card = 6 := by omega
              have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA6)
              have hdeg3 : ∀ v : Fin 6, 3 ≤ G.degree v := by
                intro v
                have hvA : v ∈ A := by rw [hAuniv]; exact Finset.mem_univ v
                have hpos : 0 < G.degree v := (Finset.mem_filter.mp hvA).2
                rcases hdeg03 v with h | h <;> omega
              by_cases hdeg5 : ∃ v : Fin 6, G.degree v = 5
              · obtain ⟨v, hv5⟩ := hdeg5
                have hNv : G.neighborFinset v = Finset.univ.erase v := by
                  refine Finset.eq_of_subset_of_card_le ?_ ?_
                  · intro w hw
                    exact Finset.mem_erase.mpr
                      ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm, Finset.mem_univ w⟩
                  · rw [SimpleGraph.card_neighborFinset_eq_degree, hv5,
                      Finset.card_erase_of_mem (Finset.mem_univ v)]
                    decide
                let B : Finset (Fin 6) := Finset.univ.erase v
                have hBcard : B.card = 5 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ v)]; decide
                let e : Fin 5 ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
                let H : SimpleGraph (Fin 5) := G.comap (fun i => (e i).val)
                have hK3H : ∀ a b c : Fin 5, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) := by
                  intro a b c ⟨hab, hbc, hca⟩
                  have hva : G.Adj v (e a).val := (G.mem_neighborFinset v _).mp (hNv ▸ (e a).property)
                  have hvb : G.Adj v (e b).val := (G.mem_neighborFinset v _).mp (hNv ▸ (e b).property)
                  have hvc : G.Adj v (e c).val := (G.mem_neighborFinset v _).mp (hNv ▸ (e c).property)
                  apply hK4 ![v, (e a).val, (e b).val, (e c).val]
                  intro i j hij
                  fin_cases i <;> fin_cases j
                  · exact absurd rfl hij
                  · exact hva
                  · exact hvb
                  · exact hvc
                  · exact G.symm.symm _ _ hva
                  · exact absurd rfl hij
                  · exact hab
                  · exact G.symm.symm _ _ hca
                  · exact G.symm.symm _ _ hvb
                  · exact G.symm.symm _ _ hab
                  · exact absurd rfl hij
                  · exact hbc
                  · exact G.symm.symm _ _ hvc
                  · exact hca
                  · exact G.symm.symm _ _ hbc
                  · exact absurd rfl hij
                have hC5H : ∀ f : Fin 5 → Fin 5, ¬ ∀ i : Fin 5, H.Adj (f i) (f (i + 1)) := by
                  intro f hf
                  exact hW5 v (fun i => (e (f i)).val)
                    ⟨fun i => (G.mem_neighborFinset v _).mp (hNv ▸ (e (f i)).property), hf⟩
                obtain ⟨cB, hcB⟩ := two_colorable_fin5_of_no_K3_no_C5 H hK3H hC5H
                let c : Fin 6 → Fin 3 := fun x =>
                  if hx : x ∈ B then ⟨(cB (e.symm ⟨x, hx⟩)).val, by omega⟩ else 2
                refine ⟨c, fun x y hxy => ?_⟩
                by_cases hxv : x = v
                · subst hxv
                  have hyB : y ∈ B := Finset.mem_erase.mpr ⟨(G.ne_of_adj hxy).symm, Finset.mem_univ y⟩
                  have hxB : x ∉ B := Finset.notMem_erase x Finset.univ
                  simp only [c, dif_neg hxB, dif_pos hyB]
                  intro heq
                  have hval := congrArg Fin.val heq
                  have hlt := (cB (e.symm ⟨y, hyB⟩)).isLt
                  simp at hval
                  omega
                · by_cases hyv : y = v
                  · subst hyv
                    have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
                    have hyB : y ∉ B := Finset.notMem_erase y Finset.univ
                    simp only [c, dif_pos hxB, dif_neg hyB]
                    intro heq
                    have hval := congrArg Fin.val heq
                    have hlt := (cB (e.symm ⟨x, hxB⟩)).isLt
                    simp at hval
                    omega
                  · have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
                    have hyB : y ∈ B := Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩
                    simp only [c, dif_pos hxB, dif_pos hyB]
                    intro heq
                    have hval := congrArg Fin.val heq
                    simp at hval
                    apply hcB (e.symm ⟨x, hxB⟩) (e.symm ⟨y, hyB⟩)
                    · show G.Adj (e (e.symm ⟨x, hxB⟩)).val (e (e.symm ⟨y, hyB⟩)).val
                      simpa using hxy
                    · exact Fin.ext hval
              · push Not at hdeg5
                refine three_colorable_fin6_of_deg_three_four G (fun v => ?_) hK4
                have hle5 : G.degree v ≤ 5 := by
                  have hlt := G.degree_lt_card_verts v
                  simp at hlt
                  omega
                have hne5 := hdeg5 v
                exact ⟨hdeg3 v, by omega⟩

open Classical in
/-- Every planar unit-distance graph on at most 6 vertices is 3-colorable. -/
theorem three_colorable_of_card_le_six (S : Finset P) (hcard : S.card ≤ 6) :
    ∃ c : P → Fin 3, ∀ x ∈ S, ∀ y ∈ S, dist x y = 1 → c x ≠ c y := by
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun i j =>
        ∃ (hi : i.val < S.card) (hj : j.val < S.card),
          dist (e.symm ⟨i.val, hi⟩).val (e.symm ⟨j.val, hj⟩).val = 1
      symm := ⟨fun _ _ ⟨hi, hj, h⟩ => ⟨hj, hi, by rw [dist_comm]; exact h⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => by rw [dist_self] at h; norm_num at h⟩ }
  have hK4 : ∀ f : Fin 4 → Fin 6, ¬ ∀ i j : Fin 4, i ≠ j → G.Adj (f i) (f j) := by
    intro f hf
    have hlt : ∀ i : Fin 4, (f i).val < S.card := by
      intro i
      obtain ⟨hi, _, _⟩ := hf i (i + 1) (by fin_cases i <;> decide)
      exact hi
    apply no_K4 (fun i => (e.symm ⟨(f i).val, hlt i⟩).val)
    intro i j hij
    obtain ⟨_, _, hdist⟩ := hf i j hij
    exact hdist
  have hW5 : ∀ (o : Fin 6) (f : Fin 5 → Fin 6),
      ¬ ((∀ i, G.Adj o (f i)) ∧ ∀ i, G.Adj (f i) (f (i + 1))) := by
    intro o f ⟨ho, hp⟩
    have ho_lt : o.val < S.card := (ho 0).1
    have hf_lt : ∀ i : Fin 5, (f i).val < S.card := fun i => (ho i).2.1
    apply no_W5 (e.symm ⟨o.val, ho_lt⟩).val (fun i => (e.symm ⟨(f i).val, hf_lt i⟩).val)
    · intro i
      obtain ⟨_, _, hdist⟩ := ho i
      exact hdist
    · intro i
      obtain ⟨_, _, hdist⟩ := hp i
      exact hdist
  obtain ⟨cG, hcG⟩ := three_colorable_fin6_aux
    (Set.ncard {p : Fin 6 × Fin 6 | G.Adj p.1 p.2}) G hK4 hW5 le_rfl
  let c : P → Fin 3 := fun x =>
    if hx : x ∈ S then cG ⟨(e ⟨x, hx⟩).val, (e ⟨x, hx⟩).isLt.trans_le hcard⟩ else 0
  refine ⟨c, fun x hx y hy hdist => ?_⟩
  simp only [c, dif_pos hx, dif_pos hy]
  apply hcG
  refine ⟨(e ⟨x, hx⟩).isLt, (e ⟨y, hy⟩).isLt, ?_⟩
  have hx' : (e.symm ⟨(e ⟨x, hx⟩).val, (e ⟨x, hx⟩).isLt⟩).val = x := by simp
  have hy' : (e.symm ⟨(e ⟨y, hy⟩).val, (e ⟨y, hy⟩).isLt⟩).val = y := by simp
  rw [hx', hy']
  exact hdist

/-- Every planar unit-distance graph on at most 6 vertices has `fracChrom S ≤ 3`. -/
theorem fracChrom_le_three_of_card_le_six (S : Finset P) (hcard : S.card ≤ 6) :
    fracChrom S ≤ 3 := by
  obtain ⟨c, hc⟩ := three_colorable_of_card_le_six S hcard
  have h := fracChrom_le_of_coloring S 3 c hc
  simpa using h

def H1 : Prop :=
  ∃ S : Finset OMA.S_arxiv_2311_10069.P, (7 : ℝ) / 2 ≤ OMA.S_arxiv_2311_10069.fracChrom S

def H2 : Prop :=
  ∀ b : ℝ, (7 : ℝ) / 2 ≤ b → b < 4 →
    ∃ S : Finset OMA.S_arxiv_2311_10069.P, b < OMA.S_arxiv_2311_10069.fracChrom S

def H3 : Prop :=
  ∀ S : Finset OMA.S_arxiv_2311_10069.P, 7 ≤ S.card → OMA.S_arxiv_2311_10069.fracChrom S < 4

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2311_10069.main := by
  intro h1 h2 h3
  have hlt : ∀ S : Finset P, fracChrom S < 4 := by
    intro S
    by_cases hcard : S.card ≤ 6
    · exact lt_of_le_of_lt (fracChrom_le_three_of_card_le_six S hcard) (by norm_num)
    · exact h3 S (by omega)
  refine ⟨⟨?_, ?_⟩, hlt⟩
  · rintro _ ⟨S, rfl⟩
    exact (hlt S).le
  · intro b hb
    by_contra hlt4
    push Not at hlt4
    by_cases h72 : b < (7 : ℝ) / 2
    · obtain ⟨S, hS⟩ := h1
      have hSb : fracChrom S ≤ b := hb ⟨S, rfl⟩
      linarith
    · push Not at h72
      obtain ⟨S, hS⟩ := h2 b h72 hlt4
      have hSb : fracChrom S ≤ b := hb ⟨S, rfl⟩
      linarith

end OMA.R_arxiv_2311_10069_R1
