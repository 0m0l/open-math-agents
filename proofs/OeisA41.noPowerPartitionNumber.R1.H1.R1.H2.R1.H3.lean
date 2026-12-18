import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1_H1_R1_H2_R1

/-!
Proof of `OeisA41.noPowerPartitionNumber.R1.H1.R1.H2.R1.H3`:
for every `5000 < k ≤ 100000`, `Nat.partitionNumber k` is not a square `b ^ 2` (`b > 1`).

Strategy:
1. By Mathlib's `Pentagonal.PowerSeries` and `Nat.Partition.GenFun`, the formal product
   `pentagonalSeries ℤ * PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) = 1`.
2. Packing coefficients in radix `B = 2 ^ 1200` (`> 520 * 2 ^ 1160 + 1`), we construct the
   truncated pentagonal series `E = buildETree limit` via a balanced binary tree, compute
   its inverse `P = invertModBCap limit steps E` modulo `B ^ (limit + 1)` via Newton
   iteration, and certify `(E * P) % B ^ (limit + 1) = 1` in the kernel (`decide +kernel`).
3. Checking every digit `< 2 ^ 1160` prevents carries and forces every digit `0..100000`
   of `P` to equal `Nat.partitionNumber k`.
4. Checking `5000 < k ≤ 100000` across four slices modulo the 15 residue moduli
   (`105, 143, 323, 23, 29, 31, 37, 41` dividing `M1`, and `43, 47, 53, 59, 61, 67, 71`
   dividing `M2`) exhibits a quadratic nonresidue witness for every `5000 < k ≤ 100000`.
-/

namespace OeisA41H3Solve

open PowerSeries Nat.Partition Filter
open scoped PowerSeries.WithPiTopology Topology

private def BITS : Nat := 1200
private def EXP_BOUND : Nat := 1160
private def B : Nat := 1 <<< BITS
private def BOUND : Nat := 1 <<< EXP_BOUND

private lemma B_eq : B = 2 ^ BITS := by
  rw [B, Nat.shiftLeft_eq, one_mul]

private lemma BOUND_eq : BOUND = 2 ^ EXP_BOUND := by
  rw [BOUND, Nat.shiftLeft_eq, one_mul]

private lemma B_pos : 0 < B := by rw [B_eq]; positivity
private lemma B_pos_Z : (0 : ℤ) < (B : ℤ) := by exact_mod_cast B_pos
private lemma B_ne_zero_Z : (B : ℤ) ≠ 0 := B_pos_Z.ne'

private lemma bound_mul_lt_B : 520 * (BOUND : ℤ) + 1 < (B : ℤ) := by
  rw [BOUND_eq, B_eq]
  have h1 : (520 : ℤ) < (2 : ℤ) ^ 10 := by norm_num
  have h2 : ((2 : ℤ) ^ 10) * ((2 : ℤ) ^ EXP_BOUND) + 1 ≤ (2 : ℤ) ^ BITS := by
    rw [← pow_add]
    have hpow : (2 : ℤ) ^ (10 + EXP_BOUND) < (2 : ℤ) ^ BITS := by
      gcongr
      · norm_num
      · decide
    omega
  have hp : (0 : ℤ) < (2 : ℤ) ^ EXP_BOUND := by positivity
  push_cast
  nlinarith

private def digit (k P : Nat) : Nat := (P / (B ^ k)) % B

private def buildERec (limit : Nat) (lo hi : Nat) : Nat × Nat × Nat :=
  if _h1 : hi ≤ lo then (0, 0, 0)
  else if _h2 : hi ≤ lo + 1 then
    let g1 := lo * (3 * lo - 1) / 2
    if g1 > limit then (0, 0, 0)
    else
      let g2 := lo * (3 * lo + 1) / 2
      let v := 1 + (if g2 ≤ limit then 1 <<< (lo * BITS) else 0)
      if lo % 2 == 1 then (g1, 0, v) else (g1, v, 0)
  else
    let mid := (lo + hi) / 2
    let (bL, pL, nL) := buildERec limit lo mid
    let (bR, pR, nR) := buildERec limit mid hi
    if pR == 0 && nR == 0 then (bL, pL, nL)
    else if pL == 0 && nL == 0 then (bR, pR, nR)
    else
      let sh := (bR - bL) * BITS
      (bL, pL + (pR <<< sh), nL + (nR <<< sh))
  termination_by hi - lo
  decreasing_by all_goals omega

private def buildETree (limit : Nat) : Nat :=
  let (b, ep0, en0) := buildERec limit 1 260
  let ep := 1 + (ep0 <<< (b * BITS))
  let en := en0 <<< (b * BITS)
  let modLim := 1 <<< ((limit + 1) * BITS)
  (ep + modLim - (en % modLim)) % modLim

private lemma coeff_genFun_one (n : ℕ) :
    (genFun (fun _ _ => (1 : ℤ))).coeff n = (Nat.partitionNumber n : ℤ) := by
  rw [coeff_genFun, Nat.partitionNumber]
  simp [Finset.sum_const]

private lemma mul_genFun_term (i : ℕ) :
    let : TopologicalSpace ℤ := ⊥
    ((1 - (X : ℤ⟦X⟧) ^ (i + 1)) *
      (1 + ∑' j : ℕ, (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))) = 1 := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hsum : Summable (fun j : ℕ => (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) :=
    summable_genFun_term (fun _ _ => (1 : ℤ)) i
  set S : ℤ⟦X⟧ := ∑' j : ℕ, (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))
  have hcoeff : ∀ n : ℕ, (1 + S).coeff n = if (i + 1) ∣ n then (1 : ℤ) else 0 := by
    intro n
    rw [map_add, hsum.map_tsum _ (WithPiTopology.continuous_coeff _ _)]
    by_cases hn : n = 0
    · subst hn
      simp [coeff_one, coeff_X_pow]
    · have htsum : (∑' j : ℕ, ((1 : ℤ) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))).coeff n) =
          if (i + 1) ∣ n then (1 : ℤ) else 0 := by
        simp only [one_smul, coeff_X_pow]
        split_ifs with hd
        · obtain ⟨q, hq⟩ := hd
          have hqpos : 1 ≤ q := by
            rcases q with _ | q
            · simp at hq; contradiction
            · exact Nat.succ_le_succ (Nat.zero_le _)
          rw [tsum_eq_single (q - 1)]
          · rw [if_pos]
            rw [Nat.sub_add_cancel hqpos, ← hq]
          · intro b hb
            rw [if_neg]
            intro h
            apply hb
            have : (i + 1) * (b + 1) = (i + 1) * q := h.symm.trans hq
            have : b + 1 = q := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) this
            omega
        · convert tsum_zero with j
          rw [if_neg]
          intro h
          exact hd ⟨j + 1, h⟩
      rw [coeff_one, if_neg hn, zero_add]
      exact htsum
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  by_cases hn : i + 1 ≤ n
  · rw [if_pos hn, hcoeff n, hcoeff (n - (i + 1)), coeff_one]
    have h0 : n ≠ 0 := by omega
    rw [if_neg h0]
    have hdvd : (i + 1 ∣ n - (i + 1)) ↔ (i + 1 ∣ n) := by
      rw [Nat.dvd_sub_self_right]
      constructor
      · intro h
        rcases h with h | h
        · exact h
        · have : n = i + 1 := Nat.le_antisymm h hn
          rw [this]
      · intro h; exact Or.inl h
    by_cases h : i + 1 ∣ n <;> simp [h, hdvd]
  · rw [if_neg hn, sub_zero, hcoeff n, coeff_one]
    by_cases h0 : n = 0
    · subst h0; simp
    · have hnd : ¬ (i + 1 ∣ n) := by
        intro ⟨q, hq⟩
        rcases q with _ | q
        · simp at hq; contradiction
        · have : i + 1 ≤ (i + 1) * (q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
          omega
      simp [h0, hnd]

private lemma pentagonalSeries_mul_partitionSeries :
    pentagonalSeries ℤ * PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) = 1 := by
  have hgen : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) = genFun (fun _ _ => (1 : ℤ)) := by
    ext n; rw [PowerSeries.coeff_mk, coeff_genFun_one]
  rw [hgen]
  ext n
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hp1 := coeff_prod_one_sub_X_pow_eventually_eq ℤ
  have hp2 := hasProd_genFun (fun _ _ => (1 : ℤ))
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at hp2
  have hev1 : ∀ m ∈ Finset.range (n + 1),
      ∀ᶠ s in atTop, (∏ i ∈ s, (1 - (X : ℤ⟦X⟧) ^ (i + 1))).coeff m = (pentagonalSeries ℤ).coeff m :=
    fun m _ => hp1 m
  have hev2 : ∀ m ∈ Finset.range (n + 1),
      ∀ᶠ s in atTop, (∏ i ∈ s, ((1 : ℤ⟦X⟧) + ∑' j, (1 : ℤ) • X ^ ((i + 1) * (j + 1)))).coeff m =
        (genFun (fun _ _ => (1 : ℤ))).coeff m := by
    intro m _
    have hp2m : Tendsto (fun s => (∏ i ∈ s, ((1 : ℤ⟦X⟧) + ∑' j, (1 : ℤ) • X ^ ((i + 1) * (j + 1)))).coeff m)
        atTop (𝓝 ((genFun (fun _ _ => (1 : ℤ))).coeff m)) := hp2 m
    simpa only [nhds_discrete, Filter.tendsto_pure] using hp2m
  rw [← Finset.eventually_all] at hev1 hev2
  obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
  have hmul_coeff : ((pentagonalSeries ℤ) * genFun (fun _ _ => (1 : ℤ))).coeff n =
      ((∏ i ∈ s, (1 - (X : ℤ⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ s, ((1 : ℤ⟦X⟧) + ∑' j, (1 : ℤ) • X ^ ((i + 1) * (j + 1))))).coeff n := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    have hsum_xy : xy.1 + xy.2 = n := by simpa using hxy
    have hx : xy.1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hy : xy.2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [hs1 _ hx, hs2 _ hy]
  rw [hmul_coeff, ← Finset.prod_mul_distrib]
  simp_rw [mul_genFun_term]
  simp

private def termZ (limit j : ℕ) : ℤ :=
  (if j * (3 * j - 1) / 2 ≤ limit then (-1 : ℤ) ^ j * (B : ℤ) ^ (j * (3 * j - 1) / 2) else 0) +
  (if j * (3 * j + 1) / 2 ≤ limit then (-1 : ℤ) ^ j * (B : ℤ) ^ (j * (3 * j + 1) / 2) else 0)

private lemma shiftLeft_mul_BITS (x k : ℕ) : x <<< (k * BITS) = x * B ^ k := by
  rw [Nat.shiftLeft_eq, B_eq, ← pow_mul, Nat.mul_comm BITS k]

private lemma g2_eq_g1_add (j : ℕ) (hj : 1 ≤ j) :
    j * (3 * j + 1) / 2 = j * (3 * j - 1) / 2 + j := by
  have h1 : 1 ≤ 3 * j := by omega
  have heven : 2 ∣ j * (3 * j - 1) := by
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) - 1), by ring⟩
    · have : 3 * (2 * m + 1) - 1 = 2 * (3 * m + 1) := by omega
      rw [this]
      exact ⟨(2 * m + 1) * (3 * m + 1), by ring⟩
  obtain ⟨q, hq⟩ := heven
  have hdiff : j * (3 * j + 1) = j * (3 * j - 1) + 2 * j := by
    zify [hj, h1]
    ring
  rw [hq] at hdiff ⊢
  omega

private lemma g1_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * (3 * a - 1) / 2 ≤ b * (3 * b - 1) / 2 := by
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul hab
  omega

private lemma buildERec_spec (limit lo hi : ℕ) (hlo : 1 ≤ lo) :
    let (b, p, n) := buildERec limit lo hi
    (((p : ℤ) - (n : ℤ)) * (B : ℤ) ^ b = ∑ j ∈ Finset.Ico lo hi, termZ limit j) ∧
    ((p = 0 ∧ n = 0 ∧ b = 0) ∨
      (lo * (3 * lo - 1) / 2 ≤ b ∧ b ≤ (hi - 1) * (3 * (hi - 1) - 1) / 2)) := by
  induction hlen : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h m ih =>
    unfold buildERec
    by_cases h1 : hi ≤ lo
    · rw [dif_pos h1]
      simp [Finset.Ico_eq_empty_of_le h1]
    · rw [dif_neg h1]
      by_cases h2 : hi ≤ lo + 1
      · rw [dif_pos h2]
        have hhi : hi = lo + 1 := by omega
        subst hhi
        have hico : Finset.Ico lo (lo + 1) = {lo} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hico, Finset.sum_singleton]
        set g1 := lo * (3 * lo - 1) / 2
        set g2 := lo * (3 * lo + 1) / 2
        by_cases hlim1 : limit < g1
        · rw [if_pos hlim1]
          have hlim2 : ¬ (g2 ≤ limit) := by
            have := g2_eq_g1_add lo hlo
            omega
          dsimp only [termZ]
          rw [if_neg (by omega), if_neg hlim2]
          simp
        · rw [if_neg hlim1]
          have hg1le : g1 ≤ limit := by omega
          have hg2 : g2 = g1 + lo := g2_eq_g1_add lo hlo
          set v := 1 + if g2 ≤ limit then 1 <<< (lo * BITS) else 0
          have hvZ : (v : ℤ) * (B : ℤ) ^ g1 =
              (B : ℤ) ^ g1 + (if g2 ≤ limit then (B : ℤ) ^ g2 else 0) := by
            dsimp [v]
            split_ifs with hg2le
            · have hsl := shiftLeft_mul_BITS 1 lo
              rw [one_mul] at hsl
              push_cast [hsl]
              rw [add_mul, one_mul, hg2, pow_add, mul_comm ((B : ℤ) ^ lo)]
            · simp
          rcases Nat.mod_two_eq_zero_or_one lo with hev | hod
          · rw [if_neg (by simp [hev])]
            have hp1 : (-1 : ℤ) ^ lo = 1 := by
              rw [← Nat.div_add_mod lo 2, hev, add_zero, pow_mul]; norm_num
            constructor
            · change ((v : ℤ) - (0 : ℕ)) * (B : ℤ) ^ g1 = termZ limit lo
              rw [Nat.cast_zero, sub_zero, hvZ]
              dsimp only [termZ]
              change (B : ℤ) ^ g1 + (if g2 ≤ limit then (B : ℤ) ^ g2 else 0) =
                (if g1 ≤ limit then (-1 : ℤ) ^ lo * (B : ℤ) ^ g1 else 0) +
                (if g2 ≤ limit then (-1 : ℤ) ^ lo * (B : ℤ) ^ g2 else 0)
              rw [if_pos hg1le, hp1, one_mul, one_mul]
            · right; exact ⟨le_rfl, by simp [g1]⟩
          · rw [if_pos (by simp [hod])]
            have hp1 : (-1 : ℤ) ^ lo = -1 := by
              rw [← Nat.div_add_mod lo 2, hod, pow_add, pow_mul]; norm_num
            constructor
            · change ((0 : ℕ) - (v : ℤ)) * (B : ℤ) ^ g1 = termZ limit lo
              rw [Nat.cast_zero, zero_sub, neg_mul, hvZ]
              dsimp only [termZ]
              change -((B : ℤ) ^ g1 + (if g2 ≤ limit then (B : ℤ) ^ g2 else 0)) =
                (if g1 ≤ limit then (-1 : ℤ) ^ lo * (B : ℤ) ^ g1 else 0) +
                (if g2 ≤ limit then (-1 : ℤ) ^ lo * (B : ℤ) ^ g2 else 0)
              rw [if_pos hg1le, hp1]
              split_ifs <;> ring
            · right; exact ⟨le_rfl, by simp [g1]⟩
      · rw [dif_neg h2]
        set mid := (lo + hi) / 2
        have hm1 : mid - lo < m := by omega
        have hm2 : hi - mid < m := by omega
        have hmid_ge : 1 ≤ mid := by omega
        have ihL := ih (mid - lo) hm1 lo mid hlo rfl
        have ihR := ih (hi - mid) hm2 mid hi hmid_ge rfl
        rcases hL : buildERec limit lo mid with ⟨bL, pL, nL⟩
        rcases hR : buildERec limit mid hi with ⟨bR, pR, nR⟩
        rw [hL] at ihL
        rw [hR] at ihR
        dsimp only
        rw [hL, hR]
        dsimp only
        have hunion : Finset.Ico lo hi = Finset.Ico lo mid ∪ Finset.Ico mid hi :=
          (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
        have hdisj : Disjoint (Finset.Ico lo mid) (Finset.Ico mid hi) :=
          Finset.Ico_disjoint_Ico_consecutive lo mid hi
        rw [hunion, Finset.sum_union hdisj, ← ihL.1, ← ihR.1]
        by_cases hRz : (pR == 0 && nR == 0) = true
        · rw [if_pos hRz]
          simp only [Bool.and_eq_true, beq_iff_eq] at hRz
          rcases hRz with ⟨rfl, rfl⟩
          constructor
          · simp
          · rcases ihL.2 with ⟨rfl, rfl, rfl⟩ | ⟨hLb1, hLb2⟩
            · exact Or.inl ⟨rfl, rfl, rfl⟩
            · right; refine ⟨hLb1, hLb2.trans (g1_mono (by omega) (by omega))⟩
        · rw [if_neg hRz]
          by_cases hLz : (pL == 0 && nL == 0) = true
          · rw [if_pos hLz]
            simp only [Bool.and_eq_true, beq_iff_eq] at hLz
            rcases hLz with ⟨rfl, rfl⟩
            constructor
            · simp
            · rcases ihR.2 with ⟨rfl, rfl, rfl⟩ | ⟨hRb1, hRb2⟩
              · exact Or.inl ⟨rfl, rfl, rfl⟩
              · right; refine ⟨(g1_mono hlo (by omega)).trans hRb1, hRb2⟩
          · rw [if_neg hLz]
            have hLnz : ¬ (pL = 0 ∧ nL = 0 ∧ bL = 0) := fun ⟨h1, h2, _⟩ =>
              hLz (by simp [h1, h2])
            have hRnz : ¬ (pR = 0 ∧ nR = 0 ∧ bR = 0) := fun ⟨h1, h2, _⟩ =>
              hRz (by simp [h1, h2])
            obtain ⟨hLb1, hLb2⟩ := ihL.2.resolve_left hLnz
            obtain ⟨hRb1, hRb2⟩ := ihR.2.resolve_left hRnz
            have hbLR : bL ≤ bR :=
              hLb2.trans ((g1_mono (by omega) (by omega)).trans hRb1)
            have hpRsh : (pR <<< ((bR - bL) * BITS) : ℕ) = pR * B ^ (bR - bL) :=
              shiftLeft_mul_BITS pR (bR - bL)
            have hnRsh : (nR <<< ((bR - bL) * BITS) : ℕ) = nR * B ^ (bR - bL) :=
              shiftLeft_mul_BITS nR (bR - bL)
            constructor
            · rw [hpRsh, hnRsh]
              push_cast
              have hpow : (B : ℤ) ^ (bR - bL) * (B : ℤ) ^ bL = (B : ℤ) ^ bR := by
                rw [← pow_add, Nat.sub_add_cancel hbLR]
              calc
                ((pL : ℤ) + (pR : ℤ) * (B : ℤ) ^ (bR - bL) -
                  ((nL : ℤ) + (nR : ℤ) * (B : ℤ) ^ (bR - bL))) * (B : ℤ) ^ bL
                    = ((pL : ℤ) - (nL : ℤ)) * (B : ℤ) ^ bL +
                      ((pR : ℤ) - (nR : ℤ)) * ((B : ℤ) ^ (bR - bL) * (B : ℤ) ^ bL) := by ring
                _ = ((pL : ℤ) - (nL : ℤ)) * (B : ℤ) ^ bL +
                      ((pR : ℤ) - (nR : ℤ)) * (B : ℤ) ^ bR := by rw [hpow]
            · right; exact ⟨hLb1, hLb2.trans (g1_mono (by omega) (by omega))⟩

private lemma pentagonal_large {k : ℤ} (hk : 260 ≤ k ∨ k ≤ -260) :
    100000 < pentagonal k := by
  dsimp [pentagonal]
  rcases hk with hk | hk
  · have h : 100000 * 2 + 1 < k * (3 * k - 1) := by nlinarith
    omega
  · have h : 100000 * 2 + 1 < k * (3 * k - 1) := by nlinarith
    omega

private lemma pentagonal_pos_eq (j : ℕ) : pentagonal (j : ℤ) = j * (3 * j - 1) / 2 := by
  dsimp [pentagonal]
  rcases j with _ | j
  · simp
  · have : (↑(j + 1) : ℤ) * (3 * ↑(j + 1) - 1) = ↑((j + 1) * (3 * (j + 1) - 1)) := by
      zify [show 1 ≤ 3 * (j + 1) by omega]
    rw [this]; norm_cast

private lemma pentagonal_neg_eq (j : ℕ) (_hj : 1 ≤ j) :
    pentagonal (-(j : ℤ)) = j * (3 * j + 1) / 2 := by
  dsimp [pentagonal]
  have : (-(j : ℤ)) * (3 * (-(j : ℤ)) - 1) = ↑(j * (3 * j + 1)) := by
    push_cast; ring
  rw [this]; norm_cast

private lemma negOnePow_nat (j : ℕ) : (Int.negOnePow (j : ℤ) : ℤ) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul, ih,
      Units.val_neg, Units.val_one, pow_succ]

private lemma negOnePow_nat_neg (j : ℕ) : (Int.negOnePow (-(j : ℤ)) : ℤ) = (-1 : ℤ) ^ j := by
  rw [Int.negOnePow_neg, negOnePow_nat]

private lemma sum_pentagonal_eq (limit : ℕ) (hlim : limit ≤ 100000) :
    (1 : ℤ) + ∑ j ∈ Finset.Ico 1 260, termZ limit j =
      ∑ m ∈ Finset.range (limit + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m := by
  let g : ℤ → ℤ := fun k =>
    if pentagonal k ≤ limit then Int.negOnePow k * (B : ℤ) ^ pentagonal k else 0
  have hS_split : ∑ k ∈ Finset.Icc (-259 : ℤ) 259, g k =
      (1 : ℤ) + ∑ j ∈ Finset.Ico 1 260, termZ limit j := by
    let embPos : ℕ ↪ ℤ := ⟨fun j => (j : ℤ), fun a b h => Int.ofNat.inj h⟩
    let embNeg : ℕ ↪ ℤ := ⟨fun j => -(j : ℤ), fun a b h => Int.ofNat.inj (neg_inj.mp h)⟩
    have hPos : ∀ j, embPos j = (j : ℤ) := fun _ => rfl
    have hNeg : ∀ j, embNeg j = -(j : ℤ) := fun _ => rfl
    have h1 : Finset.Icc (-259 : ℤ) 259 =
        insert 0 ((Finset.Ico 1 260).map embPos ∪ (Finset.Ico 1 260).map embNeg) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
        Finset.mem_Ico]
      constructor
      · intro hk
        rcases lt_trichotomy k 0 with hlt | rfl | hgt
        · right; right
          have htn : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
          refine ⟨(-k).toNat, by omega, ?_⟩
          rw [hNeg, htn, neg_neg]
        · left; rfl
        · right; left
          have htn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
          refine ⟨k.toNat, by omega, ?_⟩
          rw [hPos, htn]
      · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · omega
        · rw [hPos]; omega
        · rw [hNeg]; omega
    rw [h1, Finset.sum_insert]
    · rw [Finset.sum_union]
      · rw [Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
        have hg0 : g 0 = 1 := by
          dsimp only [g]
          have hp0 : pentagonal 0 = 0 := by simp [pentagonal]
          rw [hp0, if_pos (Nat.zero_le _), pow_zero, mul_one, Int.negOnePow_zero, Units.val_one]
        rw [hg0]
        refine congrArg (1 + ·) (Finset.sum_congr rfl fun j hj => ?_)
        rw [Finset.mem_Ico] at hj
        dsimp only [g, termZ]
        rw [hPos, hNeg, pentagonal_pos_eq, pentagonal_neg_eq j hj.1, negOnePow_nat, negOnePow_nat_neg]
      · rw [Finset.disjoint_left]
        simp only [Finset.mem_map, Finset.mem_Ico]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
        rw [hPos, hNeg] at h; omega
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_Ico]
      rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
      · rw [hPos] at h; omega
      · rw [hNeg] at h; omega
  rw [← hS_split]
  open Classical in
  have hL : ∑ k ∈ Finset.Icc (-259 : ℤ) 259, g k =
      ∑ k ∈ (Finset.Icc (-259 : ℤ) 259).filter (fun k => pentagonal k ≤ limit),
        Int.negOnePow k * (B : ℤ) ^ pentagonal k := by
    rw [Finset.sum_filter]
  open Classical in
  have hR : ∑ m ∈ Finset.range (limit + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m =
      ∑ m ∈ (Finset.range (limit + 1)).filter (fun m => m ∈ Set.range pentagonal),
        (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rfl
    · rw [coeff_pentagonalSeries_eq_zero ℤ hm, zero_mul]
  rw [hL, hR]
  open Classical in
  refine Finset.sum_nbij' (fun k => pentagonal k)
    (fun m => if h : ∃ k : ℤ, pentagonal k = m then h.choose else 0) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hk.2, k, rfl⟩
  · intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨k, hk⟩ := hm.2
    have hd : ∃ k : ℤ, pentagonal k = m := ⟨k, hk⟩
    rw [dif_pos hd, Finset.mem_filter, Finset.mem_Icc]
    have hklim : pentagonal hd.choose ≤ limit := by
      rw [hd.choose_spec]; exact Nat.le_of_lt_succ hm.1
    refine ⟨?_, hklim⟩
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    have hgt := pentagonal_large (by omega : 260 ≤ hd.choose ∨ hd.choose ≤ -260)
    omega
  · intro k _
    have hd : ∃ k' : ℤ, pentagonal k' = pentagonal k := ⟨k, rfl⟩
    rw [dif_pos hd]
    exact pentagonal_injective hd.choose_spec
  · intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨k, hk⟩ := hm.2
    have hd : ∃ k' : ℤ, pentagonal k' = m := ⟨k, hk⟩
    rw [dif_pos hd]
    exact hd.choose_spec
  · intro k _
    rw [coeff_pentagonalSeries_pentagonal]
    rfl

private lemma buildETree_mod (limit : ℕ) (hlim : limit ≤ 100000) :
    ((buildETree limit : ℤ) ≡
      ∑ m ∈ Finset.range (limit + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m
      [ZMOD (B : ℤ) ^ (limit + 1)]) := by
  have hspec := buildERec_spec limit 1 260 (by omega)
  unfold buildETree
  rcases hER : buildERec limit 1 260 with ⟨b, ep0, en0⟩
  rw [hER] at hspec
  dsimp only
  set modLim := 1 <<< ((limit + 1) * BITS)
  have hmodLim : modLim = B ^ (limit + 1) := by
    have := shiftLeft_mul_BITS 1 (limit + 1)
    rwa [one_mul] at this
  have hmodLimZ : (modLim : ℤ) = (B : ℤ) ^ (limit + 1) := by exact_mod_cast hmodLim
  have hmodLim_pos : 0 < modLim := by rw [hmodLim]; exact pow_pos B_pos _
  have hep_sh : ep0 <<< (b * BITS) = ep0 * B ^ b := shiftLeft_mul_BITS ep0 b
  set ep := 1 + ep0 <<< (b * BITS)
  set en := en0 <<< (b * BITS)
  have hsub_le : en % modLim ≤ ep + modLim := by
    have : en % modLim < modLim := Nat.mod_lt _ hmodLim_pos
    omega
  have hcast : (((ep + modLim - en % modLim) % modLim : ℕ) : ℤ) ≡
      (ep : ℤ) - (en : ℤ) [ZMOD (B : ℤ) ^ (limit + 1)] := by
    rw [Int.modEq_iff_dvd]
    have hnat : (((ep + modLim - en % modLim) % modLim : ℕ) : ℤ) =
        ((ep : ℤ) + (modLim : ℤ) - ((en % modLim : ℕ) : ℤ)) % (modLim : ℤ) := by
      zify [hsub_le]
    have henm : ((en % modLim : ℕ) : ℤ) = (en : ℤ) % (modLim : ℤ) := by norm_cast
    rw [hnat, henm, ← hmodLimZ]
    have h1 : (((ep : ℤ) + (modLim : ℤ) - (en : ℤ) % (modLim : ℤ)) % (modLim : ℤ)) ≡
        (ep : ℤ) + (modLim : ℤ) - (en : ℤ) % (modLim : ℤ) [ZMOD (modLim : ℤ)] :=
      Int.mod_modEq _ _
    have h2 : (ep : ℤ) + (modLim : ℤ) - (en : ℤ) % (modLim : ℤ) ≡
        (ep : ℤ) - (en : ℤ) [ZMOD (modLim : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hdiv : (modLim : ℤ) ∣ (en : ℤ) - (en : ℤ) % (modLim : ℤ) := by
        rw [← Int.modEq_iff_dvd]; exact Int.mod_modEq (en : ℤ) (modLim : ℤ)
      have hsum : (modLim : ℤ) ∣ ((en : ℤ) - (en : ℤ) % (modLim : ℤ)) + (modLim : ℤ) :=
        dvd_add hdiv (dvd_refl (modLim : ℤ))
      have heqsub : ((ep : ℤ) - (en : ℤ)) - ((ep : ℤ) + (modLim : ℤ) - (en : ℤ) % (modLim : ℤ)) =
          -(((en : ℤ) - (en : ℤ) % (modLim : ℤ)) + (modLim : ℤ)) := by ring
      rw [heqsub]
      exact dvd_neg.mpr hsum
    exact (h2.symm.trans h1.symm).symm.dvd
  have heq : (ep : ℤ) - (en : ℤ) =
      ∑ m ∈ Finset.range (limit + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m := by
    rw [← sum_pentagonal_eq limit hlim, ← hspec.1]
    dsimp only [ep, en]
    rw [hep_sh, shiftLeft_mul_BITS en0 b]
    push_cast
    ring
  rwa [heq] at hcast

private lemma nat_mod_pow_eq_sum_digits (N m : ℕ) :
    m % B ^ N = ∑ k ∈ Finset.range N, ((m / B ^ k) % B) * B ^ k := by
  induction N generalizing m with
  | zero => simp [Nat.mod_one]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one]
    have hstep : ∀ k : ℕ, (m / B ^ (k + 1)) % B * B ^ (k + 1) = ((m / B) / B ^ k % B * B ^ k) * B := by
      intro k
      rw [pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm B (B ^ k)]
      ring
    simp_rw [hstep, ← Finset.sum_mul]
    rw [← ih (m / B)]
    have hdiv : m % (B ^ N * B) = m % B + B * (m / B % B ^ N) := by
      have h1 := Nat.mod_lt m B_pos
      have h2 := Nat.mod_lt (m / B) (pow_pos B_pos N)
      have hlt : m % B + B * (m / B % B ^ N) < B ^ N * B := by nlinarith
      have hdm1 := Nat.div_add_mod m B
      have hdm2 := Nat.div_add_mod (m / B) (B ^ N)
      have heq : m = (B ^ N * B) * (m / B / B ^ N) + (m % B + B * (m / B % B ^ N)) := by
        nlinarith
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [pow_succ, hdiv]
    ring

private lemma modEq_of_nat_mul_mod {M E P : ℕ} (h : (E * P) % M = 1) :
    (E : ℤ) * (P : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  have hge : 1 ≤ E * P := by
    by_contra h0
    have : E * P = 0 := by omega
    rw [this, Nat.zero_mod] at h
    exact Nat.zero_ne_one h
  have hdm := Nat.div_add_mod (E * P) M
  rw [h] at hdm
  have hdmZ : (M : ℤ) * ((E * P / M : ℕ) : ℤ) + 1 = (E : ℤ) * (P : ℤ) := by
    exact_mod_cast hdm
  refine ⟨-((E * P / M : ℕ) : ℤ), ?_⟩
  linarith

private lemma kronecker_digits_eq_partition (limit P : ℕ) (hlim : limit ≤ 100000)
    (hinv : (buildETree limit * P) % (1 <<< ((limit + 1) * BITS)) = 1)
    (hbound : ∀ k ≤ limit, digit k P < BOUND) :
    ∀ k ≤ limit, digit k P = Nat.partitionNumber k := by
  set pPoly : ℤ⟦X⟧ := PowerSeries.mk fun k => if k ≤ limit then (digit k P : ℤ) else 0
  let c : ℕ → ℤ := fun n => (pentagonalSeries ℤ * pPoly).coeff n
  have hc_sum : ∀ n ≤ limit,
      c n = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        (pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ) := by
    intro n hn
    dsimp [c]
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy => ?_
    have hxy' : xy.1 + xy.2 = n := by simpa using hxy
    simp [pPoly, show xy.2 ≤ limit by omega]
  have hmodLim : (1 <<< ((limit + 1) * BITS)) = B ^ (limit + 1) := by
    have := shiftLeft_mul_BITS 1 (limit + 1)
    rwa [one_mul] at this
  have hinvM : (buildETree limit : ℤ) * (P : ℤ) ≡ 1 [ZMOD (B : ℤ) ^ (limit + 1)] := by
    rw [hmodLim] at hinv
    exact modEq_of_nat_mul_mod hinv
  have hPmod : (P : ℤ) ≡ ∑ k ∈ Finset.range (limit + 1), (digit k P : ℤ) * (B : ℤ) ^ k
      [ZMOD (B : ℤ) ^ (limit + 1)] := by
    have hs := nat_mod_pow_eq_sum_digits (limit + 1) P
    change P % B ^ (limit + 1) = ∑ k ∈ Finset.range (limit + 1), digit k P * B ^ k at hs
    have hm := (Int.mod_modEq (P : ℤ) ((B : ℤ) ^ (limit + 1))).symm
    have hcast : ((P % B ^ (limit + 1) : ℕ) : ℤ) = (P : ℤ) % ((B : ℤ) ^ (limit + 1)) := by
      norm_cast
    rw [← hcast, hs] at hm
    push_cast at hm
    exact hm
  have hEmod := buildETree_mod limit hlim
  have hmul_mod : (∑ m ∈ Finset.range (limit + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m) *
      (∑ k ∈ Finset.range (limit + 1), (digit k P : ℤ) * (B : ℤ) ^ k) ≡
      1 [ZMOD (B : ℤ) ^ (limit + 1)] :=
    (hEmod.symm.mul hPmod.symm).trans hinvM
  have hprod_mod : (∑ m ∈ Finset.range (limit + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m) *
      (∑ k ∈ Finset.range (limit + 1), (digit k P : ℤ) * (B : ℤ) ^ k) ≡
      ∑ n ∈ Finset.range (limit + 1), c n * (B : ℤ) ^ n [ZMOD (B : ℤ) ^ (limit + 1)] := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hsplit : ∑ x ∈ Finset.range (limit + 1) ×ˢ Finset.range (limit + 1),
        ((pentagonalSeries ℤ).coeff x.1 * (B : ℤ) ^ x.1) * ((digit x.2 P : ℤ) * (B : ℤ) ^ x.2) ≡
        ∑ x ∈ (Finset.range (limit + 1) ×ˢ Finset.range (limit + 1)).filter
          (fun x => x.1 + x.2 ≤ limit),
        ((pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ)) * (B : ℤ) ^ (x.1 + x.2)
        [ZMOD (B : ℤ) ^ (limit + 1)] := by
      open Classical in
      rw [Finset.sum_filter, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun x _ => Int.modEq_iff_dvd.mp ?_
      have hterm : ((pentagonalSeries ℤ).coeff x.1 * (B : ℤ) ^ x.1) * ((digit x.2 P : ℤ) * (B : ℤ) ^ x.2) =
          ((pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ)) * (B : ℤ) ^ (x.1 + x.2) := by
        rw [pow_add]; ring
      rw [hterm]
      split_ifs with hle
      · exact Int.ModEq.rfl
      · rw [Int.modEq_zero_iff_dvd]
        refine dvd_mul_of_dvd_right ?_ _
        exact pow_dvd_pow (B : ℤ) (by omega)
    have hgroup_eq : ∑ x ∈ (Finset.range (limit + 1) ×ˢ Finset.range (limit + 1)).filter
          (fun x => x.1 + x.2 ≤ limit),
          ((pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ)) * (B : ℤ) ^ (x.1 + x.2) =
        ∑ n ∈ Finset.range (limit + 1), c n * (B : ℤ) ^ n := by
      have hgroup : ∑ n ∈ Finset.range (limit + 1), c n * (B : ℤ) ^ n =
          ∑ n ∈ Finset.range (limit + 1),
            ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
              ((pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ)) * (B : ℤ) ^ (x.1 + x.2) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        rw [hc_sum n (by omega), Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x.1 + x.2 = n := by simpa using hx
        rw [hx']
      have hsig : ∑ sx ∈ (Finset.range (limit + 1)).sigma Finset.HasAntidiagonal.antidiagonal,
            ((pentagonalSeries ℤ).coeff sx.2.1 * (digit sx.2.2 P : ℤ)) * (B : ℤ) ^ (sx.2.1 + sx.2.2) =
          ∑ n ∈ Finset.range (limit + 1),
            ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
              ((pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ)) * (B : ℤ) ^ (x.1 + x.2) :=
        (Finset.sum_sigma' (Finset.range (limit + 1)) Finset.HasAntidiagonal.antidiagonal
          (fun _ x => ((pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ)) * (B : ℤ) ^ (x.1 + x.2))).symm
      rw [hgroup, ← hsig]
      refine Finset.sum_nbij' (fun x => ⟨x.1 + x.2, x⟩) (fun sx => sx.2) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨Nat.lt_succ_of_le hx.2, rfl⟩
      · intro sx hsx
        rw [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hsx
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
      · intro sx hsx
        rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hsx
        ext <;> simp [hsx.2]
      · intro _ _; rfl
    rw [← hgroup_eq]
    exact hsplit
  have hc_mod : ∑ n ∈ Finset.range (limit + 1), c n * (B : ℤ) ^ n ≡ 1 [ZMOD (B : ℤ) ^ (limit + 1)] :=
    hprod_mod.symm.trans hmul_mod
  have hc_abs : ∀ n ≤ limit, |c n| ≤ 519 * (BOUND : ℤ) := by
    intro n hn
    rw [hc_sum n hn]
    have hbij : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          (pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ) =
        ∑ k ∈ (Finset.Icc (-259 : ℤ) 259).filter (fun k => pentagonal k ≤ n),
          Int.negOnePow k * (digit (n - pentagonal k) P : ℤ) := by
      open Classical in
      have hflt : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            (pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ) =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun x => x.1 ∈ Set.range pentagonal),
            (pentagonalSeries ℤ).coeff x.1 * (digit x.2 P : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hx
        · rfl
        · rw [coeff_pentagonalSeries_eq_zero ℤ hx, zero_mul]
      rw [hflt]
      refine (Finset.sum_nbij'
        (fun k => (pentagonal k, n - pentagonal k))
        (fun x => if h : ∃ k : ℤ, pentagonal k = x.1 then h.choose else 0) ?_ ?_ ?_ ?_ ?_).symm
      · intro k hk
        rw [Finset.mem_filter] at hk
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨Nat.add_sub_of_le hk.2, k, rfl⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        obtain ⟨k, hk⟩ := hx.2
        have hd : ∃ k' : ℤ, pentagonal k' = x.1 := ⟨k, hk⟩
        rw [dif_pos hd, Finset.mem_filter, Finset.mem_Icc]
        have hpn : pentagonal hd.choose ≤ n := by rw [hd.choose_spec]; omega
        refine ⟨?_, hpn⟩
        by_contra hnot
        rw [not_and_or, not_le, not_le] at hnot
        have hgt := pentagonal_large (by omega : 260 ≤ hd.choose ∨ hd.choose ≤ -260)
        omega
      · intro k _
        have hd : ∃ k' : ℤ, pentagonal k' = pentagonal k := ⟨k, rfl⟩
        rw [dif_pos hd]
        exact pentagonal_injective hd.choose_spec
      · intro x hx
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        obtain ⟨k, hk⟩ := hx.2
        have hd : ∃ k' : ℤ, pentagonal k' = x.1 := ⟨k, hk⟩
        rw [dif_pos hd]
        ext
        · exact hd.choose_spec
        · dsimp only; rw [hd.choose_spec]; omega
      · intro k _
        rw [coeff_pentagonalSeries_pentagonal]
        rfl
    rw [hbij]
    calc
      |∑ k ∈ (Finset.Icc (-259 : ℤ) 259).filter (fun k => pentagonal k ≤ n),
          Int.negOnePow k * (digit (n - pentagonal k) P : ℤ)|
          ≤ ∑ k ∈ (Finset.Icc (-259 : ℤ) 259).filter (fun k => pentagonal k ≤ n),
              |Int.negOnePow k * (digit (n - pentagonal k) P : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ (Finset.Icc (-259 : ℤ) 259).filter (fun k => pentagonal k ≤ n), (BOUND : ℤ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul]
            have h1 : |(Int.negOnePow k : ℤ)| = 1 := by
              rcases Int.units_eq_one_or (Int.negOnePow k) with h | h <;> simp [h]
            have h2 : |(digit (n - pentagonal k) P : ℤ)| ≤ (BOUND : ℤ) := by
              rw [abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast (hbound (n - pentagonal k) (by omega)).le
            rw [h1, one_mul]
            exact h2
      _ ≤ ∑ _k ∈ Finset.Icc (-259 : ℤ) 259, (BOUND : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
      _ = 519 * (BOUND : ℤ) := by
            rw [Finset.sum_const, Int.card_Icc]
            norm_num
  have hc_zero : ∀ m ≤ limit, c m = if m = 0 then 1 else 0 := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hdvd_sum : (B : ℤ) ^ (m + 1) ∣ ∑ n ∈ Finset.range (limit + 1), c n * (B : ℤ) ^ n - 1 := by
        have hsub : (B : ℤ) ^ (m + 1) ∣ (B : ℤ) ^ (limit + 1) := pow_dvd_pow _ (by omega)
        exact hsub.trans (Int.modEq_iff_dvd.mp hc_mod.symm)
      have hsplit_sum : (∑ n ∈ Finset.range (limit + 1), c n * (B : ℤ) ^ n) ≡
          (∑ n ∈ Finset.range (m + 1), c n * (B : ℤ) ^ n) [ZMOD (B : ℤ) ^ (m + 1)] := by
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ limit + 1)]
        have hhi : (∑ n ∈ Finset.Ico (m + 1) (limit + 1), c n * (B : ℤ) ^ n) ≡
            0 [ZMOD (B : ℤ) ^ (m + 1)] := by
          rw [Int.modEq_zero_iff_dvd]
          refine Finset.dvd_sum fun n hn => ?_
          rw [Finset.mem_Ico] at hn
          exact dvd_mul_of_dvd_right (pow_dvd_pow _ hn.1) _
        have hadd : (∑ n ∈ Finset.range (m + 1), c n * (B : ℤ) ^ n) +
            ∑ n ∈ Finset.Ico (m + 1) (limit + 1), c n * (B : ℤ) ^ n ≡
            (∑ n ∈ Finset.range (m + 1), c n * (B : ℤ) ^ n) + 0 [ZMOD (B : ℤ) ^ (m + 1)] :=
          Int.ModEq.add Int.ModEq.rfl hhi
        simpa using hadd
      have hlow : ∑ n ∈ Finset.range (m + 1), c n * (B : ℤ) ^ n ≡ 1 [ZMOD (B : ℤ) ^ (m + 1)] :=
        hsplit_sum.symm.trans (Int.modEq_iff_dvd.mpr hdvd_sum).symm
      have int_zero_dvd : ∀ x : ℤ, (B : ℤ) ∣ x → |x| < (B : ℤ) → x = 0 := by
        intro x ⟨q, hq⟩ hlt
        rcases eq_or_ne q 0 with rfl | hq0
        · simp [hq]
        · exfalso
          have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
          have hax : |x| = (B : ℤ) * |q| := by
            rw [hq, abs_mul, abs_of_pos B_pos_Z]
          nlinarith [B_pos_Z]
      rcases m with _ | m'
      · simp only [zero_add, pow_one, Finset.sum_range_one, pow_zero, mul_one] at hlow
        have hdvd : (B : ℤ) ∣ c 0 - 1 := Int.modEq_iff_dvd.mp hlow.symm
        have hlt : |c 0 - 1| < (B : ℤ) := by
          have := hc_abs 0 (by omega)
          have hb := bound_mul_lt_B
          have ha := abs_sub (c 0) 1
          have h1 : |(1 : ℤ)| = 1 := rfl
          omega
        have hcz : c 0 - 1 = 0 := int_zero_dvd (c 0 - 1) hdvd hlt
        simp [sub_eq_zero.mp hcz]
      · have hpref : ∑ n ∈ Finset.range (m' + 1), c n * (B : ℤ) ^ n = 1 := by
          rw [Finset.sum_range_succ']
          have hrest : ∑ x ∈ Finset.range m', c (x + 1) * (B : ℤ) ^ (x + 1) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [Finset.mem_range] at hx
            rw [ih (x + 1) (by omega) (by omega), if_neg (by omega), zero_mul]
          rw [hrest, zero_add, ih 0 (by omega) (by omega), if_pos rfl]
          simp
        rw [Finset.sum_range_succ, hpref] at hlow
        have hdvd : (B : ℤ) ^ (m' + 1 + 1) ∣ c (m' + 1) * (B : ℤ) ^ (m' + 1) := by
          have := Int.modEq_iff_dvd.mp hlow.symm
          convert this using 1; ring
        rw [pow_succ'] at hdvd
        have hdvd1 : (B : ℤ) ∣ c (m' + 1) := by
          obtain ⟨q, hq⟩ := hdvd
          have hnz : (B : ℤ) ^ (m' + 1) ≠ 0 := pow_ne_zero _ B_ne_zero_Z
          refine ⟨q, ?_⟩
          apply mul_right_cancel₀ hnz
          calc
            c (m' + 1) * (B : ℤ) ^ (m' + 1) = (B : ℤ) * (B : ℤ) ^ (m' + 1) * q := hq
            _ = (B : ℤ) * q * (B : ℤ) ^ (m' + 1) := by ring
        have hlt : |c (m' + 1)| < (B : ℤ) := by
          have := hc_abs (m' + 1) hm
          have hb := bound_mul_lt_B
          have hbp : (0 : ℤ) ≤ BOUND := Nat.cast_nonneg _
          omega
        exact int_zero_dvd (c (m' + 1)) hdvd1 hlt
  intro k hk
  set partSeries : ℤ⟦X⟧ := PowerSeries.mk fun n => (Nat.partitionNumber n : ℤ)
  have hleft : (partSeries * (pentagonalSeries ℤ * pPoly)).coeff k = (digit k P : ℤ) := by
    rw [← mul_assoc, mul_comm partSeries (pentagonalSeries ℤ),
      pentagonalSeries_mul_partitionSeries, one_mul]
    simp [pPoly, hk]
  have hright : (partSeries * (pentagonalSeries ℤ * pPoly)).coeff k = (Nat.partitionNumber k : ℤ) := by
    rw [PowerSeries.coeff_mul]
    have hmatch : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
          partSeries.coeff x.1 * (pentagonalSeries ℤ * pPoly).coeff x.2 =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, partSeries.coeff x.1 * (1 : ℤ⟦X⟧).coeff x.2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x.1 + x.2 = k := by simpa using hx
      have hcx : (pentagonalSeries ℤ * pPoly).coeff x.2 = c x.2 := rfl
      rw [hcx, hc_zero x.2 (by omega), coeff_one]
    rw [hmatch, ← PowerSeries.coeff_mul, mul_one]
    simp [partSeries]
  exact Nat.cast_injective (hleft.symm.trans hright)

private lemma nat_mod_mul_div (P a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    (P % (a * c)) / a = (P / a) % c := by
  have h1 := Nat.div_add_mod P a
  have h2 := Nat.div_add_mod (P / a) c
  have hmod1 : P % a < a := Nat.mod_lt _ ha
  have hmod2 : (P / a) % c < c := Nat.mod_lt _ hc
  have hlt : a * ((P / a) % c) + P % a < a * c := by nlinarith
  have heq : P = (a * c) * ((P / a) / c) + (a * ((P / a) % c) + P % a) := by nlinarith
  conv_lhs => rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div ha,
    Nat.div_eq_of_lt hmod1, add_zero]

private lemma inv_mod_unique (lo hi P1 P2 : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ 100000)
    (hinv1 : (buildETree lo * P1) % (1 <<< ((lo + 1) * BITS)) = 1)
    (hinv2 : (buildETree hi * P2) % (1 <<< ((hi + 1) * BITS)) = 1) :
    ∀ k ≤ lo, digit k P1 = digit k P2 := by
  have hm1 : 1 <<< ((lo + 1) * BITS) = B ^ (lo + 1) := by
    have := shiftLeft_mul_BITS 1 (lo + 1); rwa [one_mul] at this
  have hm2 : 1 <<< ((hi + 1) * BITS) = B ^ (hi + 1) := by
    have := shiftLeft_mul_BITS 1 (hi + 1); rwa [one_mul] at this
  have hE1 : (buildETree lo : ℤ) ≡
      ∑ m ∈ Finset.range (lo + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m
      [ZMOD (B : ℤ) ^ (lo + 1)] := buildETree_mod lo (by omega)
  have hE2 : (buildETree hi : ℤ) ≡
      ∑ m ∈ Finset.range (hi + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m
      [ZMOD (B : ℤ) ^ (lo + 1)] := by
    have h := buildETree_mod hi hhi
    exact Int.ModEq.of_dvd (pow_dvd_pow _ (by omega)) h
  have hEsame : (buildETree lo : ℤ) ≡ (buildETree hi : ℤ) [ZMOD (B : ℤ) ^ (lo + 1)] := by
    refine hE1.trans (Int.ModEq.trans ?_ hE2.symm)
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : lo + 1 ≤ hi + 1)]
    have hhi0 : ∑ m ∈ Finset.Ico (lo + 1) (hi + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m ≡
        0 [ZMOD (B : ℤ) ^ (lo + 1)] := by
      rw [Int.modEq_zero_iff_dvd]
      refine Finset.dvd_sum fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hm.1) _
    have hadd : (∑ m ∈ Finset.range (lo + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m) +
        ∑ m ∈ Finset.Ico (lo + 1) (hi + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m ≡
        (∑ m ∈ Finset.range (lo + 1), (pentagonalSeries ℤ).coeff m * (B : ℤ) ^ m) + 0
        [ZMOD (B : ℤ) ^ (lo + 1)] :=
      Int.ModEq.add Int.ModEq.rfl hhi0
    simpa using hadd
  have hi1 : (buildETree lo : ℤ) * (P1 : ℤ) ≡ 1 [ZMOD (B : ℤ) ^ (lo + 1)] := by
    rw [hm1] at hinv1
    exact modEq_of_nat_mul_mod hinv1
  have hi2 : (buildETree hi : ℤ) * (P2 : ℤ) ≡ 1 [ZMOD (B : ℤ) ^ (lo + 1)] := by
    rw [hm2] at hinv2
    have h := modEq_of_nat_mul_mod hinv2
    exact Int.ModEq.of_dvd (pow_dvd_pow _ (by omega)) h
  have hP1P2 : (P1 : ℤ) ≡ (P2 : ℤ) [ZMOD (B : ℤ) ^ (lo + 1)] := by
    calc
      (P1 : ℤ) ≡ (P1 : ℤ) * 1 [ZMOD (B : ℤ) ^ (lo + 1)] := by simp
      _ ≡ (P1 : ℤ) * ((buildETree hi : ℤ) * (P2 : ℤ)) [ZMOD (B : ℤ) ^ (lo + 1)] :=
          Int.ModEq.mul_left _ hi2.symm
      _ = ((buildETree hi : ℤ) * (P1 : ℤ)) * (P2 : ℤ) := by ring
      _ ≡ ((buildETree lo : ℤ) * (P1 : ℤ)) * (P2 : ℤ) [ZMOD (B : ℤ) ^ (lo + 1)] :=
          Int.ModEq.mul_right _ (Int.ModEq.mul_right _ hEsame.symm)
      _ ≡ 1 * (P2 : ℤ) [ZMOD (B : ℤ) ^ (lo + 1)] := Int.ModEq.mul_right _ hi1
      _ = (P2 : ℤ) := one_mul _
  have hPeq : P1 % B ^ (lo + 1) = P2 % B ^ (lo + 1) := by
    have hz : ((P1 % B ^ (lo + 1) : ℕ) : ℤ) = ((P2 % B ^ (lo + 1) : ℕ) : ℤ) := by
      push_cast
      exact Int.ModEq.eq hP1P2
    exact Nat.cast_injective hz
  intro k hk
  dsimp [digit]
  have hmod_div : ∀ P : ℕ, (P / B ^ k) % B = ((P % B ^ (lo + 1)) / B ^ k) % B := by
    intro P
    have hsplit : B ^ (lo + 1) = B ^ k * (B * B ^ (lo - k)) := by
      rw [← pow_succ', ← pow_add, show k + (lo - k + 1) = lo + 1 by omega]
    rw [hsplit, nat_mod_mul_div P (B ^ k) (B * B ^ (lo - k)) (pow_pos B_pos _)
      (Nat.mul_pos B_pos (pow_pos B_pos _))]
    symm
    exact Nat.mod_mul_right_mod _ _ _
  rw [hmod_div P1, hmod_div P2, hPeq]

private def checkBoundLeaf (Bval bound : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | len + 1, v =>
    if (v % Bval) < bound then checkBoundLeaf Bval bound len (v / Bval) else false

private def checkBoundTree (Bval bound : Nat) : Nat → Nat → Nat → Bool
  | 0, len, v => checkBoundLeaf Bval bound len v
  | d + 1, len, v =>
    if len ≤ 16 then checkBoundLeaf Bval bound len v
    else
      let half := len / 2
      let splitPow := 1 <<< (half * BITS)
      checkBoundTree Bval bound d half (v % splitPow) &&
      checkBoundTree Bval bound d (len - half) (v / splitPow)

private lemma checkBoundLeaf_sound (len : Nat) (v k : Nat)
    (hk : k < len) (h : checkBoundLeaf B BOUND len v = true) :
    digit k v < BOUND := by
  induction len generalizing v k with
  | zero => omega
  | succ len ih =>
    unfold checkBoundLeaf at h
    rw [ite_eq_iff] at h
    rcases h with ⟨hlt, hrest⟩ | ⟨_, hbad⟩
    · rcases k with _ | k'
      · simpa [digit] using hlt
      · have hsub := ih (v / B) k' (by omega) hrest
        simpa [digit, pow_succ', Nat.div_div_eq_div_mul] using hsub
    · contradiction

private lemma checkBoundTree_sound (d len v k : Nat)
    (hk : k < len) (h : checkBoundTree B BOUND d len v = true) :
    digit k v < BOUND := by
  induction d generalizing len v k with
  | zero => exact checkBoundLeaf_sound len v k hk h
  | succ d ih =>
    unfold checkBoundTree at h
    split_ifs at h with hle
    · exact checkBoundLeaf_sound len v k hk h
    · set half := len / 2
      have hsplitPow : 1 <<< (half * BITS) = B ^ half := by
        have := shiftLeft_mul_BITS 1 half; rwa [one_mul] at this
      rw [Bool.and_eq_true, hsplitPow] at h
      by_cases hkh : k < half
      · have hL := ih half (v % B ^ half) k hkh h.1
        dsimp [digit] at hL ⊢
        have hsplit : B ^ half = B ^ k * (B * B ^ (half - 1 - k)) := by
          rw [← pow_succ', ← pow_add, show k + (half - 1 - k + 1) = half by omega]
        rw [hsplit, nat_mod_mul_div v (B ^ k) (B * B ^ (half - 1 - k)) (pow_pos B_pos _)
          (Nat.mul_pos B_pos (pow_pos B_pos _)), Nat.mod_mul_right_mod] at hL
        exact hL
      · have hR := ih (len - half) (v / B ^ half) (k - half) (by omega) h.2
        dsimp [digit] at hR ⊢
        rw [Nat.div_div_eq_div_mul, ← pow_add, show half + (k - half) = k by omega] at hR
        exact hR

private def M1 : Nat := 152125131763605
private def M2 : Nat := 1833822011059

private def bitAt (mask idx : Nat) : Bool :=
  (mask / (2 ^ idx)) % 2 == 1

private def hasQNR1 (r : Nat) : Bool :=
  bitAt 38660806374928341274292503084524 (r % 105) ||
  bitAt 11138034673498437266891858553180686361996772 (r % 143) ||
  bitAt 12746459281707735302849066773921167440748259283708916205420915412293451069654587074055938401172972 (r % 323) ||
  bitAt 8047776 (r % 23) ||
  bitAt 204397836 (r % 29) ||
  bitAt 1843574856 (r % 31) ||
  bitAt 41370444132 (r % 37) ||
  bitAt 328519579848 (r % 41)

private def hasQNR2 (r : Nat) : Bool :=
  bitAt 5117392458156 (r % 43) ||
  bitAt 136111353015328 (r % 47) ||
  bitAt 3697175711994156 (r % 53) ||
  bitAt 420134283961986372 (r % 59) ||
  bitAt 642916798280633796 (r % 61) ||
  bitAt 85765845717156641196 (r % 67) ||
  bitAt 2341131200001827039360 (r % 71)

private def hasQNR (d : Nat) : Bool :=
  hasQNR1 (d % M1) || hasQNR2 (d % M2)

private lemma bitAt_sound (q M mask : Nat) (hqpos : 0 < q) (hdvd : q ∣ M)
    (hmask : ∀ x : Nat, x < q → bitAt mask ((x * x) % q) = false)
    (d : Nat) (hb : bitAt mask ((d % M) % q) = true) :
    ¬ ∃ b : Nat, b ^ 2 = d := by
  rintro ⟨b, rfl⟩
  have hmod : (b ^ 2 % M) % q = ((b % q) * (b % q)) % q := by
    rw [Nat.mod_mod_of_dvd _ hdvd, sq, Nat.mul_mod]
  have hx := hmask (b % q) (Nat.mod_lt b hqpos)
  rw [← hmod, hb] at hx
  contradiction

private lemma hasQNR_sound (d : Nat) (h : hasQNR d = true) : ¬ ∃ b : Nat, b ^ 2 = d := by
  unfold hasQNR hasQNR1 hasQNR2 at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | ((((((h | h) | h) | h) | h) | h) | h)
  · exact bitAt_sound 105 M1 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 143 M1 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 323 M1 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 23 M1 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 29 M1 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 31 M1 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 37 M1 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 41 M1 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 43 M2 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 47 M2 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 53 M2 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 59 M2 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 61 M2 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 67 M2 _ (by decide) (by decide) (by decide +kernel) d h
  · exact bitAt_sound 71 M2 _ (by decide) (by decide) (by decide +kernel) d h

private def checkQnrLeaf (Bval : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | len + 1, v =>
    if hasQNR (v % Bval) then checkQnrLeaf Bval len (v / Bval) else false

private def checkQnrTree (Bval : Nat) : Nat → Nat → Nat → Bool
  | 0, len, v => checkQnrLeaf Bval len v
  | d + 1, len, v =>
    if len ≤ 16 then checkQnrLeaf Bval len v
    else
      let half := len / 2
      let splitPow := 1 <<< (half * BITS)
      checkQnrTree Bval d half (v % splitPow) &&
      checkQnrTree Bval d (len - half) (v / splitPow)

private lemma checkQnrLeaf_sound (len v k : Nat)
    (hk : k < len) (h : checkQnrLeaf B len v = true) :
    hasQNR (digit k v) = true := by
  induction len generalizing v k with
  | zero => omega
  | succ len ih =>
    unfold checkQnrLeaf at h
    rw [ite_eq_iff] at h
    rcases h with ⟨hqnr, hrest⟩ | ⟨_, hbad⟩
    · rcases k with _ | k'
      · simpa [digit] using hqnr
      · have hsub := ih (v / B) k' (by omega) hrest
        simpa [digit, pow_succ', Nat.div_div_eq_div_mul] using hsub
    · contradiction

private lemma checkQnrTree_sound (d len v k : Nat)
    (hk : k < len) (h : checkQnrTree B d len v = true) :
    hasQNR (digit k v) = true := by
  induction d generalizing len v k with
  | zero => exact checkQnrLeaf_sound len v k hk h
  | succ d ih =>
    unfold checkQnrTree at h
    split_ifs at h with hle
    · exact checkQnrLeaf_sound len v k hk h
    · set half := len / 2
      have hsplitPow : 1 <<< (half * BITS) = B ^ half := by
        have := shiftLeft_mul_BITS 1 half; rwa [one_mul] at this
      rw [Bool.and_eq_true, hsplitPow] at h
      by_cases hkh : k < half
      · have hL := ih half (v % B ^ half) k hkh h.1
        dsimp [digit] at hL ⊢
        have hsplit : B ^ half = B ^ k * (B * B ^ (half - 1 - k)) := by
          rw [← pow_succ', ← pow_add, show k + (half - 1 - k + 1) = half by omega]
        rw [hsplit, nat_mod_mul_div v (B ^ k) (B * B ^ (half - 1 - k)) (pow_pos B_pos _)
          (Nat.mul_pos B_pos (pow_pos B_pos _)), Nat.mod_mul_right_mod] at hL
        exact hL
      · have hR := ih (len - half) (v / B ^ half) (k - half) (by omega) h.2
        dsimp [digit] at hR ⊢
        rw [Nat.div_div_eq_div_mul, ← pow_add, show half + (k - half) = k by omega] at hR
        exact hR

private def invertModBCap (limit steps : Nat) (E : Nat) : Nat :=
  let lim1 := limit + 1
  let modLim := 1 <<< (lim1 * BITS)
  let rec loop (s : Nat) (stepLen : Nat) (p : Nat) : Nat :=
    match s with
    | 0 => p
    | s' + 1 =>
      let nextLen := min (stepLen * 2) lim1
      let m := if nextLen == lim1 then modLim else 1 <<< (nextLen * BITS)
      let eTrunc := E % m
      let prod := (eTrunc * p) % m
      let factor := (2 + m - prod) % m
      let pNext := (p * factor) % m
      loop s' nextLen pNext
  loop steps 1 1

private def checkBoundSlice (lo hi steps : Nat) : Bool :=
  let E := buildETree hi
  let P := invertModBCap hi steps E
  let slice := P / (1 <<< (lo * BITS))
  ((E * P) % (1 <<< ((hi + 1) * BITS)) == 1) &&
  checkBoundTree B BOUND 20 (hi + 1 - lo) slice

private def checkQnrSlice (lo hi steps : Nat) : Bool :=
  let E := buildETree hi
  let P := invertModBCap hi steps E
  let slice := P / (1 <<< (lo * BITS))
  ((E * P) % (1 <<< ((hi + 1) * BITS)) == 1) &&
  checkQnrTree B 20 (hi + 1 - lo) slice

private lemma inv_of_checkBoundSlice {lo hi steps : Nat}
    (h : checkBoundSlice lo hi steps = true) :
    (buildETree hi * invertModBCap hi steps (buildETree hi)) % (1 <<< ((hi + 1) * BITS)) = 1 := by
  unfold checkBoundSlice at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private lemma digit_of_checkBoundSlice {lo hi steps k : Nat}
    (h : checkBoundSlice lo hi steps = true) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    digit k (invertModBCap hi steps (buildETree hi)) < BOUND := by
  unfold checkBoundSlice at h
  rw [Bool.and_eq_true] at h
  have hsound := checkBoundTree_sound 20 (hi + 1 - lo) _ (k - lo) (by omega) h.2
  dsimp [digit] at hsound ⊢
  have hsh : 1 <<< (lo * BITS) = B ^ lo := by
    have := shiftLeft_mul_BITS 1 lo; rwa [one_mul] at this
  rw [hsh, Nat.div_div_eq_div_mul, ← pow_add, show lo + (k - lo) = k by omega] at hsound
  exact hsound

private lemma inv_of_checkQnrSlice {lo hi steps : Nat}
    (h : checkQnrSlice lo hi steps = true) :
    (buildETree hi * invertModBCap hi steps (buildETree hi)) % (1 <<< ((hi + 1) * BITS)) = 1 := by
  unfold checkQnrSlice at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

private lemma qnr_of_checkQnrSlice {lo hi steps k : Nat}
    (h : checkQnrSlice lo hi steps = true) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    hasQNR (digit k (invertModBCap hi steps (buildETree hi))) = true := by
  unfold checkQnrSlice at h
  rw [Bool.and_eq_true] at h
  have hsound := checkQnrTree_sound 20 (hi + 1 - lo) _ (k - lo) (by omega) h.2
  dsimp [digit] at hsound ⊢
  have hsh : 1 <<< (lo * BITS) = B ^ lo := by
    have := shiftLeft_mul_BITS 1 lo; rwa [one_mul] at this
  rw [hsh, Nat.div_div_eq_div_mul, ← pow_add, show lo + (k - lo) = k by omega] at hsound
  exact hsound

lemma h3_of_oracles
    (hb1 : checkBoundSlice 0 50000 16 = true)
    (hb2 : checkBoundSlice 50001 100000 17 = true)
    (hq1 : checkQnrSlice 5001 30000 15 = true)
    (hq2 : checkQnrSlice 30001 55000 16 = true)
    (hq3 : checkQnrSlice 55001 78000 17 = true)
    (hq4 : checkQnrSlice 78001 100000 17 = true) :
    OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R1_H2_R1.H3 := by
  set P50 := invertModBCap 50000 16 (buildETree 50000)
  set P100 := invertModBCap 100000 17 (buildETree 100000)
  have hinv50 := inv_of_checkBoundSlice hb1
  have hinv100 := inv_of_checkBoundSlice hb2
  have huniq50 := inv_mod_unique 50000 100000 P50 P100 (by omega) (by omega) hinv50 hinv100
  have hbound100 : ∀ k ≤ 100000, digit k P100 < BOUND := by
    intro k hk
    by_cases hk50 : k ≤ 50000
    · rw [← huniq50 k hk50]
      exact digit_of_checkBoundSlice hb1 (Nat.zero_le _) hk50
    · exact digit_of_checkBoundSlice hb2 (by omega) hk
  have hpart := kronecker_digits_eq_partition 100000 P100 le_rfl hinv100 hbound100
  intro k hk1 hk2 ⟨b, _, hsq⟩
  have hqnr : hasQNR (Nat.partitionNumber k) = true := by
    rw [← hpart k hk2]
    by_cases h1 : k ≤ 30000
    · rw [← inv_mod_unique 30000 100000 _ P100 (by omega) le_rfl (inv_of_checkQnrSlice hq1) hinv100 k h1]
      exact qnr_of_checkQnrSlice hq1 (by omega) h1
    · by_cases h2 : k ≤ 55000
      · rw [← inv_mod_unique 55000 100000 _ P100 (by omega) le_rfl (inv_of_checkQnrSlice hq2) hinv100 k h2]
        exact qnr_of_checkQnrSlice hq2 (by omega) h2
      · by_cases h3 : k ≤ 78000
        · rw [← inv_mod_unique 78000 100000 _ P100 (by omega) le_rfl (inv_of_checkQnrSlice hq3) hinv100 k h3]
          exact qnr_of_checkQnrSlice hq3 (by omega) h3
        · rw [← inv_mod_unique 100000 100000 _ P100 le_rfl le_rfl (inv_of_checkQnrSlice hq4) hinv100 k hk2]
          exact qnr_of_checkQnrSlice hq4 (by omega) hk2
  exact hasQNR_sound (Nat.partitionNumber k) hqnr ⟨b, hsq⟩

private theorem ok_bound1 : checkBoundSlice 0 50000 16 = true := by decide +kernel
private theorem ok_bound2 : checkBoundSlice 50001 100000 17 = true := by decide +kernel
private theorem ok_qnr1 : checkQnrSlice 5001 30000 15 = true := by decide +kernel
private theorem ok_qnr2 : checkQnrSlice 30001 55000 16 = true := by decide +kernel
private theorem ok_qnr3 : checkQnrSlice 55001 78000 17 = true := by decide +kernel
private theorem ok_qnr4 : checkQnrSlice 78001 100000 17 = true := by decide +kernel

end OeisA41H3Solve

theorem OMA.solution : OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R1_H2_R1.H3 :=
  OeisA41H3Solve.h3_of_oracles
    OeisA41H3Solve.ok_bound1
    OeisA41H3Solve.ok_bound2
    OeisA41H3Solve.ok_qnr1
    OeisA41H3Solve.ok_qnr2
    OeisA41H3Solve.ok_qnr3
    OeisA41H3Solve.ok_qnr4
