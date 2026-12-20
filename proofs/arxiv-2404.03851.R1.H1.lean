-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2404_03851_R1

open scoped BigOperators

namespace OMA.Proof_arxiv_2404_03851_R1_H1

open OMA.S_arxiv_2404_03851

private lemma constantCoeff_pochhammer {d a m : ℕ} (ha : 1 ≤ a) :
    PowerSeries.constantCoeff (pochhammer d a m) = 1 := by
  unfold pochhammer
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]

private lemma theta_symm (d a m : ℕ) (ha : a ≤ m) :
    theta d (m - a) m = theta d a m := by
  unfold theta
  rw [Nat.sub_sub_self ha, mul_comm]

private lemma card_admissible_eq_zero_of_all_zero {n d : ℕ} (hd : 1 ≤ d)
    (k : Fin (n + 1) → ℕ) (hk : ∀ i, k i = 0) :
    Nat.card {f : Frequencies n d // IsAdmissible k f} = 0 := by
  have hempty : IsEmpty {f : Frequencies n d // IsAdmissible k f} := by
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    have hex : ∃ c₀ : Fin n, ∃ i₀ : Fin d, 0 < (f c₀ i₀).val := by
      by_contra hno
      push Not at hno
      have hzero : (∑ c : Fin n, ∑ i : Fin d, (i.val + 1) * (f c i).val) = 0 := by
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ => ?_
        have h0 : (f c i).val = 0 := Nat.eq_zero_of_le_zero (hno c i)
        simp [h0]
      have hsum := hf.1
      omega
    obtain ⟨c₀, i₀, hpos⟩ := hex
    let a : ℕ := i₀.val + 1
    have ha1 : 1 ≤ a := by omega
    have had : a ≤ d := i₀.isLt
    let r₀ : Fin (2 * n) := ⟨2 * c₀.val + a % 2, by have := c₀.isLt; omega⟩
    let p : Fin (2 * n) → ℤ := fun r => (a : ℤ) + |(r.val : ℤ) - (r₀.val : ℤ)|
    have hp1 : ∀ r : Fin (2 * n), -1 ≤ p r ∧ p r % 2 = (r.val : ℤ) % 2 := by
      intro r
      dsimp only [p]
      constructor
      · have hnn : (0 : ℤ) ≤ |(r.val : ℤ) - (r₀.val : ℤ)| := abs_nonneg _
        omega
      · rcases le_or_gt (r₀.val : ℤ) (r.val : ℤ) with hle | hgt
        · rw [abs_of_nonneg (by omega)]
          have hr₀ : r₀.val = 2 * c₀.val + a % 2 := rfl
          omega
        · rw [abs_of_neg (by omega)]
          have hr₀ : r₀.val = 2 * c₀.val + a % 2 := rfl
          omega
    have hp2 : ∀ r s : Fin (2 * n), r.val + 1 = s.val → |p r - p s| = 1 := by
      intro r s hrs
      dsimp only [p]
      rcases lt_or_ge r.val r₀.val with hlt | hge
      · rw [abs_of_neg (by omega : (r.val : ℤ) - (r₀.val : ℤ) < 0),
          abs_of_nonpos (by omega : (s.val : ℤ) - (r₀.val : ℤ) ≤ 0)]
        rw [show (a : ℤ) + -((r.val : ℤ) - (r₀.val : ℤ)) -
            ((a : ℤ) + -((s.val : ℤ) - (r₀.val : ℤ))) = 1 by omega]
        norm_num
      · rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (r.val : ℤ) - (r₀.val : ℤ)),
          abs_of_nonneg (by omega : (0 : ℤ) ≤ (s.val : ℤ) - (r₀.val : ℤ))]
        rw [show (a : ℤ) + ((r.val : ℤ) - (r₀.val : ℤ)) -
            ((a : ℤ) + ((s.val : ℤ) - (r₀.val : ℤ))) = -1 by omega]
        norm_num
    have hbound := hf.2 p hp1 hp2
    have hrhs0 : (∑ c : Fin (n + 1), k c) = 0 := Finset.sum_eq_zero fun c _ => hk c
    have hsingle : entry k f r₀ (p r₀) ≤ ∑ r : Fin (2 * n), entry k f r (p r) :=
      Finset.single_le_sum (f := fun r : Fin (2 * n) => entry k f r (p r))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀)
    have hpr₀ : p r₀ = (a : ℤ) := by
      dsimp only [p]
      simp
    have hentry : entry k f r₀ (p r₀) = (f c₀ i₀).val := by
      rw [hpr₀]
      unfold entry
      dsimp only
      have hdiv : (⟨r₀.val / 2, by have := r₀.isLt; omega⟩ : Fin n) = c₀ := by
        ext
        have hr₀ : r₀.val = 2 * c₀.val + a % 2 := rfl
        dsimp
        omega
      have hne1 : (a : ℤ) ≠ -1 := by omega
      have hne0 : (a : ℤ) ≠ 0 := by omega
      have hcond : 0 < (a : ℤ) ∧ (a : ℤ).toNat ≤ d := by
        refine ⟨by omega, ?_⟩
        simpa using had
      rw [if_neg hne1, if_neg hne0, dif_pos hcond, hdiv]
      have hidx : (⟨(a : ℤ).toNat - 1, by omega⟩ : Fin d) = i₀ := by
        ext
        simp [a]
      rw [hidx]
    omega
  exact Nat.card_of_isEmpty

private lemma height_eq_of_all_zero {n : ℕ} (k : Fin (n + 1) → ℕ) (hk : ∀ i, k i = 0)
    (i : Fin n) : height k i = n - i.val := by
  unfold height
  have hsum : (∑ j : Fin (n + 1), if i.val < j.val then k j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hk j]
  rw [hsum, zero_add]

private lemma prod_theta_single (n d : ℕ) :
    (∏ i : Fin n, theta d (n - i.val) (2 * n + 1)) =
      ∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1) := by
  refine Finset.prod_bij (fun (i : Fin n) _ => n - i.val) ?_ ?_ ?_ ?_
  · intro i _
    have hi := i.isLt
    simp only [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ heq
    have h1 := i₁.isLt
    have h2 := i₂.isLt
    exact Fin.ext (by omega)
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    refine ⟨⟨n - r, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp
    omega
  · intro _ _
    rfl

private lemma prod_pairs_reindex (n : ℕ) (F : ℕ → ℕ → PowerSeries ℚ) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), F (n - i.val) (n - j.val)) =
      ∏ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.2 < p.1), F p.1 p.2 := by
  have h1 :
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), F (n - i.val) (n - j.val)) =
        ∏ q ∈ ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun q => q.1 < q.2),
          F (n - q.1.val) (n - q.2.val) := by
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_filter]
  rw [h1]
  refine Finset.prod_bij (fun (q : Fin n × Fin n) _ => (n - q.1.val, n - q.2.val)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hq ⊢
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have hlt : q.1.val < q.2.val := hq
    omega
  · intro q₁ _ q₂ _ heq
    have h11 := q₁.1.isLt
    have h12 := q₁.2.isLt
    have h21 := q₂.1.isLt
    have h22 := q₂.2.isLt
    have he1 : n - q₁.1.val = n - q₂.1.val := congrArg Prod.fst heq
    have he2 : n - q₁.2.val = n - q₂.2.val := congrArg Prod.snd heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine ⟨(⟨n - p.1, by omega⟩, ⟨n - p.2, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      show n - p.1 < n - p.2
      omega
    · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro _ _
    rfl

private lemma prod_theta_diff (n d : ℕ) :
    (∏ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.2 < p.1),
        theta d (p.1 - p.2) (2 * n + 1)) =
      ∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1) ^ (n - r) := by
  set S := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.2 < p.1)
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 - p.2)
    (t := Finset.Icc 1 n)]
  · refine Finset.prod_congr rfl fun r hr => ?_
    simp only [Finset.mem_Icc] at hr
    have hconst :
        (∏ p ∈ S.filter (fun p => p.1 - p.2 = r), theta d (p.1 - p.2) (2 * n + 1)) =
          ∏ _p ∈ S.filter (fun p => p.1 - p.2 = r), theta d r (2 * n + 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.prod_const]
    congr 1
    have hcard :
        (S.filter (fun p => p.1 - p.2 = r)).card = (Finset.Icc 1 (n - r)).card := by
      refine Finset.card_bij (fun (p : ℕ × ℕ) _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        omega
      · intro p hp q hq heq
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
        exact Prod.ext (by omega) heq
      · intro b hb
        simp only [Finset.mem_Icc] at hb
        refine ⟨(b + r, b), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
    rw [hcard, Nat.card_Icc]
    omega
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega

private lemma prod_theta_sum (n d : ℕ) :
    (∏ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.2 < p.1),
        theta d (p.1 + p.2) (2 * n + 1)) =
      ∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1) ^ (r - 1) := by
  set S := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.2 < p.1)
  have hfold :
      (∏ p ∈ S, theta d (p.1 + p.2) (2 * n + 1)) =
        ∏ p ∈ S, theta d (min (p.1 + p.2) (2 * n + 1 - (p.1 + p.2))) (2 * n + 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    by_cases hle : p.1 + p.2 ≤ 2 * n + 1 - (p.1 + p.2)
    · rw [min_eq_left hle]
    · rw [min_eq_right (by omega), theta_symm d (p.1 + p.2) (2 * n + 1) (by omega)]
  rw [hfold, ← Finset.prod_fiberwise_of_maps_to
    (g := fun p : ℕ × ℕ => min (p.1 + p.2) (2 * n + 1 - (p.1 + p.2)))
    (t := Finset.Icc 1 n)]
  · refine Finset.prod_congr rfl fun r hr => ?_
    simp only [Finset.mem_Icc] at hr
    have hconst :
        (∏ p ∈ S.filter (fun p => min (p.1 + p.2) (2 * n + 1 - (p.1 + p.2)) = r),
            theta d (min (p.1 + p.2) (2 * n + 1 - (p.1 + p.2))) (2 * n + 1)) =
          ∏ _p ∈ S.filter (fun p => min (p.1 + p.2) (2 * n + 1 - (p.1 + p.2)) = r),
            theta d r (2 * n + 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hconst, Finset.prod_const]
    congr 1
    set F1 := S.filter (fun p => p.1 + p.2 = r)
    set F2 := S.filter (fun p => p.1 + p.2 = 2 * n + 1 - r)
    have hunion :
        S.filter (fun p => min (p.1 + p.2) (2 * n + 1 - (p.1 + p.2)) = r) = F1 ∪ F2 := by
      ext p
      simp only [F1, F2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc]
      omega
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [F1, F2, Finset.mem_filter] at hp1 hp2
      omega
    have hcard1 : F1.card = (Finset.Icc 1 ((r - 1) / 2)).card := by
      refine Finset.card_bij (fun (p : ℕ × ℕ) _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [F1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        omega
      · intro p hp q hq heq
        simp only [F1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
        exact Prod.ext (by omega) heq
      · intro b hb
        simp only [Finset.mem_Icc] at hb
        refine ⟨(r - b, b), ?_, rfl⟩
        simp only [F1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
    have hcard2 : F2.card = (Finset.Ico (n + 1 - r) (n + 1 - r + r / 2)).card := by
      refine Finset.card_bij (fun (p : ℕ × ℕ) _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [F2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_Ico] at hp ⊢
        omega
      · intro p hp q hq heq
        simp only [F2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
        exact Prod.ext (by omega) heq
      · intro b hb
        simp only [Finset.mem_Ico] at hb
        refine ⟨(2 * n + 1 - r - b, b), ?_, rfl⟩
        simp only [F2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2, Nat.card_Icc, Nat.card_Ico]
    omega
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega

private lemma prod_pochhammer_full (d m : ℕ) (hm : 1 ≤ m) :
    (∏ a ∈ Finset.Icc 1 m, pochhammer d a m) =
      ∏ t ∈ Finset.Icc 1 (m * (d + 1)), (1 - (PowerSeries.X : PowerSeries ℚ) ^ t) := by
  unfold pochhammer
  rw [← Finset.prod_product']
  refine Finset.prod_bij (fun (p : ℕ × ℕ) _ => p.1 + m * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    constructor
    · omega
    · nlinarith
  · intro p hp q hq heq
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp hq
    have hp2 : p.2 = q.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : m * (p.2 + 1) ≤ m * q.2 := Nat.mul_le_mul_left m hlt
        nlinarith
      · have h1 : m * (q.2 + 1) ≤ m * p.2 := Nat.mul_le_mul_left m hgt
        nlinarith
    exact Prod.ext (by nlinarith) hp2
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    let a : ℕ := (t - 1) % m + 1
    let j : ℕ := (t - 1) / m
    have hmod : (t - 1) % m < m := Nat.mod_lt (t - 1) (by omega)
    have hdiv : j < d + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [mul_comm]
      omega
    have hdm : m * j + (t - 1) % m = t - 1 := Nat.div_add_mod (t - 1) m
    refine ⟨(a, j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, hdiv⟩
    · dsimp only [a]
      omega
  · intro _ _
    rfl

private lemma prod_one_sub_X_pow_split (d m : ℕ) (hm : 1 ≤ m) :
    (∏ t ∈ Finset.Icc 1 (m * (d + 1)), (1 - (PowerSeries.X : PowerSeries ℚ) ^ t)) =
      pochhammer d 1 1 *
        ∏ t ∈ Finset.Icc (d + 2) (m * (d + 1)), (1 - (PowerSeries.X : PowerSeries ℚ) ^ t) := by
  have hunion :
      Finset.Icc 1 (m * (d + 1)) = Finset.Icc 1 (d + 1) ∪ Finset.Icc (d + 2) (m * (d + 1)) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Icc]
    have hle : d + 1 ≤ m * (d + 1) := by nlinarith
    omega
  have hdisj : Disjoint (Finset.Icc 1 (d + 1)) (Finset.Icc (d + 2) (m * (d + 1))) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  unfold pochhammer
  symm
  refine Finset.prod_bij (fun (j : ℕ) _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ _ j₂ _ heq
    omega
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    simp [Nat.add_comm]

private lemma pochhammer_mul_prod_theta (n d : ℕ) :
    pochhammer d (2 * n + 1) (2 * n + 1) * (∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1)) =
      ∏ a ∈ Finset.Icc 1 (2 * n + 1), pochhammer d a (2 * n + 1) := by
  set m := 2 * n + 1
  have htheta :
      (∏ r ∈ Finset.Icc 1 n, theta d r m) =
        (∏ r ∈ Finset.Icc 1 n, pochhammer d r m) *
          (∏ r ∈ Finset.Icc 1 n, pochhammer d (m - r) m) := by
    simp only [theta, Finset.prod_mul_distrib]
  have hupper :
      (∏ r ∈ Finset.Icc 1 n, pochhammer d (m - r) m) =
        ∏ a ∈ Finset.Icc (n + 1) (2 * n), pochhammer d a m := by
    refine Finset.prod_bij (fun (r : ℕ) _ => m - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Icc] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_Icc] at hr₁ hr₂
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      exact ⟨m - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have hunion1 : Finset.Icc 1 (2 * n) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc] at ha1 ha2
    omega
  have hinsert : Finset.Icc 1 m = insert m (Finset.Icc 1 (2 * n)) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : m ∉ Finset.Icc 1 (2 * n) := by
    simp only [Finset.mem_Icc]
    omega
  rw [htheta, hupper, ← Finset.prod_union hdisj1, ← hunion1, hinsert,
    Finset.prod_insert hnotmem]

private lemma productSide_all_zero {n : ℕ} (d : ℕ) (k : Fin (n + 1) → ℕ)
    (hk : ∀ i, k i = 0) :
    productSide d k =
      (∏ t ∈ Finset.Icc (d + 2) ((2 * n + 1) * (d + 1)),
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ t)) ^ n := by
  unfold productSide
  have hksum : (∑ i : Fin (n + 1), k i) = 0 := Finset.sum_eq_zero fun i _ => hk i
  have hm : 2 * (∑ i : Fin (n + 1), k i) + 2 * n + 1 = 2 * n + 1 := by rw [hksum]; omega
  dsimp only
  rw [hm]
  simp_rw [height_eq_of_all_zero k hk]
  rw [prod_theta_single, prod_pairs_reindex n
    (fun a b => theta d (a - b) (2 * n + 1) * theta d (a + b) (2 * n + 1)),
    Finset.prod_mul_distrib, prod_theta_diff, prod_theta_sum]
  have hcombine :
      (∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1)) *
        ((∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1) ^ (n - r)) *
          (∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1) ^ (r - 1))) =
        (∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1)) ^ n := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r hr => ?_
    simp only [Finset.mem_Icc] at hr
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  rw [mul_assoc, hcombine, ← mul_pow]
  congr 1
  have hmul_assoc :
      pochhammer d (2 * n + 1) (2 * n + 1) * PowerSeries.invOfUnit (pochhammer d 1 1) 1 *
        (∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1)) =
      (pochhammer d (2 * n + 1) (2 * n + 1) * (∏ r ∈ Finset.Icc 1 n, theta d r (2 * n + 1))) *
        PowerSeries.invOfUnit (pochhammer d 1 1) 1 := by ring
  rw [hmul_assoc, pochhammer_mul_prod_theta, prod_pochhammer_full d (2 * n + 1) (by omega),
    prod_one_sub_X_pow_split d (2 * n + 1) (by omega)]
  have hinv :
      pochhammer d 1 1 * PowerSeries.invOfUnit (pochhammer d 1 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit (pochhammer d 1 1) 1
      (by simpa using constantCoeff_pochhammer (d := d) (a := 1) (m := 1) le_rfl)
  calc
    pochhammer d 1 1 *
        (∏ t ∈ Finset.Icc (d + 2) ((2 * n + 1) * (d + 1)),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ t)) *
        PowerSeries.invOfUnit (pochhammer d 1 1) 1
      = (pochhammer d 1 1 * PowerSeries.invOfUnit (pochhammer d 1 1) 1) *
          (∏ t ∈ Finset.Icc (d + 2) ((2 * n + 1) * (d + 1)),
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ t)) := by ring
    _ = ∏ t ∈ Finset.Icc (d + 2) ((2 * n + 1) * (d + 1)),
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ t) := by rw [hinv, one_mul]

private lemma coeff_eq_zero_mul {d : ℕ} {f g : PowerSeries ℚ}
    (hf : ∀ r, 1 ≤ r → r ≤ d → PowerSeries.coeff r f = 0)
    (hg : ∀ r, 1 ≤ r → r ≤ d → PowerSeries.coeff r g = 0) :
    ∀ r, 1 ≤ r → r ≤ d → PowerSeries.coeff r (f * g) = 0 := by
  intro r hr1 hrd
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hadd : p.1 + p.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
  · rw [hg p.2 (by omega) (by omega), mul_zero]
  · rw [hf p.1 hpos (by omega), zero_mul]

private lemma coeff_eq_zero_pow {d n : ℕ} {f : PowerSeries ℚ}
    (hf : ∀ r, 1 ≤ r → r ≤ d → PowerSeries.coeff r f = 0) :
    ∀ r, 1 ≤ r → r ≤ d → PowerSeries.coeff r (f ^ n) = 0 := by
  induction n with
  | zero =>
    intro r hr1 _
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
  | succ m ih =>
    rw [pow_succ]
    exact coeff_eq_zero_mul ih hf

private lemma coeff_eq_zero_prod {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, ∀ r, 1 ≤ r → r ≤ d → PowerSeries.coeff r (f i) = 0) :
    ∀ r, 1 ≤ r → r ≤ d → PowerSeries.coeff r (∏ i ∈ s, f i) = 0 := by
  induction s using Finset.cons_induction with
  | empty =>
    intro r hr1 _
    rw [Finset.prod_empty, PowerSeries.coeff_one, if_neg (by omega)]
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact coeff_eq_zero_mul (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

end OMA.Proof_arxiv_2404_03851_R1_H1

theorem OMA.solution : OMA.R_arxiv_2404_03851_R1.H1 := by
  intro n k d _ hd hk
  open OMA.Proof_arxiv_2404_03851_R1_H1 in
  have hlhs : Nat.card {f : OMA.S_arxiv_2404_03851.Frequencies n d //
      OMA.S_arxiv_2404_03851.IsAdmissible k f} = 0 :=
    card_admissible_eq_zero_of_all_zero (by omega) k hk
  rw [hlhs, Nat.cast_zero, productSide_all_zero d k hk]
  symm
  refine coeff_eq_zero_pow ?_ d (by omega) le_rfl
  refine coeff_eq_zero_prod _ d _ fun t ht r hr1 hrd => ?_
  simp only [Finset.mem_Icc] at ht
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, if_neg (by omega),
    if_neg (by omega), sub_zero]
