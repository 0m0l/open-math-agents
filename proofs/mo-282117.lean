import OMAStatements.S_mo_282117

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_282117

noncomputable def oma_P (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N).product (Finset.range (N + 1))).filter (fun p => p.2 ≤ p.1)

noncomputable def oma_H (N : ℕ) (ε x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => |(n : ℝ) * x - (round ((n : ℝ) * x) : ℝ)| ≤ ε)

lemma oma_memH {N : ℕ} {ε x : ℝ} {n : ℕ} : n ∈ oma_H N ε x ↔
    1 ≤ n ∧ n ≤ N ∧ |(n : ℝ) * x - (round ((n : ℝ) * x) : ℝ)| ≤ ε := by
  simp [oma_H, and_assoc]

lemma oma_count (N : ℕ) (ε x : ℝ) : hitCount N ε x = (oma_H N ε x).card := by
  unfold hitCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  exact oma_memH.symm

lemma oma_card_le (N : ℕ) (ε x : ℝ) : hitCount N ε x ≤ N := by
  rw [oma_count]
  have h : oma_H N ε x ⊆ Finset.Icc 1 N := fun _ hn =>
    Finset.mem_Icc.mpr ⟨(oma_memH.mp hn).1,(oma_memH.mp hn).2.1⟩
  simpa [Nat.card_Icc] using Finset.card_le_card h

lemma oma_memP {N : ℕ} {p : ℕ × ℕ} : p ∈ oma_P N ↔ 1 ≤ p.1 ∧ p.1 ≤ N ∧ p.2 ≤ p.1 := by
  unfold oma_P
  rw [Finset.mem_filter]
  change p ∈ (Finset.Icc 1 N ×ˢ Finset.range (N+1)) ∧ _ ↔ _
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  omega

noncomputable def oma_A (δ : ℝ) (p : ℕ × ℕ) : Set ℝ :=
  Set.Icc (((p.2 : ℝ) - δ) / (p.1 : ℝ)) (((p.2 : ℝ) + δ) / (p.1 : ℝ))

lemma oma_memA {δ x : ℝ} {p : ℕ × ℕ} (hp : 0 < p.1) : x ∈ oma_A δ p ↔
    |(p.1 : ℝ) * x - (p.2 : ℝ)| ≤ δ := by
  have h : 0 < (p.1 : ℝ) := by exact_mod_cast hp
  simp only [oma_A, Set.mem_Icc, div_le_iff₀ h, le_div_iff₀ h, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

lemma oma_round_nat {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ m : ℕ, round ((n : ℝ)*x) = (m : ℤ) ∧ m ≤ n := by
  rcases hx with ⟨hx₀,hx₁⟩
  have hy₀ : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx₀
  have hy₁ : (n : ℝ) * x ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) hx₁
  have hr₀ : (0 : ℤ) ≤ round ((n : ℝ) * x) := by
    have hh := sub_half_lt_round ((n : ℝ) * x)
    by_contra! hh'
    have hi : round ((n : ℝ) * x) ≤ (-1 : ℤ) := by omega
    linarith [show (round ((n : ℝ) * x) : ℝ) ≤ -1 by exact_mod_cast hi]
  have hr₁ : round ((n : ℝ) * x) ≤ (n : ℤ) := by
    have hh := round_le_add_half ((n : ℝ) * x)
    by_contra! hh'
    have hi : (n : ℤ) + 1 ≤ round ((n : ℝ) * x) := by omega
    linarith [show (n : ℝ) + 1 ≤ (round ((n : ℝ) * x) : ℝ) by exact_mod_cast hi]
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le hr₀
  exact ⟨m,hm,by omega⟩

lemma oma_round_hit {N : ℕ} {ε x : ℝ} {n : ℕ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    n ∈ oma_H N ε x ↔ ∃ m : ℕ, (n,m) ∈ oma_P N ∧ x ∈ oma_A (min ε (1/2)) (n,m) := by
  constructor
  · intro h
    rcases oma_memH.mp h with ⟨hn,hN,he⟩
    obtain ⟨m,hm,hmn⟩ := oma_round_nat (n := n) hx
    refine ⟨m, oma_memP.mpr ⟨hn,hN,hmn⟩, (oma_memA (p := (n,m)) hn).mpr ?_⟩
    have hmin := le_min he (abs_sub_round ((n : ℝ) * x))
    simpa [hm] using hmin
  · rintro ⟨m,hp,hm⟩
    rcases oma_memP.mp hp with ⟨hn,hN,_⟩
    have ha := (oma_memA (p := (n,m)) hn).mp hm
    have h := round_le ((n : ℝ) * x) (m : ℤ)
    push_cast at h
    exact oma_memH.mpr ⟨hn,hN,h.trans (ha.trans (min_le_left _ _))⟩

lemma oma_ae_abs (r : ℝ) : ∀ᵐ x : ℝ ∂volume, ∀ n m : ℕ, 0 < n → |(n : ℝ)*x - (m : ℝ)| ≠ r := by
  simp only [ae_all_iff]
  intro n m hn
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have e (z : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ z := by simp [ae_iff]
  filter_upwards [e (((m : ℝ)+r)/(n : ℝ)), e (((m : ℝ)-r)/(n : ℝ))] with x hx hy he
  rcases le_total 0 ((n : ℝ)*x - (m : ℝ)) with hz|hz
  · rw [abs_of_nonneg hz] at he
    exact hx ((eq_div_iff h.ne').mpr (by linarith))
  · rw [abs_of_nonpos hz] at he
    exact hy ((eq_div_iff h.ne').mpr (by linarith))

noncomputable def oma_G (N : ℕ) (δ x : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (oma_P N).filter (fun p => x ∈ oma_A δ p)

lemma oma_memG {N : ℕ} {δ x : ℝ} {p : ℕ × ℕ} : p ∈ oma_G N δ x ↔ p ∈ oma_P N ∧ x ∈ oma_A δ p := by
  simp [oma_G]

lemma oma_subG (N : ℕ) (δ x : ℝ) : oma_G N δ x ⊆ oma_P N := fun _ hp => (oma_memG.mp hp).1

lemma oma_cardG {N : ℕ} {ε x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hh : ∀ n m : ℕ, 0 < n → |(n : ℝ)*x-(m : ℝ)| ≠ 1/2) :
    (oma_G N (min ε (1/2)) x).card = hitCount N ε x := by
  classical
  have hi : (oma_G N (min ε (1/2)) x).image Prod.fst = oma_H N ε x := by
    ext n
    constructor
    · intro hn
      rcases Finset.mem_image.mp hn with ⟨⟨a,b⟩,h,rfl⟩
      exact (oma_round_hit hx).mpr ⟨b, oma_memG.mp h⟩
    · intro hn
      rcases (oma_round_hit hx).mp hn with ⟨m,hm⟩
      exact Finset.mem_image.mpr ⟨(n,m), oma_memG.mpr hm,rfl⟩
  rw [oma_count, ← hi, Finset.card_image_of_injOn]
  rintro ⟨n,m⟩ hp ⟨n',m'⟩ hp' e
  change n = n' at e
  subst n'
  obtain ⟨hp,hxm⟩ := oma_memG.mp hp
  obtain ⟨hp',hxm'⟩ := oma_memG.mp hp'
  have hn : 0 < n := (oma_memP.mp hp).1
  have a (j : ℕ) (hj : x ∈ oma_A (min ε (1/2)) (n,j)) : |(n : ℝ)*x-(j : ℝ)| < 1/2 :=
    lt_of_le_of_ne (((oma_memA hn).mp hj).trans (min_le_right _ _)) (hh n j hn)
  have hdist : |(m : ℝ) - (m' : ℝ)| < 1 := by
    rw [show (m : ℝ) - (m' : ℝ) = -((n : ℝ)*x-(m : ℝ)) + ((n : ℝ)*x-(m' : ℝ)) by ring]
    exact (abs_add_le _ _).trans_lt (by rw [abs_neg]; linarith [a m hxm, a m' hxm'])
  have h : |(m : ℤ) - (m' : ℤ)| < 1 := by exact_mod_cast hdist
  have := abs_lt.mp h
  congr 1
  omega

noncomputable def oma_coeff (k j : ℕ) : ℝ :=
  if k = 0 then (if j = 0 then 1 else 0)
  else if k ≤ j then (-1 : ℝ) ^ (j - k) * (Nat.choose (j - 1) (k - 1) : ℝ) else 0

lemma oma_coeff_succ (k j : ℕ) : oma_coeff (k+1) j + oma_coeff (k+1) (j+1) = oma_coeff k j := by
  cases k with
  | zero =>
    cases j with
    | zero => norm_num [oma_coeff]
    | succ j => simp [oma_coeff, pow_succ]
  | succ k =>
    by_cases h : j ≤ k
    · have h₁ : ¬ k+1 ≤ j := by omega
      have h₂ : ¬ k+1+1 ≤ j+1 := by omega
      have h₃ : ¬ k+1+1 ≤ j := by omega
      simp only [oma_coeff, Nat.succ_ne_zero, if_false, h₁, h₂, h₃, add_zero]
    · by_cases h' : j = k+1
      · subst j
        simp [oma_coeff, show ¬ k+1+1 ≤ k+1 by omega]
      · have h₁ : k+1+1 ≤ j := by omega
        have h₂ : k+1+1 ≤ j+1 := by omega
        have h₃ : k+1 ≤ j := by omega
        simp only [oma_coeff, Nat.succ_ne_zero, if_false, h₁, h₂, h₃, if_true,
          Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        have hc : j.choose (k+1) = (j-1).choose k + (j-1).choose (k+1) :=
          (congrArg (fun n => n.choose (k+1)) (show j = j-1+1 by omega)).trans (Nat.choose_succ_succ _ _)
        rw [hc, Nat.cast_add, show j - (k + 1) = j - (k + 1 + 1) + 1 by omega, pow_succ]
        ring

lemma oma_sum_coeff {α : Type} (s : Finset α) (k : ℕ) :
    ∑ u ∈ s.powerset, oma_coeff k u.card = if k ≤ s.card then 1 else 0 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => by_cases h : k = 0 <;> simp [oma_coeff, h]
  | insert a s ha ih =>
    cases k with
    | zero => simp [oma_coeff, Finset.sum_ite_eq', Finset.card_eq_zero]
    | succ k =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · have he : ∑ u ∈ s.powerset, oma_coeff (k+1) (insert a u).card =
              ∑ u ∈ s.powerset, oma_coeff (k+1) (u.card+1) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hu h))]
        rw [he, ← Finset.sum_add_distrib]
        simp_rw [oma_coeff_succ]
        rw [ih, Finset.card_insert_of_notMem ha]
        simp
      · intro u hu v hv e
        have h₁ : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
        have h₂ : a ∉ v := fun h => ha (Finset.mem_powerset.mp hv h)
        simpa [h₁, h₂] using congrArg (Finset.erase · a) e
      · rw [Finset.disjoint_left]
        intro u hu hv
        rcases Finset.mem_image.mp hv with ⟨v,hv,rfl⟩
        exact ha (Finset.mem_powerset.mp hu (Finset.mem_insert_self _ _))

lemma oma_sum_trunc {α : Type} (s : Finset α) (N k : ℕ) (hs : s.card ≤ N) (hk : 0 < k) :
    (∑ j ∈ Finset.Icc k N, ∑ _u ∈ s.powersetCard j, oma_coeff k j) = if k ≤ s.card then 1 else 0 := by
  classical
  rw [← oma_sum_coeff s k, ← Finset.sum_filter_add_sum_filter_not (s := s.powerset)
    (p := fun u => u.card ∈ Finset.Icc k N)]
  rw [← Finset.sum_fiberwise_eq_sum_filter' s.powerset (Finset.Icc k N) Finset.card (oma_coeff k)]
  have h (j : ℕ) : s.powerset.filter (fun u => u.card = j) = s.powersetCard j := by
    ext u
    simp [Finset.mem_powersetCard]
  simp_rw [h]
  suffices ∑ u ∈ s.powerset.filter (fun u => u.card ∉ Finset.Icc k N), oma_coeff k u.card = 0 by rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro u hu
  obtain ⟨hu, hn⟩ := Finset.mem_filter.mp hu
  have hle := (Finset.card_le_card (Finset.mem_powerset.mp hu)).trans hs
  have hku : ¬ k ≤ u.card := fun h => hn (Finset.mem_Icc.mpr ⟨h,hle⟩)
  simp [oma_coeff, hk.ne', hku]

noncomputable def oma_B (δ : ℝ) (s : Finset (ℕ × ℕ)) : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ p ∈ s, x ∈ oma_A δ p}

lemma oma_measB (δ : ℝ) (s : Finset (ℕ × ℕ)) : MeasurableSet (oma_B δ s) := by
  rw [show oma_B δ s = Set.Icc (0 : ℝ) 1 ∩ ⋂ p ∈ s, oma_A δ p by ext x; simp [oma_B]]
  exact measurableSet_Icc.inter (MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ => measurableSet_Icc)

lemma oma_finite {s : Set ℝ} (hs : s ⊆ Set.Icc (0 : ℝ) 1) : volume s ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (measure_mono hs)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

lemma oma_volB (δ : ℝ) (s : Finset (ℕ × ℕ)) (hs : ∀ p ∈ s, p.1 ≠ 0) :
    volume.real (oma_B δ s) = intersectionLength δ s := by
  let u := insert ((0,0) : ℕ × ℕ) s
  have hu : u.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let hi (p : ℕ × ℕ) := if p.1 = 0 then 1 else ((p.2 : ℝ)+δ)/(p.1 : ℝ)
  let lo (p : ℕ × ℕ) := if p.1 = 0 then 0 else ((p.2 : ℝ)-δ)/(p.1 : ℝ)
  change volume.real (oma_B δ s) = max 0 (u.inf' hu hi - u.sup' hu lo)
  have h : oma_B δ s = Set.Icc (u.sup' hu lo) (u.inf' hu hi) := by
    ext x
    simp only [oma_B, Set.mem_ofPred_eq, Set.mem_Icc, Finset.sup'_le_iff, Finset.le_inf'_iff]
    simp only [u, Finset.mem_insert, forall_eq_or_imp, hi, lo, if_true]
    constructor
    · rintro ⟨⟨hx₀,hx₁⟩,hx⟩
      exact ⟨⟨hx₀,fun p hp => by simpa [hs p hp, oma_A] using (hx p hp).1⟩,
        ⟨hx₁,fun p hp => by simpa [hs p hp, oma_A] using (hx p hp).2⟩⟩
    · rintro ⟨⟨hx₀,hxlo⟩,⟨hx₁,hxhi⟩⟩
      exact ⟨⟨hx₀,hx₁⟩,fun p hp =>
        ⟨by simpa [hs p hp] using hxlo p hp, by simpa [hs p hp] using hxhi p hp⟩⟩
  rw [h, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]

lemma oma_int_ind {s : Set ℝ} (hm : MeasurableSet s) (hf : volume s ≠ ⊤) (c : ℝ) :
    Integrable (s.indicator (fun _ => c)) :=
  (integrableOn_const hf (by simp)).integrable_indicator hm

lemma oma_memB {N : ℕ} {δ x : ℝ} {s : Finset (ℕ × ℕ)} (hs : s ⊆ oma_P N) :
    x ∈ oma_B δ s ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ s ⊆ oma_G N δ x := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro p hp
    exact oma_memG.mpr ⟨hs hp,h.2 p hp⟩
  · intro h
    exact ⟨h.1,fun p hp => (oma_memG.mp (h.2 hp)).2⟩

noncomputable def oma_TG (N : ℕ) (δ : ℝ) (k : ℕ) : Set ℝ :=
  ⋃ s ∈ (oma_P N).powersetCard k, oma_B δ s

lemma oma_memTG {N k : ℕ} {δ x : ℝ} : x ∈ oma_TG N δ k ↔
    x ∈ Set.Icc (0 : ℝ) 1 ∧ k ≤ (oma_G N δ x).card := by
  simp only [oma_TG, Set.mem_iUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨s,⟨hs, rfl⟩, hx⟩
    obtain ⟨hx, hg⟩ := (oma_memB hs).mp hx
    exact ⟨hx, Finset.card_le_card hg⟩
  · rintro ⟨hx,hk⟩
    obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq hk
    have hp := hs.trans (oma_subG N δ x)
    exact ⟨s,⟨hp,he⟩,(oma_memB hp).mpr ⟨hx,hs⟩⟩

lemma oma_ind_sum (N j : ℕ) (δ x c : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑ u ∈ (oma_P N).powersetCard j, (oma_B δ u).indicator (fun _ => c) x) =
      ∑ _u ∈ (oma_G N δ x).powersetCard j, c := by
  classical
  have he : ((oma_P N).powersetCard j).filter (fun u => u ⊆ oma_G N δ x) = (oma_G N δ x).powersetCard j := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (oma_subG N δ x),h.2⟩,h.1⟩⟩
  rw [← he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  simp [Set.indicator, oma_memB (Finset.mem_powersetCard.mp hu).1, hx]

lemma oma_general (N : ℕ) (ε : ℝ) (k : ℕ) (hk : 0 < k) :
    (volume {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ k ≤ hitCount N ε x}).toReal = intervalTail N ε k := by
  classical
  let δ : ℝ := min ε (1/2)
  let T := oma_TG N δ k
  have hmT : MeasurableSet T := MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => oma_measB _ s
  have ha : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ k ≤ hitCount N ε x} =ᵐ[(volume : Measure ℝ)] T := by
    filter_upwards [oma_ae_abs (1/2)] with x hx
    apply propext
    change (x ∈ Set.Icc (0 : ℝ) 1 ∧ k ≤ hitCount N ε x) ↔ x ∈ T
    rw [oma_memTG]
    exact and_congr_right (fun hc => by rw [oma_cardG hc hx])
  rw [measure_congr ha]
  change volume.real T = _
  have hi : (∫ x : ℝ, T.indicator (fun _ => (1 : ℝ)) x) = volume.real T := by
    rw [integral_indicator_const _ hmT, smul_eq_mul, mul_one]
  rw [← hi]
  let f (j : ℕ) (u : Finset (ℕ × ℕ)) := (oma_B δ u).indicator (fun _ => oma_coeff k j)
  have he : T.indicator (fun _ => (1 : ℝ)) =ᵐ[(volume : Measure ℝ)]
      (fun x => ∑ j ∈ Finset.Icc k N, ∑ u ∈ (oma_P N).powersetCard j, f j u x) := by
    filter_upwards [oma_ae_abs (1/2)] with x hx
    by_cases hb : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [f, oma_ind_sum _ _ _ _ _ hb]
      rw [oma_sum_trunc _ N k (by rw [oma_cardG (N := N) hb hx]; exact oma_card_le N ε x) hk]
      simp [Set.indicator, T, oma_memTG, hb]
    · have ht : x ∉ T := fun ht => hb (oma_memTG.mp ht).1
      have hu (u : Finset (ℕ × ℕ)) : x ∉ oma_B δ u := fun ht => hb ht.1
      simp [Set.indicator, ht, f, hu]
  rw [integral_congr_ae he]
  have hf (j u) : Integrable (f j u) := oma_int_ind (oma_measB δ u) (oma_finite (fun _ h => h.1)) _
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun u _ => hf j u))]
  unfold intervalTail
  change (∑ j ∈ Finset.Icc k N, ∫ x : ℝ, ∑ u ∈ (oma_P N).powersetCard j, f j u x) =
    ∑ j ∈ Finset.Icc k N, (-1 : ℝ)^(j-k) * (Nat.choose (j-1) (k-1) : ℝ) *
      ∑ u ∈ (oma_P N).powersetCard j, intersectionLength δ u
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_finsetSum _ (fun u _ => hf j u), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  dsimp only [f]
  rw [integral_indicator_const _ (oma_measB δ u), smul_eq_mul, oma_volB]
  · simp only [oma_coeff, hk.ne', if_false, (Finset.mem_Icc.mp hj).1, if_true]
    ring
  · intro p hp
    have h := (oma_memP.mp ((Finset.mem_powersetCard.mp hu).1 hp)).1
    omega

lemma oma_det_bound {N a b : ℕ} {u v : ℤ} {x : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hu : |(a : ℝ)*x - (u : ℝ)| < 1 / (N : ℝ))
    (hv : |(b : ℝ)*x - (v : ℝ)| < 1 / (N : ℝ)) :
    |((a : ℤ)*v - (b : ℤ)*u : ℝ)| < ((a : ℝ) + (b : ℝ)) * (1 / (N : ℝ)) := by
  push_cast
  rw [show (a : ℝ)*(v : ℝ) - (b : ℝ)*(u : ℝ) =
    (b : ℝ)*((a : ℝ)*x - (u : ℝ)) + (a : ℝ)*(-((b : ℝ)*x - (v : ℝ))) by ring]
  apply (abs_add_le _ _).trans_lt
  simp only [abs_mul, abs_of_nonneg (show 0 ≤ (b : ℝ) from Nat.cast_nonneg b),
    abs_of_nonneg (show 0 ≤ (a : ℝ) from Nat.cast_nonneg a), abs_neg, add_mul]
  rw [add_comm ((a : ℝ) * _)]
  exact add_lt_add (mul_lt_mul_of_pos_left hu (by exact_mod_cast hb)) (mul_lt_mul_of_pos_left hv (by exact_mod_cast ha))

lemma oma_det_lt {N a b L : ℕ} {u v : ℤ} {x : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ L * N)
    (hu : |(a : ℝ)*x - (u : ℝ)| < 1 / (N : ℝ))
    (hv : |(b : ℝ)*x - (v : ℝ)| < 1 / (N : ℝ)) :
    |(a : ℤ)*v - (b : ℤ)*u| < (L : ℤ) := by
  have h := oma_det_bound ha hb hu hv
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have ht : ((a : ℝ) + (b : ℝ)) * (1 / (N : ℝ)) ≤ (L : ℝ) := by
    rw [mul_one_div, div_le_iff₀ hN']
    exact_mod_cast hab
  exact_mod_cast h.trans_le ht

lemma oma_triple_aux (a b c A B C : ℤ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hA : |A| < 2) (hB : |B| < 2) (hC : |C| < 2)
    (h : a*C - b*B + c*A = 0)
    (hzero : a+b=c → A = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨hA₁,hA₂⟩ := abs_lt.mp hA
  obtain ⟨hB₁,hB₂⟩ := abs_lt.mp hB
  obtain ⟨hC₁,hC₂⟩ := abs_lt.mp hC
  interval_cases A <;> interval_cases B <;> interval_cases C <;> simp_all <;> omega

lemma oma_triple {N a b c : ℕ} {u v w : ℤ} {x : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c ≤ N)
    (hu : |(a : ℝ)*x - (u : ℝ)| < 1 / (N : ℝ))
    (hv : |(b : ℝ)*x - (v : ℝ)| < 1 / (N : ℝ))
    (hw : |(c : ℝ)*x - (w : ℝ)| < 1 / (N : ℝ)) :
    (a : ℤ)*v = (b : ℤ)*u ∧ (a : ℤ)*w = (c : ℤ)*u ∧ (b : ℤ)*w = (c : ℤ)*v := by
  have hN : 0 < N := by omega
  have hh := oma_triple_aux (a : ℤ) (b : ℤ) (c : ℤ)
    ((a : ℤ)*v - (b : ℤ)*u) ((a : ℤ)*w - (c : ℤ)*u) ((b : ℤ)*w - (c : ℤ)*v)
    (by omega) (by omega) (by omega)
    (oma_det_lt (L := 2) hN ha (by omega) (by omega) hu hv)
    (oma_det_lt (L := 2) hN ha (by omega) (by omega) hu hw)
    (oma_det_lt (L := 2) hN (by omega) (by omega) (by omega) hv hw) (by ring)
    (fun he => by
      have hh := abs_lt.mp (oma_det_lt (L := 1) hN ha (by omega) (by omega) hu hv)
      norm_num at hh
      omega)
  omega

lemma oma_scale_abs (q m d : ℕ) (x : ℝ) :
    |((q*d : ℕ) : ℝ)*x-((m*d : ℕ) : ℝ)| = (d : ℝ)*|(q : ℝ)*x-(m : ℝ)| := by
  push_cast
  rw [show (q : ℝ)*(d : ℝ)*x-(m : ℝ)*(d : ℝ) = (d : ℝ)*((q : ℝ)*x-(m : ℝ)) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]

lemma oma_large_multiple (s : Finset ℕ) (k q : ℕ) (hq : 0 < q) (hk : 0 < k) (hs : k ≤ s.card)
    (hd : ∀ n ∈ s, 0 < n ∧ q ∣ n) : ∃ n ∈ s, q*k ≤ n := by
  by_contra! h
  have hc : s.card ≤ (Finset.Icc 1 (k-1)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n/q)
    · intro n hn
      have hn' : n ∈ s := hn
      obtain ⟨hnp, d, rfl⟩ := hd n hn'
      change q*d/q ∈ Finset.Icc 1 (k-1)
      rw [Nat.mul_div_cancel_left _ hq, Finset.mem_Icc]
      have hl : d < k := Nat.lt_of_mul_lt_mul_left (h _ hn')
      have hdp : 0 < d := Nat.pos_of_mul_pos_left hnp
      omega
    · intro n hn m hm e
      change n / q = m / q at e
      have hn' : n ∈ s := hn
      have hm' : m ∈ s := hm
      calc
        n = n/q*q := (Nat.div_mul_cancel (hd n hn').2).symm
        _ = m := by rw [e,Nat.div_mul_cancel (hd m hm').2]
  rw [Nat.card_Icc] at hc
  omega

lemma oma_pair_of_triple {s : Finset ℕ} {m : ℕ → ℤ}
    (hs : 3 ≤ s.card)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c →
       (a : ℤ)*m b = (b : ℤ)*m a ∧ (a : ℤ)*m c = (c : ℤ)*m a ∧ (b : ℤ)*m c = (c : ℤ)*m b) :
    ∀ a ∈ s, ∀ b ∈ s, (a : ℤ)*m b = (b : ℤ)*m a := by
  have h' (a : ℕ) (ha : a ∈ s) (b : ℕ) (hb : b ∈ s) (hab : a < b) : (a : ℤ)*m b = (b : ℤ)*m a := by
    have hc : ({a,b} : Finset ℕ).card < s.card := by
      rw [Finset.card_insert_of_notMem (by simpa using hab.ne), Finset.card_singleton]
      omega
    obtain ⟨c,hc,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    by_cases hca : c < a
    · exact (h c hc a ha b hb hca hab).2.2
    · by_cases hcb : c < b
      · exact (h a ha c hc b hb (by omega) hcb).2.1
      · exact (h a ha b hb c hc hab (by omega)).1
  intro a ha b hb
  rcases lt_trichotomy a b with hab|rfl|hba
  · exact h' a ha b hb hab
  · rfl
  · exact (h' b hb a ha hba).symm

lemma oma_small_arith (N k : ℕ) (ε x : ℝ) (hk : 3 ≤ k)
    (s : Finset ℕ) (m : ℕ → ℕ) (hc : k ≤ s.card)
    (hs : ∀ n ∈ s, 0 < n ∧ n ≤ N ∧ m n ≤ n ∧ |(n : ℝ)*x-(m n : ℝ)| < ε)
    (hp : ∀ a ∈ s, ∀ b ∈ s, a*m b = b*m a) :
    ∃ q l : ℕ, 1 ≤ q ∧ q ≤ N/k ∧ l ≤ q ∧ q.Coprime l ∧ |(q : ℝ)*x-(l : ℝ)| ≤ ε/(k : ℝ) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have ha' := hs a ha
  have red : ∃ q l : ℕ, 0 < q ∧ l ≤ q ∧ q.Coprime l ∧
       ∀ n : ℕ, n ∈ s → ∃ d : ℕ, n = q*d ∧ m n = l*d := by
    let g := a.gcd (m a)
    let q := a/g
    let l := m a/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha'.1
    have aq : q*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have al : l*g = m a := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hq : 0 < q := by
      by_contra! h
      have hz : q = 0 := Nat.eq_zero_of_le_zero h
      rw [hz, zero_mul] at aq
      omega
    have hl : l ≤ q := Nat.le_of_mul_le_mul_right (by simpa [aq,al] using ha'.2.2.1) hg
    have hcop : q.Coprime l := Nat.gcd_div_gcd_div_gcd_of_pos_left ha'.1
    refine ⟨q,l,hq,hl,hcop,?_⟩
    intro n hn
    have e : q*m n = n*l := by
      apply Nat.eq_of_mul_eq_mul_right hg
      calc
        q*m n*g = (q*g)*m n := by ring
        _ = n*(l*g) := by simpa [aq,al] using hp a ha n hn
        _ = n*l*g := by ring
    have hd : q ∣ n := hcop.dvd_mul_right.mp (e ▸ dvd_mul_right q (m n))
    obtain ⟨d,hd⟩ := hd
    refine ⟨d,hd,Nat.eq_of_mul_eq_mul_left hq ?_⟩
    calc
      q*m n = (q*d)*l := by rw [← hd]; exact e
      _ = q*(l*d) := by ring
  obtain ⟨q,l,hq,hl,hcop,hd⟩ := red
  obtain ⟨n,hn,hkn⟩ := oma_large_multiple s k q hq (by omega) hc fun n hn =>
    ⟨(hs n hn).1, by obtain ⟨d,hd,_⟩ := hd n hn; exact ⟨d,hd⟩⟩
  have hn' := hs n hn
  obtain ⟨d,hnd,hmd⟩ := hd n hn
  have hkd : k ≤ d := Nat.le_of_mul_le_mul_left (hnd ▸ hkn) hq
  have hqN : q ≤ N/k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (hkn.trans hn'.2.1)
  refine ⟨q,l,hq,hqN,hl,hcop,(le_div_iff₀ (by exact_mod_cast (show 0 < k by omega))).mpr ?_⟩
  have herr := hn'.2.2.2
  rw [hmd,hnd,oma_scale_abs] at herr
  calc
    |(q : ℝ)*x-(l : ℝ)| * (k : ℝ) ≤ (d : ℝ)*|(q : ℝ)*x-(l : ℝ)| := by
      rw [mul_comm _ (k : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkd) (abs_nonneg _)
    _ ≤ ε := herr.le

lemma oma_fwd {N k : ℕ} {ε x : ℝ} (hk : 3 ≤ k) (he : ε ≤ 1/(N : ℝ))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hs : k ≤ (oma_H N ε x).card)
    (hae : ∀ n m : ℕ, 0 < n → |(n : ℝ)*x-(m : ℝ)| ≠ ε) :
    ∃ q l : ℕ, 1 ≤ q ∧ q ≤ N/k ∧ l ≤ q ∧ q.Coprime l ∧ |(q : ℝ)*x-(l : ℝ)| ≤ ε/(k : ℝ) := by
  let m (n : ℕ) := (round ((n : ℝ)*x)).toNat
  have hm (n : ℕ) : round ((n : ℝ)*x) = (m n : ℤ) ∧ m n ≤ n := by
    obtain ⟨a,ha,hb⟩ := oma_round_nat (n := n) hx
    simp [m,ha,hb]
  have hh (n : ℕ) (hn : n ∈ oma_H N ε x) : 0 < n ∧ n ≤ N ∧ m n ≤ n ∧ |(n : ℝ)*x-(m n : ℝ)| < ε := by
    obtain ⟨hn₀,hn₁,hn₂⟩ := oma_memH.mp hn
    rw [(hm n).1, Int.cast_natCast] at hn₂
    exact ⟨hn₀,hn₁,(hm n).2,lt_of_le_of_ne hn₂ (hae n (m n) hn₀)⟩
  apply oma_small_arith N k ε x hk _ m hs hh
  have hp := oma_pair_of_triple (s := oma_H N ε x) (m := fun n => round ((n : ℝ)*x)) (hk.trans hs) (by
    intro a ha b hb c hc hab hbc
    have herr (n : ℕ) (hn : n ∈ oma_H N ε x) : |(n : ℝ)*x-(round ((n : ℝ)*x) : ℝ)| < 1/(N : ℝ) := by
      rw [(hm n).1, Int.cast_natCast]
      exact ((hh n hn).2.2.2).trans_le he
    exact oma_triple (hh a ha).1 hab hbc (hh c hc).2.1 (herr a ha) (herr b hb) (herr c hc))
  intro a ha b hb
  have e := hp a ha b hb
  rw [(hm a).1, (hm b).1] at e
  exact_mod_cast e

lemma oma_back {N k q m : ℕ} {ε x : ℝ} (hk : 0 < k) (hq : 0 < q) (hN : q ≤ N/k)
    (he : |(q : ℝ)*x-(m : ℝ)| ≤ ε/(k : ℝ)) : k ≤ (oma_H N ε x).card := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hbase := (le_div_iff₀ hk').mp he
  have hcard : ((Finset.Icc 1 k).image (fun d => q*d)).card = k := by
    rw [Finset.card_image_of_injOn]
    · simp [Nat.card_Icc]
    · intro a ha b hb e
      exact Nat.eq_of_mul_eq_mul_left hq e
  rw [← hcard]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hd₀,hd₁⟩ := Finset.mem_Icc.mp hd
  refine oma_memH.mpr ⟨Nat.mul_pos hq hd₀, (Nat.mul_le_mul_left _ hd₁).trans ((Nat.le_div_iff_mul_le hk).mp hN), ?_⟩
  have hh := round_le (((q*d : ℕ) : ℝ)*x) ((m*d : ℕ) : ℤ)
  rw [Int.cast_natCast] at hh
  have hmul : |((q*d : ℕ) : ℝ)*x-((m*d : ℕ) : ℝ)| ≤ ε := by
    rw [oma_scale_abs]
    have hdk : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd₁
    exact (mul_le_mul_of_nonneg_right hdk (abs_nonneg _)).trans (by simpa only [mul_comm (k : ℝ) _] using hbase)
  exact hh.trans hmul

lemma oma_disj_geom {N k q r m l : ℕ} {ε x : ℝ} (hN : 0 < N) (hk : 3 ≤ k) (he : ε ≤ 1/(N : ℝ))
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hqN : q ≤ N/k) (hrN : r ≤ N/k)
    (ha : |(q : ℝ)*x-(m : ℝ)| ≤ ε/(k : ℝ)) (hb : |(r : ℝ)*x-(l : ℝ)| ≤ ε/(k : ℝ)) : q*l = r*m := by
  have hk' : 0 < k := by omega
  have hkR : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hdel : ε/(k : ℝ) < 1/(N : ℝ) := (div_le_div_of_nonneg_right he (by positivity)).trans_lt
    (div_lt_self (by positivity : 0 < 1/(N : ℝ)) hkR)
  have hq' : 2*q ≤ N := by
    calc
      2*q ≤ k*q := Nat.mul_le_mul_right q (by omega)
      _ ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk').mp hqN
  have hr' : 2*r ≤ N := by
    calc
      2*r ≤ k*r := Nat.mul_le_mul_right r (by omega)
      _ ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk').mp hrN
  have h := abs_lt.mp (oma_det_lt (L := 1) (u := (m : ℤ)) (v := (l : ℤ)) hN hq hr (by omega)
    (by push_cast; exact ha.trans_lt hdel) (by push_cast; exact hb.trans_lt hdel))
  norm_num at h
  exact_mod_cast (show (q : ℤ)*(l : ℤ) = (r : ℤ)*(m : ℤ) by omega)

def oma_M (q : ℕ) : Finset ℕ := (Finset.range (q+1)).filter (Nat.Coprime q)

lemma oma_memM {q m : ℕ} : m ∈ oma_M q ↔ m ≤ q ∧ q.Coprime m := by simp [oma_M]

noncomputable def oma_C (δ : ℝ) (q m : ℕ) : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ oma_A δ (q,m)
noncomputable def oma_U (δ : ℝ) (q : ℕ) : Set ℝ := ⋃ m ∈ oma_M q, oma_C δ q m

lemma oma_C_meas (δ : ℝ) (q m : ℕ) : MeasurableSet (oma_C δ q m) :=
  measurableSet_Icc.inter measurableSet_Icc

lemma oma_U_vol (δ : ℝ) (q : ℕ) (hδ : 0 ≤ δ) (hhalf : δ < 1/2) (hq : 0 < q)
    (hdisj : (↑(oma_M q) : Set ℕ).PairwiseDisjoint (oma_C δ q)) :
    volume.real (oma_U δ q) = (2*δ) * ((q.totient : ℝ)/(q : ℝ)) := by
  have un := measureReal_biUnion_finset (μ := (volume : Measure ℝ)) hdisj
    (fun m _ => oma_C_meas δ q m) (fun _ _ => oma_finite Set.inter_subset_left)
  change volume.real (oma_U δ q) = _ at un
  rw [un]
  by_cases he : q = 1
  · subst q
    have hM : oma_M 1 = {0,1} := by decide
    have h0 : oma_C δ 1 0 = Set.Icc 0 δ := by
      ext x
      simp [oma_C, oma_A]
      constructor <;> intro h <;> rcases h with ⟨ha,hb⟩
      · exact ⟨ha.1,hb.2⟩
      · exact ⟨⟨ha,by linarith⟩,⟨by linarith,hb⟩⟩
    have h1 : oma_C δ 1 1 = Set.Icc (1-δ) 1 := by
      ext x
      simp [oma_C, oma_A]
      constructor <;> intro h <;> rcases h with ⟨ha,hb⟩
      · exact ⟨hb.1,ha.2⟩
      · exact ⟨⟨by linarith,hb⟩,⟨ha,by linarith⟩⟩
    rw [hM, Finset.sum_insert (by simp), Finset.sum_singleton, h0, h1]
    simp only [Measure.real, Real.volume_Icc, sub_zero, Nat.totient_one, Nat.cast_one, div_one, mul_one]
    rw [show 1 - (1 - δ) = δ by ring, ENNReal.toReal_ofReal hδ]
    ring
  · have eq (m : ℕ) (hm : m ∈ oma_M q) : volume.real (oma_C δ q m) = 2*δ/(q : ℝ) := by
      obtain ⟨hm,hcop⟩ := oma_memM.mp hm
      have hm₀ : 1 ≤ m := by
        by_contra! h
        have hz : m = 0 := by omega
        subst m
        exact he (by simpa using hcop)
      have hm₁ : m+1 ≤ q := by
        by_contra! h
        have heq : m = q := by omega
        subst m
        exact he (by simpa using hcop)
      have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
      have hs : oma_A δ (q,m) ⊆ Set.Icc 0 1 := by
        rintro x ⟨hx,hy⟩
        have a : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₀
        have b : (m : ℝ)+1 ≤ (q : ℝ) := by exact_mod_cast hm₁
        refine ⟨(div_nonneg (by linarith) hqr.le).trans hx,hy.trans ?_⟩
        apply (div_le_iff₀ hqr).mpr
        linarith
      rw [oma_C, Set.inter_eq_right.mpr hs, oma_A, Measure.real, Real.volume_Icc]
      change (ENNReal.ofReal (((m : ℝ)+δ)/(q:ℝ) - ((m : ℝ)-δ)/(q:ℝ))).toReal = _
      rw [← sub_div, show ((m : ℝ)+δ)-((m : ℝ)-δ) = 2*δ by ring, ENNReal.toReal_ofReal]
      positivity
    rw [Finset.sum_congr rfl eq, Finset.sum_const, nsmul_eq_mul]
    have hM : (oma_M q).card = q.totient := by
      unfold oma_M Nat.totient
      congr 1
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hm,hc⟩
        have hne : m ≠ q := fun e => he (by simpa [e] using hc)
        exact ⟨by omega,hc⟩
      · rintro ⟨hm,hc⟩
        exact ⟨by omega,hc⟩
    rw [hM]
    ring

lemma oma_reduced_unique {q r m l : ℕ} (hq : 0 < q) (hc : q.Coprime m) (hd : r.Coprime l)
    (e : q*l = r*m) : q = r ∧ m = l := by
  have hqr : q ∣ r := hc.dvd_mul_right.mp (e ▸ dvd_mul_right q l)
  have hrq : r ∣ q := hd.dvd_mul_right.mp (e.symm ▸ dvd_mul_right r m)
  have eq := Nat.dvd_antisymm hqr hrq
  subst r
  exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left hq e).symm⟩

lemma oma_small_vol (N k : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hhalf : δ < 1/2)
    (huniq : ∀ q ∈ Finset.Icc 1 (N/k), ∀ r ∈ Finset.Icc 1 (N/k),
      ∀ m ∈ oma_M q, ∀ l ∈ oma_M r, ∀ x ∈ oma_C δ q m, x ∈ oma_C δ r l → q = r ∧ m = l) :
    volume.real (⋃ q ∈ Finset.Icc 1 (N/k), oma_U δ q) =
      (2*δ) * ∑ q ∈ Finset.Icc 1 (N/k), (q.totient : ℝ)/(q : ℝ) := by
  have hdisj : (↑(Finset.Icc 1 (N/k)) : Set ℕ).PairwiseDisjoint (oma_U δ) := by
    intro q hq r hr hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [oma_U, Set.mem_iUnion] at hx hy
    obtain ⟨m,hm,hx⟩ := hx
    obtain ⟨l,hl,hy⟩ := hy
    exact hne (huniq q hq r hr m hm l hl x hx hy).1
  have hm (q : ℕ) : MeasurableSet (oma_U δ q) :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => oma_C_meas δ q m
  have hf (q : ℕ) : volume (oma_U δ q) ≠ ⊤ := by
    apply oma_finite
    intro x hx
    simp only [oma_U, Set.mem_iUnion] at hx
    obtain ⟨m,hm,hx⟩ := hx
    exact hx.1
  rw [measureReal_biUnion_finset hdisj (fun q _ => hm q) (fun q _ => hf q), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply oma_U_vol δ q hδ hhalf (Finset.mem_Icc.mp hq).1
  intro m hm l hl hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hne (huniq q hq q hq m hm l hl x hx hy).2

lemma oma_small (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) (k : ℕ) (hk : 3 ≤ k) (he : ε ≤ 1/(N : ℝ)) :
    (volume {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ k ≤ hitCount N ε x}).toReal =
    (2*ε/(k : ℝ)) * ∑ q ∈ Finset.Icc 1 (N/k), (q.totient : ℝ)/(q : ℝ) := by
  let δ := ε/(k : ℝ)
  let S : Set ℝ := ⋃ q ∈ Finset.Icc 1 (N/k), oma_U δ q
  have hk₀ : 0 < k := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have hδ : 0 ≤ δ := div_nonneg hε hkR.le
  have hhalf : δ < 1/2 := by
    have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N from hN)
    have hkr : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hx : 1/(N : ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hNr)
    exact (div_lt_iff₀ hkR).mpr (by linarith [he.trans hx])
  have hAE : {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧ k ≤ hitCount N ε x} =ᵐ[(volume : Measure ℝ)] S := by
    filter_upwards [oma_ae_abs ε] with x hx
    apply propext
    change (x ∈ Set.Icc (0 : ℝ) 1 ∧ k ≤ hitCount N ε x) ↔ x ∈ S
    simp only [S, oma_U, Set.mem_iUnion, oma_count]
    constructor
    · rintro ⟨hx₀,hc⟩
      obtain ⟨q,m,hq,hqN,hm,hcop,h⟩ := oma_fwd hk he hx₀ hc hx
      exact ⟨q,Finset.mem_Icc.mpr ⟨hq,hqN⟩,m,oma_memM.mpr ⟨hm,hcop⟩,
        ⟨hx₀,(oma_memA (p := (q,m)) hq).mpr h⟩⟩
    · rintro ⟨q,hq,m,hm,ha⟩
      obtain ⟨hq,hqN⟩ := Finset.mem_Icc.mp hq
      exact ⟨ha.1,oma_back hk₀ hq hqN ((oma_memA (p := (q,m)) hq).mp ha.2)⟩
  rw [measure_congr hAE]
  change volume.real (⋃ q ∈ Finset.Icc 1 (N/k), oma_U δ q) = _
  have h := oma_small_vol N k δ hδ hhalf (by
    intro q hq r hr m hm l hl x hx hy
    obtain ⟨hq,hqN⟩ := Finset.mem_Icc.mp hq
    obtain ⟨hr,hrN⟩ := Finset.mem_Icc.mp hr
    exact oma_reduced_unique hq (oma_memM.mp hm).2 (oma_memM.mp hl).2
      (oma_disj_geom hN hk he hq hr hqN hrN ((oma_memA (p := (q,m)) hq).mp hx.2)
        ((oma_memA (p := (r,l)) hr).mp hy.2)))
  simpa only [δ, mul_div_assoc] using h

end OMA.S_mo_282117

open OMA.S_mo_282117 in
theorem OMA.solution : type_of% @OMA.S_mo_282117.main := by
  intro N hN ε t hε
  dsimp only
  unfold tailMeasure
  simp only [← Nat.ceil_le]
  split_ifs with hk hs
  · simp only [hk, Nat.zero_le, and_true]
    change (volume (Set.Icc (0 : ℝ) 1)).toReal = 1
    rw [Real.volume_Icc]
    norm_num
  · exact oma_small N hN ε hε _ hs.1 hs.2
  · exact oma_general N ε _ (Nat.pos_of_ne_zero hk)
