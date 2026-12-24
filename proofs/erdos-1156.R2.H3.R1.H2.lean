import OMAReductions.R_erdos_1156_R2_H3_R1

namespace OMA.S_erdos_1156
open Filter Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
def powN (n : ℕ) (x : ℝ) := (n : ℝ) ^ x
def cutoff : ℕ := (fun m : ℕ => 2 ^ m)^[5] 10000
def err (n : ℕ) : ℝ := min (1/100) (1 / Real.log n)
def L (n : ℕ) : ℝ := Real.log n / Real.log 2
def g (n : ℕ) : ℝ := 2 * L n - 2 * Real.log (L n) / Real.log 2 - 2
def Win (n k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ n ∧ |(n : ℝ) / k - g n| ≤ 1 / Real.sqrt (L n)
def Base (n k : ℕ) : Prop := Win n (k+1)
variable {n : ℕ}
def pr (n : ℕ) (A : Graph n → Prop) : ℝ :=
  ((Finset.univ.filter A).card : ℝ) / (Fintype.card (Graph n) : ℝ)
theorem L1 {A B : Graph n → Prop} (h : ∀ G, A G → B G) :
    pr n A ≤ pr n B := by
  unfold pr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro G hG
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h G (Finset.mem_filter.mp hG).2⟩
theorem L2 (A B : Graph n → Prop) :
    pr n (fun G => A G ∨ B G) ≤ pr n A + pr n B := by
  unfold pr
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro G hG
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hG ⊢
  exact hG
abbrev Score (n : ℕ) := Graph n → ℕ → ℝ
def Enough (V : Score n) (t : ℝ) : Prop :=
  ∀ k, Base n k → pr n (fun G => t ≤ V G k ∧ k < chi G) ≤ err n
def num {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  ((s.filter P).card : ℝ)
def mass {α : Type} (s : Finset α) (P : α → Prop) : ℝ :=
  num s P / s.card
def av {α : Type} (s : Finset α) (Z : α → ℝ) : ℝ :=
  (∑ a ∈ s, Z a) / s.card
def fiber {β : Type} (Y : Graph n → β) (b : β) :=
  Finset.univ.filter fun G => Y G = b
theorem L7 {α : Type} (s : Finset α) (P : α → Prop) :
    num s P = ∑ x ∈ s, if P x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [num]
theorem L8 {β : Type} [Fintype β] (Y : Graph n → β)
    (P : Graph n → Prop) (δ : ℝ)
    (h : ∀ b, (fiber Y b).Nonempty → mass (fiber Y b) P ≤ δ) :
    pr n P ≤ δ := by
  have hs : ∀ b, num (fiber Y b) P ≤ δ * (fiber Y b).card := by
    intro b
    by_cases he : (fiber Y b).Nonempty
    · exact (div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr he :
        (0 : ℝ) < (fiber Y b).card)).mp (h b he)
    simp [Finset.not_nonempty_iff_eq_empty.mp he, num]
  have key (Z : Graph n → ℝ) :
      (∑ b, ∑ G ∈ fiber Y b, Z G) = ∑ G, Z G := by
    unfold fiber
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hs b)
  simp only [L7, key, ← Finset.mul_sum] at hb
  have ht : (∑ b, ((fiber Y b).card : ℝ)) = (Fintype.card (Graph n) : ℝ) := by
    simpa using key (fun _ => 1)
  rw [ht, ← L7] at hb
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (Graph n))).mpr hb
theorem L9 {α : Type} {s : Finset α} (hs : s.Nonempty)
    (P : α → Prop) (Z : α → ℝ) (δ : ℝ)
    (hz : ∀ x ∈ s, P x → Z x = 0)
    (hp : 0 < av s Z)
    (hm : av s (fun x => (Z x)^2) ≤ (1+δ)*(av s Z)^2) :
    mass s P ≤ δ := by
  let m := av s Z
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have ha : (∑ x ∈ s, Z x) = m * s.card := (div_eq_iff hc.ne').mp rfl
  have hb : (∑ x ∈ s, (Z x)^2) ≤ (1+δ)*m^2*s.card := (div_le_iff₀ hc).mp hm
  have hi : (∑ x ∈ s, (if P x then (1 : ℝ) else 0) * m^2) ≤
      ∑ x ∈ s, ((Z x)^2 - (2*m)*Z x + m^2) := by
    apply Finset.sum_le_sum
    intro x hx
    by_cases h : P x
    · simp [h, hz x hx h]
    simp only [if_neg h, zero_mul]
    nlinarith [sq_nonneg (Z x - m)]
  rw [← Finset.sum_mul, ← L7, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ha, Finset.sum_const, nsmul_eq_mul] at hi
  apply (div_le_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (by exact pow_pos hp 2 : 0 < m^2)
  linarith only [hi, hb]
theorem L10 {β : Type} [Fintype β] (Y : Graph n → β)
    (A : Graph n → Prop) (good : β → Prop) (d : ℝ) (hd : 0 ≤ d)
    (hg : pr n (fun G => ¬ good (Y G)) ≤ d)
    (h : ∀ b, (fiber Y b).Nonempty → good b →
      mass (fiber Y b) A ≤ d) : pr n A ≤ d+d := by
  have hf : pr n (fun G => good (Y G) ∧ A G) ≤ d := by
    apply L8 Y
    intro b hb
    unfold mass
    rw [L7]
    by_cases h' : good b
    · have ha := h b hb h'
      unfold mass at ha
      rw [L7] at ha
      refine le_trans ?_ ha
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro G _
      split_ifs <;> norm_num
      all_goals grind
    · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)) hd
      apply Finset.sum_nonpos
      intro G hG
      have hY := (Finset.mem_filter.mp hG).2
      exact le_of_eq (if_neg fun ha => h' (hY ▸ ha.1))
  refine le_trans (L1 ?_) ((L2 _ _).trans (add_le_add hg hf))
  exact fun G hG => or_iff_not_imp_left.mpr fun h' => ⟨not_not.mp h', hG⟩
theorem L11 (n : ℕ) : 0 ≤ err n := by
  have hh : 0 ≤ Real.log n := by
    by_cases hn : n = 0
    · simp [hn]
    exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  unfold err
  exact le_min (by norm_num) (by positivity)
def eps (n : ℕ) := err n / 100
abbrev Block (n : ℕ) := Finset (Fin n)
abbrev Fam (n : ℕ) := Finset (Block n)
abbrev Item (n : ℕ) := Fam n × Fam n
def indep (G : Graph n) (U : Block n) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v
def proper (G : Graph n) (P : Fam n) := ∀ U ∈ P, indep G U
def family (a : ℕ) (G : Graph n) : Fam n :=
  Finset.univ.filter fun U => U.card = a ∧ indep G U
def Y (a : ℕ) (G : Graph n) : ℝ := (family a G).card
def unionV (P : Fam n) : Block n := P.biUnion id
def leftV (P : Fam n) : Block n := Finset.univ \ unionV P
def disj (P : Fam n) : Prop := (P : Set (Block n)).Pairwise Disjoint
def d (a : ℕ) : ℝ := Nat.choose a 2
def nu (M a : ℕ) : ℝ := (Nat.choose M a : ℝ) * (2 : ℝ) ^ (-d a)
def pwr (a : ℕ) : ℝ := (2 : ℝ) ^ a
def allG (n : ℕ) : Finset (Graph n) := Finset.univ
def fibers (a : ℕ) (H : Fam n) := fiber (family a) H
def Dense (n b : ℕ) (y : ℝ) : Prop :=
  |(b : ℝ) - g n| ≤ 5 ∧ nu n b = powN n (1+y) ∧ -1/100 ≤ y ∧ y ≤ 51/100
def bins (S : Block n) (k a : ℕ) : Finset (Fam n) :=
  Finset.univ.filter fun P =>
    disj P ∧ unionV P = S ∧ P.card = k ∧ ∀ U ∈ P, 1 ≤ U.card ∧ U.card ≤ a
def wt (z : ℝ) (i : ℕ) : ℝ := z^i * (2 : ℝ)^(-d i) / i.factorial
def Hpoly (c : ℕ) (z : ℝ) := ∑ i ∈ Finset.Icc 1 c, wt z i
def distSize (c : ℕ) (z : ℝ) (i : ℕ) := wt z i / Hpoly c z
def Saddle (M K c : ℕ) (z : ℝ) : Prop :=
  0 < z ∧ (∑ i ∈ Finset.Icc 1 c, (i : ℝ)*distSize c z i) = (M : ℝ)/K
def zeta (M K c : ℕ) := Classical.epsilon (Saddle M K c)
def S (M K c : ℕ) : ℝ :=
  let z := zeta M K c
  M * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z
abbrev Profile := ℕ → ℕ
def shapes (R : Block n) (K c : ℕ) (r : Profile) : Finset (Fam n) :=
  (bins R K c).filter fun P => ∀ i ∈ Finset.Icc 1 c,
    (P.filter fun U => U.card = i).card = r i
def edgesIn (c : ℕ) (r : Profile) : ℝ :=
  ∑ i ∈ Finset.Icc 1 c, (r i : ℝ) * d i
def multiplicity (M c : ℕ) (r : Profile) : ℝ :=
  M.factorial / (∏ i ∈ Finset.Icc 1 c, (i.factorial : ℝ) ^ (r i) * (r i).factorial)
def Rounded (n M K c : ℕ) (r : Profile) : Prop :=
  (∑ i ∈ Finset.Icc 1 c, r i) = K ∧ (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
  (∀ i ∈ Finset.Icc 1 c, 0 < r i → |(i : ℝ) - (M : ℝ)/K| ≤ 10 * Real.sqrt (L n)) ∧
  (∀ i ∈ Finset.Icc 1 c, i ≠ M/K → i ≠ M/K+1 →
    r i = ⌊K * distSize c (zeta M K c) i⌋₊) ∧
  (∑ i ∈ Finset.Icc 1 c, |(r i : ℝ) - K * distSize c (zeta M K c) i|) ≤ (L n)^4
def Params (n M K c : ℕ) : Prop :=
  85*n ≤ 100*M ∧ M ≤ n ∧ 0 < K ∧
  |(M : ℝ)/K - g n| ≤ 1 ∧ 13/10 ≤ (c : ℝ) - M/(K : ℝ) ∧ (c : ℝ) - M/(K : ℝ) ≤ 3
def SubGaussian (M K c : ℕ) : Prop :=
  ∀ t : ℝ, (∑ i ∈ Finset.Icc 1 c, distSize c (zeta M K c) i *
    Real.exp (t * ((i : ℝ) - M/(K : ℝ)))) ≤ Real.exp (3*t^2/4)
def ProfileOK (n M K c : ℕ) (r : Profile) : Prop :=
  Rounded n M K c r ∧
  |Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c| ≤ (L n)^8
def Catalog (n : ℕ) : Prop :=
  ∀ M K c, Params n M K c → (∃! z, Saddle M K c z) ∧
    SubGaussian M K c ∧ ∃ r, ProfileOK n M K c r
theorem L21_aux1 (hn : cutoff ≤ n) :
    0 < (n : ℝ) ∧ 10000 ≤ L n ∧ 100 ≤ g n ∧ g n ≤ 2 * L n := by
  have h : 2 ^ 10000 ≤ n := by
    have hm : Monotone (fun m => (fun a : ℕ => 2 ^ a)^[m]) :=
      Function.monotone_iterate_of_id_le (fun _ => Nat.lt_two_pow_self.le)
    exact le_trans (hm (show 1 ≤ 5 by decide) 10000) hn
  have h' : (2 : ℝ) ^ 10000 ≤ n := by exact_mod_cast h
  have ht : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hl : 10000 ≤ L n := by
    unfold L
    apply (le_div_iff₀ ht).mpr
    have ha := Real.log_le_log (by positivity) h'
    rw [Real.log_pow] at ha
    push_cast at ha
    exact ha
  have hb : Real.log (L n) ≤ L n / 4 + 4 := by
    have he := Real.log_le_sub_one_of_pos (by linarith only [hl] : 0 < L n / 4)
    rw [Real.log_div (by linarith only [hl]) (by norm_num)] at he
    linarith only [he, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hu : 2 * Real.log (L n) / Real.log 2 ≤ L n := by
    apply (div_le_iff₀ ht).mpr
    nlinarith only [hl, hb, Real.log_two_gt_d9]
  have hd : 0 ≤ 2 * Real.log (L n) / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hl]))) ht.le
  refine ⟨lt_of_lt_of_le (by positivity) h', hl, ?_, ?_⟩ <;> unfold g <;>
    linarith only [hl,hu,hd]
theorem L21_aux2 {z : ℝ} (hz : 0 < z) (i : ℕ) : 0 < wt z i := by
  have h := Nat.factorial_pos i
  unfold wt
  positivity
theorem L21_aux3 {z : ℝ} {c : ℕ} (hz : 0 < z) (hc : 1 ≤ c) : 0 < Hpoly c z :=
  Finset.sum_pos (fun i _ => L21_aux2 hz i) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,hc⟩⟩
theorem L21_aux4 {c : ℕ} (hc : 1 ≤ c) (r t : ℝ) :
    (∑ i ∈ Finset.Icc 1 c, (i : ℝ) * distSize c (Real.exp t) i) = r ↔
    (∑ i ∈ Finset.Icc 1 c,
      ((i : ℝ) - r) * wt 1 i * Real.exp (((i : ℝ) - r) * t)) = 0 := by
  have h : 0 < Hpoly c (Real.exp t) := L21_aux3 (Real.exp_pos _) hc
  simp only [distSize, ← mul_div_assoc, ← Finset.sum_div]
  have e (x : ℝ) : x = 0 ↔ x / Real.exp (r*t) = 0 := by
    simp [div_eq_zero_iff, (Real.exp_pos _).ne']
  rw [div_eq_iff h.ne', ← sub_eq_zero, e]
  unfold Hpoly
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine iff_of_eq (congrArg (fun x : ℝ => x = 0) ?_)
  apply Finset.sum_congr rfl
  intro i hi
  rw [sub_mul _ _ t, Real.exp_sub, Real.exp_nat_mul]
  simp only [wt, one_pow]
  ring
theorem L21_aux5 {s : Finset ℕ} (w a : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (il ih : ℕ) (hl : il ∈ s) (hh : ih ∈ s) (hal : a il < 0) (hah : 0 < a ih) :
    ∃! t : ℝ, (∑ i ∈ s, a i * w i * Real.exp (a i * t)) = 0 := by
  let f (i : ℕ) (t : ℝ) := a i * w i * Real.exp (a i * t)
  let F (t : ℝ) := ∑ i ∈ s, f i t
  have hm (i : ℕ) : Monotone (f i) := by
    intro x y hxy
    unfold f
    rcases le_total 0 (a i) with hi|hi
    · exact mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_left hxy hi))
        (mul_nonneg hi (hw i).le)
    exact mul_le_mul_of_nonpos_left (Real.exp_monotone (mul_le_mul_of_nonpos_left hxy hi))
      (mul_nonpos_of_nonpos_of_nonneg hi (hw i).le)
  have hs : StrictMono F := by
    intro x y hxy
    apply Finset.sum_lt_sum (fun i _ => hm i hxy.le)
    exact ⟨ih, hh, mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hah)) (mul_pos hah (hw ih))⟩
  let q (i : ℕ) := a i * w i * a i
  have hql : 0 < q il := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hal (hw il)) hal
  have hqh : 0 < q ih := mul_pos (mul_pos hah (hw ih)) hah
  let l := -|F 0| / q il
  let u := |F 0| / q ih
  have hl0 : l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) hql.le
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg _) hqh.le
  have hFl : F l ≤ 0 := by
    have h1 := Finset.single_le_sum (s := s) (f := fun i => f i 0 - f i l)
      (fun i _ => sub_nonneg.mpr (hm i hl0)) hl
    rw [Finset.sum_sub_distrib] at h1
    change f il 0 - f il l ≤ F 0 - F l at h1
    have he := mul_le_mul_of_nonpos_left (Real.add_one_le_exp (a il * l))
      (mul_neg_of_neg_of_pos hal (hw il)).le
    have hq : q il * l = -|F 0| := mul_div_cancel₀ _ hql.ne'
    unfold q at hq
    unfold f at h1
    rw [mul_zero, Real.exp_zero] at h1
    linarith only [h1, he, hq, le_abs_self (F 0)]
  have hFu : 0 ≤ F u := by
    have h1 := Finset.single_le_sum (s := s) (f := fun i => f i u - f i 0)
      (fun i _ => sub_nonneg.mpr (hm i hu0)) hh
    rw [Finset.sum_sub_distrib] at h1
    change f ih u - f ih 0 ≤ F u - F 0 at h1
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a ih * u))
      (mul_pos hah (hw ih)).le
    have hq : q ih * u = |F 0| := mul_div_cancel₀ _ hqh.ne'
    unfold q at hq
    unfold f at h1
    rw [mul_zero, Real.exp_zero] at h1
    linarith only [h1, he, hq, neg_le_abs (F 0)]
  have hcont : Continuous F := continuous_finsetSum s (fun i _ => by unfold f; fun_prop)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (hl0.trans hu0) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F l) (F u) from ⟨hFl,hFu⟩)
  exact ⟨t, ht, fun _ hy => hs.injective (hy.trans ht.symm)⟩
theorem L21 (hn : cutoff ≤ n) (M K c : ℕ) (hp : Params n M K c) :
    ∃! z, Saddle M K c z := by
  have h := (L21_aux1 hn).2.2.1
  obtain ⟨_,_,_,hm,hl,_⟩ := hp
  rw [abs_le] at hm
  have hr : 1 < (M : ℝ) / K := by linarith only [hm,h]
  have hc : 1 ≤ c := by
    exact_mod_cast (show (1 : ℝ) ≤ c by linarith only [hr,hl])
  obtain ⟨t,ht,hu⟩ := L21_aux5 (wt 1) (fun i => (i : ℝ) - M / (K : ℝ))
    (L21_aux2 one_pos) 1 c (Finset.mem_Icc.mpr ⟨le_rfl,hc⟩)
    (Finset.mem_Icc.mpr ⟨hc,le_rfl⟩) (by simp; linarith only [hr]) (by linarith only [hl])
  refine ⟨Real.exp t, ⟨Real.exp_pos _, (L21_aux4 hc _ _).mpr ht⟩, ?_⟩
  intro z hz
  have he := (L21_aux4 hc (M / (K : ℝ)) (Real.log z)).mp (by rw [Real.exp_log hz.1]; exact hz.2)
  rw [← hu _ he, Real.exp_log hz.1]
theorem L22_aux1 (z : ℝ) (i : ℕ) :
    wt z (i+1) * ((i:ℝ)+1) * 2^i = wt z i * z := by
  have he : d (i+1) = (i:ℝ) + d i := by
    unfold d
    rw [Nat.choose_succ_succ i 1, Nat.choose_one_right, Nat.cast_add]
  have hf : 0 < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  unfold wt
  rw [he, neg_add, Real.rpow_add (by norm_num : (0:ℝ) < 2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
theorem L22_aux2 (k : ℕ) :
    ((k:ℝ)+2)^2 - 1 ≤ (if k = 0 then (3:ℝ)/2 else 2) * 2^(k+1) := by
  by_cases hk : k = 0
  · norm_num [hk]
  rw [if_neg hk]
  have hk' : 1 ≤ k := by omega
  clear hk
  induction k, hk' using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.cast_succ, pow_succ _ (k+1)]
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
theorem L22_aux3 {z : ℝ} (hz : 0 < z) {c : ℕ} (hc : 1 ≤ c) (r t : ℝ)
    (i j : ℕ) (hij : i+2 ≤ j) :
    let w (l : ℕ) := distSize c z l * Real.exp (t * ((l:ℝ) - r))
    w i * w j * (((j:ℝ)-i)^2-1) ≤
      w (i+1) * w (j-1) * (if i+1 = j-1 then (3:ℝ)/2 else 2) := by
  intro w
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [show i+2+k-1 = i+1+k by omega]
  have hpos (l : ℕ) : 0 < w l :=
    mul_pos (div_pos (L21_aux2 hz l) (L21_aux3 hz hc)) (Real.exp_pos _)
  have hrec (l : ℕ) :
      w (l+1) * ((l:ℝ)+1) * 2^l = w l * (z * Real.exp t) := by
    unfold w distSize
    rw [Nat.cast_succ, show t * ((l:ℝ) + 1 - r) = t * ((l:ℝ)-r) + t by ring,
      Real.exp_add, ← mul_assoc (wt z l / Hpoly c z * _) z _, mul_right_comm _ _ z,
      div_mul_eq_mul_div (wt z l) _ z, ← L22_aux1]
    ring
  have hpair : w i * w (i+2+k) * 2^(k+1) ≤ w (i+1) * w (i+1+k) := by
    apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+k+2) * 2^i by positivity)
    have he := hrec (i+1+k)
    rw [show i+1+k+1 = i+2+k by omega, show i+1+k = i+(k+1) by omega,
      pow_add] at he
    push_cast at he
    calc
      _ = w i * (w (i+2+k) * ((i:ℝ)+(k+1)+1) * (2^i*2^(k+1))) := by ring
      _ = w (i+1) * w (i+1+k) * (((i:ℝ)+1)*2^i) := by
        rw [he, ← Nat.add_assoc i k 1, Nat.add_right_comm i k 1]
        linear_combination -w (i+1+k) * hrec i
      _ ≤ _ := by gcongr <;> first | exact (mul_pos (hpos _) (hpos _)).le | exact (hpos _).le | positivity | linarith
  have h := L22_aux2 k
  simp only [show i+1 = i+1+k ↔ k = 0 by omega]
  push_cast
  rw [show (i:ℝ)+2+k-i = k+2 by ring]
  exact (mul_le_mul_of_nonneg_left h (mul_pos (hpos i) (hpos _)).le).trans (by
    rw [mul_comm (if k = 0 then (3:ℝ)/2 else 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpair (by split <;> norm_num))
set_option maxHeartbeats 800000 in
theorem L22_aux4 (c : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∀ i j : ℕ, i+2 ≤ j → w i * w j * (((j:ℝ)-i)^2-1) ≤
      w (i+1) * w (j-1) * (if i+1 = j-1 then (3:ℝ)/2 else 2)) :
    (∑ i ∈ Finset.Icc 1 c, ∑ j ∈ Finset.Icc 1 c,
      w i * w j * (((j:ℝ)-i)^2-3)) ≤ 0 := by
  let s := Finset.Icc 1 c
  let D := s ×ˢ s
  let A (i j : ℕ) := w i * w j * (((j:ℝ)-i)^2-1)
  let B (i j : ℕ) := w i * w j * (if i = j then (3:ℝ)/2 else 2)
  let S₁ := D.filter fun p => p.1+2 ≤ p.2
  let S₂ := D.filter fun p => p.1 ≤ p.2
  let f (p : ℕ × ℕ) := (p.1+1,p.2-1)
  have hm : S₁.image f ⊆ S₂ := by
    rintro p hp
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hp
    simp only [S₁, S₂, D, s, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hij ⊢
    omega
  have hinj : Set.InjOn f ↑S₁ := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
    simp only [Finset.mem_coe, S₁, Finset.mem_filter, f, Prod.mk.injEq] at *
    omega
  have hsum : ∑ p ∈ S₁, A p.1 p.2 ≤ ∑ p ∈ S₂, B p.1 p.2 := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hm ?_)
    · rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum (fun p hp => h _ _ (Finset.mem_filter.mp hp).2)
    · intro p _ _
      exact mul_nonneg (mul_pos (hw _) (hw _)).le (by split <;> norm_num)
  let G (i j : ℕ) := (if i+2 ≤ j then A i j else 0) - (if i ≤ j then B i j else 0)
  have hG : (∑ i ∈ s, ∑ j ∈ s, G i j) ≤ 0 := by
    rw [← Finset.sum_product']
    unfold G
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    exact sub_nonpos.mpr hsum
  have he (i j : ℕ) : w i * w j * (((j:ℝ)-i)^2-3) = G i j + G j i := by
    unfold G A B
    rcases lt_trichotomy i j with hl|hl|hl
    · by_cases hd : i+2 ≤ j
      · simp only [if_pos hd, if_pos hl.le, if_neg (by omega : ¬ j+2 ≤ i),
          if_neg hl.ne, if_neg hl.not_ge]; ring
      · obtain rfl : j = i+1 := by omega
        simp [Nat.cast_succ]; ring
    · subst j; simp; ring
    · by_cases hd : j+2 ≤ i
      · simp only [if_pos hd, if_pos hl.le, if_neg (by omega : ¬ i+2 ≤ j),
          if_neg hl.ne, if_neg hl.not_ge]; ring
      · obtain rfl : i = j+1 := by omega
        simp [Nat.cast_succ]; ring
  simp_rw [he, Finset.sum_add_distrib]
  exact add_nonpos hG (by rw [Finset.sum_comm]; exact hG)
theorem L22_aux5 (c : ℕ) (r : ℝ) (w : ℕ → ℝ)
    (h : (∑ i ∈ Finset.Icc 1 c, ∑ j ∈ Finset.Icc 1 c,
      w i * w j * (((j:ℝ)-i)^2-3)) ≤ 0) :
    let a (i : ℕ) := (i:ℝ) - r
    let s := Finset.Icc 1 c
    (∑ i ∈ s, w i * a i * a i) * (∑ i ∈ s, w i) -
      (∑ i ∈ s, w i * a i) * (∑ i ∈ s, w i * a i) ≤
      3/2 * (∑ i ∈ s, w i)^2 := by
  intro a s
  have he (i j : ℕ) :
      w i * w j * (((j:ℝ)-i)^2-3) =
      w i * a i * a i * w j + w i * (w j * a j * a j) -
      2 * (w i * a i * (w j * a j)) - 3 * (w i * w j) := by unfold a; ring
  change (∑ i ∈ s, ∑ j ∈ s, w i * w j * (((j:ℝ)-i)^2-3)) ≤ 0 at h
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith only [h]
theorem L22_aux6 (F G H : ℝ → ℝ) (hF : ∀ t, HasDerivAt F (G t) t)
    (hG : ∀ t, HasDerivAt G (H t) t) (hp : ∀ t, 0 < F t)
    (h0 : F 0 = 1) (hg : G 0 = 0)
    (h : ∀ t, H t * F t - G t * G t ≤ 3/2 * (F t)^2) :
    ∀ t, F t ≤ Real.exp (3*t^2/4) := by
  let Q (t : ℝ) := G t / F t - 3/2 * t
  let P (t : ℝ) := Real.log (F t) - 3*t^2/4
  have hQ (t : ℝ) : HasDerivAt Q
      ((H t * F t - G t * G t) / (F t)^2 - 3/2 * 1) t :=
    ((hG t).fun_div (hF t) (hp t).ne').sub ((hasDerivAt_id' t).const_mul (3/2))
  have hP (t : ℝ) : HasDerivAt P (Q t) t := by
    unfold P Q
    convert ((hF t).log (hp t).ne').sub
      ((((hasDerivAt_id' t).pow 2).const_mul 3).div_const 4) using 1 <;> first | rfl | skip
    ring
  have hq0 : Q 0 = 0 := by simp [Q,hg]
  have hp0 : P 0 = 0 := by simp [P,h0]
  have hq : Antitone Q := by
    refine antitone_of_deriv_nonpos (fun x => (hQ x).differentiableAt) (fun x => ?_)
    rw [(hQ x).deriv, mul_one, sub_nonpos, div_le_iff₀ (pow_pos (hp x) 2)]
    exact h x
  have hd : Differentiable ℝ P := fun t => (hP t).differentiableAt
  intro t
  apply (Real.log_le_iff_le_exp (hp t)).mp
  suffices P t ≤ P 0 by rw [hp0] at this; exact sub_nonpos.mp this
  rcases le_total t 0 with ht|ht
  · have hm : MonotoneOn P (Set.Iic 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic _) hd.continuous.continuousOn
        hd.differentiableOn (fun x hx => ?_)
      rw [(hP x).deriv, ← hq0]
      exact hq (Set.mem_Iic.mp (interior_subset hx))
    exact hm ht (Set.mem_Iic.mpr le_rfl) ht
  · have hm : AntitoneOn P (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn
        hd.differentiableOn (fun x hx => ?_)
      rw [(hP x).deriv, ← hq0]
      exact hq (Set.mem_Ici.mp (interior_subset hx))
    exact hm (Set.mem_Ici.mpr le_rfl) ht ht
theorem L22_aux7 {c : ℕ} {z : ℝ} (hz : 0 < z) (hc : 1 ≤ c) :
    (∑ i ∈ Finset.Icc 1 c, distSize c z i) = 1 := by
  unfold distSize
  rw [← Finset.sum_div]
  exact div_self (L21_aux3 hz hc).ne'
theorem L22 (hn : cutoff ≤ n) (M K c : ℕ) (hp : Params n M K c)
    (hz : ∃! z, Saddle M K c z) : SubGaussian M K c := by
  have hs : Saddle M K c (zeta M K c) := Classical.epsilon_spec hz.exists
  have hK := hp.2.2.1
  have hC := hp.2.2.2.2.1
  have hc : 1 ≤ c := by
    exact_mod_cast (show (1:ℝ) ≤ c by linarith only [hC, show 0 ≤ (M:ℝ)/K by positivity])
  let s := Finset.Icc 1 c
  let z := zeta M K c
  let r := (M:ℝ)/K
  let a (i : ℕ) := (i:ℝ) - r
  let w (t : ℝ) (i : ℕ) := distSize c z i * Real.exp (t * a i)
  let F (t : ℝ) := ∑ i ∈ s, w t i
  let G (t : ℝ) := ∑ i ∈ s, w t i * a i
  let H (t : ℝ) := ∑ i ∈ s, w t i * a i * a i
  have hw (t : ℝ) (i : ℕ) : 0 < w t i :=
    mul_pos (div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 hc)) (Real.exp_pos _)
  have hd (t : ℝ) (i : ℕ) : HasDerivAt (fun x => w x i) (w t i * a i) t := by
    unfold w
    convert (((hasDerivAt_id' t).mul_const (a i)).exp.const_mul (distSize c z i)) using 1 <;> first | rfl | skip
    ring
  have hF (t : ℝ) : HasDerivAt F (G t) t :=
    HasDerivAt.fun_sum (A := fun i x => w x i) (fun i _ => hd t i)
  have hG (t : ℝ) : HasDerivAt G (H t) t :=
    HasDerivAt.fun_sum (A := fun i x => w x i * a i) (fun i _ => (hd t i).mul_const (a i))
  have hp' (t : ℝ) : 0 < F t :=
    Finset.sum_pos (fun i _ => hw t i) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl,hc⟩⟩
  have h0 : F 0 = 1 := by simpa [F, s, w, z] using L22_aux7 hs.1 hc
  have hg : G 0 = 0 := by
    have he : (∑ i ∈ s, (i:ℝ) * distSize c z i) = r := hs.2
    simp only [G,w,a,zero_mul, sub_self, Real.exp_zero,mul_one, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    rw [show (∑ i ∈ s, distSize c z i) = 1 from L22_aux7 hs.1 hc, one_mul, sub_eq_zero, ← he]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact L22_aux6 F G H hF hG hp' h0 hg (fun t =>
    L22_aux5 c r (w t) (L22_aux4 c (w t) (hw t) (L22_aux3 hs.1 hc r t)))
theorem L23_aux1 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c) :
    100 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 3 * L n ∧ (c:ℝ)^40 ≤ K ∧ K ≤ n ∧
    (M:ℝ)/K ≤ (c:ℝ) - 1 ∧ (c:ℝ) - 3 ≤ (M:ℝ)/K := by
  obtain ⟨hn',hl,hg,hg'⟩ := L21_aux1 hn
  obtain ⟨hb,hm,hk,hw,ha,hd⟩ := hp
  rw [abs_le] at hw
  have hc : 100 ≤ (c:ℝ) := by linarith only [hg,hw,ha]
  have hc' : (c:ℝ) ≤ 3 * L n := by linarith only [hg',hl,hw,hd]
  have kc : 0 < (K:ℝ) := by exact_mod_cast hk
  have hm1 := (le_div_iff₀ kc).mp (show 1 ≤ (M:ℝ)/K by linarith only [hg,hw])
  have hmn : (M:ℝ) ≤ n := by exact_mod_cast hm
  refine ⟨hc, hc', ?_, by exact_mod_cast (show (K:ℝ) ≤ n by linarith only [hm1,hmn]),
    by linarith only [ha], by linarith only [hd]⟩
  have hcp : 0 < (c:ℝ) := by linarith only [hc]
  have hlog : Real.log c ≤ L n / 100 := by
    have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < (c:ℝ)/1024)
    rw [Real.log_div hcp.ne' (by norm_num),
        show (1024:ℝ) = 2^10 by norm_num, Real.log_pow] at hu
    push_cast at hu
    linarith only [hu, hc',hl,Real.log_two_lt_d9]
  have hpow : (c:ℝ)^42 ≤ n := by
    rw [← Real.log_le_log_iff (by positivity) hn', Real.log_pow]
    have he : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ (by linarith only [Real.log_two_gt_d9])
    push_cast
    nlinarith only [hl,hlog,he,Real.log_two_gt_d9]
  have hb' : 85 * (n:ℝ) ≤ 100 * (M:ℝ) := by exact_mod_cast hb
  have hmc := (div_le_iff₀ kc).mp (show (M:ℝ)/K ≤ c by linarith only [ha])
  apply le_of_mul_le_mul_left _ (show 0 < (c:ℝ)^2 by positivity)
  calc
    _ = (c:ℝ)^42 := by ring
    _ ≤ n := hpow
    _ ≤ 2 * (c * (K:ℝ)) := by linarith only [hb',hmc,hn']
    _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (mul_pos hcp kc).le, mul_pos hcp kc]
theorem L23_aux2 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    {z : ℝ} (hs : Saddle M K c z) :
    (∃ i ∈ Finset.Icc 1 c, c ≤ i+3 ∧ 1 ≤ 8 * c * distSize c z i) ∧
    (∃ i ∈ Finset.Icc 1 c, i < c ∧ 1 ≤ 2 * (c:ℝ)^2 * distSize c z i) := by
  obtain ⟨hc,_,_,_,hr,hr'⟩ := L23_aux1 hn hp
  have hcp : 0 < (c:ℝ) := by linarith only [hc]
  have hc1 : 1 ≤ c := by exact_mod_cast (show 1 ≤ (c:ℝ) by linarith only [hc])
  let p := distSize c z
  let s := Finset.Icc 1 c
  have hp' (i : ℕ) : 0 < p i := div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 hc1)
  have h1 : ∑ i ∈ s, p i = 1 := L22_aux7 hs.1 hc1
  have h2 : ∑ i ∈ s, (i:ℝ) * p i = (M:ℝ) / K := hs.2
  have h3 : (∑ _i ∈ s, (1:ℝ)) = c := by simp [s,Nat.card_Icc]
  constructor
  · by_contra! h
    have h4 : (∑ i ∈ s, 2 * (c:ℝ) * ((i:ℝ) * p i - (c-4:ℝ)*p i)) ≤ c := by
      refine le_trans (Finset.sum_le_sum ?_) h3.le
      intro i hi
      have hic : (i:ℝ) ≤ c := by exact_mod_cast (Finset.mem_Icc.mp hi).2
      by_cases hm : c ≤ i+3
      · have ht : 8 * (c:ℝ) * p i < 1 := h i hi hm
        linarith only [ht, mul_le_mul_of_nonneg_right hic (mul_pos hcp (hp' i)).le]
      have he : (i:ℝ) + 4 ≤ c := by exact_mod_cast (show i+4 ≤ c by omega)
      linarith only [mul_le_mul_of_nonneg_right he (mul_pos hcp (hp' i)).le]
    simp only [← Finset.mul_sum,Finset.sum_sub_distrib,h1,h2] at h4
    nlinarith only [h4,hr',hcp]
  · by_contra! h
    have h4 : (∑ i ∈ s, 2 * (c:ℝ) * ((c:ℝ)*p i - (i:ℝ) * p i)) ≤ c := by
      refine le_trans (Finset.sum_le_sum ?_) h3.le
      intro i hi
      have hic : i ≤ c := (Finset.mem_Icc.mp hi).2
      rcases hic.eq_or_lt with he|hlt
      · subst i; simp
      have ht : 2 * (c:ℝ)^2 * p i < 1 := h i hi hlt
      linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (mul_pos hcp (hp' i)).le]
    simp only [← Finset.mul_sum,Finset.sum_sub_distrib,h1,h2] at h4
    nlinarith only [h4,hr,hcp]
set_option maxHeartbeats 800000 in
theorem L23_aux3 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    {z : ℝ} (hs : Saddle M K c z) :
    ∀ i : ℕ, c ≤ i+3 → i < c →
    distSize c z i ≤ (c:ℝ)^5 * distSize c z (i+1) ∧
    distSize c z (i+1) ≤ (c:ℝ)^5 * distSize c z i := by
  obtain ⟨hc,_,_,_,_,_⟩ := L23_aux1 hn hp
  have hc' : 100 ≤ c := by exact_mod_cast hc
  let p := distSize c z
  have hcp : 0 < (c:ℝ) := by linarith only [hc]
  have hp' (i : ℕ) : 0 < p i := div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 (by omega))
  have hu (i : ℕ) (hi : i ∈ Finset.Icc 1 c) : p i ≤ 1 :=
    (Finset.single_le_sum (f := p) (fun l _ => (hp' l).le) hi).trans_eq
      (L22_aux7 hs.1 (by omega))
  have recu (i : ℕ) : p (i+1) * ((i:ℝ)+1) * 2^i = p i * z := by
    unfold p distSize
    rw [div_mul_eq_mul_div (wt z i) _ z, ← L22_aux1]
    ring
  obtain ⟨⟨a,ha,ha',hpa⟩,⟨b,hb,hb',hpb⟩⟩ := L23_aux2 hn hp hs
  change 1 ≤ 8 * (c:ℝ) * p a at hpa
  change 1 ≤ 2 * (c:ℝ)^2 * p b at hpb
  obtain ⟨ha1,hac⟩ := Finset.mem_Icc.mp ha
  have hz : (2:ℝ)^c ≤ 128 * c * z := by
    have hpow : (2:ℝ)^c ≤ 2^(a-1) * 16 := by
      have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show c ≤ a-1+4 by omega)
      rw [pow_add] at e
      norm_num at e
      exact e
    have hr := recu (a-1)
    rw [Nat.sub_add_cancel ha1] at hr
    have he : p a * 2^(a-1) ≤ z := by
      calc
        _ ≤ p a * (((a-1:ℕ):ℝ)+1) * 2^(a-1) := by
          gcongr
          all_goals first | exact (hp' _).le | exact le_mul_of_one_le_right (hp' a).le (by simp)
        _ = _ := hr
        _ ≤ z := mul_le_of_le_one_left hs.1.le (hu _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
    linarith only [hpow, mul_le_mul_of_nonneg_right hpa
      (show (0:ℝ) ≤ 2^(a-1) by positivity), mul_le_mul_of_nonneg_left he hcp.le]
  have hz' : z ≤ 2 * (c:ℝ)^3 * 2^c := by
    have he : p b * z ≤ (c:ℝ) * 2^c := by
      rw [← recu]
      have he1 := hu (b+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      have he2 : (b:ℝ)+1 ≤ c := by exact_mod_cast hb'
      have he3 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb'.le
      exact mul_le_mul (by nlinarith only [he1,he2, Nat.cast_nonneg (α := ℝ) b])
        he3 (by positivity) hcp.le
    linarith only [mul_le_mul_of_nonneg_right hpb hs.1.le,
      mul_le_mul_of_nonneg_left he (sq_nonneg (c:ℝ))]
  intro i hi hi'
  have hic : (i:ℝ)+1 ≤ c := by exact_mod_cast hi'
  have ht : (2:ℝ)^c ≤ 2^i * 8 := by
    have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
    rw [pow_add] at e
    norm_num at e
    exact e
  have ht' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi'.le
  have he : ((i:ℝ)+1) * 2^i ≤ (c:ℝ)^5 * z := by
    have h5 : 128 * (c:ℝ)^2 ≤ (c:ℝ)^5 := by
      have e : 128 ≤ (c:ℝ)^3 := by
        exact le_trans (by norm_num : (128:ℝ) ≤ 100^3) (pow_le_pow_left₀ (by norm_num) hc 3)
      linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (c:ℝ))]
    calc
      _ ≤ (c:ℝ) * 2^c := mul_le_mul hic ht' (by positivity) hcp.le
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hz hcp.le, mul_le_mul_of_nonneg_right h5 hs.1.le]
  have he' : z ≤ (c:ℝ)^5 * (((i:ℝ)+1) * 2^i) := by
    have h5 : 16 * (c:ℝ)^3 ≤ (c:ℝ)^5 := by
      have e : 16 ≤ (c:ℝ)^2 := by nlinarith only [hc]
      linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ (c:ℝ)^3 by positivity)]
    have h6 : 16 * (c:ℝ)^3 ≤ (c:ℝ)^5 * ((i:ℝ)+1) :=
      h5.trans (le_mul_of_one_le_right (by positivity) (by simp))
    linarith only [hz',mul_le_mul_of_nonneg_left ht (show 0 ≤ (c:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_right h6 (show 0 ≤ (2:ℝ)^i by positivity)]
  change p i ≤ (c:ℝ)^5 * p (i+1) ∧ p (i+1) ≤ (c:ℝ)^5 * p i
  constructor
  · apply le_of_mul_le_mul_right _ hs.1
    linarith only [recu i, mul_le_mul_of_nonneg_left he (hp' (i+1)).le]
  · apply le_of_mul_le_mul_right _ (show 0 < ((i:ℝ)+1) * 2^i by positivity)
    linarith only [recu i, mul_le_mul_of_nonneg_left he' (hp' i).le]
theorem L23_aux3a {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    {z : ℝ} (hs : Saddle M K c z) (j : ℕ) (hj : c ≤ j+3) (hj' : j ≤ c) :
    1 ≤ (c:ℝ)^32 * distSize c z j := by
  obtain ⟨hc,_,_,_,_,_⟩ := L23_aux1 hn hp
  have hc1 : (1:ℝ) ≤ c := by linarith only [hc]
  have hcp : 0 < (c:ℝ) := by linarith only [hc]
  let p := distSize c z
  let B := (c:ℝ)^5
  have hB : 1 ≤ B := one_le_pow₀ hc1
  have hp' (i : ℕ) : 0 < p i :=
    div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 (by exact_mod_cast hc1))
  have chain (i : ℕ) (hi : i ≤ c) (he : c ≤ i+3) :
      p i ≤ B^(c-i) * p c ∧ p c ≤ B^(c-i) * p i := by
    induction hi using Nat.decreasingInduction with
    | self => simp
    | of_succ i hi ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      obtain ⟨h₃,h₄⟩ := L23_aux3 hn hp hs i he hi
      rw [show c-i = c-(i+1)+1 by omega, pow_succ]
      constructor
      · exact h₃.trans (by rw [mul_comm (B^_) B, mul_assoc]
                           exact mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hB))
      · exact h₂.trans (by rw [mul_assoc]
                           exact mul_le_mul_of_nonneg_left h₄ (pow_nonneg (zero_le_one.trans hB) _))
  obtain ⟨a,ha,ha',hpa⟩ := (L23_aux2 hn hp hs).1
  have hb (i : ℕ) (hi : c ≤ i+3) := pow_le_pow_right₀ hB (show c-i ≤ 3 by omega)
  have h₁ : p a ≤ B^3 * p c :=
    (chain a (Finset.mem_Icc.mp ha).2 ha').1.trans (mul_le_mul_of_nonneg_right (hb a ha') (hp' c).le)
  have h₂ : p c ≤ B^3 * p j :=
    (chain j hj' hj).2.trans (mul_le_mul_of_nonneg_right (hb j hj) (hp' j).le)
  have he : p a ≤ (c:ℝ)^30 * p j :=
    h₁.trans ((mul_le_mul_of_nonneg_left h₂ (pow_nonneg (zero_le_one.trans hB) 3)).trans_eq
      (by unfold B; ring))
  change 1 ≤ 8 * (c:ℝ) * p a at hpa
  change 1 ≤ (c:ℝ)^32 * p j
  have hx : 8 * (c:ℝ)^31 ≤ (c:ℝ)^32 := by
    linarith only [mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ c by linarith only [hc])
      (show 0 ≤ (c:ℝ)^31 by positivity)]
  linarith only [hpa, mul_le_mul_of_nonneg_left he hcp.le, mul_le_mul_of_nonneg_right hx (hp' j).le]
theorem L23_aux4 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    {z : ℝ} (hs : Saddle M K c z) (j : ℕ) (hj : c ≤ j+3) (hj' : j ≤ c) :
    2 * (c:ℝ)^2 ≤ (K:ℝ) * distSize c z j := by
  obtain ⟨hc,_,hk,_,_,_⟩ := L23_aux1 hn hp
  have hc1 : 1 ≤ c := by exact_mod_cast (show 1 ≤ (c:ℝ) by linarith only [hc])
  have ht := L23_aux3a hn hp hs j hj hj'
  have hp' : 0 < distSize c z j := div_pos (L21_aux2 hs.1 j) (L21_aux3 hs.1 hc1)
  have hx : 2 * (c:ℝ)^34 ≤ K := by
    refine le_trans ?_ hk
    have h6 : 2 ≤ (c:ℝ)^6 :=
      (show (2:ℝ) ≤ 100^6 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hc 6)
    linarith only [mul_le_mul_of_nonneg_right h6 (show 0 ≤ (c:ℝ)^34 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (c:ℝ)),mul_le_mul_of_nonneg_right hx hp'.le]
theorem L23_aux5 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c)
    (hg : SubGaussian M K c) {i : ℕ} (hi : i ∈ Finset.Icc 1 c)
    (hs : Saddle M K c (zeta M K c))
    (h : 1 ≤ (K:ℝ) * distSize c (zeta M K c) i) :
    |(i:ℝ) - (M:ℝ)/K| ≤ 10 * Real.sqrt (L n) := by
  obtain ⟨hc,_,_,hkn,_,_⟩ := L23_aux1 hn hp
  obtain ⟨hn',hl,_,_⟩ := L21_aux1 hn
  have he : Real.log n ≤ L n := by
    have he : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ (by linarith only [Real.log_two_gt_d9])
    nlinarith only [hl,he,Real.log_two_lt_d9]
  let u := (i:ℝ) - (M:ℝ)/K
  let p := distSize c (zeta M K c)
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have h1 : p i * Real.exp (u * u) ≤ Real.exp (3*u^2/4) :=
    (Finset.single_le_sum (f := fun j => p j * Real.exp (u * ((j:ℝ) - M/(K:ℝ))))
      (fun j _ => (mul_pos (div_pos (L21_aux2 hs.1 j) (L21_aux3 hs.1 hc1)) (Real.exp_pos _)).le)
      hi).trans (hg u)
  have hk : (K:ℝ) ≤ n := by exact_mod_cast hkn
  have h2 : Real.exp (u*u) ≤ Real.exp (Real.log n + 3*u^2/4) := by
    rw [Real.exp_add,Real.exp_log hn']
    change 1 ≤ (K:ℝ) * p i at h
    linarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (u*u)).le,
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) K),
      mul_le_mul_of_nonneg_right hk (Real.exp_pos (3*u^2/4)).le]
  have h3 := Real.exp_le_exp.mp h2
  change |u| ≤ _
  rw [abs_le]
  constructor <;> nlinarith only [h3,he,hl,Real.sq_sqrt (show 0 ≤ L n by linarith only [hl]),
    Real.sqrt_nonneg (L n)]
theorem L23_aux6 {M K c : ℕ} (hn : cutoff ≤ n) (hp : Params n M K c) :
    1 ≤ M/K ∧ M/K + 1 ≤ c ∧ c ≤ M/K + 3 := by
  obtain ⟨hc,_,_,_,hr,hr'⟩ := L23_aux1 hn hp
  have hk := hp.2.2.1
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have ha : ((M/K:ℕ):ℝ) ≤ (M:ℝ)/K := Nat.cast_div_le
  have hb : (M:ℝ)/K < ((M/K:ℕ):ℝ) + 1 := by
    rw [div_lt_iff₀ hk', mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ M hk
  have hlo : 1 ≤ ((M/K:ℕ):ℝ) := by linarith only [hc,hr',hb]
  have hhi : ((M/K:ℕ):ℝ) + 1 ≤ c := by linarith only [hr,ha]
  have hdiff : (c:ℝ) < ((M/K:ℕ):ℝ) + 4 := by linarith only [hr', hb]
  have hc' : c < M/K + 4 := by exact_mod_cast hdiff
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, by omega⟩
set_option maxHeartbeats 1200000 in
theorem L23_aux7 {M K c a : ℕ} (q : ℕ → ℝ)
    (hc : 100 ≤ (c:ℝ)) (ha : 1 ≤ a) (hb : a+1 ≤ c)
    (hq : ∀ i, 0 < q i) (h1 : (∑ i ∈ Finset.Icc 1 c, q i) = K)
    (h2 : (∑ i ∈ Finset.Icc 1 c, (i:ℝ)*q i) = M)
    (h3 : 2 * (c:ℝ)^2 ≤ q a) (h4 : 2 * (c:ℝ)^2 ≤ q (a+1)) :
    ∃ r : Profile, (∑ i ∈ Finset.Icc 1 c, r i) = K ∧
      (∑ i ∈ Finset.Icc 1 c, i * r i) = M ∧
      (∀ i, i ≠ a → i ≠ a+1 → r i = ⌊q i⌋₊) ∧
      (∀ i, |(r i:ℝ) - q i| ≤ (c:ℝ)^2 + 1) := by
  let s := Finset.Icc 1 c
  let f (i : ℕ) := ⌊q i⌋₊
  let D : ℤ := (K:ℤ) - ∑ i ∈ s, (f i:ℤ)
  let E : ℤ := (M:ℤ) - ∑ i ∈ s, (i:ℤ) * (f i:ℤ)
  have hf (i : ℕ) : (f i:ℝ) ≤ q i := Nat.floor_le (hq i).le
  have hf' (i : ℕ) : q i < (f i:ℝ)+1 := Nat.lt_floor_add_one (q i)
  have hD : (D:ℝ) = ∑ i ∈ s, (q i - (f i:ℝ)) := by
    unfold D s
    rw [Finset.sum_sub_distrib,h1]
    push_cast
    rfl
  have hE : (E:ℝ) = ∑ i ∈ s, ((i:ℝ)*q i - (i:ℝ)*f i) := by
    unfold E s
    rw [Finset.sum_sub_distrib,h2]
    push_cast
    rfl
  have hD' : 0 ≤ (D:ℝ) ∧ (D:ℝ) ≤ c := by
    rw [hD]
    refine ⟨Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hf i)), ?_⟩
    refine le_trans (Finset.sum_le_sum (g := fun _ => (1:ℝ))
      (fun i _ => by linarith only [hf' i])) ?_
    simp [s,Nat.card_Icc]
  have hE' : 0 ≤ (E:ℝ) ∧ (E:ℝ) ≤ (c:ℝ)^2 := by
    rw [hE]
    constructor
    · exact Finset.sum_nonneg (fun i _ => sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left (hf i) (Nat.cast_nonneg i)))
    refine le_trans (Finset.sum_le_sum (g := fun _ => (c:ℝ)) ?_) ?_
    · intro i hi
      have hi' : (i:ℝ) ≤ c := by exact_mod_cast (Finset.mem_Icc.mp hi).2
      linarith only [hi',mul_le_mul_of_nonneg_left (hf' i).le (Nat.cast_nonneg (α := ℝ) i)]
    simp [s,Nat.card_Icc,nsmul_eq_mul,sq]
  let X : ℤ := ((a:ℤ)+1)*D - E
  let Y : ℤ := E - (a:ℤ)*D
  have ha' : (a:ℝ)+1 ≤ c := by exact_mod_cast hb
  have hX : |(X:ℝ)| ≤ (c:ℝ)^2 ∧ |(Y:ℝ)| ≤ (c:ℝ)^2 := by
    have hd := mul_le_mul ha' hD'.2 hD'.1 (Nat.cast_nonneg c)
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hD'.1
    unfold X Y
    push_cast
    simp only [abs_le]
    constructor <;> constructor <;> linarith only [hD',hE',hd,he]
  let u (i : ℕ) : ℤ := (f i:ℤ) + (if i = a then X else 0) + (if i = a+1 then Y else 0)
  have hu (i : ℕ) : 0 ≤ u i ∧ |(u i:ℝ) - q i| ≤ (c:ℝ)^2 + 1 := by
    have hx := abs_le.mp hX.1
    have hy := abs_le.mp hX.2
    have hh : 0 ≤ (u i:ℝ) ∧ |(u i:ℝ) - q i| ≤ (c:ℝ)^2 + 1 := by
      have hF := hf i
      have hF' := hf' i
      have hq' := Nat.cast_nonneg (α := ℝ) (f i)
      unfold u
      by_cases hi : i = a
      · subst i
        simp only [if_true, if_neg (by omega : a ≠ a+1), add_zero,Int.cast_add,
          Int.cast_natCast, abs_le]
        exact ⟨by nlinarith only [h3,hF',hx,hc],by constructor <;> linarith only [hF,hF',hx]⟩
      by_cases hi' : i = a+1
      · subst i
        simp only [if_true, if_neg hi, add_zero, Int.cast_add,Int.cast_natCast,abs_le]
        exact ⟨by nlinarith only [h4,hF',hy,hc],by constructor <;> linarith only [hF,hF',hy]⟩
      simp only [if_neg hi,if_neg hi',add_zero,Int.cast_natCast,abs_le]
      exact ⟨hq',by constructor <;> linarith only [hF,hF',sq_nonneg (c:ℝ)]⟩
    exact ⟨by exact_mod_cast hh.1,hh.2⟩
  let r : Profile := fun i => (u i).toNat
  have hr (i : ℕ) : (r i:ℤ) = u i := Int.toNat_of_nonneg (hu i).1
  have ham : a ∈ s := Finset.mem_Icc.mpr ⟨ha, by omega⟩
  have hbm : a+1 ∈ s := Finset.mem_Icc.mpr ⟨by omega, hb⟩
  refine ⟨r,?_,?_,?_,?_⟩
  · suffices (∑ i ∈ s, (r i:ℤ)) = K by exact_mod_cast this
    simp_rw [hr,u,Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', ham,hbm,if_true]
    unfold X Y D
    ring
  · suffices (∑ i ∈ s, (i:ℤ)*(r i:ℤ)) = M by exact_mod_cast this
    simp_rw [hr,u,mul_add,Finset.sum_add_distrib]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq', ham,hbm,if_true]
    unfold X Y E
    push_cast
    ring
  · intro i hi hi'
    have he : (r i:ℤ) = f i := by rw [hr]; simp [u,hi,hi']
    exact_mod_cast he
  · intro i
    have he := (hu i).2
    rw [← hr i, Int.cast_natCast] at he
    exact he
theorem L23 (hn : cutoff ≤ n) (M K c : ℕ) (hp : Params n M K c)
    (hz : ∃! z, Saddle M K c z) (hg : SubGaussian M K c) :
    ∃ r, Rounded n M K c r := by
  have hs : Saddle M K c (zeta M K c) := Classical.epsilon_spec hz.exists
  obtain ⟨hc,hc',_,_,_,_⟩ := L23_aux1 hn hp
  obtain ⟨ha,hb,hd⟩ := L23_aux6 hn hp
  have hk : 0 < (K:ℝ) := by exact_mod_cast hp.2.2.1
  have hc1 : 1 ≤ c := by omega
  let q (i : ℕ) := (K:ℝ)*distSize c (zeta M K c) i
  have hq (i : ℕ) : 0 < q i :=
    mul_pos hk (div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 hc1))
  have h1 : (∑ i ∈ Finset.Icc 1 c, q i) = K := by
    unfold q
    rw [← Finset.mul_sum,L22_aux7 hs.1 hc1,mul_one]
  have h2 : (∑ i ∈ Finset.Icc 1 c, (i:ℝ)*q i) = M := by
    unfold q
    simp_rw [mul_left_comm _ (K:ℝ), ← Finset.mul_sum,hs.2,mul_div_cancel₀ _ hk.ne']
  have h3 : 2 * (c:ℝ)^2 ≤ q (M/K) := L23_aux4 hn hp hs _ hd (by omega)
  have h4 : 2 * (c:ℝ)^2 ≤ q (M/K+1) := L23_aux4 hn hp hs _ (by omega) hb
  obtain ⟨r,hr,hr',hf,he⟩ := L23_aux7 q hc ha hb hq h1 h2 h3 h4
  refine ⟨r, hr, hr', ?_, fun i _ => hf i, ?_⟩
  · intro i hi hir
    apply L23_aux5 hn hp hg hi hs
    change 1 ≤ q i
    by_cases hai : i = M/K
    · rw [hai]; nlinarith only [hc,h3]
    by_cases hbi : i = M/K+1
    · rw [hbi]; nlinarith only [hc,h4]
    have hir' : 1 ≤ (r i:ℝ) := by exact_mod_cast hir
    rw [hf _ hai hbi] at hir'
    exact hir'.trans (Nat.floor_le (hq i).le)
  · refine le_trans (Finset.sum_le_sum (g := fun _ => (c:ℝ)^2 + 1) (fun i _ => he i)) ?_
    rw [Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    have hl := (L21_aux1 hn).2.1
    calc
      _ ≤ 3 * L n * ((3 * L n)^2 + 1) := by gcongr
      _ ≤ (L n)^4 := by
        have hl' : 0 < L n := by linarith only [hl]
        nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (L n)^3 by positivity),
          mul_le_mul_of_nonneg_right (show 1 ≤ (L n)^2 by nlinarith only [hl]) hl'.le,hl']
theorem L24_aux1 (m : ℕ) :
    (m:ℝ) * Real.log m - m ≤ Real.log m.factorial ∧
    Real.log m.factorial ≤ (m:ℝ) * Real.log m - m + 1 + Real.log m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ,Nat.cast_mul, Nat.cast_succ, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos m).ne')]
    rcases eq_or_ne m 0 with hm|hm
    · subst m; norm_num
    have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hq : 0 < (m:ℝ)+1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hq hp)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hp hq)
    rw [Real.log_div hq.ne' hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at h1
    rw [Real.log_div hp.ne' hq.ne', le_sub_iff_add_le, le_div_iff₀ hq] at h2
    constructor <;> linarith only [h1,h2,ih]
theorem L24_aux2 (m : ℕ) {q l : ℝ} (hq : 0 < q) (hl : 1 ≤ l) (hm : Real.log m ≤ l)
    (hg : q < (m:ℝ) → 1 ≤ q) :
    |Real.log m.factorial - ((m:ℝ) * Real.log q - m)| ≤
      (l+1) * (|(m:ℝ)-q| + 1) := by
  obtain ⟨h1,h2⟩ := L24_aux1 m
  have h3 := abs_nonneg ((m:ℝ)-q)
  have h4 := le_abs_self ((m:ℝ)-q)
  have h5 := neg_le_abs ((m:ℝ)-q)
  have he := mul_le_mul_of_nonneg_right hl h3
  rw [abs_le]
  rcases eq_or_ne m 0 with hm'|hm'
  · subst m
    simp only [Nat.cast_zero,zero_mul,sub_zero] at *
    constructor <;> nlinarith only [h1,h2,he,h3,hl,hm]
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm'
  constructor
  · have hb := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at hb
    linarith only [hb,h1,h3,h5,he,hl]
  rcases le_or_gt (m:ℝ) q with h|h
  · linarith only [h2, hm,he,h3, mul_le_mul_of_nonneg_left (Real.log_le_log hp h) hp.le]
  have hb := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne', le_sub_iff_add_le, le_div_iff₀ hq] at hb
  have hl' : Real.log m - Real.log q ≤ l := by linarith only [hm,Real.log_nonneg (hg h)]
  linarith only [hb,h2,hm,h4,mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hl),
    mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr h.le)]
set_option maxHeartbeats 800000 in
theorem L24_aux3 {M K c : ℕ} {r : Profile} (hs : Saddle M K c (zeta M K c))
    (hk : 0 < K) (hc : 1 ≤ c) (hr : Rounded n M K c r) :
    let q (i : ℕ) := (K:ℝ) * distSize c (zeta M K c) i
    Real.log (multiplicity M c r) - edgesIn c r * Real.log 2 - S M K c =
      Real.log M.factorial - ((M:ℝ) * Real.log M - M) -
        ∑ i ∈ Finset.Icc 1 c, (Real.log (r i).factorial - ((r i:ℝ) * Real.log (q i) - r i)) := by
  intro q
  let z := zeta M K c
  let s := Finset.Icc 1 c
  have hz : 0 < z := hs.1
  have hH := L21_aux3 hz hc
  have hf (i : ℕ) : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
  have h1 : ∑ i ∈ s, (r i:ℝ) = K := by exact_mod_cast hr.1
  have h2 : ∑ i ∈ s, (i:ℝ) * r i = M := by exact_mod_cast hr.2.1
  have hq (i : ℕ) : Real.log (q i) = Real.log K + (i:ℝ) * Real.log z -
      d i * Real.log 2 - Real.log i.factorial - Real.log (Hpoly c z) := by
    change Real.log ((K:ℝ) * (wt z i / Hpoly c z)) = _
    rw [Real.log_mul (by positivity) (div_pos (L21_aux2 hz i) hH).ne',
      Real.log_div (L21_aux2 hz i).ne' hH.ne']
    unfold wt
    rw [Real.log_div (by positivity) (hf i).ne',Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    ring
  have he (i : ℕ) :
      Real.log (r i).factorial - ((r i:ℝ)*Real.log (q i) - r i) =
      Real.log ((i.factorial:ℝ)^(r i)*(r i).factorial) +
        ((r i:ℝ)*d i)*Real.log 2 - (r i:ℝ)*Real.log K -
        ((i:ℝ)*r i)*Real.log z + (r i:ℝ)*Real.log (Hpoly c z) + r i := by
    rw [hq,Real.log_mul (pow_pos (hf i) _).ne' (hf _).ne',Real.log_pow]
    ring
  have hprod (i : ℕ) (_ : i ∈ s) :
      (i.factorial:ℝ)^(r i)*(r i).factorial ≠ 0 :=
    (mul_pos (pow_pos (hf _) _) (hf _)).ne'
  have e : Real.log (multiplicity M c r) = Real.log M.factorial -
      ∑ i ∈ s, Real.log ((i.factorial:ℝ)^(r i)*(r i).factorial) := by
    unfold multiplicity
    rw [Real.log_div (hf M).ne' (Finset.prod_ne_zero_iff.mpr hprod),Real.log_prod hprod]
  rw [e]
  unfold edgesIn S
  change _ - (∑ i ∈ s, (r i:ℝ) * d i) * Real.log 2 -
    ((M:ℝ) * Real.log M - M - K * Real.log K + K + K * Real.log (Hpoly c z) - M * Real.log z) =
      _ - ∑ i ∈ s, _
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,h1,h2]
  ring
theorem L24 (hn : cutoff ≤ n) (M K c : ℕ) (hp : Params n M K c)
    (hz : ∃! z, Saddle M K c z) {r : Profile} (hr : Rounded n M K c r) :
    ProfileOK n M K c r := by
  refine ⟨hr,?_⟩
  have hs : Saddle M K c (zeta M K c) := Classical.epsilon_spec hz.exists
  obtain ⟨hc,hc',_,hkn,_,_⟩ := L23_aux1 hn hp
  obtain ⟨ha,hb,hd⟩ := L23_aux6 hn hp
  have hk := hp.2.2.1
  have hc1 : 1 ≤ c := by omega
  have hl := (L21_aux1 hn).2.1
  have hl' : 1 ≤ L n := by linarith only [hl]
  have hnlog : Real.log n ≤ L n := by
    have he : L n * Real.log 2 = Real.log n :=
      div_mul_cancel₀ _ (by linarith only [Real.log_two_gt_d9])
    nlinarith only [hl,he,Real.log_two_lt_d9]
  let q (i : ℕ) := (K:ℝ)*distSize c (zeta M K c) i
  let E (i : ℕ) := Real.log (r i).factorial - ((r i:ℝ)*Real.log (q i) - r i)
  let s := Finset.Icc 1 c
  have hlog (m : ℕ) (hm : m ≤ n) : Real.log m ≤ L n := by
    by_cases h : m = 0
    · rw [h,Nat.cast_zero,Real.log_zero]; linarith only [hl]
    have hp' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact (Real.log_le_log hp' (by exact_mod_cast hm : (m:ℝ) ≤ n)).trans hnlog
  have he (i : ℕ) (hi : i ∈ s) :
      |E i| ≤ (L n + 1) * (|(r i:ℝ) - q i| + 1) := by
    have hq : 0 < q i :=
      mul_pos (by positivity) (div_pos (L21_aux2 hs.1 i) (L21_aux3 hs.1 hc1))
    have hrK : r i ≤ K :=
      (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hi).trans_eq hr.1
    apply L24_aux2 _ hq hl' (hlog _ (hrK.trans hkn))
    intro h
    by_cases hia : i = M/K
    · exact (show (1:ℝ) ≤ 2 * (c:ℝ)^2 by nlinarith only [hc]).trans
        (L23_aux4 hn hp hs i (by omega) (by omega))
    by_cases hib : i = M/K+1
    · exact (show (1:ℝ) ≤ 2 * (c:ℝ)^2 by nlinarith only [hc]).trans
        (L23_aux4 hn hp hs i (by omega) (by omega))
    rw [hr.2.2.2.1 i hi hia hib] at h
    exact False.elim ((not_lt.mpr (Nat.floor_le hq.le)) h)
  have hEs : |∑ i ∈ s, E i| ≤ (L n + 1) * ((L n)^4 + 3 * L n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum he).trans ?_)
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add hr.2.2.2.2 (by simpa [s,Nat.card_Icc] using hc'))
      (by linarith only [hl])
  have hM : |Real.log M.factorial - ((M:ℝ)*Real.log M - M)| ≤ L n + 1 := by
    obtain ⟨h1,h2⟩ := L24_aux1 M
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith only [h2,hlog M hp.2.1]
  rw [L24_aux3 hs hk hc1 hr]
  have hbnd : L n + 1 + (L n + 1) * ((L n)^4 + 3 * L n) ≤ (L n)^8 := by
    have hpow (i : ℕ) (hi : i ≤ 5) := pow_le_pow_right₀ hl' hi
    have h6 : 10 * (L n)^5 ≤ (L n)^6 := by
      linarith only [mul_le_mul_of_nonneg_right (show 10 ≤ L n by linarith only [hl])
        (pow_nonneg (zero_le_one.trans hl') 5)]
    have h8 := pow_le_pow_right₀ hl' (show 6 ≤ 8 by decide)
    linarith only [hpow 0 (by decide), hpow 1 (by decide), hpow 2 (by decide),
      hpow 4 (by decide),h6,h8]
  rw [abs_le] at hM hEs ⊢
  change _ ≤ _ - (∑ i ∈ s, E i) ∧ _ - (∑ i ∈ s, E i) ≤ _
  constructor <;> linarith only [hM,hEs,hbnd]
theorem L25 (hn : cutoff ≤ n) : Catalog n := by
  intro M K c hp
  have hz := L21 hn M K c hp
  have hg := L22 hn M K c hp hz
  obtain ⟨r, hr⟩ := L23 hn M K c hp hz hg
  exact ⟨hz, hg, r, L24 hn M K c hp hz hr⟩
structure Trial (n : ℕ) where
  C : Finset (Item n)
  term : Item n → Graph n → ℝ
  raw : Item n → ℝ
  norm : ℝ
  near : Item n → Item n → Prop
  farCost : Item n → Item n → ℝ
  nearCost : Item n → Item n → ℝ
  loss : ℝ
  cap : ℝ
def Trial.Z (T : Trial n) (G : Graph n) := ∑ i ∈ T.C, T.term i G
def Trial.Valid (T : Trial n) (s : Finset (Graph n)) (k : ℕ) : Prop :=
  ∀ G ∈ s, k < chi G → T.Z G = 0
def Trial.ScaleOK (T : Trial n) : Prop :=
  0 < T.norm ∧ 0 ≤ T.loss ∧ 0 ≤ T.cap ∧ T.loss * T.cap ≤ eps n * T.norm ∧
  (∀ i ∈ T.C, 0 ≤ T.raw i) ∧ (1-eps n)*T.norm ≤ ∑ i ∈ T.C, T.raw i ∧
  (∑ i ∈ T.C, T.raw i) ≤ T.norm
def Trial.First (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, (1-eps n)*T.raw i ≤ av s (T.term i)
def Trial.Far (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, ¬ T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤
      (1+eps n) * (T.raw i * T.raw j * T.farCost i j)
def Trial.Close (T : Trial n) (s : Finset (Graph n)) : Prop :=
  ∀ i ∈ T.C, ∀ j ∈ T.C, T.near i j →
    av s (fun G => T.term i G * T.term j G) ≤ T.raw i * T.loss * T.nearCost i j
def Trial.FarSum (T : Trial n) : Prop :=
  (∑ i ∈ T.C, ∑ j ∈ T.C with ¬ T.near i j, T.raw i * T.raw j * T.farCost i j)
    ≤ (1+eps n)*T.norm^2
def Trial.CloseSum (T : Trial n) : Prop :=
  ∀ i ∈ T.C, (∑ j ∈ T.C with T.near i j, T.nearCost i j) ≤ T.cap
theorem L26 (T : Trial n) (s : Finset (Graph n)) (hs : T.ScaleOK) (hf : T.First s) :
    (1-eps n)^2*T.norm ≤ av s T.Z := by
  have he : 0 ≤ 1-eps n := by
    unfold eps
    linarith [show err n ≤ 1/100 from min_le_left _ _]
  have h := Finset.sum_le_sum hf
  unfold av at h ⊢
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_comm] at h
  rw [sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hs.2.2.2.2.2.1 he).trans h
theorem L27 (T : Trial n) (s : Finset (Graph n))
    (ha : T.Far s) (hp : T.FarSum) :
    (∑ i ∈ T.C, ∑ j ∈ T.C with ¬ T.near i j,
      av s (fun G => T.term i G * T.term j G)) ≤ (1+eps n)^2*T.norm^2 := by
  have he : 0 ≤ 1+eps n := by unfold eps; linarith [L11 n]
  rw [sq, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp he)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  exact ha i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
theorem L28 (T : Trial n) (s : Finset (Graph n)) (hs : T.ScaleOK)
    (ha : T.Close s) (hp : T.CloseSum) :
    (∑ i ∈ T.C, ∑ j ∈ T.C with T.near i j,
      av s (fun G => T.term i G * T.term j G)) ≤ eps n*T.norm^2 := by
  obtain ⟨ht,hl,hc,hb,hr,_,hu⟩ := hs
  calc
    _ ≤ ∑ i ∈ T.C, T.raw i * T.loss * T.cap := by
      apply Finset.sum_le_sum
      intro i hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp i hi) (mul_nonneg (hr i hi) hl))
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      exact ha i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    _ = (∑ i ∈ T.C, T.raw i) * (T.loss * T.cap) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
    _ ≤ T.norm * (eps n * T.norm) := mul_le_mul hu hb (mul_nonneg hl hc) ht.le
    _ = _ := by ring
theorem L29 (T : Trial n) (s : Finset (Graph n)) (hs : T.ScaleOK)
    (ha : T.Far s) (hp : T.FarSum) (hb : T.Close s) (hq : T.CloseSum) :
    av s (fun G => (T.Z G)^2) ≤ ((1+eps n)^2+eps n)*T.norm^2 := by
  have h := add_le_add (L28 T s hs hb hq) (L27 T s ha hp)
  rw [← Finset.sum_add_distrib] at h
  simp only [Finset.sum_filter_add_sum_filter_not] at h
  rw [add_comm ((1+eps n)^2), add_mul]
  refine le_trans (le_of_eq ?_) h
  simp only [av, Trial.Z, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm (s := s)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp only [mul_comm]
theorem L30 (T : Trial n) (s : Finset (Graph n)) (hne : s.Nonempty)
    (P : Graph n → Prop) (hv : ∀ G ∈ s, P G → T.Z G = 0)
    (hs : T.ScaleOK) (hf : T.First s) (ha : T.Far s) (hp : T.FarSum)
    (hb : T.Close s) (hq : T.CloseSum) : mass s P ≤ err n / 2 := by
  have h := L26 T s hs hf
  have hm := L29 T s hs ha hp hb hq
  have he : 0 ≤ eps n := div_nonneg (L11 n) (by norm_num)
  have hu : eps n ≤ 1/10000 := by
    unfold eps
    linarith [show err n ≤ 1/100 from min_le_left _ _]
  have hq' : (1+eps n)^2+eps n ≤ (1+err n/2)*((1-eps n)^2)^2 := by
    have h1 : 1-4*eps n ≤ ((1-eps n)^2)^2 := by
      nlinarith [sq_nonneg (((1-eps n)^2)-1)]
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [L11 n] : 0 ≤ 1+err n/2)
    have h3 : err n = 100*eps n := by unfold eps; ring
    rw [h3] at h2 ⊢
    nlinarith
  have ht := hs.1
  have hh : 0 < (1-eps n)^2*T.norm :=
    mul_pos (pow_pos (by linarith) _) ht
  apply L9 hne P T.Z _ hv (hh.trans_le h)
  refine hm.trans ((mul_le_mul_of_nonneg_right hq' (sq_nonneg T.norm)).trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le h _) (by linarith [L11 n])
section Avoidance
variable {ι : Type} [Fintype ι]
def allOn (p : ι → ℝ) (U : Finset ι) := ∏ e ∈ U, p e
def probBits (p : ι → ℝ) (Q : Finset ι → Prop) : ℝ :=
  ∑ R ∈ Finset.univ with Q R, allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e))
def avoids {m : ℕ} (E : Fin m → Finset ι) (R : Finset ι) :=
  ∀ j, ¬ E j ⊆ R
def BitLoss : Prop :=
  ∀ (α : Type) [Fintype α] (p : α → ℝ) (_ : ∀ e, 0 ≤ p e ∧ p e < 1)
    (m : ℕ) (E : Fin m → Finset α) (_ : ∀ i, (E i).Nonempty) (U : Finset α)
    (D : Finset (Fin m)), (∀ i ∈ D, ¬ Disjoint (E i) U) →
    let C := probBits p (avoids E)
    let change := allOn p U - probBits p (fun R => U ⊆ R ∧ avoids E R) / C
    let N := Finset.univ.filter fun i => ¬ Disjoint (E i) U
    let q := fun i => allOn p (E i \ U)
    let r := ∑ i ∈ D, q i
    let s := ∑ i ∈ N \ D, q i
    let loss := ∑ i ∈ D, q i *
      (∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i),
        allOn p (E j \ (U ∪ E i)))
    let cov := ∑ i ∈ D, (allOn p (U ∪ E i) - allOn p U * allOn p (E i))
    0 ≤ change ∧ change ≤ allOn p U * (r+s) ∧
    |change-cov| ≤ 10*allOn p U*(s + r^2 + loss)
theorem L30a_split (e : ι) (f : Finset ι → ℝ) :
    (∑ R, f R) = ∑ R ∈ Finset.univ with e ∉ R, (f R + f (insert e R)) := by
  rw [Finset.sum_add_distrib]
  have he : (∑ R ∈ Finset.univ with e ∉ R, f (insert e R)) =
      ∑ R ∈ Finset.univ with e ∈ R, f R := by
    refine Finset.sum_bij' (fun R _ => insert e R) (fun R _ => R.erase e)
      (by simp) (by simp) ?_ ?_ (by simp)
    · exact fun R h => Finset.erase_insert (Finset.mem_filter.mp h).2
    · exact fun R h => Finset.insert_erase (Finset.mem_filter.mp h).2
  rw [he, add_comm, Finset.sum_filter_add_sum_filter_not]
theorem L30a_one (p : ι → ℝ) (e : ι) (Q : Finset ι → Prop) :
    probBits p (fun R => e ∈ R ∧ Q R) =
      p e * probBits p (fun R => Q (insert e R)) := by
  unfold probBits
  rw [Finset.sum_filter, Finset.sum_filter, L30a_split e, L30a_split e
    (fun R => if Q (insert e R) then
      allOn p R * (∏ a ∈ Finset.univ \ R, (1-p a)) else 0), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R hR
  have h := (Finset.mem_filter.mp hR).2
  have hd : (Finset.univ \ R) = insert e (Finset.univ \ insert e R) := by
    ext a
    by_cases ha : a = e <;> simp [ha,h]
  have hh : e ∉ (Finset.univ \ insert e R) := by simp
  by_cases hq : Q (insert e R)
  · simp [h,hq,allOn,hd,Finset.prod_insert hh,Finset.prod_insert h]
    <;> ring
  · simp [h,hq]
theorem L30a_force (p : ι → ℝ) (T : Finset ι) (Q : Finset ι → Prop) :
    probBits p (fun R => T ⊆ R ∧ Q R) =
      allOn p T * probBits p (fun R => Q (R ∪ T)) := by
  induction T using Finset.induction_on generalizing Q with
  | empty => simp [allOn]
  | @insert e T he ih =>
    have heq : (fun R => insert e T ⊆ R ∧ Q R) = fun R =>
        e ∈ R ∧ (T ⊆ R ∧ Q R) := by
      funext R
      apply propext
      exact ⟨fun h => ⟨h.1 (Finset.mem_insert_self _ _),
        fun _ ha => h.1 (Finset.mem_insert.mpr (Or.inr ha)), h.2⟩,
        fun h => ⟨Finset.insert_subset h.1 h.2.1, h.2.2⟩⟩
    have hk : (fun R => T ⊆ insert e R ∧ Q (insert e R)) =
        fun R => T ⊆ R ∧ Q (insert e R) := by
      funext R
      have hh : T ⊆ insert e R ↔ T ⊆ R := by
        constructor
        · intro h a ha
          rcases Finset.mem_insert.mp (h ha) with rfl | hr
          · exact (he ha).elim
          · exact hr
        · intro h a ha
          exact Finset.mem_insert.mpr (Or.inr (h ha))
      rw [hh]
    rw [heq, L30a_one p e (fun R => T ⊆ R ∧ Q R), hk,
      ih (fun R => Q (insert e R))]
    simp [allOn, Finset.prod_insert he, mul_assoc]
theorem L30a_pos (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {m : ℕ} (E : Fin m → Finset ι) (hE : ∀ i, (E i).Nonempty) :
    0 < probBits p (avoids E) := by
  apply Finset.sum_pos'
  · exact fun R _ => mul_nonneg (Finset.prod_nonneg fun e _ => (hp e).1)
      (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2.le)
  refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨a,ha⟩ := hE i
    exact Finset.notMem_empty a (hi ha)
  · simp only [allOn, Finset.prod_empty, one_mul]
    exact Finset.prod_pos fun e _ => sub_pos.mpr (hp e).2
theorem L30a_nn (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1) (T : Finset ι) :
    0 ≤ allOn p T := Finset.prod_nonneg fun e _ => (hp e).1
theorem L30a_anti (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {T S : Finset ι} (h : T ⊆ S) : allOn p S ≤ allOn p T :=
  Finset.prod_le_prod_of_subset_of_le_one h (fun e _ => (hp e).1) (fun e _ _ => (hp e).2.le)
theorem L30a_union (p : ι → ℝ) (T S : Finset ι) :
    allOn p (T ∪ S) = allOn p T * allOn p (S \ T) := by
  unfold allOn
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
theorem L30a_mono (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {Q W : Finset ι → Prop} (h : ∀ R, Q R → W R) : probBits p Q ≤ probBits p W := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro R hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h R (Finset.mem_filter.mp hR).2⟩
  exact fun R _ _ => mul_nonneg (L30a_nn p hp R)
    (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2.le)
theorem L30a_down {m : ℕ} (E : Fin m → Finset ι) (R T : Finset ι)
    (h : avoids E (R ∪ T)) : avoids E R :=
  fun i hi => h i (fun a ha => Finset.mem_union.mpr (Or.inl (hi ha)))
theorem L30a_hit (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {m : ℕ} (E : Fin m → Finset ι) (T : Finset ι) :
    probBits p (fun R => T ⊆ R ∧ avoids E R) ≤ allOn p T * probBits p (avoids E) := by
  rw [L30a_force p T (avoids E)]
  exact mul_le_mul_of_nonneg_left (L30a_mono p hp (fun R => L30a_down E R T)) (L30a_nn p hp T)
theorem L30a_cover (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {m : ℕ} (Q W : Finset ι → Prop) (N : Finset (Fin m)) (T : Fin m → Finset ι)
    (h : ∀ R, Q R → ¬ W R → ∃ i ∈ N, T i ⊆ R) :
    probBits p Q - probBits p W ≤ ∑ i ∈ N, probBits p (fun R => T i ⊆ R ∧ Q R) := by
  unfold probBits
  simp only [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro R _
  have hw : 0 ≤ allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e)) :=
    mul_nonneg (L30a_nn p hp R) (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2.le)
  by_cases hq : Q R
  · by_cases hv : W R
    · rw [if_pos hq, if_pos hv, sub_self]
      exact Finset.sum_nonneg fun i _ => by split <;> first | exact hw | exact le_refl _
    obtain ⟨i,hi,hs⟩ := h R hq hv
    rw [if_pos hq, if_neg hv, sub_zero]
    refine le_trans ?_ (Finset.single_le_sum (fun a _ => ?_) hi)
    · rw [if_pos ⟨hs,hq⟩]
    · split <;> first | exact hw | exact le_refl _
  · simp only [hq, and_false, if_false, Finset.sum_const_zero]
    split <;> linarith
theorem L30a_lower (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {m : ℕ} (Q W : Finset ι → Prop) (D : Finset (Fin m)) (T : Fin m → Finset ι)
    (h : ∀ R, W R → Q R) (ht : ∀ R i, T i ⊆ R → ¬ W R) :
    (∑ i ∈ D, (probBits p (fun R => T i ⊆ R ∧ Q R) -
      ∑ j ∈ D.erase i, probBits p (fun R => T i ∪ T j ⊆ R ∧ Q R))) ≤
    probBits p Q - probBits p W := by
  unfold probBits
  simp only [Finset.sum_filter]
  simp_rw [show ∀ i, (∑ j ∈ D.erase i, ∑ R, if T i ∪ T j ⊆ R ∧ Q R then
      allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e)) else 0) =
      ∑ R, ∑ j ∈ D.erase i, if T i ∪ T j ⊆ R ∧ Q R then
      allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e)) else 0 from fun _ => Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro R _
  let w := allOn p R * (∏ e ∈ Finset.univ \ R, (1-p e))
  have hw : 0 ≤ w :=
    mul_nonneg (L30a_nn p hp R) (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2.le)
  have hn (i : Fin m) :
      0 ≤ ∑ j ∈ D.erase i, if T i ∪ T j ⊆ R ∧ Q R then w else 0 :=
    Finset.sum_nonneg fun _ _ => by split <;> first | exact hw | exact le_refl _
  by_cases ha : ∃ i ∈ D, T i ⊆ R ∧ Q R
  · obtain ⟨i,hi,hts,hq⟩ := ha
    rw [if_pos hq, if_neg (ht R i hts), sub_zero, ← Finset.add_sum_erase _ _ hi,
      if_pos ⟨hts,hq⟩]
    refine le_trans (add_le_add (sub_le_self _ (hn i)) (Finset.sum_nonpos ?_)) (by rw [add_zero])
    intro j hj
    apply sub_nonpos.mpr
    split
    next hjq =>
      have hmem : i ∈ D.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm,hi⟩
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => ?_) hmem)
      · rw [if_pos ⟨Finset.union_subset hjq.1 hts,hq⟩]
      · split <;> first | exact hw | exact le_refl _
    next => exact hn j
  · refine le_trans (Finset.sum_nonpos ?_) ?_
    · intro i hi
      rw [if_neg (fun hq => ha ⟨i,hi,hq⟩)]
      exact sub_nonpos.mpr (hn i)
    · by_cases hv : W R
      · rw [if_pos hv, if_pos (h R hv), sub_self]
      rw [if_neg hv, sub_zero]
      split <;> first | exact hw | exact le_refl _
theorem L30a_crude (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {m : ℕ} (E : Fin m → Finset ι) (T : Finset ι) (N : Finset (Fin m))
    (h : ∀ i, ¬ Disjoint (E i) T → i ∈ N) :
    probBits p (avoids E) - probBits p (fun R => avoids E (R ∪ T)) ≤
    (∑ i ∈ N, allOn p (E i \ T)) * probBits p (avoids E) := by
  rw [Finset.sum_mul]
  refine le_trans (L30a_cover p hp (avoids E) (fun R => avoids E (R ∪ T)) N
    (fun i => E i \ T) ?_) (Finset.sum_le_sum fun i _ => L30a_hit p hp E _)
  intro R hR hno
  unfold avoids at hno
  push Not at hno
  obtain ⟨i,hi⟩ := hno
  have hh : E i \ T ⊆ R := by
    intro a ha
    obtain ⟨ha1,ha2⟩ := Finset.mem_sdiff.mp ha
    exact (Finset.mem_union.mp (hi ha1)).resolve_right ha2
  refine ⟨i,h i ?_,hh⟩
  intro hd
  exact hR i fun a ha => hh (Finset.mem_sdiff.mpr ⟨ha,Finset.disjoint_left.mp hd ha⟩)
theorem L30a_local (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {m : ℕ} (E : Fin m → Finset ι) (hE : ∀ i, (E i).Nonempty)
    (U : Finset ι) (i : Fin m) (T : Finset ι) (ht : T ⊆ E i) :
    let J := Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i)
    let M := ∑ j ∈ J, allOn p (E j \ (U ∪ E i))
    let C := probBits p (avoids E)
    C - probBits p (fun R => avoids E (R ∪ T)) ≤ (allOn p (E i \ T) + M) * C := by
  intro J M C
  have hsub : T ⊆ U ∪ E i := fun _ h => Finset.mem_union.mpr (Or.inr (ht h))
  have hx : i ∉ J := by simp [J]
  refine le_trans (L30a_crude p hp E T (insert i J) ?_) ?_
  · intro j hj
    by_cases he : j = i
    · exact Finset.mem_insert.mpr (Or.inl he)
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,?_⟩))
    obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp hj
    exact Finset.not_disjoint_iff.mpr ⟨a,ha,hsub hb⟩
  · rw [Finset.sum_insert hx]
    refine mul_le_mul_of_nonneg_right (add_le_add (le_refl _) ?_) (L30a_pos p hp E hE).le
    exact Finset.sum_le_sum fun j _ => L30a_anti p hp
      (Finset.sdiff_subset_sdiff (fun _ h => h) hsub)
theorem L30a_single (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {m : ℕ} (E : Fin m → Finset ι) (hE : ∀ i, (E i).Nonempty)
    (U : Finset ι) (i : Fin m) :
    let J := Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i)
    let M := ∑ j ∈ J, allOn p (E j \ (U ∪ E i))
    let q := allOn p (E i \ U)
    let a := allOn p (E i)
    let C := probBits p (avoids E)
    let H := probBits p (fun R => E i \ U ⊆ R ∧ avoids E R)
    (q - a - q*M)*C ≤ H ∧ H ≤ (q - a + q^2 + q*M)*C := by
  intro J M q a C H
  let F := E i \ U
  let G := E i \ F
  have hF : F ⊆ E i := Finset.sdiff_subset
  have hG : G ⊆ E i := Finset.sdiff_subset
  have hfg : E i \ G = F := by
    ext e
    simp only [G, Finset.mem_sdiff]
    by_cases h : e ∈ F
    · simp [h,hF h]
    · simp [h]
  have ha : a = q * allOn p G := by
    unfold a q G F allOn
    rw [mul_comm, Finset.prod_sdiff hF]
  have hf : H = q * probBits p (fun R => avoids E (R ∪ F)) := L30a_force p F (avoids E)
  have hn : 0 ≤ q := L30a_nn p hp F
  constructor
  · have hl : C - probBits p (fun R => avoids E (R ∪ F)) ≤
        (allOn p G + M)*C := L30a_local p hp E hE U i F hF
    rw [hf,ha]
    linarith only [mul_le_mul_of_nonneg_left hl hn]
  · have hx : probBits p (fun R => avoids E (R ∪ F)) +
        probBits p (fun R => G ⊆ R ∧ avoids E R) ≤ C := by
      unfold C probBits
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro R _
      have hw := mul_nonneg (L30a_nn p hp R)
        (Finset.prod_nonneg (s := Finset.univ \ R) (f := fun e => 1-p e)
          fun e _ => sub_nonneg.mpr (hp e).2.le)
      by_cases h : avoids E (R ∪ F)
      · have hv : ¬ G ⊆ R := by
          intro hv
          apply h i
          rw [← Finset.sdiff_union_of_subset hF]
          exact Finset.union_subset_union hv (fun _ he => he)
        simp [h, hv, L30a_down E R F h]
      · by_cases h' : avoids E R
        · simp only [h,h',if_false,if_true,zero_add]
          split <;> first | exact hw | exact le_refl _
        · simp [h,h']
    rw [L30a_force p G (avoids E)] at hx
    have hy : C - probBits p (fun R => avoids E (R ∪ G)) ≤ (q + M)*C := by
      have h := L30a_local p hp E hE U i G hG
      dsimp only at h
      rw [hfg] at h
      exact h
    have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => L30a_nn p hp _
    have hsmall : a ≤ q := L30a_anti p hp hF
    have hc : 0 ≤ C := (L30a_pos p hp E hE).le
    have hz := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (add_nonneg hn hm) hc)
    have hy' := mul_le_mul_of_nonneg_left hy (show 0 ≤ a from L30a_nn p hp _)
    rw [ha] at hy' hz
    rw [hf, ha]
    linarith only [mul_le_mul_of_nonneg_left hx hn, hy', hz]
theorem L30a_pairs (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {m : ℕ} (E : Fin m → Finset ι) (hE : ∀ i, (E i).Nonempty)
    (U : Finset ι) (D : Finset (Fin m)) (hd : ∀ i ∈ D, ¬ Disjoint (E i) U)
    (i : Fin m) :
    (∑ j ∈ D.erase i, probBits p (fun R => (E i \ U) ∪ (E j \ U) ⊆ R ∧ avoids E R)) ≤
    allOn p (E i \ U) * (∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i),
      allOn p (E j \ (U ∪ E i))) * probBits p (avoids E) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  have hs : D.erase i ⊆ Finset.univ.filter
      (fun j => j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i)) := by
    intro j hj
    obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
    obtain ⟨e,he,hU⟩ := Finset.not_disjoint_iff.mp (hd j hj')
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,
      Finset.not_disjoint_iff.mpr ⟨e,he,Finset.mem_union.mpr (Or.inl hU)⟩⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    mul_nonneg (mul_nonneg (L30a_nn p hp _) (L30a_nn p hp _)) (L30a_pos p hp E hE).le))
  apply Finset.sum_le_sum
  intro j _
  have hh : (E j \ U) \ (E i \ U) = E j \ (U ∪ E i) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [← hh, ← L30a_union]
  exact L30a_hit p hp E _
theorem L30a_sum (p : ι → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    {m : ℕ} (E : Fin m → Finset ι) (hE : ∀ i, (E i).Nonempty)
    (U : Finset ι) (D : Finset (Fin m)) (hd : ∀ i ∈ D, ¬ Disjoint (E i) U) :
    let C := probBits p (avoids E)
    let W := probBits p (fun R => avoids E (R ∪ U))
    let N := Finset.univ.filter fun i => ¬ Disjoint (E i) U
    let q := fun i => allOn p (E i \ U)
    let r := ∑ i ∈ D, q i
    let s := ∑ i ∈ N \ D, q i
    let loss := ∑ i ∈ D, q i *
      (∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i),
        allOn p (E j \ (U ∪ E i)))
    let b := ∑ i ∈ D, (q i - allOn p (E i))
    0 ≤ C - W ∧ C - W ≤ (r+s)*C ∧
    (b - 2*loss)*C ≤ C - W ∧ C - W ≤ (b + r^2 + loss + s)*C := by
  intro C W N q r s loss b
  let H := fun i => probBits p (fun R => E i \ U ⊆ R ∧ avoids E R)
  let M := fun i => ∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i),
      allOn p (E j \ (U ∪ E i))
  have hc : 0 ≤ C := (L30a_pos p hp E hE).le
  have hs : D ⊆ N := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd i hi⟩
  have hq (i) : 0 ≤ q i := L30a_nn p hp _
  have ht : C - W ≤ ∑ i ∈ N, H i := by
    apply L30a_cover p hp (avoids E) (fun R => avoids E (R ∪ U)) N (fun i => E i \ U)
    intro R hR hno
    unfold avoids at hno
    push Not at hno
    obtain ⟨i,hi⟩ := hno
    have hh : E i \ U ⊆ R := by
      intro a ha
      obtain ⟨ha1,ha2⟩ := Finset.mem_sdiff.mp ha
      exact (Finset.mem_union.mp (hi ha1)).resolve_right ha2
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hh⟩
    intro hj
    exact hR i fun a ha => hh (Finset.mem_sdiff.mpr ⟨ha,Finset.disjoint_left.mp hj ha⟩)
  refine ⟨sub_nonneg.mpr (L30a_mono p hp (fun R => L30a_down E R U)),?_,?_,?_⟩
  · have hr : r + s = ∑ i ∈ N, q i := by rw [add_comm]; exact Finset.sum_sdiff hs
    rw [hr,Finset.sum_mul]
    exact le_trans ht (Finset.sum_le_sum fun _ _ => L30a_hit p hp E _)
  · have hl := L30a_lower p hp (avoids E) (fun R => avoids E (R ∪ U))
      D (fun i => E i \ U) (fun R => L30a_down E R U) (by
        intro R i hh hno
        apply hno i
        intro a ha
        by_cases he : a ∈ U
        · exact Finset.mem_union.mpr (Or.inr he)
        exact Finset.mem_union.mpr (Or.inl (hh (Finset.mem_sdiff.mpr ⟨ha,he⟩))))
    apply le_trans _ hl
    change ((∑ i ∈ D, (q i - allOn p (E i))) - 2*(∑ i ∈ D, q i*M i))*C ≤ _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    refine le_trans ?_ (sub_le_sub (L30a_single p hp E hE U i).1
      (L30a_pairs p hp E hE U D hd i))
    change (q i - allOn p (E i) - 2 * (q i*M i))*C ≤
      (q i - allOn p (E i) - q i*M i)*C - q i*M i*C
    exact le_of_eq (by ring)
  · have hu : (∑ i ∈ D, H i) ≤ (b + r^2 + loss)*C := by
      have hx : (∑ i ∈ D, H i) ≤
          ∑ i ∈ D, (q i - allOn p (E i) + q i*r + q i*M i)*C := by
        apply Finset.sum_le_sum
        intro i hi
        refine le_trans (L30a_single p hp E hE U i).2 (mul_le_mul_of_nonneg_right ?_ hc)
        have hle : q i ≤ r := Finset.single_le_sum (fun j _ => hq j) hi
        change q i - allOn p (E i) + (q i)^2 + q i*M i ≤ _
        linarith only [mul_le_mul_of_nonneg_left hle (hq i)]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul] at hx
      rw [sq]
      exact hx
    have hv : (∑ i ∈ N \ D, H i) ≤ s*C := by
      unfold s
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun _ _ => L30a_hit p hp E _
    rw [← Finset.sum_sdiff hs] at ht
    linarith only [ht,hu,hv]
theorem L30a : BitLoss := by
  intro α inst p hp m E hE U D hd C change N q r s loss cov
  let W := probBits p (fun R => avoids E (R ∪ U))
  let b := ∑ i ∈ D, (q i - allOn p (E i))
  let a := allOn p U
  have hpos : 0 < C := L30a_pos p hp E hE
  have ha : 0 ≤ a := L30a_nn p hp _
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => L30a_nn p hp _
  have hl : 0 ≤ loss := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (L30a_nn p hp _) (Finset.sum_nonneg fun _ _ => L30a_nn p hp _)
  have hc : cov = a*b := by
    unfold b cov
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [L30a_union, mul_sub]
  have he : change*C = a*(C-W) := by
    unfold change
    rw [L30a_force p U (avoids E),sub_mul,div_mul_cancel₀ _ hpos.ne',mul_sub]
  have hz : 0 ≤ C - W ∧ C - W ≤ (r+s)*C ∧
      (b-2*loss)*C ≤ C-W ∧ C-W ≤ (b + r^2 + loss + s)*C :=
    L30a_sum p hp E hE U D hd
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hpos
    rw [zero_mul,he]
    exact mul_nonneg ha hz.1
  · apply le_of_mul_le_mul_right _ hpos
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left hz.2.1 ha
  · rw [hc,abs_sub_le_iff]
    have hx := mul_nonneg ha hpos.le
    have h1 := mul_nonneg hx hs
    have h2 := mul_nonneg hx hl
    have h3 := mul_nonneg hx (sq_nonneg r)
    change change - a*b ≤ 10*a*(s+r^2+loss) ∧ a*b-change ≤ 10*a*(s+r^2+loss)
    constructor
    · apply le_of_mul_le_mul_right _ hpos
      linarith only [he, h1,h2,h3,mul_le_mul_of_nonneg_left hz.2.2.2 ha]
    · apply le_of_mul_le_mul_right _ hpos
      linarith only [he, h1,h2,h3,mul_le_mul_of_nonneg_left hz.2.2.1 ha]
end Avoidance
def pairs (U : Block n) := U.powersetCard 2
def inside (P : Fam n) := P.biUnion pairs
def absent (G : Graph n) (R : Block n) := (pairs R).filter (indep G)
variable {A b k : ℕ} {x y : ℝ}
def Ipair (P Q : Fam n) : ℝ := (inside P ∩ inside Q).card
def cores (P Q : Fam n) : ℝ :=
  ∑ uv ∈ P ×ˢ Q, if 3*L n ≤ 2*((uv.1 ∩ uv.2).card : ℝ)
    then ((uv.1 ∩ uv.2).card : ℝ) else 0
def agreeCost (H P Q : Fam n) : ℝ :=
  1 / pwr (inside Q \ (inside P ∪ inside H)).card
def tokens (D : Finset (Fam n)) (K c : ℕ) (r : Profile)
    (ok : Fam n → Prop) : Finset (Item n) :=
  Finset.univ.filter fun i =>
    i.1 ∈ D ∧ i.2 ∈ shapes (leftV i.1) K c r ∧ ok i.2
variable {H : Fam n} {j : ℕ} {r : Profile}
theorem L40a_pair (G : Graph n) (x y : Fin n) :
    indep G {x,y} ↔ ¬ G.Adj x y := by
  constructor
  · exact fun h => h x (by simp) y (by simp)
  intro h a ha b hb hab
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact G.irrefl hab
  · exact h hab
  · exact h hab.symm
  · exact G.irrefl hab
theorem L40a_indep (G : Graph n) (U : Block n) :
    indep G U ↔ pairs U ⊆ absent G Finset.univ := by
  constructor
  · intro h e he
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩,
      fun x hx y hy => h x (hs hx) y (hs hy)⟩
  intro h x hx y hy ha
  have he : ({x,y} : Block n) ∈ pairs U :=
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),
      Finset.card_pair ha.ne⟩
  exact (L40a_pair G x y).mp (Finset.mem_filter.mp (h he)).2 ha
theorem L40a_proper (G : Graph n) (P : Fam n) :
    proper G P ↔ inside P ⊆ absent G Finset.univ := by
  unfold proper inside
  simp only [L40a_indep, Finset.biUnion_subset_iff_forall_subset]
theorem L40a_inj (G G' : Graph n) (h : absent G Finset.univ = absent G' Finset.univ) :
    G = G' := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases he : x = y
  · subst y
    simp
  have hp : ({x,y} : Block n) ∈ pairs (Finset.univ : Block n) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair he⟩
  have hi : ({x,y} : Block n) ∈ absent G Finset.univ ↔
      ({x,y} : Block n) ∈ absent G' Finset.univ := by rw [h]
  simp only [absent,Finset.mem_filter,hp,true_and,L40a_pair] at hi
  exact not_iff_not.mp hi
theorem L40a_surj (S : Fam n) (hs : S ⊆ pairs (Finset.univ : Block n)) :
    ∃ G : Graph n, absent G Finset.univ = S := by
  let G : Graph n := {
    Adj := fun x y => x ≠ y ∧ ({x,y} : Block n) ∉ S
    symm := ⟨fun x y h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨G,?_⟩
  ext e
  by_cases he : e ∈ pairs (Finset.univ : Block n)
  · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    rw [absent,Finset.mem_filter,L40a_pair]
    change (_ ∧ ¬ (x ≠ y ∧ ({x,y} : Block n) ∉ S)) ↔ _
    simp [hxy,he]
  · simp [absent,he,show e ∉ S from fun h => he (hs h)]
theorem L40a_sub (P : Fam n) : inside P ⊆ pairs (Finset.univ : Block n) := by
  intro e he
  obtain ⟨U,_,hu⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp hu).2⟩
theorem L40a_enum (P : Fam n) (Z : Fam n → ℝ) :
    (∑ G ∈ allG n with proper G P, Z (absent G Finset.univ)) =
    ∑ S ∈ (pairs (Finset.univ : Block n) \ inside P).powerset, Z (S ∪ inside P) := by
  refine Finset.sum_bij (fun G _ => absent G Finset.univ \ inside P) ?_ ?_ ?_ ?_
  · intro G _
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
      (Finset.filter_subset _ _) (fun _ h => h))
  · intro G hG G' hG' h
    apply L40a_inj
    have h₁ := Finset.sdiff_union_of_subset ((L40a_proper G P).mp (Finset.mem_filter.mp hG).2)
    have h₂ := Finset.sdiff_union_of_subset ((L40a_proper G' P).mp (Finset.mem_filter.mp hG').2)
    rw [h] at h₁
    exact h₁.symm.trans h₂
  · intro S hS
    have hs := Finset.mem_powerset.mp hS
    obtain ⟨G,hG⟩ := L40a_surj (S ∪ inside P) (Finset.union_subset
      (fun _ h => (Finset.mem_sdiff.mp (hs h)).1) (L40a_sub P))
    refine ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(L40a_proper G P).mpr ?_⟩,?_⟩
    · rw [hG]
      exact Finset.subset_union_right
    · rw [hG]
      ext e
      simp only [Finset.mem_sdiff,Finset.mem_union]
      have h : e ∈ S → e ∉ inside P := fun he => (Finset.mem_sdiff.mp (hs he)).2
      tauto
  · intro G hG
    rw [Finset.sdiff_union_of_subset ((L40a_proper G P).mp (Finset.mem_filter.mp hG).2)]
theorem L40a_card (P : Fam n) :
    ((allG n).filter (fun G => proper G P)).card =
      2 ^ (pairs (Finset.univ : Block n) \ inside P).card := by
  have h := L40a_enum P (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_powerset] at h
  exact_mod_cast h
theorem L40a_family (A : ℕ) (H : Fam n) (G : Graph n) :
    family A G = H ↔ ∀ U : Block n,
      (U.card = A ∧ pairs U ⊆ absent G Finset.univ) ↔ U ∈ H := by
  rw [Finset.ext_iff]
  simp [family,L40a_indep]
theorem L40a_split {α : Type} [Fintype α] (p : α → ℝ) (D : Finset α)
    (Q : Finset α → Prop) :
    probBits p Q =
      ∑ S ∈ D.powerset, (allOn p S * ∏ e ∈ D \ S, (1-p e)) *
        ∑ T ∈ (Finset.univ \ D).powerset with Q (S ∪ T),
          allOn p T * ∏ e ∈ (Finset.univ \ D) \ T, (1-p e) := by
  let B := (Finset.univ : Finset α) \ D
  let f := fun x : Finset α × Finset α =>
    (allOn p x.1 * ∏ e ∈ D \ x.1, (1-p e)) *
      (if Q (x.1 ∪ x.2) then allOn p x.2 * ∏ e ∈ B \ x.2, (1-p e) else 0)
  have he : probBits p Q = ∑ x ∈ D.powerset ×ˢ B.powerset, f x := by
    unfold probBits
    rw [Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => x.1 ∪ x.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · rintro ⟨S,T⟩ h ⟨S',T'⟩ h' he
      simp only [Finset.mem_product,Finset.mem_powerset] at h h'
      change S ∪ T = S' ∪ T' at he
      have aux (A C : Finset α) (ha : A ⊆ D) (hc : C ⊆ B) :
          (A ∪ C) ∩ D = A ∧ (A ∪ C) \ D = C := by
        constructor <;> ext e <;> simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union]
        all_goals
          have h₁ : e ∈ A → e ∈ D := fun h => ha h
          have h₂ : e ∈ C → e ∉ D := fun h => (Finset.mem_sdiff.mp (hc h)).2
          tauto
      obtain ⟨h1,h2⟩ := aux S T h.1 h.2
      obtain ⟨h3,h4⟩ := aux S' T' h'.1 h'.2
      rw [he,h3] at h1
      rw [he,h4] at h2
      rw [h1,h2]
    · intro R _
      refine ⟨(R ∩ D,R \ D), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
        Finset.inter_subset_right,Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (fun _ h => h))⟩,?_⟩
      exact (Finset.union_comm _ _).trans (Finset.sdiff_union_inter R D)
    · rintro ⟨S,T⟩ h
      simp only [Finset.mem_product,Finset.mem_powerset] at h
      have hd : Disjoint S T := Finset.disjoint_left.mpr fun _ hs ht =>
        (Finset.mem_sdiff.mp (h.2 ht)).2 (h.1 hs)
      have hc : Disjoint (D \ S) (B \ T) :=
        Finset.disjoint_left.mpr fun _ hs ht =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht).1).2 (Finset.mem_sdiff.mp hs).1
      have hh : (Finset.univ : Finset α) \ (S ∪ T) = (D \ S) ∪ (B \ T) := by
        ext e
        have h₁ : e ∈ S → e ∈ D := fun h' => h.1 h'
        have h₂ : e ∈ T → e ∉ D := fun h' => (Finset.mem_sdiff.mp (h.2 h')).2
        simp only [B,Finset.mem_sdiff,Finset.mem_union,Finset.mem_univ]
        tauto
      dsimp only [f,allOn]
      rw [hh, Finset.prod_union hd, Finset.prod_union hc]
      split <;> ring
  rw [he, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_filter,Finset.mul_sum]
theorem L45_log (hn : cutoff ≤ n) : 10000000000 ≤ Real.log n := by
  let f := fun m : ℕ => 2 ^ m
  have ha (k m : ℕ) : m ≤ f^[k] m := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans ih Nat.lt_two_pow_self.le
  have hb : 20000000000 ≤ f^[4] 10000 := by
    rw [Function.iterate_succ_apply']
    refine le_trans (show 20000000000 ≤ (2:ℕ)^35 by norm_num) ?_
    exact Nat.pow_le_pow_right (by decide) (le_trans (by decide : 35 ≤ 10000) (ha 3 _))
  have hc : (2:ℕ)^(f^[4] 10000) ≤ n := by
    change f (f^[4] 10000) ≤ n
    rw [← Function.iterate_succ_apply' f 4 10000]
    exact hn
  have hd : (2:ℝ)^(f^[4] 10000) ≤ (n:ℝ) := by exact_mod_cast hc
  refine le_trans ?_ (Real.log_le_log (by positivity) hd)
  rw [Real.log_pow]
  have he : (20000000000:ℝ) ≤ (f^[4] 10000 : ℕ) := by exact_mod_cast hb
  have hmul (x : ℝ) (h : 20000000000 ≤ x) : 10000000000 ≤ x * Real.log 2 := by
    linarith only [mul_le_mul h Real.log_two_gt_d9.le (by norm_num) (by linarith : 0 ≤ x)]
  exact hmul _ he
theorem L45_range (hn : cutoff ≤ n) {b : ℕ} (h : |(b:ℝ) - g n| ≤ 5) :
    1100 < b ∧ (b:ℝ) < 3*L n := by
  have hz := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := by linarith
  have hl : 10000 ≤ L n := (le_div_iff₀ hp).mpr (by linarith [L45_log hn])
  have hl' : 0 < L n := by linarith
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < L n / 2)
  rw [Real.log_div hl'.ne' (by norm_num)] at hh
  have he : 2 * Real.log (L n) / Real.log 2 ≤ 3/2 * L n := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hh,hu,hl,mul_le_mul_of_nonneg_left hz.le hl'.le]
  have hg := abs_le.mp h
  unfold g at hg
  have ht : 1100 < (b:ℝ) := by linarith
  have hm : 0 ≤ 2 * Real.log (L n) / Real.log 2 :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hp.le
  exact ⟨by exact_mod_cast ht, by linarith⟩
theorem L47a_aux1 (hn : cutoff ≤ n) :
    1 ≤ (n : ℝ) ∧ 10^25 ≤ Real.log n := by
  have inc (i : ℕ) : 10000 ≤ (fun m : ℕ => 2^m)^[i] 10000 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Nat.lt_two_pow_self.le
  have aux (m : ℕ) (hm : 2 ^ 100 ≤ m) (t : 2 ^ m ≤ n) :
      1 ≤ (n:ℝ) ∧ 10^25 ≤ Real.log n := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (Nat.two_pow_pos m).trans_le t
    have he : (2:ℝ)^m ≤ n := by exact_mod_cast t
    have hl := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at hl
    have hm' : (2:ℝ)^100 ≤ m := by exact_mod_cast hm
    exact ⟨h1, by nlinarith only [hl, hm',Real.log_two_gt_d9]⟩
  have gen (i : ℕ) (hi : 2 ≤ i) (hg : (fun m : ℕ => 2^m)^[i] 10000 ≤ n) :
      1 ≤ (n:ℝ) ∧ 10^25 ≤ Real.log n := by
    cases i with
    | zero => contradiction
    | succ i =>
      rw [Function.iterate_succ_apply'] at hg
      apply aux _ _ hg
      cases i with
      | zero => contradiction
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact Nat.pow_le_pow_right (by decide) ((by decide : 100 ≤ 10000).trans (inc i))
  exact gen 5 (by decide) hn
theorem L47a_aux2 (hn : cutoff ≤ n) :
    Real.log n ≤ L n ∧ L n ≤ 2 * Real.log n ∧
    2 ≤ Real.log (L n) ∧ Real.log (L n) ≤ Real.log n / 1000000 ∧
    err n = 1 / Real.log n := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  clear hn
  have hl' : 100 ≤ Real.log n := by linarith
  have ha : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ ha.ne'
  have h0 : 0 ≤ L n := div_nonneg (by linarith) ha.le
  have h2 : Real.log n ≤ L n := by nlinarith [Real.log_two_lt_d9]
  have h3 : L n ≤ 2 * Real.log n := by nlinarith [Real.log_two_gt_d9]
  refine ⟨h2,h3,?_,?_,min_eq_right (one_div_le_one_div_of_le (by norm_num) hl')⟩
  · have hm := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
      (by linarith : (2:ℝ)^4 ≤ L n)
    rw [Real.log_pow] at hm
    norm_num at hm
    linarith [Real.log_two_gt_d9]
  · have hm := Real.log_le_sub_one_of_pos (by linarith : 0 < L n / 10000000)
    rw [Real.log_div (by linarith : L n ≠ 0) (by norm_num)] at hm
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 10000000)]
theorem L47a_aux3 (hn : cutoff ≤ n) :
    100000000 * Real.log n ^ 6 ≤ powN n (1/10000) := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  have hu := (L47a_aux2 hn).2.2.2.1
  have hm := Real.log_le_log (by linarith only [hl] : 0 < Real.log n) (L47a_aux2 hn).1
  clear hn
  have ht : 0 < Real.log n := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  unfold powN
  rw [Real.rpow_def_of_pos hp, ← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 100000000)]
theorem L47a_aux4 (hn : cutoff ≤ n) {a : ℕ} (ha : |(a:ℝ) - g n| ≤ 5) :
    3 ≤ a ∧ (a:ℝ) ≤ 4 * Real.log n ∧
    2 * (a:ℝ) ≤ n ∧ powN n (19999/10000) ≤ (2:ℝ)^a ∧ (2:ℝ)^a ≤ (n:ℝ)^2 ∧
    2884/1000 * Real.log n ≤ a := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  obtain ⟨_,_,hd,hu,_⟩ := L47a_aux2 hn
  have hb := L47a_aux3 hn
  clear hn
  have ht : 1 ≤ Real.log n := by linarith
  have hp : 0 < (n:ℝ) := by linarith
  have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : g n * Real.log 2 = 2 * Real.log n - 2 * Real.log (L n) - 2 * Real.log 2 := by
    unfold g L
    field_simp
  obtain ⟨hx,hy⟩ := abs_le.mp ha
  have hlow : 19999/10000 * Real.log n ≤ a * Real.log 2 := by
    linarith [mul_le_mul_of_nonneg_right hx h2.le, Real.log_two_lt_d9]
  have hhi : (a:ℝ) * Real.log 2 ≤ 2 * Real.log n := by
    linarith [mul_le_mul_of_nonneg_right hy h2.le, Real.log_two_lt_d9]
  have hhi' : (a:ℝ) ≤ 4 * Real.log n := by
    nlinarith [Real.log_two_gt_d9]
  have hlow' : 2884/1000 * Real.log n ≤ a := by
    nlinarith [Real.log_two_lt_d9]
  refine ⟨?_,hhi',?_,?_,?_,hlow'⟩
  · exact_mod_cast (show (3:ℝ) ≤ a by linarith)
  · have hn' := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1:ℝ)/10000 ≤ 1)
    rw [Real.rpow_one] at hn'
    unfold powN at hb
    have hm := pow_le_pow_right₀ ht (by decide : 1 ≤ 6)
    linarith
  · unfold powN
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hp, Real.log_pow]
    exact hlow
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    exact hhi
theorem L47a_aux5 (n a : ℕ) :
    nu n (a+1) * (a+1 : ℝ) * (2:ℝ)^a = nu n a * ((n-a : ℕ):ℝ) := by
  have hd : d (a+1) = d a + a := by
    unfold d
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]
  have hc : (n.choose (a+1):ℝ) * (a+1 : ℝ) = (n.choose a : ℝ) * ((n-a:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n a
  unfold nu
  rw [hd, neg_add_rev, Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (a:ℝ), Real.rpow_natCast]
  field_simp
  linarith only [hc]
theorem L49_aux1 (P : Fam n) :
    pr n (fun G => proper G P) ≤ (2:ℝ)^(-((inside P).card:ℝ)) := by
  let C := (allG n).filter (fun G => proper G P)
  let D := (inside P).powerset
  let put (z : Graph n × Fam n) : Graph n :=
    { Adj := fun u v => z.1.Adj u v ∨ (u ≠ v ∧ {u,v} ∈ z.2)
      symm := ⟨by
        intro u v h
        rw [Finset.pair_comm]
        exact h.imp SimpleGraph.Adj.symm (fun a => ⟨a.1.symm,a.2⟩)⟩
      loopless := ⟨fun _ h => h.elim z.1.irrefl (fun a => a.1 rfl)⟩ }
  have miss {z : Graph n × Fam n} (hz : z ∈ C ×ˢ D) {u v : Fin n}
      (hp : ({u,v} : Block n) ∈ inside P) : ¬ z.1.Adj u v := by
    obtain ⟨U,hU,he⟩ := Finset.mem_biUnion.mp hp
    have sub := (Finset.mem_powersetCard.mp he).1
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2 U hU
      u (sub (by simp)) v (sub (by simp))
  have sub {z : Graph n × Fam n} (hz : z ∈ C ×ˢ D) : z.2 ⊆ inside P :=
    Finset.mem_powerset.mp (Finset.mem_product.mp hz).2
  have recover {z w : Graph n × Fam n} (hz : z ∈ C ×ˢ D) (hw : w ∈ C ×ˢ D)
      (he : put z = put w) : z.2 ⊆ w.2 := by
    intro e h
    have hh := sub hz h
    obtain ⟨U,hU,hs⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨u,v,hne,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    have ha : (put z).Adj u v := Or.inr ⟨hne,h⟩
    rw [he] at ha
    exact (ha.resolve_left (miss hw hh)).2
  have incl {z w : Graph n × Fam n} (hz : z ∈ C ×ˢ D) (hw : w ∈ C ×ˢ D)
      (he : put z = put w) {u v : Fin n} (ha : z.1.Adj u v) : w.1.Adj u v := by
    have hh : (put z).Adj u v := Or.inl ha
    rw [he] at hh
    exact hh.resolve_right (fun h => miss hz (sub hw h.2) ha)
  have hc : (C ×ˢ D).card ≤ (allG n).card := by
    apply Finset.card_le_card_of_injOn put (fun _ _ => Finset.mem_univ _)
    intro z hz w hw he
    refine Prod.ext (SimpleGraph.ext ?_) (Finset.ext fun e =>
      ⟨fun h => recover hz hw he h, fun h => recover hw hz he.symm h⟩)
    funext u v
    exact propext ⟨incl hz hw he, incl hw hz he.symm⟩
  unfold D allG at hc
  rw [Finset.card_product, Finset.card_powerset, Finset.card_univ] at hc
  change (C.card:ℝ) / (Fintype.card (Graph n):ℝ) ≤ _
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hc
structure Row where
  rho : ℕ
  lam : ℕ
  u : ℕ
  off : ℕ
def row (y : ℝ) : Row :=
  if y ≤ 75/1000 then ⟨54,167,0,0⟩ else
  if y ≤ 16/100 then ⟨77,238,4300,2724⟩ else
  if y ≤ 25/100 then ⟨89,276,4000,2634⟩ else
  if y ≤ 33/100 then ⟨102,317,3730,2554⟩ else
  if y ≤ 40/100 then ⟨118,369,3540,2484⟩ else
  if y ≤ 46/100 then ⟨128,402,3350,2424⟩ else ⟨140,442,3200,2374⟩
def rho (y : ℝ) := ((row y).rho : ℝ)/1000
def lam (y : ℝ) := ((row y).lam : ℝ)/1000
def pad (y : ℝ) := rho y + 2/1000
def margin (y : ℝ) : Prop :=
  0 < rho y ∧ pad y ≤ 142/1000 ∧
  -2*Real.log (1-pad y)/Real.log 2 < lam y ∧ lam y - y ≤ 177/1000 ∧
  235/1000 ≤ (1+y)/2-1/100-max y (lam y)
theorem L52_aux1 (t : ℝ) (ht : 0 ≤ t) :
    1 + t + t^2/2 + t^3/6 + t^4/24 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]
theorem L52_aux2 (r l : ℝ) (hl : 0 < l) (hr : 0 < 1-r)
    (h : let t := l * (693147/1000000) / 2
         (1-r)⁻¹ ≤ 1 + t + t^2/2 + t^3/6 + t^4/24) :
    -2 * Real.log (1-r) / Real.log 2 < l := by
  have ht := h.trans (L52_aux1 _ (by positivity))
  have hm := (Real.log_le_iff_le_exp (by positivity : 0 < (1-r)⁻¹)).mpr ht
  rw [Real.log_inv] at hm
  apply (div_lt_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)).mpr
  nlinarith only [hm,hl,Real.log_two_gt_d9]
set_option maxHeartbeats 6000000 in
theorem L52_aux3 (lo : -1/100 ≤ y) (hi : y ≤ 51/100) : margin y := by
  unfold margin pad rho lam row
  split_ifs <;> refine ⟨by norm_num,by norm_num,L52_aux2 _ _ (by norm_num) (by norm_num)
    (by norm_num),?_,?_⟩
  all_goals
    first
    | rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, max_le_iff]
      constructor <;> norm_num <;> linarith
    | norm_num; linarith
theorem L52 (h : Dense n b y) : margin y := by
  exact L52_aux3 h.2.2.1 h.2.2.2
def available (b : ℕ) (H : Fam n) := H ∪
  (Finset.univ.filter fun U : Block n => U.card = b+1 ∧ U.powersetCard b ⊆ H)
def packs (b : ℕ) (H : Fam n) (p : ℝ) :=
  (available b H).powerset.filter fun P => disj P ∧ ((unionV P).card : ℝ) ≤ p*n
def logWt (b k : ℕ) (P : Fam n) := S (leftV P).card (k-P.card) (b-1)
def ZZ (b k : ℕ) (H : Fam n) (p : ℝ) :=
  ∑ P ∈ packs b H p, Real.exp (logWt b k P)
def Zscore (n b : ℕ) (p : ℝ) : Score n := fun G k => Real.log (ZZ b k (family b G) p)
def bigT (n : ℕ) := powN n (21/100)
def scarce (b : ℕ) (G : Graph n) : Prop :=
  family (b+2) G = ∅ ∧ Y (b+1) G ≤ powN n (53/100) ∧
  ((available b (family b G) \ family b G).card : ℝ) ≤ powN n (53/100)
theorem L54_aux1 (a : ℕ) {t : ℝ} (ht : 0 < t) :
    pr n (fun G => t ≤ Y a G) ≤ nu n a / t := by
  let T := (Finset.univ : Block n).powersetCard a
  let F := fun (G : Graph n) (U : Block n) => if indep G U then (1:ℝ) else 0
  have hsum (G : Graph n) : Y a G = ∑ U ∈ T, F G U := by
    have hh : family a G = T.filter (indep G) := by
      ext U
      simp [family,T,Finset.mem_powersetCard]
    rw [Y,hh]
    exact L7 T (indep G)
  have hu (U : Block n) (h : U ∈ T) :
      (∑ G : Graph n, F G U) / Fintype.card (Graph n) ≤ (2:ℝ)^(-d a) := by
    have hc := (Finset.mem_powersetCard.mp h).2
    have hb := L49_aux1 ({U} : Fam n)
    have he : inside ({U} : Fam n) = pairs U := by simp [inside]
    rw [he,pairs,Finset.card_powersetCard,hc] at hb
    have heq : pr n (fun G => indep G U) ≤ (2:ℝ)^(-d a) := by
      refine (L1 ?_).trans hb
      intro G hG V hV
      rwa [Finset.mem_singleton.mp hV]
    change num Finset.univ (fun G : Graph n => indep G U) / Fintype.card (Graph n) ≤ _ at heq
    rw [L7] at heq
    exact heq
  apply (le_div_iff₀ ht).mpr
  change num (allG n) (fun G => t ≤ Y a G) / Fintype.card (Graph n) * t ≤ _
  rw [L7,div_mul_eq_mul_div,Finset.sum_mul]
  have hsum' : ∀ G ∈ allG n, (if t ≤ Y a G then (1:ℝ) else 0) * t ≤ ∑ U ∈ T, F G U := by
    intro G _
    rw [← hsum]
    split
    · rwa [one_mul]
    rw [zero_mul]
    unfold Y
    positivity
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hsum') (by positivity)).trans ?_
  rw [Finset.sum_comm,Finset.sum_div]
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  simp [T,Finset.card_powersetCard,nu]
theorem L54_aux2 (hb : 2 ≤ b) (G : Graph n) :
    available b (family b G) \ family b G ⊆ family (b+1) G := by
  intro U hU
  obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp hU
  have hs := (Finset.mem_union.mp hh).resolve_left hn
  obtain ⟨hc,hs⟩ := (Finset.mem_filter.mp hs).2
  unfold family
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨hc, ?_⟩
  intro u hu v hv
  have hw : 0 < ((U.erase u).erase v).card := by
    by_cases he : u = v
    · subst v
      simp [Finset.card_erase_of_mem hu,hc]
      omega
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm he,hv⟩),
      Finset.card_erase_of_mem hu,hc]
    omega
  obtain ⟨w,hw'⟩ := Finset.card_pos.mp hw
  obtain ⟨hv',hw'⟩ := Finset.mem_erase.mp hw'
  obtain ⟨hu',hw'⟩ := Finset.mem_erase.mp hw'
  have hm : U.erase w ∈ family b G := hs (Finset.mem_powersetCard.mpr
    ⟨Finset.erase_subset _ _,by rw [Finset.card_erase_of_mem hw',hc,Nat.add_sub_cancel]⟩)
  unfold family at hm
  simp only [Finset.mem_filter] at hm
  exact hm.2.2 u (Finset.mem_erase.mpr ⟨Ne.symm hu',hu⟩)
    v (Finset.mem_erase.mpr ⟨Ne.symm hv',hv⟩)
theorem L54_aux3 {a : ℕ} (h1 : 1 ≤ (n:ℝ)) (he : powN n (19999/10000) ≤ (2:ℝ)^a)
    {z : ℝ} (h : nu n a ≤ powN n z) :
    nu n (a+1) ≤ powN n (z-9999/10000) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 0 ≤ nu n (a+1) := by unfold nu; positivity
  apply le_of_mul_le_mul_right _ (by unfold powN; positivity : 0 < powN n (19999/10000))
  calc
    _ ≤ nu n (a+1) * (a+1:ℝ) * (2:ℝ)^a :=
      mul_le_mul (by nlinarith) he (by unfold powN; positivity) (by positivity)
    _ = _ := L47a_aux5 n a
    _ ≤ powN n z * n := mul_le_mul h (by exact_mod_cast Nat.sub_le n a)
      (by positivity) (by unfold powN; positivity)
    _ = _ := by
      unfold powN
      rw [← Real.rpow_add hp,show z-9999/10000 + 19999/10000 = z + 1 by ring,
        Real.rpow_add hp,Real.rpow_one]
theorem L54_aux4 (hn : cutoff ≤ n) (a : ℕ) {u v : ℝ}
    (h : nu n a ≤ powN n u) (hu : u+1/10000 ≤ v) :
    pr n (fun G => powN n v ≤ Y a G) ≤ err n/32 := by
  obtain ⟨h1,hl⟩ := L47a_aux1 hn
  have he := (L47a_aux2 hn).2.2.2.2
  have hm := L47a_aux3 hn
  clear hn
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 1 ≤ Real.log n := by linarith
  have hc : 32*Real.log n ≤ powN n (1/10000) := by
    linarith [pow_le_pow_right₀ ht (by decide : 1 ≤ 6)]
  have hv : 0 < powN n v := by unfold powN; positivity
  refine (L54_aux1 _ hv).trans ?_
  rw [he,div_le_iff₀ hv]
  have hh : nu n a * (32*Real.log n) ≤ powN n v := by
    refine (mul_le_mul h hc (by linarith) (by unfold powN; positivity)).trans ?_
    unfold powN
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le h1 hu
  have hz : 0 < Real.log n := by linarith
  field_simp
  linarith only [hh]
theorem L54 (hn : cutoff ≤ n) (h : Dense n b y) :
    pr n (fun G => ¬ scarce b G) ≤ err n/16 := by
  have h1 := (L47a_aux1 hn).1
  obtain ⟨hb,_,_,he,_⟩ := L47a_aux4 hn h.1
  have h' := L54_aux3 h1 he h.2.1.le
  have he' := he.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ b))
  have h'' := L54_aux3 h1 he' h'
  have htop := L54_aux4 hn _ (v := 0) h'' (by linarith only [h.2.2.2])
  have hmid := L54_aux4 hn _ (v := 53/100) h' (by linarith only [h.2.2.2])
  have hm := (L2 _ _).trans (add_le_add htop hmid)
  refine (L1 ?_).trans (hm.trans (by linarith))
  intro G hG
  by_cases hz : family (b+2) G = ∅
  · right
    by_contra! hh
    have hc : ((available b (family b G) \ family b G).card:ℝ) ≤ Y (b+1) G :=
      Nat.cast_le.mpr (Finset.card_le_card (L54_aux2 (by omega : 2 ≤ b) G))
    exact hG ⟨hz,hh.le,hc.trans hh.le⟩
  left
  rw [powN,Real.rpow_zero,Y]
  exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
theorem L65_aux5 (hn : cutoff ≤ n) :
    1 < (n : ℝ) ∧ 1000000000000 ≤ Real.log n ∧
    Real.log n ≤ L n ∧ L n ≤ 2 * Real.log n ∧ err n = 1 / Real.log n := by
  let f : ℕ → ℕ := fun m => 2^m
  have hf : id ≤ f := fun m => Nat.lt_two_pow_self.le
  have hlo (m : ℕ) (hm : 41 ≤ m) : 2000000000000 ≤ f^[4] m := by
    have hu : (2 : ℕ)^m ≤ f^[4] m :=
      (Function.monotone_iterate_of_id_le hf (show 1 ≤ 4 by decide)) m
    exact (show 2000000000000 ≤ (2 : ℕ)^41 by norm_num).trans
      ((Nat.pow_le_pow_right (by decide : 2 > 0) hm).trans hu)
  have he := hlo 10000 (by decide)
  have hp : 2 ^ (f^[4] 10000) ≤ n := by
    change f^[5] 10000 ≤ n at hn
    rw [Function.iterate_succ_apply'] at hn
    exact hn
  have hl : 1000000000000 ≤ Real.log n := by
    have hw : (2 : ℝ) ^ (f^[4] 10000) ≤ n := by exact_mod_cast hp
    refine le_trans ?_ (Real.log_le_log (by positivity) hw)
    rw [Real.log_pow]
    have hm' : (2000000000000 : ℝ) ≤ f^[4] 10000 := by exact_mod_cast he
    nlinarith only [hm', Real.log_two_gt_d9]
  have hn' : 1 < (n : ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (by omega : 1 ≤ f^[4] 10000)
      (Nat.lt_two_pow_self.trans_le hp))
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  refine ⟨hn',hl,?_,?_,min_eq_right (one_div_le_one_div_of_le (by norm_num) (by linarith))⟩
  · apply (le_div_iff₀ h2).mpr
    nlinarith only [hl,Real.log_two_lt_d9]
  · apply (div_le_iff₀ h2).mpr
    nlinarith only [hl,Real.log_two_gt_d9]
theorem L66_aux1 (hn : cutoff ≤ n) :
    1000000000000 ≤ L n ∧ 3 ≤ Real.log (L n) ∧ Real.log (L n) ≤ L n / 100000 ∧
      100000000 * (L n)^2 ≤ (n : ℝ) ∧ L n * Real.log 2 = Real.log n := by
  obtain ⟨hn',hl,hL,hu,_⟩ := L65_aux5 hn
  have hh := hl.trans hL
  have hp : 0 < L n := by linarith
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  refine ⟨hh,?_,?_,?_,div_mul_cancel₀ _ h2.ne'⟩
  · refine le_trans ?_ (Real.log_le_log (by positivity : (0 : ℝ) < 2^5)
      (by linarith only [hh] : (2 : ℝ)^5 ≤ L n))
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  · have ha := Real.log_le_sub_one_of_pos (show 0 < L n / 1000000 by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at ha
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000000)
    linarith only [ha,hb,hh]
  · have ha : 10000 * L n ≤ Real.exp (Real.log n / 2) := by
      refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by positivity))
      nlinarith only [hu,hl]
    have hb := pow_le_pow_left₀ (by positivity) ha 2
    rw [pow_two (Real.exp _), ← Real.exp_add, add_halves, Real.exp_log (by linarith)] at hb
    linarith only [hb]
theorem L66_aux2 (hn : cutoff ≤ n) (h : Dense n b y) :
    1999/1000 * L n ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2 * L n ∧ 0 < b ∧ b ≤ n ∧
    346/1000 * b ≤ Real.log n ∧ Real.log n ≤ 347/1000 * b := by
  obtain ⟨hl,hlo,hhi,hs,he⟩ := L66_aux1 hn
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h1 : 6 ≤ 2 * Real.log (L n) / Real.log 2 := by
    rw [le_div_iff₀ h2]
    linarith only [hlo,Real.log_two_lt_d9]
  have ht : 2 * Real.log (L n) / Real.log 2 ≤ L n / 10000 := by
    rw [div_le_iff₀ h2]
    nlinarith only [hl,hhi,Real.log_two_gt_d9]
  have hg := abs_le.mp h.1
  unfold g at hg
  have ha : 1999/1000 * L n ≤ (b : ℝ) := by linarith only [hg,ht,hl]
  have hb : (b : ℝ) ≤ 2 * L n := by linarith only [hg,h1]
  refine ⟨ha,hb,Nat.cast_pos (α := ℝ) |>.mp (by linarith only [ha,hl]),?_,?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith only [hl,hb,hs]
  · nlinarith only [hb,hl,he,Real.log_two_gt_d9]
  · nlinarith only [ha,hl,he,Real.log_two_lt_d9]
theorem L66_aux3 (m : ℕ) (hm : 0 < m) :
    (m : ℝ) * Real.log m - m ≤ Real.log m.factorial ∧
    Real.log m.factorial ≤ m * Real.log m - m + Real.log m + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      norm_num
    obtain ⟨hl,hu⟩ := ih (by omega)
    have hp : (0 : ℝ) < m := by positivity
    have ha := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ)+1)/m by positivity)
    have hb := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ)/(m+1) by positivity)
    rw [Real.log_div (by positivity) hp.ne'] at ha
    rw [Real.log_div hp.ne' (by positivity)] at hb
    have ha' := mul_le_mul_of_nonneg_right ha hp.le
    have hb' := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ m+1)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at ha'
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at hb'
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero m)]
    constructor <;> linarith only [hl,hu,ha',hb']
theorem L66_aux4 {m a : ℕ} (ha : 0 < a) (hs : 100 * (a : ℝ)^2 ≤ m) :
    0 < (m.choose a : ℝ) ∧
    (a : ℝ) * Real.log m - Real.log a.factorial - 1/10 ≤ Real.log (m.choose a) ∧
    Real.log (m.choose a) ≤ (a : ℝ) * Real.log m - Real.log a.factorial := by
  have hp : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hm : (a : ℝ) < m := by nlinarith
  have hma : a < m := Nat.cast_lt.mp hm
  have hq := Nat.cast_pos (α := ℝ) |>.mpr (Nat.choose_pos hma.le)
  have hr := Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos a)
  have hv : 0 < (m : ℝ) - a := by linarith
  have ht : (0 : ℝ) < m := by linarith
  have hu : (m : ℝ) / (m-a) ≤ 1 + 1 / (10 * a) := by
    rw [div_le_iff₀ hv,add_mul,one_mul,← sub_le_iff_le_add',div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith
  have hw := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / (m-a) by positivity)
  rw [Real.log_div ht.ne' hv.ne'] at hw
  have hw' : ((Real.log m - Real.log ((m : ℝ) - a)) * (10*a)) ≤ 1 := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 10*a)).mp
    linarith only [hw,hu]
  have lo : ((m : ℝ) - a)^a ≤ a.factorial * (m.choose a : ℝ) := by
    rw [← Nat.cast_sub hma.le]
    have h0 := (Nat.pow_sub_le_descFactorial m a)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h0
    exact_mod_cast le_trans (Nat.pow_le_pow_left (by omega : m-a ≤ m+1-a) a) h0
  have hi : (a.factorial : ℝ) * (m.choose a : ℝ) ≤ (m : ℝ)^a := by
    have h0 := Nat.descFactorial_le_pow m a
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h0
    exact_mod_cast h0
  have h1 := Real.log_le_log (by positivity) lo
  have h2 := Real.log_le_log (by positivity) hi
  rw [Real.log_pow,Real.log_mul hr.ne' hq.ne'] at h1 h2
  exact ⟨hq,by linarith only [h1,hw'],by linarith only [h2]⟩
theorem L66_aux5 (m : ℕ) (hm : 0 < m) :
    d m * 2 = (m : ℝ) * (m - 1 : ℝ) := by
  have ht := Nat.choose_succ_right_eq m 1
  rw [Nat.choose_one_right] at ht
  unfold d
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hm]
  exact_mod_cast ht
theorem L66_aux6 (hn : cutoff ≤ n) (h : Dense n b y) :
    234/100 ≤ (b : ℝ) - g n ∧ (b : ℝ) - g n ≤ 292/100 := by
  obtain ⟨hl,_,hlog,hs,he⟩ := L66_aux1 hn
  obtain ⟨ha,hb,hp,_,hu,hv⟩ := L66_aux2 hn h
  have h0 : (0 : ℝ) < b := by positivity
  have hL : 0 < L n := by linarith
  have hn' : (0 : ℝ) < n := by linarith only [(L65_aux5 hn).1]
  have h2 : 0 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hs' : 100 * (b : ℝ)^2 ≤ (n : ℝ) := by nlinarith only [hs,hb,h0,hL]
  obtain ⟨hch,hcl,hcu⟩ := L66_aux4 hp hs'
  obtain ⟨hfl,hfu⟩ := L66_aux3 b hp
  have ha' := Real.log_le_sub_one_of_pos (show 0 < 2 * L n / b by positivity)
  rw [Real.log_div (by positivity) h0.ne',Real.log_mul (by norm_num) hL.ne'] at ha'
  have ha'' : 2 * L n / b ≤ 1001/1000 := by rw [div_le_iff₀ h0]; linarith only [ha,hL]
  have hb' := Real.log_le_log h0 hb
  rw [Real.log_mul (by norm_num) hL.ne'] at hb'
  have hlog' : Real.log b + 2 ≤ b / (1000 : ℝ) := by
    linarith only [hb',hl,ha,hlog,Real.log_two_lt_d9]
  have hnu := congrArg Real.log h.2.1
  unfold nu powN at hnu
  rw [Real.log_mul hch.ne' (by positivity),Real.log_rpow (by norm_num),
    Real.log_rpow hn'] at hnu
  have hlo : 342/1000 * b ≤ (1+y) * Real.log n := by
    nlinarith only [h.2.2.1,hu,h0]
  have hhi : (1+y) * Real.log n ≤ 524/1000 * b := by
    nlinarith only [h.2.2.2,hv,hu,h0]
  have id : b * Real.log n - ((b : ℝ)*Real.log b - b) - d b * Real.log 2 =
      b * (1 + Real.log 2/2 - (b - g n)*Real.log 2/2 +
        (Real.log 2 + Real.log (L n) - Real.log b)) := by
    have hg : g n * Real.log 2 = 2 * Real.log n - 2 * Real.log (L n) - 2 * Real.log 2 := by
      unfold g
      rw [sub_mul,sub_mul,div_mul_cancel₀ _ h2.ne',mul_assoc,he]
    linarith only [congrArg (fun x : ℝ => x * Real.log 2) (L66_aux5 b hp),
      congrArg (fun x : ℝ => x * b) hg]
  have hlow : 1 + Real.log 2/2 - ((b : ℝ) - g n)*Real.log 2/2 ≤ 526/1000 := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [id,hnu,hcl,hfu,hlog',hhi,h0,mul_le_mul_of_nonneg_left hb' h0.le]
  have hupp : 341/1000 ≤ 1 + Real.log 2/2 - ((b : ℝ) - g n)*Real.log 2/2 := by
    apply le_of_mul_le_mul_left _ h0
    linarith only [id,hnu,hcu,hfl,hlo,mul_le_mul_of_nonneg_left ha' h0.le,
      mul_le_mul_of_nonneg_left ha'' h0.le]
  constructor
  · apply le_of_mul_le_mul_right _ h2
    linarith only [hlow,Real.log_two_lt_d9]
  · apply le_of_mul_le_mul_right _ h2
    linarith only [hupp,Real.log_two_gt_d9]
theorem L66_aux7 (hn : cutoff ≤ n) (h : Dense n b y) (hk : Base n k)
    {m t : ℕ} (hm : m ≤ n) (hs : (n : ℝ) - m ≤ 143/1000 * n)
    (hl : (t : ℝ)*b ≤ (n : ℝ) - m) (hu : (n : ℝ) - m ≤ (t : ℝ)*(b+1)) :
    Params n m (k-t) (b-1) ∧ 100 * (b : ℝ)^2 ≤ m ∧
      (n : ℝ) / (4*L n) ≤ ((k-t : ℕ) : ℝ) := by
  obtain ⟨hL,_,_,hsq,_⟩ := L66_aux1 hn
  obtain ⟨hb,hb',hp,_,_,_⟩ := L66_aux2 hn h
  obtain ⟨hg,hg'⟩ := L66_aux6 hn h
  have hpos : 0 < L n := by linarith
  have hb0 : (0 : ℝ) < b := by positivity
  have hK : 2 ≤ k+1 := hk.1
  have hkp : (0 : ℝ) < (k : ℝ)+1 := by positivity
  have he : 1 / Real.sqrt (L n) ≤ 1 / 1000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact (Real.le_sqrt (by norm_num) hpos.le).mpr (by linarith)
  have hw := abs_le.mp (hk.2.2.trans he)
  rw [Nat.cast_succ] at hw
  have hw1 := (le_div_iff₀ hkp).mp (le_sub_iff_add_le.mp hw.1)
  have hw2 := (div_le_iff₀ hkp).mp (sub_le_iff_le_add.mp hw.2)
  have hnK : (n : ℝ) ≤ 2 * L n * (k+1) := by
    linarith only [hw2,mul_le_mul_of_nonneg_right hg hkp.le,
      mul_le_mul_of_nonneg_right hb' hkp.le,hkp]
  have hK' : 1000000 * L n ≤ (k : ℝ) + 1 := by
    apply le_of_mul_le_mul_left _ hpos
    nlinarith only [hsq,hnK,sq_nonneg (L n)]
  have ht : (t : ℝ) ≤ 143/1000 * (k+1) := by
    apply le_of_mul_le_mul_right _ hb0
    linarith only [hl,hs,hw2,mul_le_mul_of_nonneg_right hg hkp.le,hkp]
  have hkt : t < k := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    linarith only [hK',ht,hL]
  have hkr : 85/100 * ((k : ℝ)+1) ≤ ((k-t : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkt.le]
    linarith only [hK',ht,hL]
  have hkr' : (0 : ℝ) < ((k-t : ℕ) : ℝ) := by linarith only [hkr,hkp]
  have h1 : g n - 8/10 ≤ (m : ℝ) / (k-t : ℕ) := by
    apply (le_div_iff₀ hkr').mpr
    rw [Nat.cast_sub hkt.le]
    linarith only [hw1,hu,ht,mul_le_mul_of_nonneg_right hg' (Nat.cast_nonneg t),
      hg',hb,hL,Nat.cast_nonneg (α := ℝ) k]
  have h2 : (m : ℝ) / (k-t : ℕ) ≤ g n + 1/100 := by
    apply (div_le_iff₀ hkr').mpr
    rw [Nat.cast_sub hkt.le]
    linarith only [hw2,hl,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg t),
      hg,hb',hK',hL,Nat.cast_nonneg (α := ℝ) t]
  refine ⟨⟨?_,hm,Nat.cast_pos.mp hkr',?_,?_,?_⟩,?_,?_⟩
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hs,Nat.cast_nonneg (α := ℝ) n]
  · rw [abs_le]
    constructor <;> linarith only [h1,h2]
  · rw [Nat.cast_sub hp,Nat.cast_one]
    linarith only [h2,hg]
  · rw [Nat.cast_sub hp,Nat.cast_one]
    linarith only [h1,hg']
  · nlinarith only [hb',hb0,hpos,hs,hsq,sq_nonneg (L n)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith only [hnK,hkr,hpos,hkp]
theorem L66_aux8 {P : Fam n} {p : ℝ} (he : (fibers b H).Nonempty)
    (hp : P ∈ packs b H p) :
    (n : ℝ) - (leftV P).card ≤ p*n ∧
    (P.card : ℝ)*b ≤ (n : ℝ) - (leftV P).card ∧
    (n : ℝ) - (leftV P).card ≤ (P.card : ℝ)*(b+1) := by
  obtain ⟨G,hG⟩ := he
  simp only [fibers,fiber,Finset.mem_filter] at hG
  have hh := hG.2
  obtain ⟨hmem,hd,hu⟩ := Finset.mem_filter.mp hp
  have hx : (n : ℝ) - (leftV P).card = ((unionV P).card : ℝ) := by
    unfold leftV
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ _)),Finset.card_univ,Fintype.card_fin]
    ring
  have hw : ∀ U ∈ P, b ≤ U.card ∧ U.card ≤ b+1 := by
    intro U hU
    have hv := Finset.mem_powerset.mp hmem hU
    rcases Finset.mem_union.mp hv with hv|hv
    · rw [← hh] at hv
      have := (Finset.mem_filter.mp hv).2.1
      omega
    · have := (Finset.mem_filter.mp hv).2.1
      omega
  have hd' : (unionV P).card = ∑ U ∈ P, U.card := Finset.card_biUnion (t := id) hd
  rw [hx]
  refine ⟨hu,?_⟩
  rw [hd', Nat.cast_sum]
  constructor
  · simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := P) (fun U hU => Nat.cast_le (α := ℝ) |>.mpr (hw U hU).1)
  · simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using
      Finset.sum_le_sum (s := P) (fun U hU => Nat.cast_le (α := ℝ) |>.mpr (hw U hU).2)
section
open Real Finset
open Nat (cast_sub cast_pos cast_one cast_succ cast_le)
end
theorem L67_aux1 {p : ℝ} (hp : 0 ≤ p) (b k : ℕ) (H : Fam n) :
    0 < ZZ b k H p := by
  apply Finset.sum_pos (fun _ _ => Real.exp_pos _)
  refine ⟨∅, ?_⟩
  simp only [packs, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.empty_subset _, ?_, ?_⟩
  · simp [disj]
  · simpa [unionV] using (mul_nonneg hp (Nat.cast_nonneg n))
section
open Real Finset Function
end
def tests (b : ℕ) (H : Fam n) := (Finset.univ : Block n).powersetCard b \ H
def free (H : Fam n) (U : Block n) := pairs U \ inside H
def exceptional (b : ℕ) (H : Fam n) :=
  (tests b H).filter fun U => 2 ≤ (pairs U ∩ inside H).card
def ordinary (b : ℕ) (H : Fam n) := tests b H \ exceptional b H
def fair (F : Fam n) := 1 / pwr F.card
def RegularB (b : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  (∀ v : Fin n, num (inside H) (fun e => v ∈ e) ≤ powN n (max 0 y + 1/10000)) ∧
  (H.card : ℝ) ≤ powN n (1+y+1/10000) ∧
  (∑ U ∈ exceptional b H, fair (free H U)) ≤ powN n (56/100)
def bias (b : ℕ) (H : Fam n) (e : Block n) :=
  2*mass (fibers b H) (fun G => indep G e) - 1
def theta (n b : ℕ) := nu n b * d b / d n
def localTheta (b : ℕ) (H : Fam n) (e : Block n) :=
  ∑ U ∈ ordinary b H with e ∈ free H U, fair (free H U)
def penalty (b : ℕ) (H : Fam n) (e : Block n) :=
  localTheta b H e * (1-(d b-1)*theta n b) + (theta n b)^2/2
def bitTilt (b : ℕ) (H : Fam n) : Prop :=
  let D := free H Finset.univ
  (∑ e ∈ D, |bias b H e + theta n b|) ≤ powN n (105/100) ∧
  ∀ h : Block n → ℝ, (∀ e ∈ D, |h e| ≤ (L n)^6/n) →
    |Real.log (av (fibers b H) (fun G =>
        Real.exp (∑ e ∈ D, if indep G e then h e else 0))) -
      (∑ e ∈ D, (h e*(1+bias b H e)/2 + (h e)^2/8))| ≤ eps n/100
def capOK (H P : Fam n) : Prop := ∀ U ∈ P, (pairs U ∩ inside H).card ≤ 4
def partWeight (b : ℕ) (H P : Fam n) : ℝ :=
  if capOK H P then
    ∏ e ∈ inside P, if e ∈ inside H then (2 : ℝ) else Real.exp (-penalty b H e)
  else 0
def normalizer (b : ℕ) (H : Fam n) (K : ℕ) (r : Profile) (R : Block n) :=
  av (shapes R K (b-1) r) (partWeight b H)
def star (U : Block n) (v : Fin n) := pairs (insert v U) \ pairs U
def stars (c : ℕ) (H P : Fam n) :=
  (P ×ˢ (Finset.univ : Block n)).filter fun uv =>
    uv.1.card = c ∧ uv.2 ∉ uv.1 ∧ Disjoint (pairs (insert uv.2 uv.1)) (inside H)
def admB (b : ℕ) (H P : Fam n) : Prop :=
  let W := inside P \ inside H
  let E := exceptional b H
  capOK H P ∧ Ipair H P ≤ powN n (55/100) ∧
  (∑ U ∈ E with ¬ Disjoint (free H U) W, fair (free H U \ W)) ≤ powN n (-1/10) ∧
  (∑ uv ∈ stars (b-1) H P,
     ∑ U ∈ E with ¬ Disjoint (free H U) (star uv.1 uv.2),
       fair (free H U ∪ star uv.1 uv.2)) ≤ powN n (-1/10)
def goodPack (b : ℕ) (H P : Fam n) : Prop :=
  (-(powN n (109/100)) ≤ ∑ e ∈ pairs (leftV P), bias b H e) ∧
  num H (fun U => 68*b ≤ 100*(U \ leftV P).card ∧ ∀ V ∈ P, ¬ U ⊆ V) ≤ powN n (6/100)
def chosen (b _k : ℕ) (y : ℝ) (H : Fam n) :=
  (packs b H (pad y)).filter (goodPack b H)
def HalfGood (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  ZZ b k H (pad y)/2 ≤ ∑ P ∈ chosen b k y H, Real.exp (logWt b k P)
def Good (b k : ℕ) (y : ℝ) (H : Fam n) : Prop :=
  RegularB b y H ∧ ((available b H \ H).card : ℝ) ≤ powN n (53/100) ∧ HalfGood b k y H
def retained (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) :=
  (chosen b k y H).filter fun P => (leftV P).card = M ∧ P.card + K = k
structure Batch (n b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Prop where
  hk : Base n k
  he : (fibers b H).Nonempty
  hg : Good b k y H
  ne : (retained b k y H M K).Nonempty
  params : Params n M K (b-1)
  score : bigT n - 4*Real.log n ≤ Real.log (retained b k y H M K).card + S M K (b-1)
  prof : ProfileOK n M K (b-1) r
variable {M K : ℕ}
theorem L69_count (P : Fam n) :
    (((allG n).filter (fun G => proper G P)).card : ℝ) * pwr (inside P).card =
      ((allG n).card : ℝ) := by
  have he : (allG n).filter (fun G => proper G ∅) = allG n := by
    ext G
    simp [proper]
  have h := L40a_card (∅ : Fam n)
  rw [he] at h
  simp only [inside,Finset.biUnion_empty,Finset.sdiff_empty] at h
  unfold pwr
  rw [L40a_card,h,Nat.cast_pow,Nat.cast_two,Nat.cast_pow,Nat.cast_two,← pow_add,
    Finset.card_sdiff_add_card_eq_card (L40a_sub P)]
theorem L69_mass (Gset : Block n) :
    num (allG n) (fun G => indep G Gset) =
      (2 : ℝ)^(-d Gset.card) * ((allG n).card : ℝ) := by
  have h := L69_count ({Gset} : Fam n)
  have he : ((allG n).filter fun G => proper G {Gset}) =
      (allG n).filter (fun G => indep G Gset) := by
    ext G
    simp [proper]
  rw [he,inside, Finset.singleton_biUnion,pairs,Finset.card_powersetCard] at h
  unfold d num
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast, ← h]
  unfold pwr
  have hz : (2:ℝ)^(Gset.card.choose 2) ≠ 0 := by positivity
  rw [mul_comm _ ((2:ℝ)^_),← mul_assoc,inv_mul_cancel₀ hz,one_mul]
theorem L69_mean (n b : ℕ) :
    (∑ G ∈ allG n, Y b G) = nu n b * ((allG n).card : ℝ) := by
  let T := (Finset.univ : Block n).powersetCard b
  have hY (G : Graph n) : Y b G = num T (indep G) := by
    unfold Y num
    congr 2
    ext U
    simp [T,family,Finset.mem_powersetCard]
  simp_rw [hY, L7]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _U ∈ T, (2 : ℝ)^(-d b) * ((allG n).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro U hu
      have hc : U.card = b := (Finset.mem_powersetCard.mp hu).2
      rw [← L7 (allG n) (fun G => indep G U),L69_mass,hc]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      simp only [T,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nu,mul_assoc]
theorem L69_markov (n b : ℕ) (t : ℝ) (ht : 0 < t) :
    pr n (fun G => ¬ Y b G ≤ t) ≤ nu n b / t := by
  have h : num (allG n) (fun G => ¬ Y b G ≤ t) * t ≤ ∑ G ∈ allG n, Y b G := by
    rw [L7,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro G _
    split
    · rename_i he
      rw [one_mul]
      exact (lt_of_not_ge he).le
    · rw [zero_mul]
      exact Nat.cast_nonneg _
  rw [L69_mean] at h
  change num (allG n) _ / (Fintype.card (Graph n) : ℝ) ≤ _
  apply (le_div_iff₀ ht).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Graph n))).mpr
  simpa only [allG,Finset.card_univ] using h
theorem L69_size (hn : cutoff ≤ n) (h : Dense n b y) :
    pr n (fun G => ¬ ((family b G).card : ℝ) ≤ powN n (1+y+1/10000)) ≤ err n/24 := by
  have hl := L45_log hn
  have hl' : 0 < Real.log n := by linarith
  have hn' : 0 < (n:ℝ) := by
    by_contra! hz
    exact (not_lt_of_ge (Real.log_nonpos (Nat.cast_nonneg n) (by linarith))) hl'
  have he : err n = 1 / Real.log n := min_eq_right ((div_le_iff₀ hl').mpr (by linarith))
  refine le_trans (L69_markov n b (powN n (1+y+1/10000)) (Real.rpow_pos_of_pos hn' _)) ?_
  rw [h.2.1, he]
  unfold powN
  rw [Real.rpow_add hn' (1+y) (1/10000)]
  have hk : 24 * Real.log n ≤ (n:ℝ)^((1:ℝ)/10000) := by
    rw [Real.rpow_def_of_pos hn']
    refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) 2)
    norm_num [Nat.factorial]
    nlinarith only [mul_le_mul_of_nonneg_right hl hl'.le]
  have hpos := Real.rpow_pos_of_pos hn' (1+y)
  apply (div_le_iff₀ (mul_pos hpos (Real.rpow_pos_of_pos hn' _))).mpr
  field_simp
  <;> nlinarith [mul_le_mul_of_nonneg_left hk hpos.le]
theorem L69_extend (S : Fam n) (U : Block n) (hd : Disjoint (pairs U) (inside S)) :
    num (allG n) (fun G => proper G (insert U S)) * pwr (U.card.choose 2) =
      num (allG n) (fun G => proper G S) := by
  have h := L69_count (insert U S)
  have ha : (inside (insert U S)).card = U.card.choose 2 + (inside S).card := by
    unfold inside at hd ⊢
    rw [Finset.biUnion_insert,Finset.card_union_of_disjoint hd,pairs,Finset.card_powersetCard]
  have he : pwr (inside (insert U S)).card = pwr (U.card.choose 2) * pwr (inside S).card :=
    by rw [ha,pwr,pwr,pwr,pow_add]
  rw [he,← mul_assoc] at h
  apply mul_right_cancel₀ (show pwr (inside S).card ≠ 0 by unfold pwr; positivity)
  exact h.trans (L69_count S).symm
theorem L69_branch (C S : Fam n) (P : Graph n → Prop) (R : ℝ)
    (hb : ∀ G, P G → proper G S →
      R ≤ num C (fun U => indep G U ∧ Disjoint (pairs U) (inside S))) :
    R * num (allG n) (fun G => P G ∧ proper G S) ≤
    ∑ U ∈ C with Disjoint (pairs U) (inside S),
      num (allG n) (fun G => P G ∧ proper G (insert U S)) := by
  rw [L7,Finset.mul_sum]
  simp_rw [L7]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro G _
  split
  next h =>
    rw [mul_one]
    refine le_trans (hb G h.1 h.2) ?_
    rw [L7,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro U _
    by_cases hd : Disjoint (pairs U) (inside S)
    · have he : proper G (insert U S) ↔ indep G U := by
        simp only [proper,Finset.mem_insert]
        exact ⟨fun ha => ha _ (Or.inl rfl),fun ha V hv =>
          hv.elim (fun he => he.symm ▸ ha) (h.2 V)⟩
      simp [h.1,he,hd]
    · simp [hd]
  next =>
    rw [mul_zero]
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
theorem L69_paths (C : Fam n) (b m : ℕ) (hc : ∀ U ∈ C, U.card = b)
    (P : Graph n → Prop) (R z : ℝ) (hr : 0 < R) (hz : 0 ≤ z)
    (havg : C.card / pwr (b.choose 2) ≤ R*z)
    (hb : ∀ G, P G → ∀ S ⊆ C, S.card < m → proper G S →
      R ≤ num C (fun U => indep G U ∧ Disjoint (pairs U) (inside S))) :
    pr n P ≤ z^m := by
  have ht : 0 < pwr (b.choose 2) := by unfold pwr; positivity
  have main (t : ℕ) (S : Fam n) (hs : S ⊆ C) (hm : S.card + t ≤ m) :
      num (allG n) (fun G => P G ∧ proper G S) ≤
        z^t * num (allG n) (fun G => proper G S) := by
    induction t generalizing S with
    | zero =>
      rw [pow_zero,one_mul]
      unfold num
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro G h
      simp only [Finset.mem_filter] at h ⊢
      exact ⟨h.1,h.2.2⟩
    | succ t ih =>
      let A := num (allG n) (fun G => proper G S)
      have ha : 0 ≤ A := Nat.cast_nonneg _
      let v := z^t * (A / pwr (b.choose 2))
      have hv : 0 ≤ v := by unfold v; positivity
      apply le_of_mul_le_mul_left _ hr
      refine le_trans (L69_branch C S P R (fun G h => hb G h S hs (by omega))) ?_
      let D := C.filter fun U => Disjoint (pairs U) (inside S)
      have hu : (∑ U ∈ D, num (allG n) (fun G => P G ∧ proper G (insert U S))) ≤
          ∑ _U ∈ D, v := by
        apply Finset.sum_le_sum
        intro U hU
        obtain ⟨hC,hd⟩ := Finset.mem_filter.mp hU
        have hx := Finset.card_insert_le U S
        have h₁ := ih (insert U S) (Finset.insert_subset hC hs) (by omega)
        have h₂ : num (allG n) (fun G => proper G (insert U S)) = A / pwr (b.choose 2) := by
          rw [eq_div_iff ht.ne',← hc U hC]
          exact L69_extend S U hd
        rw [h₂] at h₁
        exact h₁
      refine le_trans hu ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      have hdc : (D.card : ℝ) ≤ C.card :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      refine le_trans (mul_le_mul_of_nonneg_right hdc hv) ?_
      have hb' := mul_le_mul_of_nonneg_right havg (mul_nonneg (pow_nonneg hz t) ha)
      change (C.card : ℝ)*v ≤ R*(z^(t+1)*A)
      unfold v
      rw [pow_succ]
      simp only [div_eq_mul_inv] at hb' ⊢
      linarith only [hb']
  have hb' := main m ∅ (Finset.empty_subset _) (by simp)
  have hh : num (allG n) P ≤ z^m * (Fintype.card (Graph n) : ℝ) := by
    simpa [num,proper,allG] using hb'
  exact (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Graph n))).mpr hh
theorem L69_through (v : Fin n) (hb : 0 < b) :
    let C := (Finset.univ : Fam n).filter (fun U => U.card = b ∧ v ∈ U)
    (C.card : ℝ) / pwr (b.choose 2) = b * nu n b / n := by
  intro C
  have hn : 0 < n := by have hv := v.isLt; omega
  have hx : C.card = (n-1).choose (b-1) := by
    let T := (Finset.univ : Block n).erase v
    have ht : T.card = n-1 := by simp [T,Finset.card_erase_of_mem]
    rw [← ht,← Finset.card_powersetCard]
    refine Finset.card_bij' (fun U _ => U.erase v) (fun V _ => insert v V) ?_ ?_ ?_ ?_
    · intro U hu
      obtain ⟨hc,hv⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_powersetCard.mpr ⟨fun x h => Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp h).1,Finset.mem_univ _⟩,by rw [Finset.card_erase_of_mem hv,hc]⟩
    · intro V hv
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hv
      have hne : v ∉ V := fun h => Finset.notMem_erase _ _ (hs h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hne,hc]
      omega
    · exact fun U h => Finset.insert_erase (Finset.mem_filter.mp h).2.2
    · exact fun V h => Finset.erase_insert (fun hv =>
        Finset.notMem_erase _ _ ((Finset.mem_powersetCard.mp h).1 hv))
  have hnat := Nat.add_one_mul_choose_eq (n-1) (b-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hb,← hx] at hnat
  have hr : (n:ℝ)*C.card = (n.choose b : ℝ)*b := by exact_mod_cast hnat
  rw [nu,d,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,pwr]
  apply (eq_div_iff (Nat.cast_pos.mpr hn).ne').mpr
  rw [div_mul_eq_mul_div,mul_comm (C.card : ℝ),hr]
  simp only [div_eq_mul_inv]
  ring
theorem L69_incident (v : Fin n) (H : Fam n) (hc : ∀ U ∈ H, U.card = b) :
    num (inside H) (fun e => v ∈ e) ≤ num H (fun U => v ∈ U) * d b := by
  let T := H.filter fun U => v ∈ U
  have hs : (inside H).filter (fun e => v ∈ e) ⊆ T.biUnion pairs := by
    intro e he
    obtain ⟨h,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨U,hu,he⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨U,
      Finset.mem_filter.mpr ⟨hu,(Finset.mem_powersetCard.mp he).1 hv⟩,he⟩
  have h₁ := le_trans (Finset.card_le_card hs)
    (Finset.card_biUnion_le_card_mul T pairs (b.choose 2) (by
      intro U hu
      rw [pairs,Finset.card_powersetCard,hc U (Finset.mem_filter.mp hu).1]))
  have he (S : Fam n) : num S (fun U => v ∈ U) = ((S.filter fun U => v ∈ U).card : ℝ) := by
    unfold num
    congr 2
    ext
    simp
  rw [he,he,d]
  unfold T at h₁
  exact_mod_cast h₁
theorem L69_removed (v : Fin n) (G : Graph n) (S : Fam n) (B : ℝ)
    (hs : S ⊆ family b G)
    (hb : ∀ U ∈ family b G, num (family b G)
      (fun V => ¬ Disjoint (pairs V) (pairs U)) ≤ B) :
    let C := (Finset.univ : Fam n).filter (fun U => U.card = b ∧ v ∈ U)
    num (family b G) (fun U => v ∈ U) ≤
      num C (fun U => indep G U ∧ Disjoint (pairs U) (inside S)) + S.card * B := by
  intro C
  let T := (family b G).filter fun U => v ∈ U
  let X := C.filter fun U => indep G U ∧ Disjoint (pairs U) (inside S)
  let bad := fun U => (family b G).filter (fun V => ¬ Disjoint (pairs V) (pairs U))
  have hsub : T ⊆ X ∪ S.biUnion bad := by
    intro V hv
    obtain ⟨hV,hv⟩ := Finset.mem_filter.mp hv
    obtain ⟨hc,hi⟩ := (Finset.mem_filter.mp hV).2
    by_cases hd : Disjoint (pairs V) (inside S)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc,hv⟩,hi,hd⟩))
    obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨U,hu,heU⟩ := Finset.mem_biUnion.mp he'
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨U,hu,
      Finset.mem_filter.mpr ⟨hV, Finset.not_disjoint_iff.mpr ⟨e,he,heU⟩⟩⟩))
  have hcard : T.card ≤ X.card + ∑ U ∈ S, (bad U).card :=
    le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have ht : num (family b G) (fun U => v ∈ U) = T.card := by
    unfold num T
    congr 2
    ext
    simp
  have hx : num C (fun U => indep G U ∧ Disjoint (pairs U) (inside S)) = X.card := by
    unfold num X
    congr 2
    ext
    simp
  have hbad (U) : num (family b G) (fun V => ¬ Disjoint (pairs V) (pairs U)) =
      (bad U).card := by
    unfold num bad
    congr 2
    ext
    simp
  have hb' : (∑ U ∈ S, ((bad U).card : ℝ)) ≤ ∑ _U ∈ S, B := by
    exact Finset.sum_le_sum fun U hu => by rw [← hbad]; exact hb U (hs hu)
  rw [Finset.sum_const,nsmul_eq_mul] at hb'
  rw [ht,hx]
  refine le_trans ?_ (add_le_add (le_refl _) hb')
  exact_mod_cast hcard
theorem L69_vertex (v : Fin n) (hb : 0 < b)
    (R B z : ℝ) (m : ℕ) (hr : 0 < R) (hB : 0 ≤ B) (hz : 0 ≤ z)
    (ha : b * nu n b / n ≤ R*z) :
    pr n (fun G =>
      (∀ U ∈ family b G, num (family b G)
        (fun V => ¬ Disjoint (pairs V) (pairs U)) ≤ B) ∧
      (R + m*B) * d b < num (inside (family b G)) (fun e => v ∈ e)) ≤ z^m := by
  let C := (Finset.univ : Fam n).filter fun U => U.card = b ∧ v ∈ U
  refine L69_paths C b m (fun U hu => (Finset.mem_filter.mp hu).2.1)
    _ R z hr hz ?_ ?_
  · exact le_trans (L69_through v hb).le ha
  intro G hG S hs hm hp
  have hx : S ⊆ family b G := by
    intro U hu
    have hU := (Finset.mem_filter.mp (hs hu)).2.1
    simp only [family, Finset.mem_filter]
    exact ⟨Finset.mem_univ _,hU,hp U hu⟩
  have hi := L69_incident (b := b) v (family b G)
    (by intro U h; simp only [family,Finset.mem_filter] at h; exact h.2.1)
  have hm' : (S.card : ℝ)*B ≤ m*B :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) hB
  have hrem := L69_removed v G S B hx hG.1
  by_contra! h
  apply (not_le_of_gt hG.2)
  refine le_trans hi (mul_le_mul_of_nonneg_right ?_ (by unfold d; positivity))
  exact le_trans hrem (add_le_add h.le hm')
theorem L69_union (P : Fin n → Graph n → Prop) (δ : ℝ)
    (h : ∀ v, pr n (P v) ≤ δ) :
    pr n (fun G => ∃ v, P v G) ≤ n * δ := by
  let N := (Fintype.card (Graph n) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hb : num (allG n) (fun G => ∃ v, P v G) ≤ ∑ v, num (allG n) (P v) := by
    simp_rw [L7]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro G _
    split
    · rename_i hex
      obtain ⟨v,hv⟩ := hex
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => ?_) (Finset.mem_univ v))
      · rw [if_pos hv]
      · split <;> norm_num
    · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  have hu : (∑ v, num (allG n) (P v)) ≤ ∑ _v : Fin n, δ*N :=
    Finset.sum_le_sum fun v _ => (div_le_iff₀ hN).mp (h v)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,← mul_assoc] at hu
  exact (div_le_iff₀ hN).mpr (le_trans hb hu)
theorem L69_small (hn : cutoff ≤ n) (h : Dense n b y) :
    (b:ℝ) ≤ powN n (1/100000) ∧ 40000 ≤ powN n (1/100000) ∧
    L n ≤ powN n (1/100000) := by
  have hl := L45_log hn
  have hlog : 0 < Real.log n := by linarith
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    ((Real.log_pos_iff (Nat.cast_nonneg n)).mp hlog).le
  have hb := (L45_range hn h.1).2
  have hL : L n ≤ 2*Real.log n := by
    have h₂ := Real.log_two_gt_d9
    apply (div_le_iff₀ (show 0 < Real.log 2 by linarith)).mpr
    linarith only [hlog,mul_le_mul_of_nonneg_left h₂.le hlog.le]
  have ht : 6*Real.log n ≤ powN n (1/100000) := by
    unfold powN
    rw [Real.rpow_def_of_pos hn']
    refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) 3)
    norm_num [Nat.factorial]
    have hsq := (sq_le_sq₀ (by norm_num) hlog.le).mpr hl
    linarith only [hlog,mul_le_mul_of_nonneg_right hsq hlog.le]
  refine ⟨?_,?_,?_⟩ <;> linarith
theorem L69_limits (hn : cutoff ≤ n) (h : Dense n b y) :
    let Y := max 0 y
    let z := powN n (-1/20000)
    let B := powN n (1/50000)
    let R := powN n (Y+3/50000)
    b * nu n b / n ≤ R*z ∧
    (R + (40000:ℕ)*B)*d b ≤ powN n (Y+1/10000) := by
  intro Y z B R
  have hn₁ := (Real.log_pos_iff (Nat.cast_nonneg n)).mp
    (show 0 < Real.log n by linarith [L45_log hn])
  have hn₀ : 0 < (n:ℝ) := by linarith
  obtain ⟨hb,hm,_⟩ := L69_small hn h
  let q := powN n (1/100000)
  have hq : 40000 ≤ q := hm
  have hq0 : 0 ≤ q := by linarith
  have hy : y ≤ Y := le_max_right _ _
  have hy' : 0 ≤ Y := le_max_left _ _
  have he (u v : ℝ) : powN n u * powN n v = powN n (u+v) :=
    (Real.rpow_add hn₀ _ _).symm
  have hmono (u v : ℝ) (hu : u ≤ v) : powN n u ≤ powN n v :=
    Real.rpow_le_rpow_of_exponent_le hn₁.le hu
  constructor
  · rw [h.2.1,mul_div_assoc]
    have hdiv : powN n (1+y) / n = powN n y := by
      rw [add_comm,← he, show powN n 1 = n from Real.rpow_one _, mul_div_cancel_right₀ _ hn₀.ne']
    rw [hdiv]
    refine le_trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hn₀.le y)) ?_
    unfold R z
    rw [he,he]
    exact hmono _ _ (by linarith)
  have hd : d b ≤ q*q := by
    have hh : b.choose 2 ≤ b*b := by
      rw [Nat.choose_two_right]
      have h₁ := Nat.mul_le_mul_left b (show b-1 ≤ b by omega)
      omega
    have h' : d b ≤ (b:ℝ)*b := by unfold d; exact_mod_cast hh
    exact le_trans h' (mul_le_mul hb hb (Nat.cast_nonneg b) hq0)
  have hB : 0 ≤ B := Real.rpow_nonneg hn₀.le _
  have hR : 0 ≤ R := Real.rpow_nonneg hn₀.le _
  have hm' : (40000:ℕ)*B ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_right (show ((40000:ℕ):ℝ) ≤ q by simpa using hq) hB) ?_
    unfold q B R
    rw [he]
    exact hmono _ _ (by linarith)
  have hs : R + (40000:ℕ)*B ≤ R*q := by
    linarith only [hm',mul_le_mul_of_nonneg_left (show 2 ≤ q by linarith) hR]
  refine le_trans (mul_le_mul hs hd (by unfold d; positivity) (mul_nonneg hR hq0)) ?_
  unfold R q
  rw [he,he,he]
  exact hmono _ _ (by linarith)
theorem L69_degree (hn : cutoff ≤ n) (h : Dense n b y) :
    pr n (fun G =>
      (∀ U ∈ family b G, num (family b G)
        (fun V => ¬ Disjoint (pairs V) (pairs U)) ≤ powN n (1/50000)) ∧
      ¬ (∀ v : Fin n, num (inside (family b G)) (fun e => v ∈ e) ≤
        powN n (max 0 y + 1/10000))) ≤ err n/24 := by
  let z := powN n (-1/20000)
  let B := powN n (1/50000)
  let R := powN n (max 0 y+3/50000)
  let P := fun (v : Fin n) (G : Graph n) =>
      (∀ U ∈ family b G, num (family b G)
        (fun V => ¬ Disjoint (pairs V) (pairs U)) ≤ B) ∧
      (R+(40000:ℕ)*B)*d b < num (inside (family b G)) (fun e => v ∈ e)
  have hl := L45_log hn
  have hlog : 0 < Real.log n := by linarith
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    ((Real.log_pos_iff (Nat.cast_nonneg n)).mp hlog).le
  have hb : 0 < b := by have := (L45_range hn h.1).1; omega
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  have hB : 0 ≤ B := Real.rpow_nonneg hn'.le _
  have hz : 0 ≤ z := Real.rpow_nonneg hn'.le _
  have ha : b * nu n b / n ≤ R*z := (L69_limits hn h).1
  have hw : ∀ v, pr n (P v) ≤ z^40000 := fun v =>
    L69_vertex v hb R B z 40000 hR hB hz ha
  refine le_trans (L1 ?_) (le_trans (L69_union P _ hw) ?_)
  · rintro G ⟨ha,hv⟩
    push Not at hv
    obtain ⟨v,hv⟩ := hv
    exact ⟨v,ha,lt_of_le_of_lt (L69_limits hn h).2 hv⟩
  have he : err n = 1 / Real.log n := min_eq_right ((div_le_iff₀ hlog).mpr (by linarith))
  have hpow : (n:ℝ)*z^40000 = (n:ℝ)⁻¹ := by
    unfold z powN
    rw [← Real.rpow_mul_natCast hn'.le]
    rw [show (-1:ℝ)/20000 * (40000:ℕ) = -2 by norm_num]
    calc
      _ = (n:ℝ)^((1:ℝ)+(-2)) := by rw [Real.rpow_add hn',Real.rpow_one]
      _ = _ := by rw [show (1:ℝ)+(-2) = -1 by norm_num,Real.rpow_neg_one]
  have hs := Real.pow_div_factorial_le_exp _ hlog.le 2
  rw [Real.exp_log hn'] at hs
  norm_num [Nat.factorial] at hs
  rw [he,hpow,← one_div]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 24)).mpr
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_div_iff₀ hn' hlog).mpr
  linarith only [hs,mul_le_mul_of_nonneg_right hl hlog.le,hlog]
theorem L69_reduce (hn : cutoff ≤ n) (h : Dense n b y)
    (hrest : pr n (fun G =>
      ¬ ((∀ U ∈ family b G, num (family b G)
        (fun V => ¬ Disjoint (pairs V) (pairs U)) ≤ powN n (1/50000)) ∧
        (∑ U ∈ exceptional b (family b G), fair (free (family b G) U)) ≤ powN n (56/100))) ≤
      err n/24) :
    pr n (fun G => ¬ RegularB b y (family b G)) ≤ err n/8 := by
  have hu := L69_degree hn h
  have hv := L69_size hn h
  have aux (P Q R : Graph n → Prop) (hP : pr n P ≤ err n/24)
      (hQ : pr n Q ≤ err n/24) (hR : pr n R ≤ err n/24) :
      pr n (fun G => P G ∨ Q G ∨ R G) ≤ err n/8 := by
    refine le_trans (L2 _ _) ?_
    linarith only [hP,hQ,hR,L2 Q R]
  refine le_trans (L1 ?_) (aux _ _ _ hu hv hrest)
  intro G
  unfold RegularB
  tauto
theorem L69_cover {α : Type} (s : Finset α) (P : α → Graph n → Prop) :
    pr n (fun G => ∃ i ∈ s, P i G) ≤ ∑ i ∈ s, pr n (P i) := by
  have hb : num (allG n) (fun G => ∃ i ∈ s, P i G) ≤ ∑ i ∈ s, num (allG n) (P i) := by
    simp_rw [L7]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro G _
    split
    · rename_i hex
      obtain ⟨i,hi,hv⟩ := hex
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => ?_) hi)
      · rw [if_pos hv]
      · split <;> norm_num
    · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  unfold pr
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hb (by positivity)
theorem L69_prob (P : Fam n) : pr n (fun G => proper G P) = fair (inside P) := by
  have h := L69_count P
  unfold pr fair
  rw [eq_div_iff (by unfold pwr; positivity),div_mul_eq_mul_div,
    div_eq_iff (by positivity),one_mul]
  simpa only [allG,Finset.card_univ] using h
theorem L69_pairs (U V : Block n) : (pairs U ∩ pairs V).card =
    (U ∩ V).card.choose 2 := by
  have h : pairs U ∩ pairs V = pairs (U ∩ V) := by
    ext e
    simp only [pairs,Finset.mem_inter,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hu,hc⟩,hv,_⟩
      exact ⟨fun _ h => Finset.mem_inter.mpr ⟨hu h,hv h⟩,hc⟩
    · rintro ⟨h,hc⟩
      exact ⟨⟨fun _ ha => (Finset.mem_inter.mp (h ha)).1,hc⟩,
        fun _ ha => (Finset.mem_inter.mp (h ha)).2,hc⟩
  rw [h,pairs,Finset.card_powersetCard]
theorem L69_pairCost (U : Block n) (T : Fam n)
    (hs : ∀ V ∈ T, (U ∩ V).card ≤ 3) :
    (pairs U ∩ inside T).card ≤ T.card * 3 := by
  rw [inside,Finset.inter_biUnion]
  apply Finset.card_biUnion_le_card_mul
  intro V hv
  rw [L69_pairs]
  exact le_trans (Nat.choose_le_choose 2 (hs V hv)) (by decide : Nat.choose 3 2 ≤ 3)
theorem L69_starCost (U : Block n) (T : Fam n) (hu : U.card = b)
    (ht : ∀ V ∈ T, V.card = b ∧ (V ∩ U).card ≤ 3)
    (hp : ∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3)
    (hm : T.card ≤ 5) :
    b.choose 2 + T.card * b.choose 2 ≤ (inside (insert U T)).card + T.card * 15 := by
  induction T using Finset.induction_on with
  | empty => simp [inside,pairs,hu]
  | @insert V T hv ih =>
    have hs := Finset.subset_insert V T
    have hj := Finset.mem_insert_self V T
    rw [Finset.card_insert_of_notMem hv] at hm ⊢
    have hk := ih (fun W hw => ht W (hs hw))
      (fun W hw Z hz => hp W (hs hw) Z (hs hz)) (by omega)
    have hi : (pairs V ∩ inside (insert U T)).card ≤ 15 := by
      refine le_trans (L69_pairCost V (insert U T) ?_) ?_
      · intro W hw
        rcases Finset.mem_insert.mp hw with rfl|hw
        · exact (ht _ hj).2
        exact hp _ hj W (hs hw) (fun he => hv (he.symm ▸ hw))
      · have := Finset.card_insert_le U T
        omega
    have hc := Finset.card_union_add_card_inter (pairs V) (inside (insert U T))
    have hb : (pairs V).card = b.choose 2 := by rw [pairs,Finset.card_powersetCard,(ht V hj).1]
    have he : inside (insert U (insert V T)) = pairs V ∪ inside (insert U T) := by
      ext e
      simp [inside,or_left_comm]
    rw [he,add_mul,one_mul]
    omega
theorem L69_starBound (U : Block n) (hu : U.card = b) (C : Fam n)
    (hc : ∀ V ∈ C, V.card = b ∧ (V ∩ U).card ≤ 3) :
    pr n (fun G => ∃ T ⊆ C, T.card = 5 ∧
      (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3) ∧ proper G (insert U T)) ≤
      (1 / pwr (b.choose 2)) * (C.card * pwr 15 / pwr (b.choose 2))^5 := by
  let X := (C.powersetCard 5).filter fun T =>
    ∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3
  have hX : X.card ≤ C.card^5 := by
    refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_pow _ _
  refine le_trans (L1 ?_) (le_trans (L69_cover X (fun T G => proper G (insert U T))) ?_)
  · rintro G ⟨T,hs,he,hp,hg⟩
    exact ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hs,he⟩,hp⟩,hg⟩
  let r := (1 / pwr (b.choose 2)) * (pwr 15 / pwr (b.choose 2))^5
  have hpos : 0 ≤ r := by unfold r pwr; positivity
  have hle (T : Fam n) (ht : T ∈ X) : pr n (fun G => proper G (insert U T)) ≤ r := by
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp ht
    obtain ⟨hs,he⟩ := Finset.mem_powersetCard.mp hs
    have h := L69_starCost U T hu (fun V hv => hc V (hs hv)) hp he.le
    rw [he] at h
    have h' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    rw [pow_add,pow_add,mul_comm 5 (b.choose 2),mul_comm 5 15,pow_mul,pow_mul] at h'
    rw [L69_prob]
    unfold fair r pwr
    rw [div_pow]
    field_simp
    <;> linarith only [h']
  refine le_trans (Finset.sum_le_sum hle) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have h' : (X.card : ℝ) ≤ (C.card : ℝ)^5 := by exact_mod_cast hX
  refine le_trans (mul_le_mul_of_nonneg_right h' hpos) ?_
  unfold r
  rw [mul_div_assoc,mul_pow]
  exact le_of_eq (by ring)
theorem L69_scales (hn : cutoff ≤ n) (h : Dense n b y) :
    let u := powN n (1/100000)
    40000 ≤ u ∧ (b:ℝ) ≤ u ∧ (n:ℝ) = u^100000 ∧
    nu n b ≤ u^151000 ∧ u^199990 ≤ pwr b ∧ pwr b ≤ u^200010 := by
  intro u
  have hd := L45_log hn
  have hl : 0 < Real.log n := by linarith
  have hn₁ := (Real.log_pos_iff (Nat.cast_nonneg n)).mp hl
  have hn₀ : 0 < (n:ℝ) := by linarith
  obtain ⟨hb,hu,hL⟩ := L69_small hn h
  have hu₁ : 40000 ≤ u := hu
  have hu₀ : 0 < u := by linarith
  have hu' : Real.log u = Real.log n / 100000 := by
    unfold u powN
    rw [Real.log_rpow hn₀]
    ring
  have hz : (n:ℝ) = u^100000 := by
    unfold u powN
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have hmu : nu n b ≤ u^151000 := by
    rw [h.2.1]
    unfold u powN
    rw [← Real.rpow_mul_natCast hn₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hn₁.le (by norm_num; linarith [h.2.2.2])
  refine ⟨hu,hb,hz,hmu,?_⟩
  have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ha := abs_le.mp h.1
  unfold g at ha
  have he : L n * Real.log 2 = Real.log n := div_mul_cancel₀ _ hp.ne'
  have he' : 2 * Real.log (L n) / Real.log 2 * Real.log 2 = 2 * Real.log (L n) :=
    div_mul_cancel₀ _ hp.ne'
  have h₁ := mul_le_mul_of_nonneg_right ha.1 hp.le
  have h₂ := mul_le_mul_of_nonneg_right ha.2 hp.le
  have hh : 1 ≤ L n := by
    apply (le_div_iff₀ hp).mpr
    linarith [Real.log_two_lt_d9]
  have h₃ := Real.log_le_log (by linarith : 0 < L n) hL
  change Real.log (L n) ≤ Real.log u at h₃
  unfold pwr
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    linarith only [h₁,he,he',h₃,hu',hd,Real.log_two_lt_d9]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    norm_num
    linarith only [h₂,he,he',Real.log_nonneg hh,hu',hd,Real.log_two_lt_d9]
theorem L69_slice (U : Block n) (hb : U.card = b) (i : ℕ) (hi : i ≤ b) :
    let V := (Finset.univ : Block n).powersetCard b
    let T := V.filter fun W => (U ∩ W).card = i
    T.card ≤ b.choose i * (n-i).choose (b-i) ∧
      T.card * (n+1-i)^i ≤ n.choose b * (b^3)^i := by
  intro V T
  have h₁ : T.card ≤ b.choose i * (n-i).choose (b-i) := by
    have he : (Finset.univ \ U).card = n-b := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),hb,Finset.card_univ,Fintype.card_fin]
    have ht : T.card ≤ (U.powersetCard i ×ˢ (Finset.univ \ U).powersetCard (b-i)).card := by
      apply Finset.card_le_card_of_injOn (fun W => (U ∩ W,W \ U))
      · intro W hw
        obtain ⟨hW,hc⟩ := Finset.mem_filter.mp hw
        have hb' := (Finset.mem_powersetCard.mp hW).2
        have hk := Finset.card_sdiff_add_card_inter W U
        rw [Finset.inter_comm,hc] at hk
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,hc⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
            (fun _ h => h),by dsimp; omega⟩⟩
      · intro W _ Z _ h
        have h₁ : U ∩ W = U ∩ Z := congrArg Prod.fst h
        have h₂ : W \ U = Z \ U := congrArg Prod.snd h
        have hh := Finset.sdiff_union_inter W U
        rw [h₂, Finset.inter_comm W U,h₁, Finset.inter_comm U Z,Finset.sdiff_union_inter] at hh
        exact hh.symm
    rw [Finset.card_product,Finset.card_powersetCard,Finset.card_powersetCard,hb,he] at ht
    exact le_trans ht (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
  refine ⟨h₁,?_⟩
  have h₂ := Nat.pow_sub_le_descFactorial n i
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h₂
  have h₃ := Nat.choose_mul (n := n) hi
  have hf : i.factorial ≤ b^i := le_trans (Nat.factorial_le_pow _) (Nat.pow_le_pow_left hi _)
  have hc := Nat.choose_le_pow b i
  calc
    _ ≤ b.choose i * (n-i).choose (b-i) * (i.factorial * n.choose i) :=
      Nat.mul_le_mul h₁ h₂
    _ = n.choose b * b.choose i * (b.choose i * i.factorial) := by rw [h₃]; ring
    _ ≤ n.choose b * b^i * (b^i*b^i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul hc hf)
    _ = _ := by rw [← pow_mul, Nat.mul_comm 3 i,pow_mul]; ring
theorem L69_choose (i : ℕ) : i.choose 2 * 2 + i = i*i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith
theorem L69_growth {u : ℝ} (hx : 64 ≤ u) (hb : 1100 < b)
    (hp : pwr b ≤ u^200010) {i k : ℕ} (hk : k ≤ 4) (hi : k ≤ i) (hl : 10*i ≤ 9*b) :
    pwr (i.choose 2) ≤ u * (u^95000)^(i-k) := by
  have hu : 1 ≤ u := by linarith
  have hmono := Nat.choose_le_choose 2 hi
  have ht : (i.choose 2 - k.choose 2)*100 ≤ b * (46*(i-k)) := by
    have hh : 50*(i+k) ≤ 46*b := by omega
    have h := Nat.mul_le_mul_right (i-k) hh
    have h₁ := L69_choose i
    have h₂ := L69_choose k
    have he : i-k+k = i := Nat.sub_add_cancel hi
    generalize i-k = t at he h ⊢
    rw [← he] at h h₁ hh hmono ⊢
    have heq : ((t+k).choose 2 - k.choose 2) * 100 + k.choose 2 * 100 =
        (t+k).choose 2 * 100 := by omega
    nlinarith only [h,h₁,h₂,heq,show 0 ≤ t from Nat.zero_le _]
  have hsmall : pwr (k.choose 2) ≤ u := by
    refine le_trans ?_ hx
    exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.choose_le_choose 2 hk)) (by norm_num [Nat.choose])
  have hr : pwr (i.choose 2 - k.choose 2) ≤ (u^95000)^(i-k) := by
    apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (by positivity)
    unfold pwr
    rw [← pow_mul]
    refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht) ?_
    rw [pow_mul]
    refine le_trans (pow_le_pow_left₀ (by unfold pwr; positivity) hp _) ?_
    rw [← pow_mul,← pow_mul,← pow_mul]
    apply pow_le_pow_right₀ hu
    nlinarith
  have he : pwr (i.choose 2) = pwr (k.choose 2) * pwr (i.choose 2 - k.choose 2) := by
    unfold pwr
    rw [mul_comm,← pow_add,Nat.sub_add_cancel hmono]
  rw [he]
  exact mul_le_mul hsmall hr (by unfold pwr; positivity) (by positivity)
theorem L69_shrink {u : ℝ} (hu : 1 ≤ u) (hb : 1100 < b)
    (hp : u^199990 ≤ pwr b) {i : ℕ} (hi : i ≤ b) (hl : 9*b < 10*i) :
    (u^187000)^(b-i) ≤ pwr (b.choose 2 - i.choose 2) := by
  have hm := Nat.choose_le_choose 2 hi
  have ht : b * (94*(b-i)) ≤ (b.choose 2 - i.choose 2)*100 := by
    have ha : 94*b + 50 ≤ 50*(b+i) := by omega
    have h := Nat.mul_le_mul_right (b-i) ha
    have h₁ := L69_choose b
    have h₂ := L69_choose i
    have he : b-i+i = b := Nat.sub_add_cancel hi
    generalize b-i = t at he h ⊢
    rw [← he] at h h₁ hm ⊢
    have heq : ((t+i).choose 2 - i.choose 2)*100 + i.choose 2*100 =
        (t+i).choose 2*100 := by omega
    nlinarith only [h,h₁,h₂,heq]
  apply le_of_pow_le_pow_left₀ (by decide : 100 ≠ 0) (by unfold pwr; positivity)
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
  rw [pow_mul, pow_mul _ (_ - _)] at hh
  refine le_trans ?_ (le_trans (pow_le_pow_left₀ (by positivity) hp _) hh)
  rw [← pow_mul,← pow_mul,← pow_mul]
  apply pow_le_pow_right₀ hu
  nlinarith
theorem L69_weight (hn : cutoff ≤ n) (h : Dense n b y)
    (U : Block n) (hb : U.card = b)
    (i k a : ℕ) (hk : k ≤ 4) (hki : k ≤ i) (hi : i < b)
    (ha : a + 151001 ≤ 99996*k) (ha' : a ≤ 169000) (ha'' : a ≤ 99000 ∨ i+1 < b) :
    let u := powN n (1/100000)
    let V := (Finset.univ : Block n).powersetCard b
    let T := V.filter fun W => (U ∩ W).card = i
    (T.card:ℝ) * pwr (i.choose 2) * u^a ≤ pwr (b.choose 2) := by
  intro u V T
  obtain ⟨hu,hb',hn',hμ,hp,hp'⟩ := L69_scales hn h
  have hu' : 40000 ≤ u := hu
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have ht : 0 < pwr (b.choose 2) := by unfold pwr; positivity
  have hb₀ := (L45_range hn h.1).1
  obtain ⟨ht₁,ht₂⟩ := L69_slice U hb i hi.le
  by_cases hl : 10*i ≤ 9*b
  · have hn₂ : u^99999 ≤ ((n+1-i:ℕ):ℝ) := by
      have hu₂ : u ≤ u^99999 := by
        exact le_trans (le_of_eq (pow_one u).symm) (pow_le_pow_right₀ hu₁ (by decide))
      have hcast : (i:ℝ) ≤ b := Nat.cast_le.mpr hi.le
      have hn₃ : (n:ℝ) ≤ ((n+1-i:ℕ):ℝ) + i := by exact_mod_cast (by omega : n ≤ n+1-i+i)
      have hu₃ : 2 * u^99999 ≤ (n:ℝ) := by
        rw [hn']
        change 2 * u^99999 ≤ u^(99999+1)
        rw [pow_succ' u 99999]
        exact mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ u) (by positivity)
      linarith
    have hcost : (T.card:ℝ) * (u^99996)^i ≤ (n.choose b:ℝ) := by
      apply le_of_mul_le_mul_right _ (show 0 < (u^3)^i by positivity)
      rw [mul_assoc,← mul_pow,← pow_add]
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn₂ _)
        (Nat.cast_nonneg _)) ?_
      have hm : (T.card:ℝ) * (((n+1-i:ℕ):ℝ)^i) ≤ (n.choose b:ℝ) * ((b:ℝ)^3)^i := by
        exact_mod_cast ht₂
      exact le_trans hm (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) hb' _) _) (by positivity))
    have hμ' : (n.choose b:ℝ) ≤ pwr (b.choose 2) * u^151000 := by
      rw [nu,d,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,
        ← div_eq_mul_inv] at hμ
      rw [mul_comm]
      exact (div_le_iff₀ ht).mp hμ
    have hg := L69_growth (u := u) (by linarith) hb₀ hp' hk hki hl
    have hh : pwr (i.choose 2) * u^a * u^151000 ≤ (u^99996)^i := by
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hg (by positivity)) (by positivity)) ?_
      rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hu₁ (by omega)
    apply le_of_mul_le_mul_right _ (show 0 < u^151000 by positivity)
    rw [mul_assoc (T.card:ℝ),mul_assoc (T.card:ℝ)]
    exact le_trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) (le_trans hcost hμ')
  have hT : (T.card:ℝ) ≤ (u^100001)^(b-i) := by
    have h₀ : T.card ≤ b^(b-i)*n^(b-i) := by
      refine le_trans ht₁ (Nat.mul_le_mul ?_ ?_)
      · rw [← Nat.choose_symm hi.le]
        exact Nat.choose_le_pow _ _
      · exact le_trans (Nat.choose_le_pow _ _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    have h₁ : (T.card:ℝ) ≤ (b:ℝ)^(b-i)*(n:ℝ)^(b-i) := by exact_mod_cast h₀
    rw [hn',← mul_pow] at h₁
    refine le_trans h₁ (pow_le_pow_left₀ (by positivity) ?_ _)
    change (b:ℝ) * u^100000 ≤ u^(100000+1)
    rw [pow_succ' u 100000]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have hh : (u^100001)^(b-i) * u^a ≤ pwr (b.choose 2-i.choose 2) := by
    by_cases hv : i+1 < b
    · refine le_trans ?_ (L69_shrink hu₁ hb₀ hp hi.le (lt_of_not_ge hl))
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ hu₁ (by omega)
    have hi' : b = i+1 := by omega
    have hc : b.choose 2 - i.choose 2 = b-1 := by
      rw [hi',Nat.choose_succ_succ,Nat.choose_one_right]
      change i + i.choose 2 - i.choose 2 = i + 1 - 1
      omega
    rw [hc,show b-i = 1 by omega,pow_one,← pow_add]
    apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 2)
    have he : pwr (b-1)*2 = pwr b := by
      unfold pwr
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [he]
    refine le_trans ?_ hp
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith : 2 ≤ u) (by positivity)) ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ hu₁ (by omega)
  have hd : pwr (b.choose 2-i.choose 2) * pwr (i.choose 2) = pwr (b.choose 2) := by
    unfold pwr
    rw [← pow_add,Nat.sub_add_cancel (Nat.choose_le_choose _ hi.le)]
  rw [mul_comm (T.card:ℝ),mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_trans (mul_le_mul_of_nonneg_right hT (by positivity)) hh)
    (by unfold pwr; positivity)) ?_
  rw [mul_comm,hd]
theorem L69_slices (hn : cutoff ≤ n) (h : Dense n b y)
    (U : Block n) (hb : U.card = b)
    (k a : ℕ) (hk : k ≤ 4) (ha : a + 151001 ≤ 99996*k) (ha' : a ≤ 169000)
    (X : Fam n) (hx : ∀ W ∈ X, W.card = b ∧ k ≤ (U ∩ W).card ∧ (U ∩ W).card < b ∧
      (a ≤ 99000 ∨ (U ∩ W).card + 1 < b)) :
    let u := powN n (1/100000)
    (∑ W ∈ X, pwr ((U ∩ W).card.choose 2) / pwr (b.choose 2)) ≤ u/u^a := by
  intro u
  have hu : 40000 ≤ u := (L69_scales hn h).1
  have hu₀ : 0 < u := by linarith
  have hbb : (b : ℝ) ≤ u := (L69_scales hn h).2.1
  let f := fun W => (U ∩ W).card
  let V := (Finset.univ : Block n).powersetCard b
  have hf (W) (hw : W ∈ X) : f W ∈ Finset.range b := Finset.mem_range.mpr (hx W hw).2.2.1
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  have hv : (∑ _i ∈ Finset.range b, 1/u^a) ≤ u/u^a := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hbb (by positivity)
  refine le_trans (Finset.sum_le_sum ?_) hv
  intro i _
  let D := X.filter fun W => f W = i
  by_cases hd : D.Nonempty
  · obtain ⟨W,hw⟩ := hd
    obtain ⟨hw₁,hw₂⟩ := Finset.mem_filter.mp hw
    obtain ⟨_,hi,hj,hz⟩ := hx W hw₁
    change (U ∩ W).card = i at hw₂
    rw [hw₂] at hi hj hz
    have hw' := L69_weight hn h U hb i k a hk hi hj ha ha' hz
    have hs : D ⊆ V.filter (fun W => (U ∩ W).card = i) := by
      intro Z hZ
      obtain ⟨hh,hf⟩ := Finset.mem_filter.mp hZ
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,(hx Z hh).1⟩,hf⟩
    calc
      _ = ∑ _Z ∈ D, pwr (i.choose 2) / pwr (b.choose 2) := by
        apply Finset.sum_congr rfl
        intro Z hZ
        have hh : (U ∩ Z).card = i := (Finset.mem_filter.mp hZ).2
        rw [hh]
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀
          (by unfold pwr; positivity) (by positivity),one_mul]
        refine le_trans ?_ hw'
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card hs)) (by unfold pwr; positivity)) (by positivity)
  · have hD := Finset.not_nonempty_iff_eq_empty.mp hd
    unfold D at hD
    rw [hD, Finset.sum_empty]
    positivity
theorem L69_nu (n b : ℕ) :
    (n.choose b : ℝ) * (1 / pwr (b.choose 2)) = nu n b := by
  rw [nu,d,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div,pwr]
theorem L69_anchor (b : ℕ) (Q : Block n → Fam n → Prop) (z : ℝ)
    (h : ∀ U : Block n, U.card = b →
      pr n (fun G => U ∈ family b G ∧ Q U (family b G)) ≤ 1/pwr (b.choose 2)*z) :
    pr n (fun G => ∃ U ∈ family b G, Q U (family b G)) ≤ nu n b * z := by
  let X := (Finset.univ : Block n).powersetCard b
  refine le_trans (L1 ?_) (le_trans (L69_cover X
    (fun U G => U ∈ family b G ∧ Q U (family b G))) ?_)
  · rintro G ⟨U,hu,hq⟩
    have hb : U.card = b := by simp only [family,Finset.mem_filter] at hu; exact hu.2.1
    exact ⟨U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hb⟩,hu,hq⟩
  refine le_trans (Finset.sum_le_sum (fun U hu => h U (Finset.mem_powersetCard.mp hu).2)) ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  simp only [X,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,L69_nu]
  <;> exact le_rfl
theorem L69_joint (U V : Block n) (hu : U.card = b) (hv : V.card = b) :
    pr n (fun G => proper G {U,V}) =
      1/pwr (b.choose 2) * (pwr ((U ∩ V).card.choose 2) / pwr (b.choose 2)) := by
  rw [L69_prob,fair]
  have h : (inside {U,V}).card + (U ∩ V).card.choose 2 = b.choose 2 + b.choose 2 := by
    rw [inside,Finset.biUnion_insert, Finset.singleton_biUnion, ← L69_pairs,
      Finset.card_union_add_card_inter,pairs,pairs,Finset.card_powersetCard,
      Finset.card_powersetCard,hu,hv]
  have h' := congrArg (fun j : ℕ => (2:ℝ)^j) h
  rw [pow_add,pow_add] at h'
  unfold pwr
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity),one_mul,one_mul]
  rw [mul_comm] at h'
  exact h'.symm
theorem L69_middle (hn : cutoff ≤ n) (h : Dense n b y) :
    let u := powN n (1/100000)
    pr n (fun G => ∃ U ∈ family b G, ∃ V ∈ family b G,
      4 ≤ (U ∩ V).card ∧ (U ∩ V).card + 1 < b) ≤ nu n b * (u / u^169000) := by
  intro u
  refine L69_anchor b (fun U H => ∃ V ∈ H, 4 ≤ (U ∩ V).card ∧ (U ∩ V).card + 1 < b)
    (u/u^169000) ?_
  intro U hu
  let T := ((Finset.univ : Block n).powersetCard b).filter
    fun V => 4 ≤ (U ∩ V).card ∧ (U ∩ V).card + 1 < b
  have ht (V) (hv : V ∈ T) := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hv).1).2
  refine le_trans (L1 ?_) (le_trans (L69_cover T (fun V G => proper G {U,V})) ?_)
  · rintro G ⟨hU,V,hV,hh⟩
    simp only [family,Finset.mem_filter] at hU hV
    refine ⟨V,Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hV.2.1⟩,hh⟩,?_⟩
    simp [proper,hU.2.2,hV.2.2]
  have hs := L69_slices hn h U hu 4 169000 (by decide) (by decide) (by decide) T (by
    intro V hv
    obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp hv
    exact ⟨ht V hv,hl,by omega,Or.inr hr⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by unfold pwr; positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun V hv => (L69_joint U V hu (ht V hv)).le
theorem L69_stars (hn : cutoff ≤ n) (h : Dense n b y) :
    let u := powN n (1/100000)
    pr n (fun G => ∃ U ∈ family b G, ∃ T ⊆ family b G, T.card = 5 ∧
      (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
      (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3)) ≤
      nu n b * (1/u^47000)^5 := by
  intro u
  refine L69_anchor b (fun U H => ∃ T ⊆ H, T.card = 5 ∧
    (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
    (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3)) ((1/u^47000)^5) ?_
  intro U hu
  let C := ((Finset.univ : Block n).powersetCard b).filter
    fun V => 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3
  have hC (V) (hv : V ∈ C) : V.card = b ∧ (V ∩ U).card ≤ 3 := by
    obtain ⟨hh,_,h₁⟩ := Finset.mem_filter.mp hv
    exact ⟨(Finset.mem_powersetCard.mp hh).2,h₁⟩
  refine le_trans (L1 ?_) (le_trans (L69_starBound U hu C hC) ?_)
  · rintro G ⟨hU,T,hs,ht,ha,hp⟩
    have hm (V) (hv : V ∈ T) : V.card = b ∧ indep G V := by
      have h := hs hv
      simp only [family,Finset.mem_filter] at h
      exact h.2
    refine ⟨T,?_,ht,hp,?_⟩
    · exact fun V hv => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,(hm V hv).1⟩,ha V hv⟩
    · simp only [family,Finset.mem_filter] at hU
      intro V hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hU.2.2
      · exact (hm V hv).2
  have hb := (L45_range hn h.1).1
  have hs := L69_slices hn h U hu 2 48000 (by decide) (by decide) (by decide) C (by
    intro V hv
    rw [Finset.inter_comm]
    have hl := (Finset.mem_filter.mp hv).2
    exact ⟨(hC V hv).1, hl.1, by omega,Or.inl (by decide)⟩)
  have ht : 0 < pwr (b.choose 2) := by unfold pwr; positivity
  have hx : (C.card:ℝ) / pwr (b.choose 2) ≤ u / u^48000 := by
    refine le_trans ?_ hs
    have he : (C.card:ℝ) = ∑ _V ∈ C, (1:ℝ) := by simp
    rw [he,Finset.sum_div]
    exact Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ht.le
  have hq : 40000 ≤ u := (L69_scales hn h).1
  have hq₁ : 1 ≤ u := by linarith
  have hq₀ : 0 < u := by linarith
  have hh : pwr 15 ≤ u := le_trans (by norm_num [pwr] : pwr 15 ≤ 40000) hq
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by unfold pwr; positivity)
  rw [← div_mul_eq_mul_div]
  refine le_trans (mul_le_mul hx hh (by unfold pwr; positivity) (by positivity)) ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_two,
    ← pow_add]
  exact pow_le_pow_right₀ hq₁ (by decide)
theorem L69_doubleCost (U V W : Block n)
    (hu : U.card = b) (hv : V.card = b) (hw : W.card = b)
    (hv' : (U ∩ V).card = b-1) (hw' : (U ∩ W).card = b-1)
    (hx : V ∩ W ⊆ U) (hb : 1 ≤ b) :
    pr n (fun G => proper G {W,U,V}) =
      1/pwr (b.choose 2) * (1/pwr (b-1))^2 := by
  have hsub : pairs W ∩ pairs V ⊆ pairs W ∩ pairs U := by
    intro e he
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp he
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp h₁
    have hv := (Finset.mem_powersetCard.mp h₂).1
    exact Finset.mem_inter.mpr ⟨h₁, Finset.mem_powersetCard.mpr
      ⟨fun _ h => hx (Finset.mem_inter.mpr ⟨hv h,hs h⟩),hc⟩⟩
  have hi : (pairs W ∩ (pairs U ∪ pairs V)).card = (b-1).choose 2 := by
    rw [Finset.inter_union_distrib_left,Finset.union_eq_left.mpr hsub,L69_pairs,
      Finset.inter_comm,hw']
  have h₂ := Finset.card_union_add_card_inter (pairs W) (pairs U ∪ pairs V)
  have h₁ := Finset.card_union_add_card_inter (pairs U) (pairs V)
  have hc (X : Block n) (h : X.card = b) : (pairs X).card = b.choose 2 := by
    rw [pairs, Finset.card_powersetCard,h]
  rw [hi,hc W hw] at h₂
  rw [L69_pairs,hv',hc U hu,hc V hv] at h₁
  have h₃ : b.choose 2 = b-1 + (b-1).choose 2 := by
    have h := Nat.choose_succ_succ (b-1) 1
    rw [Nat.choose_one_right,show (b-1).succ = b by omega] at h
    exact h
  have h₄ : (inside {W,U,V}).card = b.choose 2 + ((b-1)+(b-1)) := by
    rw [inside,Finset.biUnion_insert,Finset.biUnion_insert,Finset.singleton_biUnion]
    omega
  rw [L69_prob,fair,h₄]
  unfold pwr
  rw [pow_add,pow_add,pow_two]
  ring
theorem L69_doubles (hn : cutoff ≤ n) (h : Dense n b y) :
    let u := powN n (1/100000)
    pr n (fun G => ∃ U ∈ family b G, ∃ V ∈ family b G, ∃ W ∈ family b G,
      (U ∩ V).card = b-1 ∧ (U ∩ W).card = b-1 ∧ V ∩ W ⊆ U) ≤
      nu n b * (1/u^99000)^2 := by
  intro u
  refine L69_anchor b (fun U H => ∃ V ∈ H, ∃ W ∈ H,
    (U ∩ V).card = b-1 ∧ (U ∩ W).card = b-1 ∧ V ∩ W ⊆ U) ((1/u^99000)^2) ?_
  intro U hu
  let C := ((Finset.univ : Block n).powersetCard b).filter fun V => (U ∩ V).card = b-1
  let D := (C ×ˢ C).filter fun vw => vw.1 ∩ vw.2 ⊆ U
  have hh := (L45_range hn h.1).1
  refine le_trans (L1 ?_) (le_trans (L69_cover D
    (fun vw G => proper G {vw.2,U,vw.1})) ?_)
  · rintro G ⟨hU,V,hV,W,hW,hv,hw,hx⟩
    simp only [family,Finset.mem_filter] at hU hV hW
    refine ⟨(V,W), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hx⟩,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hV.2.1⟩,hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hW.2.1⟩,hw⟩
    · simp [proper,hU.2.2,hV.2.2,hW.2.2]
  have ht : 0 < pwr (b.choose 2) := by unfold pwr; positivity
  have hr : 0 < pwr (b-1) := by unfold pwr; positivity
  have hcost (vw) (hm : vw ∈ D) : pr n (fun G => proper G {vw.2,U,vw.1}) ≤
      1/pwr (b.choose 2) * (1/pwr (b-1))^2 := by
    obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hm
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hp
    obtain ⟨hv₁,hv₂⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw₁,hw₂⟩ := Finset.mem_filter.mp hw
    exact (L69_doubleCost U vw.1 vw.2 hu (Finset.mem_powersetCard.mp hv₁).2
      (Finset.mem_powersetCard.mp hw₁).2 hv₂ hw₂ hx (by omega)).le
  refine le_trans (Finset.sum_le_sum hcost) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hd : (D.card : ℝ) ≤ (C.card:ℝ)^2 := by
    have hdc : D.card ≤ C.card*C.card := le_trans
      (Finset.card_le_card (Finset.filter_subset _ _)) (Finset.card_product C C).le
    rw [pow_two]
    exact_mod_cast hdc
  refine le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) ?_
  have hs := L69_weight hn h U hu (b-1) 3 99000 (by decide) (by omega) (by omega)
    (by decide) (by decide) (Or.inl (by decide))
  change (C.card:ℝ) * pwr ((b-1).choose 2) * u^99000 ≤ pwr (b.choose 2) at hs
  have hch : b.choose 2 = b-1 + (b-1).choose 2 := by
    have hx := Nat.choose_succ_succ (b-1) 1
    rw [Nat.choose_one_right,show (b-1).succ = b by omega] at hx
    exact hx
  have hup : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 40000) (L69_scales hn h).1
  have hh' : (C.card:ℝ)*(1/pwr (b-1)) ≤ 1/u^99000 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hr (by positivity),one_mul]
    apply le_of_mul_le_mul_right _ (show 0 < pwr ((b-1).choose 2) by unfold pwr; positivity)
    have he : pwr (b.choose 2) = pwr (b-1) * pwr ((b-1).choose 2) := by
      rw [hch,pwr,pwr,pwr,pow_add]
    rw [he] at hs
    linarith only [hs]
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh' 2) (by positivity)
theorem L69_near (H : Fam n) (hc : ∀ U ∈ H, U.card = b)
    (ha : ¬ ∃ U ∈ H, ∃ V ∈ H, 4 ≤ (U ∩ V).card ∧ (U ∩ V).card + 1 < b)
    (hd : ¬ ∃ U ∈ H, ∃ V ∈ H, ∃ W ∈ H,
      (U ∩ V).card = b-1 ∧ (U ∩ W).card = b-1 ∧ V ∩ W ⊆ U)
    (U : Block n) (hu : U ∈ H) :
    ∃ V ∈ H, (V = U ∨ (U ∩ V).card = b-1) ∧
      ∀ W ∈ H, 4 ≤ (U ∩ W).card → W ⊆ U ∪ V := by
  have hl (V) (hv : V ∈ H) (hi : 4 ≤ (U ∩ V).card) (hne : V ≠ U) :
      (U ∩ V).card = b-1 := by
    have he : ¬ b ≤ (U ∩ V).card := by
      intro h
      have h₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (show U.card ≤ (U ∩ V).card by rw [hc U hu]; exact h)
      have h₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (show V.card ≤ (U ∩ V).card by rw [hc V hv]; exact h)
      exact hne (h₂.symm.trans h₁)
    have hn : ¬ (U ∩ V).card + 1 < b := fun h => ha ⟨U,hu,V,hv,hi,h⟩
    omega
  by_cases hh : ∃ V ∈ H, 4 ≤ (U ∩ V).card ∧ V ≠ U
  · obtain ⟨V,hv,hv',hne⟩ := hh
    have hv₁ := hl V hv hv' hne
    refine ⟨V,hv,Or.inr hv₁,?_⟩
    intro W hw hw'
    by_cases hwe : W = U
    · subst W
      exact Finset.subset_union_left
    have hw₁ := hl W hw hw' hwe
    have hn : ¬ V ∩ W ⊆ U := fun h => hd ⟨U,hu,V,hv,W,hw,hv₁,hw₁,h⟩
    obtain ⟨x,hx,hxU⟩ := Finset.not_subset.mp hn
    have hz : (W \ U).card ≤ 1 := by
      have he := Finset.card_sdiff_add_card_inter W U
      rw [Finset.inter_comm,hw₁,hc W hw] at he
      omega
    intro z hzW
    by_cases hzU : z ∈ U
    · exact Finset.mem_union.mpr (Or.inl hzU)
    have he := Finset.card_le_one.mp hz z (Finset.mem_sdiff.mpr ⟨hzW,hzU⟩)
      x (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,hxU⟩)
    exact Finset.mem_union.mpr (Or.inr (he.symm ▸ (Finset.mem_inter.mp hx).1))
  · refine ⟨U,hu,Or.inl rfl,?_⟩
    intro W hw hw'
    have he : W = U := by by_contra h; exact hh ⟨W,hw,hw',h⟩
    subst W
    exact Finset.subset_union_left
theorem L69_packing (H : Fam n)
    (hstar : ¬ ∃ U ∈ H, ∃ T ⊆ H, T.card = 5 ∧
      (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
      (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3))
    (U : Block n) (hu : U ∈ H) (T : Fam n) (ht : T ⊆ H)
    (hP : ∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3)
    (hm : ∀ V ∈ T, (V ∩ U).card ≤ 3) :
    (T.filter (fun V => ¬ Disjoint (pairs V) (pairs U))).card ≤ 4 := by
  by_contra! h
  obtain ⟨S,hs,he⟩ := Finset.exists_subset_card_eq (show 5 ≤
    (T.filter (fun V => ¬ Disjoint (pairs V) (pairs U))).card by omega)
  have hx : S ⊆ T := Finset.Subset.trans hs (Finset.filter_subset _ _)
  refine hstar ⟨U,hu,S,Finset.Subset.trans hx ht,he,?_,
    fun V hv W hw => hP V (hx hv) W (hx hw)⟩
  intro V hv
  obtain ⟨e,hv',hu'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp (hs hv)).2
  have he : e ⊆ V ∩ U := fun _ h => Finset.mem_inter.mpr
    ⟨(Finset.mem_powersetCard.mp hv').1 h,(Finset.mem_powersetCard.mp hu').1 h⟩
  exact ⟨le_trans (Finset.mem_powersetCard.mp hv').2.ge (Finset.card_le_card he),hm V (hx hv)⟩
theorem L69_max (A : Fam n) (hc : ∀ U ∈ A, 4 ≤ U.card) :
    ∃ T ⊆ A, (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3) ∧
      ∀ U ∈ A, ∃ V ∈ T, 4 ≤ (V ∩ U).card := by
  let D := A.powerset.filter fun T => ∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3
  have hd : D.Nonempty := ⟨∅,by simp [D]⟩
  obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image D Finset.card hd
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp ht
  have hs' := Finset.mem_powerset.mp hs
  refine ⟨T,hs',hp,?_⟩
  intro U hu
  by_contra! h
  have hn : U ∉ T := fun hx => (not_lt_of_ge (hc U hu)) (by simpa using h U hx)
  have hm : insert U T ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hu hs'),?_⟩
    intro V hv W hw hne
    rcases Finset.mem_insert.mp hv with he₁|hv₁ <;>
      rcases Finset.mem_insert.mp hw with he₂|hw₂
    · exact (hne (he₁.trans he₂.symm)).elim
    · rw [he₁,Finset.inter_comm]
      exact Nat.le_of_lt_succ (h W hw₂)
    · rw [he₂]
      exact Nat.le_of_lt_succ (h V hv₁)
    · exact hp V hv₁ W hw₂ hne
  have he := hmax _ hm
  rw [Finset.card_insert_of_notMem hn] at he
  omega
theorem L69_cap (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (hc : ∀ U ∈ H, U.card = b)
    (hnear : ∀ U ∈ H, ∃ V ∈ H, (V = U ∨ (U ∩ V).card = b-1) ∧
      ∀ W ∈ H, 4 ≤ (U ∩ W).card → W ⊆ U ∪ V)
    (hstar : ¬ ∃ U ∈ H, ∃ T ⊆ H, T.card = 5 ∧
      (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
      (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3)) :
    ∀ U ∈ H, num H (fun V => ¬ Disjoint (pairs V) (pairs U)) ≤ powN n (1/50000) := by
  intro U hu
  let N := H.filter fun V => ¬ Disjoint (pairs V) (pairs U)
  have hs : N ⊆ H := Finset.filter_subset _ _
  have hb := (L45_range hn h.1).1
  obtain ⟨T,ht,hp,hcov⟩ := L69_max N (by
    intro V hv
    rw [hc V (hs hv)]
    omega)
  let R := T.filter fun V => (V ∩ U).card ≤ 3
  have hr : R ⊆ T := Finset.filter_subset _ _
  have hR : R.card ≤ 4 := by
    have hh := L69_packing H hstar U hu R (Finset.Subset.trans hr (Finset.Subset.trans ht hs))
      (fun V hv W hw => hp V (hr hv) W (hr hw)) (fun _ h => (Finset.mem_filter.mp h).2)
    rw [Finset.filter_eq_self.mpr (fun _ hv => (Finset.mem_filter.mp (ht (hr hv))).2)] at hh
    exact hh
  have hbound (V) (hv : V ∈ H) : (H.filter fun W => 4 ≤ (V ∩ W).card).card ≤ b+1 := by
    obtain ⟨W,hw,he,hw'⟩ := hnear V hv
    have hx : (V ∪ W).card ≤ b+1 := by
      rcases he with rfl|h'
      · simp [hc W hw]
      have h₁ := Finset.card_union_add_card_inter V W
      rw [h',hc V hv,hc W hw] at h₁
      omega
    have hsub : H.filter (fun Z => 4 ≤ (V ∩ Z).card) ⊆ (V ∪ W).powersetCard b := by
      intro Z hZ
      obtain ⟨hZ,h₁⟩ := Finset.mem_filter.mp hZ
      exact Finset.mem_powersetCard.mpr ⟨hw' Z hZ h₁,hc Z hZ⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Finset.card_powersetCard]
    exact le_trans (Nat.choose_le_choose _ hx) (by simp)
  let X := H.filter fun W => 4 ≤ (U ∩ W).card
  have hsub : N ⊆ X ∪ R.biUnion (fun V => H.filter (fun W => 4 ≤ (V ∩ W).card)) := by
    intro W hw
    obtain ⟨V,hv,hvw⟩ := hcov W hw
    by_cases he : (V ∩ U).card ≤ 3
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨V,Finset.mem_filter.mpr ⟨hv,he⟩,Finset.mem_filter.mpr ⟨hs hw,hvw⟩⟩))
    have hv' := hs (ht hv)
    obtain ⟨Z,hz,hz',hZ⟩ := hnear V hv'
    have hsize : (V ∪ Z).card ≤ b+1 := by
      rcases hz' with rfl|h'
      · simp [hc Z hz]
      have h₁ := Finset.card_union_add_card_inter V Z
      rw [h',hc V hv',hc Z hz] at h₁
      omega
    have hh := Finset.card_le_card (Finset.union_subset (hZ U hu (by omega)) (hZ W (hs hw) hvw))
    have hi := Finset.card_union_add_card_inter U W
    rw [hc U hu,hc W (hs hw)] at hi
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hs hw,by omega⟩))
  have ht' : N.card ≤ (b+1)+4*(b+1) :=
    le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add (hbound _ hu) (le_trans (Finset.card_biUnion_le_card_mul _ _ _
        (fun V hv => hbound V (hs (ht (hr hv))))) (Nat.mul_le_mul_right _ hR))))
  have hh : num H (fun V => ¬ Disjoint (pairs V) (pairs U)) = (N.card : ℝ) := by
    unfold num N
    congr 2
    ext
    simp
  obtain ⟨hb',hu',_⟩ := L69_small hn h
  rw [hh,show powN n (1/50000) = powN n (1/100000)*powN n (1/100000) by
    unfold powN
    rw [← Real.rpow_add (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
      ((Real.log_pos_iff (Nat.cast_nonneg n)).mp (by linarith [L45_log hn])).le)]
    norm_num]
  have hx : (N.card:ℝ) ≤ (b+1:ℝ)+4*(b+1:ℝ) := by exact_mod_cast ht'
  nlinarith only [hb',hu',hx]
theorem L69_finish (hn : cutoff ≤ n) (h : Dense n b y) (Q : Fam n → Prop)
    (hq : ∀ H : Fam n, (∀ U ∈ H, U.card = b) →
      (∀ U ∈ H, ∃ V ∈ H, (V = U ∨ (U ∩ V).card = b-1) ∧
        ∀ W ∈ H, 4 ≤ (U ∩ W).card → W ⊆ U ∪ V) →
      (¬ ∃ U ∈ H, ∃ T ⊆ H, T.card = 5 ∧
        (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
        (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3)) → Q H)
    (hsmall : pr n (fun G => Q (family b G) ∧ powN n (56/100) <
        ∑ U ∈ exceptional b (family b G), fair (free (family b G) U)) ≤
      1/(powN n (1/100000))^2) :
    pr n (fun G => ¬ RegularB b y (family b G)) ≤ err n/8 := by
  let u := powN n (1/100000)
  obtain ⟨hu,_,_,hμ,_⟩ := L69_scales hn h
  have hu' : 40000 ≤ u := hu
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hμ' : nu n b ≤ u^151000 := hμ
  have cost (e : ℕ) (he : 151002 ≤ e) : nu n b * (1/u^e) ≤ 1/u^2 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hμ' (by positivity)) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hu₁ he
  have hA : nu n b * (u/u^169000) ≤ 1/u^2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hμ' hu₀.le) (by positivity)) ?_
    rw [← pow_succ,← pow_add]
    exact pow_le_pow_right₀ hu₁ (by decide)
  have hB : nu n b * (1/u^99000)^2 ≤ 1/u^2 := by
    rw [one_div_pow,← pow_mul]
    exact cost _ (by decide)
  have hC : nu n b * (1/u^47000)^5 ≤ 1/u^2 := by
    rw [one_div_pow,← pow_mul]
    exact cost _ (by decide)
  have hbudget : 4*(1/u^2) ≤ err n/24 := by
    have hl := L45_log hn
    have hp : 0 < Real.log n := by linarith
    have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hL : Real.log n ≤ L n := (le_div_iff₀ (by linarith [Real.log_two_gt_d9])).mpr
      (by linarith [mul_le_mul_of_nonneg_left h₂ hp.le])
    have hh : Real.log n ≤ u := le_trans hL (L69_small hn h).2.2
    have he : err n = 1 / Real.log n := min_eq_right ((div_le_iff₀ hp).mpr (by linarith))
    rw [he,← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num : (0:ℝ)<24),
      div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hp]
    nlinarith only [hh,hu']
  have aux (P R S T : Graph n → Prop)
      (hp : pr n P ≤ 1/u^2) (hr : pr n R ≤ 1/u^2)
      (hs : pr n S ≤ 1/u^2) (ht : pr n T ≤ 1/u^2) :
      pr n (fun G => P G ∨ R G ∨ S G ∨ T G) ≤ err n/24 := by
    have h₁ := L2 P (fun G => R G ∨ S G ∨ T G)
    have h₂ := L2 R (fun G => S G ∨ T G)
    linarith only [h₁,h₂,L2 S T,hp,hr,hs,ht,hbudget]
  apply L69_reduce hn h
  refine le_trans (L1 ?_) (aux _ _ _ _ (le_trans (L69_middle hn h) hA)
    (le_trans (L69_doubles hn h) hB) (le_trans (L69_stars hn h) hC) hsmall)
  intro G hbad
  by_contra hno
  have h₁ := fun h => hno (Or.inl h)
  have h₂ := fun h => hno (Or.inr (Or.inl h))
  have h₃ := fun h => hno (Or.inr (Or.inr (Or.inl h)))
  have hc : ∀ U ∈ family b G, U.card = b := by
    intro U hu
    simp only [family,Finset.mem_filter] at hu
    exact hu.2.1
  have hnear := L69_near (family b G) hc h₁ h₂
  apply hbad
  refine ⟨L69_cap hn h _ hc hnear h₃,?_⟩
  by_contra! hv
  exact hno (Or.inr (Or.inr (Or.inr ⟨hq _ hc hnear h₃,hv⟩)))
theorem L69_dist (U V W : Block n) :
    (U \ W).card ≤ (U \ V).card + (V \ W).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le (U \ V) (V \ W))
  intro x hx
  simp only [Finset.mem_union,Finset.mem_sdiff] at hx ⊢
  tauto
theorem L69_atoms (H : Fam n) (hb : 1100 < b) (hc : ∀ U ∈ H, U.card = b)
    (hnear : ∀ U ∈ H, ∃ V ∈ H, (V = U ∨ (U ∩ V).card = b-1) ∧
      ∀ W ∈ H, 4 ≤ (U ∩ W).card → W ⊆ U ∪ V) :
    ∃ S : Finset (Block n × Block n),
      (∀ a ∈ S, a.1 ∈ H ∧ a.2 ∈ H ∧ (a.2 = a.1 ∨ (a.1 ∩ a.2).card = b-1)) ∧
      (∀ a ∈ S, ∀ c ∈ S, a ≠ c → ∀ X ∈ ({a.1,a.2} : Fam n),
        ∀ Y ∈ ({c.1,c.2} : Fam n), (X ∩ Y).card ≤ 3) ∧
      inside H ⊆ S.biUnion (fun a => pairs (a.1 ∪ a.2)) := by
  obtain ⟨T,ht,hp,hcov⟩ := L69_max H (fun U hu => by rw [hc U hu]; omega)
  choose! f hf using hnear
  have ht' (V) (hv : V ∈ H) (W) (hw : W ∈ H) (hl : 4 ≤ (V ∩ W).card) :
      (V \ W).card ≤ 1 := by
    obtain ⟨hf₁,hf₂,hf₃⟩ := hf V hv
    have hs : (V ∪ f V).card ≤ b+1 := by
      have he := Finset.card_union_add_card_inter V (f V)
      rw [hc V hv,hc _ hf₁] at he
      rcases hf₂ with heq|heq
      · rw [heq,Finset.union_idempotent,hc V hv]
        omega
      omega
    have hu := Finset.card_le_card (Finset.union_subset
      (Finset.subset_union_left (s₁ := V) (s₂ := f V)) (hf₃ W hw hl))
    have he := Finset.card_union_add_card_inter V W
    have he' := Finset.card_sdiff_add_card_inter V W
    rw [hc V hv,hc W hw] at he
    rw [hc V hv] at he'
    omega
  have aux (V) (hv : V ∈ H) (X) (hx : X ∈ ({V,f V} : Fam n)) :
      X ∈ H ∧ (V \ X).card ≤ 1 ∧ (X \ V).card ≤ 1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · simp [hv]
    obtain ⟨hf₁,hf₂,_⟩ := hf V hv
    have h₁ := Finset.card_sdiff_add_card_inter V (f V)
    have h₂ := Finset.card_sdiff_add_card_inter (f V) V
    rw [Finset.inter_comm,hc _ hf₁] at h₂
    rw [hc V hv] at h₁
    refine ⟨hf₁,?_⟩
    rcases hf₂ with h|h
    · simp [h]
    omega
  refine ⟨T.image fun V => (V,f V),?_,?_,?_⟩
  · intro a ha
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨ht hv,(hf _ (ht hv)).1,(hf _ (ht hv)).2.1⟩
  · intro a ha c hc' hne X hx Y hy
    obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp hc'
    have hdiff : V ≠ W := fun h => hne (by rw [h])
    obtain ⟨hX,h₁,_⟩ := aux V (ht hv) X hx
    obtain ⟨hY,_,h₂⟩ := aux W (ht hw) Y hy
    by_contra! hl
    have h₃ := ht' X hX Y hY hl
    have h₄ := L69_dist V X Y
    have h₅ := L69_dist V Y W
    have h₆ := hp V hv W hw hdiff
    have h₇ := Finset.card_sdiff_add_card_inter V W
    rw [hc V (ht hv)] at h₇
    omega
  · intro e he
    obtain ⟨U,hu,heU⟩ := Finset.mem_biUnion.mp he
    obtain ⟨V,hv,hvu⟩ := hcov U hu
    refine Finset.mem_biUnion.mpr ⟨(V,f V),Finset.mem_image.mpr ⟨V,hv,rfl⟩,?_⟩
    exact Finset.powersetCard_mono ((hf V (ht hv)).2.2 U hu hvu) heU
theorem L69_meet (H : Fam n)
    (hstar : ¬ ∃ U ∈ H, ∃ T ⊆ H, T.card = 5 ∧
      (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
      (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3))
    (U : Block n) (hu : U ∈ H) (T : Fam n) (ht : T ⊆ H)
    (hP : ∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3)
    (hm : ∀ V ∈ T, (V ∩ U).card ≤ 3) : (pairs U ∩ inside T).card ≤ 12 := by
  let D := T.filter fun V => ¬ Disjoint (pairs V) (pairs U)
  have hx := L69_packing H hstar U hu T ht hP hm
  have hs : pairs U ∩ inside T ⊆ pairs U ∩ inside D := by
    intro e he
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp he
    obtain ⟨V,hv,he⟩ := Finset.mem_biUnion.mp h₂
    exact Finset.mem_inter.mpr ⟨h₁,Finset.mem_biUnion.mpr ⟨V,
      Finset.mem_filter.mpr ⟨hv, Finset.not_disjoint_iff.mpr ⟨e,he,h₁⟩⟩,he⟩⟩
  refine le_trans (Finset.card_le_card hs) (le_trans (L69_pairCost U D ?_) ?_)
  · intro V hv
    rw [Finset.inter_comm]
    exact hm V (Finset.mem_filter.mp hv).1
  · change D.card ≤ 4 at hx
    omega
theorem L69_loss (H : Fam n)
    (hstar : ¬ ∃ U ∈ H, ∃ T ⊆ H, T.card = 5 ∧
      (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
      (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3))
    (S : Finset (Block n × Block n))
    (hs : ∀ a ∈ S, a.1 ∈ H ∧ a.2 ∈ H)
    (hp : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → ∀ X ∈ ({a.1,a.2} : Fam n),
        ∀ Y ∈ ({c.1,c.2} : Fam n), (X ∩ Y).card ≤ 3) :
    let P := fun a : Block n × Block n => ({a.1,a.2} : Fam n)
    (∑ a ∈ S, (inside (P a)).card) ≤ (inside (S.biUnion P)).card + 48*S.card := by
  intro P
  induction S using Finset.induction_on with
  | empty => simp [inside]
  | @insert a T ha ih =>
    have hm (c) (hc : c ∈ T) : c ∈ insert a T := Finset.mem_insert_of_mem hc
    have ht := ih (fun c hc => hs c (hm c hc))
      (fun c hc d hd => hp c (hm c hc) d (hm d hd))
    have ha' := Finset.mem_insert_self a T
    have aux (X) (hx : X ∈ P a) (f : Block n × Block n → Block n)
        (hf : ∀ c, f c ∈ P c) : (pairs X ∩ inside (T.image f)).card ≤ 12 := by
      apply L69_meet H hstar
      · simp only [P,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact (hs a ha').1
        exact (hs a ha').2
      · intro Y hy
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
        have h := hf c
        simp only [P,Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with he|he
        · rw [he]; exact (hs c (hm c hc)).1
        rw [he]; exact (hs c (hm c hc)).2
      · intro Y hy Z hz hne
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
        exact hp c (hm c hc) d (hm d hd) (fun he => hne (by rw [he])) _ (hf c) _ (hf d)
      · intro Y hy
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
        exact hp c (hm c hc) a ha' (fun h => ha (h ▸ hc)) _ (hf c) _ hx
    have he : T.biUnion P = T.image Prod.fst ∪ T.image Prod.snd := by
      ext V
      simp only [Finset.mem_biUnion, P,Finset.mem_union,Finset.mem_image,Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨c,hc,h|h⟩
        · exact Or.inl ⟨c,hc,h.symm⟩
        exact Or.inr ⟨c,hc,h.symm⟩
      rintro (⟨c,hc,rfl⟩|⟨c,hc,rfl⟩)
      · exact ⟨c,hc,Or.inl rfl⟩
      exact ⟨c,hc,Or.inr rfl⟩
    have hd (X) (hx : X ∈ P a) : (pairs X ∩ inside (T.biUnion P)).card ≤ 24 := by
      rw [he,inside,Finset.union_biUnion,Finset.inter_union_distrib_left]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add
        (aux X hx Prod.fst (by simp [P])) (aux X hx Prod.snd (by simp [P])))
    have hh : (inside (P a) ∩ inside (T.biUnion P)).card ≤ 48 := by
      have he : inside (P a) = pairs a.1 ∪ pairs a.2 := by
        simp only [P,inside,Finset.biUnion_insert,Finset.singleton_biUnion]
      rw [he,Finset.union_inter_distrib_right]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add
        (hd a.1 (by simp [P])) (hd a.2 (by simp [P])))
    have hu := Finset.card_union_add_card_inter (inside (P a)) (inside (T.biUnion P))
    have he' : inside ((insert a T).biUnion P) = inside (P a) ∪ inside (T.biUnion P) := by
      simp only [inside,Finset.biUnion_insert,Finset.union_biUnion]
    rw [Finset.sum_insert ha,he',Finset.card_insert_of_notMem ha]
    omega
theorem L69_discount {α : Type} (Z : Finset α) (P : α → Fam n)
    (hc : (∑ a ∈ Z, (inside (P a)).card) ≤ (inside (Z.biUnion P)).card + 48*Z.card) :
    fair (inside (Z.biUnion P)) ≤ ∏ a ∈ Z, pwr 48 * fair (inside (P a)) := by
  simp only [fair,pwr,Finset.prod_mul_distrib,Finset.prod_div_distrib,
    Finset.prod_const_one,Finset.prod_const,Finset.prod_pow_eq_pow_sum]
  rw [← pow_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add,Nat.add_comm (48*Z.card)]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc
theorem L69_series {α : Type} (B : Finset α) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : (∑ a ∈ B, w a) ≤ 1/2) :
    (∑ Z ∈ B.powerset, ∏ a ∈ Z, w a) ≤ 1 + (∑ a ∈ B, w a) + 2*(∑ a ∈ B, w a)^2 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    have hx : 0 ≤ ∑ a ∈ T, w a := Finset.sum_nonneg (fun a _ => hw a)
    have hx' : (∑ a ∈ T, w a) ≤ 1/2 := by linarith only [hw a,hs]
    have hmul : (∑ Z ∈ T.powerset, ∏ c ∈ insert a Z, w c) =
        w a * ∑ Z ∈ T.powerset, ∏ c ∈ Z, w c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      exact fun Z hz => Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp hz h))
    rw [Finset.sum_powerset_insert ha,hmul]
    refine le_trans (add_le_add (ih hx') (mul_le_mul_of_nonneg_left (ih hx') (hw a))) ?_
    generalize (∑ a ∈ T, w a) = x at *
    nlinarith only [mul_nonneg (hw a) (mul_nonneg hx (sub_nonneg.mpr hx')),
      mul_nonneg (hw a) hx,sq_nonneg (w a)]
theorem L69_subsets {α : Type} (B : Finset α) (w : α → ℝ) (d : α → ℕ)
    (hw : ∀ a, 0 ≤ w a) (hs : (∑ a ∈ B, w a) ≤ 1/2) :
    (∑ Z ∈ B.powerset with 2 ≤ ∑ a ∈ Z, d a, ∏ a ∈ Z, w a) ≤
      (∑ a ∈ B with 2 ≤ d a, w a) + 2*(∑ a ∈ B, w a)^2 := by
  let A := B.filter (fun a => ¬ 2 ≤ d a)
  let C := B.powerset.filter (fun Z => ¬ 2 ≤ ∑ a ∈ Z, d a)
  let g := fun a : α => ({a} : Finset α)
  have ht : insert ∅ (A.image g) ⊆ C := by
    intro Z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simp [C]
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    simpa only [g,C,Finset.mem_filter,Finset.sum_singleton,Finset.mem_powerset,
      Finset.singleton_subset_iff] using (Finset.mem_filter.mp ha)
  have hh : 1 + (∑ a ∈ A, w a) ≤ ∑ Z ∈ C, ∏ a ∈ Z, w a := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ht
      (fun Z _ _ => Finset.prod_nonneg (fun a _ => hw a)))
    have hem : ∅ ∉ A.image g := by simp [g]
    rw [Finset.sum_insert hem,Finset.prod_empty,Finset.sum_image]
    · simp [g]
    intro a _ c _ h
    simpa [g] using h
  have h₁ := Finset.sum_filter_add_sum_filter_not B (fun a => 2 ≤ d a) w
  have h₂ := Finset.sum_filter_add_sum_filter_not B.powerset
    (fun Z => 2 ≤ ∑ a ∈ Z, d a) (fun Z => ∏ a ∈ Z, w a)
  unfold C A at hh
  linarith only [hh,h₁,h₂,L69_series B w hw hs]
set_option maxHeartbeats 1000000 in
theorem L69_expect {α : Type} (B : Finset α) (P : α → Fam n) (d : α → ℕ)
    (q : Graph n → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (h : ∀ G, 0 < q G → ∃ Z ⊆ B, 2 ≤ (∑ a ∈ Z, d a) ∧
      proper G (Z.biUnion P) ∧
      fair (inside (Z.biUnion P)) ≤ (∏ a ∈ Z, pwr 48 * fair (inside (P a))) ∧
      q G ≤ z * ∏ a ∈ Z, pwr (d a)) :
    (∑ G ∈ allG n, q G) ≤ ((allG n).card : ℝ) * z *
      ∑ Z ∈ B.powerset with 2 ≤ ∑ a ∈ Z, d a,
        ∏ a ∈ Z, pwr (d a) * (pwr 48 * fair (inside (P a))) := by
  let D := B.powerset.filter fun Z => 2 ≤ ∑ a ∈ Z, d a
  let r := fun Z : Finset α => ∏ a ∈ Z, pwr (d a)
  let s := fun Z : Finset α => ∏ a ∈ Z, pwr 48 * fair (inside (P a))
  have hr (Z) : 0 ≤ r Z := Finset.prod_nonneg fun _ _ => by unfold pwr; positivity
  have hs (Z) : 0 ≤ s Z := Finset.prod_nonneg fun _ _ => by unfold fair pwr; positivity
  let f := fun (G : Graph n) (Z : Finset α) =>
    if proper G (Z.biUnion P) ∧ fair (inside (Z.biUnion P)) ≤ s Z then z * r Z else 0
  have hf (G Z) : 0 ≤ f G Z := by
    unfold f
    split
    · exact mul_nonneg hz (hr _)
    exact le_rfl
  calc
    _ ≤ ∑ G ∈ allG n, ∑ Z ∈ D, f G Z := by
      apply Finset.sum_le_sum
      intro G _
      by_cases hq : 0 < q G
      · obtain ⟨Z,hZ,h₂,hp,hc,hv⟩ := h G hq
        have ht : Z ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ,h₂⟩
        refine le_trans ?_ (Finset.single_le_sum (fun Z _ => hf G Z) ht)
        unfold f
        rw [if_pos (show proper G (Z.biUnion P) ∧ fair (inside (Z.biUnion P)) ≤ s Z from
          ⟨hp,hc⟩)]
        exact hv
      exact le_trans (le_of_not_gt hq) (Finset.sum_nonneg (fun Z _ => hf G Z))
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro Z _
      rw [Finset.prod_mul_distrib]
      change _ ≤ ((allG n).card : ℝ)*z*(r Z*s Z)
      by_cases hc : fair (inside (Z.biUnion P)) ≤ s Z
      · have he : num (allG n) (fun G => proper G (Z.biUnion P)) =
            ((allG n).card : ℝ) * fair (inside (Z.biUnion P)) := by
          have h₀ := L69_prob (Z.biUnion P)
          rw [pr,div_eq_iff (by positivity),mul_comm] at h₀
          simpa only [num,allG,Finset.card_univ] using h₀
        have hh : (∑ G ∈ allG n, f G Z) =
            num (allG n) (fun G => proper G (Z.biUnion P)) * (z * r Z) := by
          rw [L7, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro G _
          by_cases hp : proper G (Z.biUnion P) <;> simp [f,hp,hc]
        rw [hh,he]
        refine le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) (mul_nonneg hz (hr Z))) ?_
        exact le_of_eq (by ring)
      simp only [f,hc,and_false,if_false,Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hz) (mul_nonneg (hr Z) (hs Z))
set_option maxHeartbeats 1500000 in
theorem L69_witness (hb : 1100 < b) (U : Block n) (hu : U.card = b)
    (G : Graph n) :
    let H := family b G
    let Q := fun H : Fam n => (∀ U ∈ H, U.card = b) ∧
      (∀ U ∈ H, ∃ V ∈ H, (V = U ∨ (U ∩ V).card = b-1) ∧
        ∀ W ∈ H, 4 ≤ (U ∩ W).card → W ⊆ U ∪ V) ∧
      (¬ ∃ U ∈ H, ∃ T ⊆ H, T.card = 5 ∧
        (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
        (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3))
    let V := (Finset.univ : Block n).powersetCard b
    let P := fun a : Block n × Block n => ({a.1,a.2} : Fam n)
    let i := fun a : Block n × Block n => (U ∩ (a.1 ∪ a.2)).card
    let B := fun k : ℕ => (V ×ˢ V).filter fun a => a.1 ≠ U ∧
      (a.2 = a.1 ∨ (a.1 ∩ a.2).card = b-1) ∧ k ≤ i a
    let d := fun a => (i a).choose 2
    Q H → U ∈ exceptional b H →
    ∃ Z ⊆ B 2, 2 ≤ (∑ a ∈ Z, d a) ∧ proper G (Z.biUnion P) ∧
      fair (inside (Z.biUnion P)) ≤ (∏ a ∈ Z, pwr 48 * fair (inside (P a))) ∧
      fair (free H U) ≤ 1/pwr (b.choose 2) * ∏ a ∈ Z, pwr (d a) := by
  intro H Q V P i B d hq he
  obtain ⟨hc,hnear,hstar⟩ := hq
  obtain ⟨S,hs,hp,hcov⟩ := L69_atoms H hb hc hnear
  have hno : U ∉ H := by
    simp only [exceptional,tests,Finset.mem_filter,Finset.mem_sdiff] at he
    exact he.1.2
  let Z := S.filter fun a => 2 ≤ i a
  have hz : Z ⊆ S := Finset.filter_subset _ _
  have hmem (X) (hx : X ∈ H) : X ∈ V :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X,hc X hx⟩
  have hZS : ∀ a ∈ Z, a.1 ∈ H ∧ a.2 ∈ H :=
    fun a ha => ⟨(hs a (hz ha)).1,(hs a (hz ha)).2.1⟩
  have ht : Z ⊆ B 2 := by
    intro a ha
    obtain ⟨h₁,h₂,h₃⟩ := hs a (hz ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem _ h₁,hmem _ h₂⟩,
      fun heq => hno (heq ▸ h₁),h₃,(Finset.mem_filter.mp ha).2⟩
  have hsub : pairs U ∩ inside H ⊆ Z.biUnion (fun a => pairs U ∩ pairs (a.1 ∪ a.2)) := by
    intro e he
    obtain ⟨he₁,he₂⟩ := Finset.mem_inter.mp he
    obtain ⟨a,ha,he₃⟩ := Finset.mem_biUnion.mp (hcov he₂)
    have hh := Finset.mem_powersetCard.mp he₁
    have hh' := Finset.mem_powersetCard.mp he₃
    have h₂ : 2 ≤ i a := by
      rw [← hh.2]
      exact Finset.card_le_card (fun x hx => Finset.mem_inter.mpr ⟨hh.1 hx,hh'.1 hx⟩)
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h₂⟩,Finset.mem_inter.mpr ⟨he₁,he₃⟩⟩
  have hl : (pairs U ∩ inside H).card ≤ ∑ a ∈ Z, d a := by
    refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_biUnion_le) ?_)
    exact le_of_eq (Finset.sum_congr rfl fun a _ => L69_pairs U (a.1 ∪ a.2))
  refine ⟨Z,ht,le_trans (Finset.mem_filter.mp he).2 hl,?_,?_,?_⟩
  · intro X hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    have hv : X ∈ H := by
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (hZS a ha).1
      exact (hZS a ha).2
    simp only [H,family,Finset.mem_filter] at hv
    exact hv.2.2
  · exact L69_discount Z P (L69_loss H hstar Z hZS
      (fun a ha c hc' => hp a (hz ha) c (hz hc')))
  have ht' := Finset.card_sdiff_add_card_inter (pairs U) (inside H)
  have hcard : (pairs U).card = b.choose 2 := by rw [pairs,Finset.card_powersetCard,hu]
  rw [hcard] at ht'
  rw [fair,free]
  unfold pwr
  rw [Finset.prod_pow_eq_pow_sum,div_mul_eq_mul_div,one_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
theorem L69_suppress {α : Type} (B : Finset α) (w : α → ℝ) (d : α → ℕ)
    (hw : ∀ a, 0 ≤ w a) {u : ℝ} (hu : 40000 ≤ u)
    (hs : (∑ a ∈ B, w a) ≤ 1/u^48800)
    (ht : (∑ a ∈ B with 2 ≤ d a, w a) ≤ 1/u^98900) :
    (∑ Z ∈ B.powerset with 2 ≤ ∑ a ∈ Z, d a, ∏ a ∈ Z, w a) ≤ 1/u^97000 := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hh : 2 ≤ u^48800 := le_trans (by linarith : 2 ≤ u)
    (le_trans (pow_one u).symm.le (pow_le_pow_right₀ hu₁ (by decide)))
  have ha := L69_subsets B w d hw (le_trans hs (one_div_le_one_div_of_le (by norm_num) hh))
  have hb := pow_le_pow_left₀ (Finset.sum_nonneg (s := B) (fun a _ => hw a)) hs 2
  refine le_trans ha (le_trans (add_le_add ht (mul_le_mul_of_nonneg_left hb (by norm_num))) ?_)
  rw [one_div_pow,← pow_mul]
  have hc : 1/u^98900 ≤ 1/u^(48800*2) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu₁ (by decide))
  refine le_trans (by linarith only [hc] : _ ≤ 3*(1/u^(48800*2))) ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 3 ≤ u) (by positivity)) ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hu₁ (by decide)
theorem L69_gain (U R W : Block n) (hb : 1 ≤ b) (hw : W.card = b)
    (hc : (R ∩ W).card = b-1) :
    (U ∩ (R ∪ W)).card ≤ (U ∩ R).card + 1 ∧
      ((U ∩ R).card < (U ∩ (R ∪ W)).card → W \ R ⊆ U) := by
  have hk := Finset.card_sdiff_add_card_inter W R
  rw [Finset.inter_comm,hc,hw] at hk
  have ht : (W \ R).card = 1 := by omega
  have hs : U ∩ (R ∪ W) ⊆ (U ∩ R) ∪ (W \ R) := by
    intro x hx
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff] at hx ⊢
    tauto
  refine ⟨le_trans (Finset.card_le_card hs)
    (le_trans (Finset.card_union_le _ _) (by rw [ht])),?_⟩
  intro h
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp ht
  rw [hx] at hs ⊢
  rw [Finset.singleton_subset_iff]
  by_contra ha
  apply (not_le.mpr h)
  apply Finset.card_le_card
  intro y hy
  rcases Finset.mem_union.mp (hs hy) with h|h
  · exact h
  have he := Finset.mem_singleton.mp h
  exact False.elim (ha (he ▸ (Finset.mem_inter.mp hy).1))
theorem L69_gainCount (U R : Block n) (hb : 1 ≤ b) (hu : U.card = b) (hr : R.card = b)
    (T : Fam n) (ht : ∀ W ∈ T, W.card = b ∧ (R ∩ W).card = b-1 ∧
      (U ∩ R).card < (U ∩ (R ∪ W)).card) : T.card ≤ b*b := by
  have ht' : T.card ≤ (R.powersetCard (b-1) ×ˢ U.powersetCard 1).card := by
    apply Finset.card_le_card_of_injOn (fun W => (R ∩ W,W \ R))
    · intro W hw
      obtain ⟨hc,hd,he⟩ := ht W hw
      have hk := Finset.card_sdiff_add_card_inter W R
      rw [Finset.inter_comm,hd,hc] at hk
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,hd⟩,
        Finset.mem_powersetCard.mpr ⟨(L69_gain U R W hb hc hd).2 he,by dsimp; omega⟩⟩
    · intro W _ Z _ h
      have h₁ : R ∩ W = R ∩ Z := congrArg Prod.fst h
      have h₂ : W \ R = Z \ R := congrArg Prod.snd h
      have hh := Finset.sdiff_union_inter W R
      rw [h₂, Finset.inter_comm W R,h₁, Finset.inter_comm R Z,Finset.sdiff_union_inter] at hh
      exact hh.symm
  rw [Finset.card_product,Finset.card_powersetCard,Finset.card_powersetCard,hr,hu,
    Nat.choose_symm hb,Nat.choose_one_right] at ht'
  exact ht'
theorem L69_base (R W : Block n) (hr : R.card = b) (hw : W.card = b)
    (hc : (R ∩ W).card = b-1) :
    fair (inside {R,W}) = 1/pwr (b.choose 2) * (1 / pwr (b-1)) := by
  rw [← L69_prob,L69_joint R W hr hw,hc]
  have he : (b-1).choose 2 + (b-1) = b.choose 2 := by
    have h₁ := L69_choose (b-1)
    have h₂ := L69_choose b
    cases b with
    | zero => decide
    | succ b =>
      simp only [Nat.add_sub_cancel] at *
      nlinarith only [h₁,h₂]
  congr 1
  unfold pwr
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,← pow_add,he]
set_option maxHeartbeats 800000 in
theorem L69_rates (hn : cutoff ≤ n) (h : Dense n b y) (i : ℕ) (hi : i < b) :
    let u := powN n (1/100000)
    let c := pwr 48
    let e := pwr (b-1)
    c + ((b:ℝ)*n)*(c/e) + (b*b:ℝ)*(c*pwr i/e) ≤ u^8 ∧
    (i ≤ 2 → (b*b:ℝ)*(c*pwr i/e) ≤ 1/u^199970) := by
  intro u c e
  obtain ⟨hu,hb,hn',_,hp,_⟩ := L69_scales hn h
  change 40000 ≤ u at hu
  change (b:ℝ) ≤ u at hb
  change (n:ℝ) = u^100000 at hn'
  change u^199990 ≤ pwr b at hp
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hc : c ≤ u^4 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hu 4)
    norm_num [c,pwr]
  have hc₀ : 0 < c := by unfold c pwr; positivity
  have he₀ : 0 < e := by unfold e pwr; positivity
  have he : u^199989 ≤ e := by
    have hm : u^199989 * 2 ≤ e*2 := by
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith : 2 ≤ u) (by positivity)) ?_
      rw [← pow_succ]
      refine le_trans hp ?_
      unfold e pwr
      rw [← pow_succ,show b-1+1 = b by omega]
    linarith only [hm]
  have hb' : (b*b:ℝ) ≤ u^2 := by rw [pow_two]; exact mul_le_mul hb hb (by positivity) hu₀.le
  have hi₀ : 0 ≤ pwr i := pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _
  have hi' : pwr i ≤ e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i ≤ b-1 by omega)
  constructor
  · have hbn : (b:ℝ)*n ≤ e := by
      rw [hn']
      refine le_trans (mul_le_mul_of_nonneg_right hb (by positivity)) ?_
      rw [← pow_succ']
      exact le_trans (pow_le_pow_right₀ hu₁ (by decide)) he
    have hx : (b:ℝ)*n*(c/e) ≤ c := by
      rw [← mul_div_assoc,div_le_iff₀ he₀,mul_comm c e]
      exact mul_le_mul_of_nonneg_right hbn hc₀.le
    have hy : (b*b:ℝ)*(c*pwr i/e) ≤ u^6 := by
      have hh : c*pwr i/e ≤ c := (div_le_iff₀ he₀).mpr
        (mul_le_mul_of_nonneg_left hi' hc₀.le)
      refine le_trans (mul_le_mul hb' (le_trans hh hc)
        (div_nonneg (mul_nonneg hc₀.le hi₀) he₀.le) (sq_nonneg u)) ?_
      rw [← pow_add]
      <;> exact le_rfl
    have hz : c ≤ u^6 := le_trans hc (pow_le_pow_right₀ hu₁ (by decide))
    refine le_trans (by linarith only [hx,hy,hz] : _ ≤ 3*u^6) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 3 ≤ u) (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hu₁ (by decide)
  intro hi₂
  have hi₃ : pwr i ≤ u := le_trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi₂) (by linarith)
  rw [← mul_div_assoc,div_le_div_iff₀ he₀ (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hb'
    (mul_le_mul hc hi₃ hi₀ (pow_nonneg hu₀.le _))
      (mul_nonneg hc₀.le hi₀) (sq_nonneg u)) (by positivity)) ?_
  rw [← pow_succ,← pow_add,← pow_add]
  exact le_trans (pow_le_pow_right₀ hu₁ (by decide)) he
set_option maxHeartbeats 2000000 in
theorem L69_row (hn : cutoff ≤ n) (h : Dense n b y) (U R : Block n)
    (hu : U.card = b) (hr : R.card = b) (hru : R ≠ U) (k : ℕ) (hk : k ≤ 3)
    (T : Fam n)
    (ht : ∀ W ∈ T, W.card = b ∧ (W = R ∨ (R ∩ W).card = b-1) ∧
        k ≤ (U ∩ (R ∪ W)).card) :
    let u := powN n (1/100000)
    let i := (U ∩ R).card
    let j := fun W : Block n => (U ∩ (R ∪ W)).card
    (∑ W ∈ T, pwr ((j W).choose 2) * (pwr 48 * fair (inside {R,W}))) ≤
      (if k ≤ i then u^8 else 1/u^199970) * (pwr (i.choose 2) / pwr (b.choose 2)) := by
  intro u i j
  have hb := (L45_range hn h.1).1
  have hi : i < b := by
    by_contra! h'
    have he : U ∩ R = U :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hu]; exact h')
    have he' : U ∩ R = R :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hr]; exact h')
    exact hru (he'.symm.trans he)
  let c := pwr 48
  let e := pwr (b-1)
  let z := pwr (i.choose 2) / pwr (b.choose 2)
  let f := fun W : Block n => pwr ((j W).choose 2) * (pwr 48 * fair (inside {R,W}))
  have hz : 0 ≤ z := by unfold z pwr; positivity
  have hc : 0 ≤ c := by unfold c pwr; positivity
  have he : 0 < e := by unfold e pwr; positivity
  have hf (W) : 0 ≤ f W := by unfold f fair pwr; positivity
  let A := T.filter fun W => i < j W
  let B := T.filter fun W => ¬ i < j W
  have hA (W) (hw : W ∈ A) : W.card = b ∧ (R ∩ W).card = b-1 ∧ i < j W := by
    obtain ⟨hw',hh⟩ := Finset.mem_filter.mp hw
    obtain ⟨h₁,h₂,_⟩ := ht W hw'
    refine ⟨h₁,?_,hh⟩
    rcases h₂ with rfl|h₂
    · simp [j,i] at hh
    exact h₂
  have hsplit : (∑ W ∈ T, f W) = (∑ W ∈ B, f W) + ∑ W ∈ A, f W := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not T (fun W => i < j W) f).symm
  have ha : (∑ W ∈ A, f W) ≤ (b*b:ℝ)*(c*pwr i/e)*z := by
    have hcard : (A.card:ℝ) ≤ (b*b:ℝ) := by
      exact_mod_cast L69_gainCount U R (by omega) hu hr A hA
    calc
      _ ≤ ∑ _W ∈ A, c*pwr i/e*z := by
        apply Finset.sum_le_sum
        intro W hw
        obtain ⟨hw',hs,hj⟩ := hA W hw
        have hj' : j W ≤ i+1 := (L69_gain U R W (by omega) hw' hs).1
        have hd : (j W).choose 2 = i.choose 2 + i := by
          rw [show j W = i+1 by omega]
          have h₁ := L69_choose i
          have h₂ := L69_choose (i+1)
          nlinarith only [h₁,h₂]
        unfold f
        rw [hd,L69_base R W hr hw' hs]
        unfold c e z pwr
        rw [pow_add]
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
          (div_nonneg (mul_nonneg hc (by unfold pwr; positivity)) he.le)) hz
  change (∑ W ∈ T, f W) ≤ _ * z
  rw [hsplit]
  obtain ⟨h₁,h₂⟩ := L69_rates hn h i hi
  split
  next hki =>
    let D := B.erase R
    have hD (W) (hw : W ∈ D) : W.card = b ∧ (R ∩ W).card = b-1 ∧ j W ≤ i := by
      obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hw
      obtain ⟨hw,hj⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw,hs,_⟩ := ht W hw
      exact ⟨hw,hs.resolve_left hne,le_of_not_gt hj⟩
    have hd : (D.card:ℝ) ≤ (b*n:ℝ) := by
      have hs : D ⊆ ((Finset.univ : Block n).powersetCard b).filter
          (fun W => (R ∩ W).card = b-1) := by
        intro W hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _,(hD W hw).1⟩,(hD W hw).2.1⟩
      have h' := le_trans (Finset.card_le_card hs) (L69_slice R hr (b-1) (by omega)).1
      rw [Nat.choose_symm (show 1 ≤ b by omega),show b-(b-1) = 1 by omega,
        Nat.choose_one_right,Nat.choose_one_right] at h'
      exact_mod_cast le_trans h' (Nat.mul_le_mul_left b (by omega : n-(b-1) ≤ n))
    have hD' : (∑ W ∈ D, f W) ≤ (b*n:ℝ)*(c/e)*z := by
      calc
        _ ≤ ∑ _W ∈ D, c/e*z := by
          apply Finset.sum_le_sum
          intro W hw
          obtain ⟨hw',hs,hj⟩ := hD W hw
          have hh : pwr ((j W).choose 2) ≤ pwr (i.choose 2) :=
            pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.choose_le_choose 2 hj)
          unfold f
          rw [L69_base R W hr hw' hs]
          refine le_trans (mul_le_mul_of_nonneg_right hh (by unfold pwr; positivity)) ?_
          unfold c e z
          exact le_of_eq (by ring)
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
            (div_nonneg hc he.le)) hz
    have hR : f R = c*z := by
      simp only [f,j,Finset.union_idempotent,Finset.insert_eq_of_mem
        (Finset.mem_singleton.mpr rfl),inside,Finset.singleton_biUnion,fair,
        pairs,Finset.card_powersetCard,hr]
      unfold c z i
      ring
    have hB : (∑ W ∈ B, f W) ≤ (c+(b*n:ℝ)*(c/e))*z := by
      have hs : B ⊆ insert R D := by
        intro W hw
        by_cases hh : W = R
        · exact Finset.mem_insert.mpr (Or.inl hh)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hh,hw⟩)
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun W _ _ => hf W)) ?_
      rw [Finset.sum_insert (show R ∉ D from Finset.notMem_erase _ _),hR,add_mul]
      exact add_le_add (le_refl _) hD'
    refine le_trans (add_le_add hB ha) ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h₁ hz
  next hki =>
    have hB : B = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro W hw
      obtain ⟨hw,hj⟩ := Finset.mem_filter.mp hw
      have hh : k ≤ j W := (ht W hw).2.2
      omega
    rw [hB,Finset.sum_empty,zero_add]
    exact le_trans ha (mul_le_mul_of_nonneg_right (h₂ (by omega)) hz)
set_option maxHeartbeats 1200000 in
theorem L69_total (hn : cutoff ≤ n) (h : Dense n b y) (U : Block n) (hu : U.card = b)
    (k : ℕ) (hk : k ≤ 3) :
    let u := powN n (1/100000)
    let V := (Finset.univ : Block n).powersetCard b
    let P := fun a : Block n × Block n => ({a.1,a.2} : Fam n)
    let i := fun a : Block n × Block n => (U ∩ (a.1 ∪ a.2)).card
    let B := fun k : ℕ => (V ×ˢ V).filter fun a => a.1 ≠ U ∧
      (a.2 = a.1 ∨ (a.1 ∩ a.2).card = b-1) ∧ k ≤ i a
    let d := fun a => (i a).choose 2
    let X := V.filter fun R => R ≠ U ∧ k ≤ (U ∩ R).card + 1
    let z := fun R : Block n => pwr ((U ∩ R).card.choose 2) / pwr (b.choose 2)
    (∑ a ∈ B k, pwr (d a) * (pwr 48 * fair (inside (P a)))) ≤
      u^8 * (∑ R ∈ X with k ≤ (U ∩ R).card, z R) +
      (1/u^199970) * (∑ R ∈ X with ¬ k ≤ (U ∩ R).card, z R) := by
  intro u V P i B d X z
  let f := fun a => pwr (d a) * (pwr 48 * fair (inside (P a)))
  let T := fun R : Block n => V.filter fun W =>
    R ≠ U ∧ (W = R ∨ (R ∩ W).card = b-1) ∧ k ≤ i (R,W)
  have hb := (L45_range hn h.1).1
  have hm (R W) (hw : W ∈ T R) : W.card = b ∧ (W = R ∨ (R ∩ W).card = b-1) ∧
        k ≤ (U ∩ (R ∪ W)).card := by
    obtain ⟨h₁,_,h₂⟩ := Finset.mem_filter.mp hw
    exact ⟨(Finset.mem_powersetCard.mp h₁).2,h₂⟩
  have he : (∑ a ∈ B k, f a) = ∑ R ∈ X, ∑ W ∈ T R, f (R,W) := by
    unfold B X
    rw [Finset.sum_filter,Finset.sum_product,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro R hr
    split
    · unfold T
      rw [Finset.sum_filter]
    rename_i hx
    apply Finset.sum_eq_zero
    intro W hw
    split
    · rename_i hh
      obtain ⟨hne,hd,hj⟩ := hh
      apply False.elim
      apply hx
      refine ⟨hne,le_trans hj ?_⟩
      change (U ∩ (R ∪ W)).card ≤ (U ∩ R).card + 1
      rcases hd with hd|hd
      · change W = R at hd
        simp [hd]
      exact (L69_gain U R W (by omega) (Finset.mem_powersetCard.mp hw).2 hd).1
    rfl
  change (∑ a ∈ B k, f a) ≤ _
  rw [he]
  rw [Finset.mul_sum,Finset.mul_sum, Finset.sum_filter (s := X) (fun R => k ≤ (U ∩ R).card),
    Finset.sum_filter (s := X) (fun R => ¬ k ≤ (U ∩ R).card),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro R hr
  obtain ⟨hv,hru,_⟩ := Finset.mem_filter.mp hr
  have hh := L69_row hn h U R hu (Finset.mem_powersetCard.mp hv).2 hru k hk (T R) (hm R)
  by_cases hx : k ≤ (U ∩ R).card
  · simpa [hx,f,z,u] using hh
  simpa [hx,f,z,u] using hh
set_option maxHeartbeats 1200000 in
theorem L69_est (hn : cutoff ≤ n) (h : Dense n b y) (U : Block n) (hu : U.card = b)
    (k a t : ℕ) (hkt : k = 2 ∧ a = 48800 ∧ t = 151000 ∨ k = 3 ∧ a = 98900 ∧ t = 0) :
    let u := powN n (1/100000)
    let V := (Finset.univ : Block n).powersetCard b
    let P := fun a : Block n × Block n => ({a.1,a.2} : Fam n)
    let i := fun a : Block n × Block n => (U ∩ (a.1 ∪ a.2)).card
    let B := fun k : ℕ => (V ×ˢ V).filter fun a => a.1 ≠ U ∧
      (a.2 = a.1 ∨ (a.1 ∩ a.2).card = b-1) ∧ k ≤ i a
    let d := fun a => (i a).choose 2
    (∑ x ∈ B k, pwr (d x) * (pwr 48 * fair (inside (P x)))) ≤ 1/u^a := by
  intro u V P i B d
  let X := V.filter fun R => R ≠ U ∧ k ≤ (U ∩ R).card + 1
  let z := fun R : Block n => pwr ((U ∩ R).card.choose 2) / pwr (b.choose 2)
  have hx (R) (hr : R ∈ X) : R.card = b ∧ (U ∩ R).card < b ∧ k ≤ (U ∩ R).card + 1 := by
    obtain ⟨hr,hne,hk⟩ := Finset.mem_filter.mp hr
    have hr := (Finset.mem_powersetCard.mp hr).2
    refine ⟨hr,?_,hk⟩
    by_contra! h'
    have he : U ∩ R = U :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hu]; exact h')
    have he' : U ∩ R = R :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hr]; exact h')
    exact hne (he'.symm.trans he)
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hg : (∑ R ∈ X with k ≤ (U ∩ R).card, z R) ≤ u/u^(a+100) := by
    refine L69_slices hn h U hu k (a+100) (by omega) (by omega) (by omega) _ ?_
    intro R hr
    obtain ⟨hr,hj⟩ := Finset.mem_filter.mp hr
    exact ⟨(hx R hr).1,hj,(hx R hr).2.1,Or.inl (by omega)⟩
  let D := X.filter fun R => ¬ k ≤ (U ∩ R).card
  have hl : (∑ R ∈ D, z R) ≤ u^t := by
    rcases hkt with ⟨hk,_,rfl⟩ | ⟨hk,_,rfl⟩
    · have hs : D ⊆ V :=
        Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      calc
        _ = ∑ _R ∈ D, 1 / pwr (b.choose 2) := by
          apply Finset.sum_congr rfl
          intro R hr
          have hi : ¬ k ≤ (U ∩ R).card := (Finset.mem_filter.mp hr).2
          have he := Nat.choose_eq_zero_of_lt (show (U ∩ R).card < 2 by omega)
          simp only [z,he,pwr,pow_zero]
        _ ≤ ∑ _R ∈ V, 1 / pwr (b.choose 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; unfold pwr; positivity)
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,V,Finset.card_powersetCard,Finset.card_univ,
            Fintype.card_fin,L69_nu]
          exact (L69_scales hn h).2.2.2.1
    have hz : (∑ R ∈ D, z R) ≤ u/u^1 := by
      refine L69_slices hn h U hu 2 1 (by decide) (by decide) (by decide) D ?_
      intro R hr
      obtain ⟨hc,hj,hm⟩ := hx R (Finset.mem_filter.mp hr).1
      exact ⟨hc,by omega,hj,Or.inl (by decide)⟩
    simpa only [pow_one,div_self hu₀.ne',pow_zero] using hz
  refine le_trans (L69_total hn h U hu k (by omega)) ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ u^8))
    (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1/u^199970))) ?_
  have h₁ : u^8*(u/u^(a+100)) ≤ 1/u^(a+1) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_succ,← pow_add]
    exact pow_le_pow_right₀ hu₁ (by omega)
  have h₂ : 1/u^199970 * u^t ≤ 1/u^(a+1) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,← pow_add]
    exact pow_le_pow_right₀ hu₁ (by omega)
  refine le_trans (add_le_add h₁ h₂) ?_
  rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ' u a]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
set_option maxHeartbeats 1200000 in
theorem L69_cond (hn : cutoff ≤ n) (h : Dense n b y) (U : Block n) (hu : U.card = b) :
    let u := powN n (1/100000)
    let Q := fun H : Fam n => (∀ U ∈ H, U.card = b) ∧
      (∀ U ∈ H, ∃ V ∈ H, (V = U ∨ (U ∩ V).card = b-1) ∧
        ∀ W ∈ H, 4 ≤ (U ∩ W).card → W ⊆ U ∪ V) ∧
      (¬ ∃ U ∈ H, ∃ T ⊆ H, T.card = 5 ∧
        (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
        (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3))
    (∑ G ∈ allG n, if Q (family b G) ∧ U ∈ exceptional b (family b G)
      then fair (free (family b G) U) else 0) ≤
      ((allG n).card : ℝ) * (1/pwr (b.choose 2)) * (1/u^97000) := by
  intro u Q
  let V := (Finset.univ : Block n).powersetCard b
  let P := fun a : Block n × Block n => ({a.1,a.2} : Fam n)
  let i := fun a : Block n × Block n => (U ∩ (a.1 ∪ a.2)).card
  let B := fun k : ℕ => (V ×ˢ V).filter fun a => a.1 ≠ U ∧
    (a.2 = a.1 ∨ (a.1 ∩ a.2).card = b-1) ∧ k ≤ i a
  let d := fun a => (i a).choose 2
  let w := fun a => pwr (d a) * (pwr 48 * fair (inside (P a)))
  have hw (a) : 0 ≤ w a := by unfold w fair pwr; positivity
  have hs : (∑ a ∈ B 2, w a) ≤ 1/u^48800 :=
    L69_est hn h U hu 2 48800 151000 (Or.inl ⟨rfl,rfl,rfl⟩)
  have ht : (∑ a ∈ B 2 with 2 ≤ d a, w a) ≤ 1/u^98900 := by
    have hsv : (B 2).filter (fun a => 2 ≤ d a) ⊆ B 3 := by
      intro a ha
      obtain ⟨ha,hd⟩ := Finset.mem_filter.mp ha
      obtain ⟨hv,hu',he,_⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hv,hu',he,?_⟩
      by_contra! hh
      have hc : d a ≤ Nat.choose 2 2 := Nat.choose_le_choose 2 (by omega : i a ≤ 2)
      have : Nat.choose 2 2 = 1 := by decide
      omega
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsv (fun a _ _ => hw a))
      (L69_est hn h U hu 3 98900 0 (Or.inr ⟨rfl,rfl,rfl⟩))
  have hz : 0 ≤ 1/pwr (b.choose 2) := by unfold pwr; positivity
  have hb := (L45_range hn h.1).1
  let q := fun G : Graph n => if Q (family b G) ∧ U ∈ exceptional b (family b G)
      then fair (free (family b G) U) else 0
  refine le_trans (L69_expect (B 2) P d q _ hz ?_)
    (mul_le_mul_of_nonneg_left (L69_suppress (B 2) w d hw (L69_scales hn h).1 hs ht)
      (mul_nonneg (Nat.cast_nonneg _) hz))
  intro G hq
  unfold q at hq ⊢
  split at hq
  · rename_i h₁
    rw [if_pos h₁]
    exact L69_witness hb U hu G h₁.1 h₁.2
  exact False.elim ((lt_irrefl _) hq)
theorem L69 (hn : cutoff ≤ n) (h : Dense n b y) :
    pr n (fun G => ¬ RegularB b y (family b G)) ≤ err n/8 := by
  let Q := fun H : Fam n => (∀ U ∈ H, U.card = b) ∧
      (∀ U ∈ H, ∃ V ∈ H, (V = U ∨ (U ∩ V).card = b-1) ∧
        ∀ W ∈ H, 4 ≤ (U ∩ W).card → W ⊆ U ∪ V) ∧
      (¬ ∃ U ∈ H, ∃ T ⊆ H, T.card = 5 ∧
        (∀ V ∈ T, 2 ≤ (V ∩ U).card ∧ (V ∩ U).card ≤ 3) ∧
        (∀ V ∈ T, ∀ W ∈ T, V ≠ W → (V ∩ W).card ≤ 3))
  refine L69_finish hn h Q (fun _ hc hd hs => ⟨hc,hd,hs⟩) ?_
  let u := powN n (1/100000)
  let V := (Finset.univ : Block n).powersetCard b
  let f := fun (G : Graph n) (U : Block n) =>
    if Q (family b G) ∧ U ∈ exceptional b (family b G) then fair (free (family b G) U) else 0
  let E := fun G : Graph n => Q (family b G) ∧ powN n (56/100) <
        ∑ U ∈ exceptional b (family b G), fair (free (family b G) U)
  let N := ((allG n).card : ℝ)
  have hN : 0 < N := by simp only [N,allG,Finset.card_univ]; positivity
  have hu : 40000 ≤ u := (L69_scales hn h).1
  have hu₀ : 0 < u := by linarith
  have hμ : nu n b ≤ u^151000 := (L69_scales hn h).2.2.2.1
  have he : powN n (56/100) = u^56000 := by
    unfold u powN
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hh : num (allG n) E * u^56000 ≤ ∑ G ∈ allG n, ∑ U ∈ V, f G U := by
    rw [L7,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro G _
    split
    · rename_i hE
      rw [one_mul,← he]
      refine le_trans hE.2.le ?_
      have hs : exceptional b (family b G) ⊆ V :=
        Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
      calc
        _ = ∑ U ∈ exceptional b (family b G), f G U := by
          apply Finset.sum_congr rfl
          intro U hu
          simp only [f,if_pos (show Q (family b G) ∧ U ∈ exceptional b (family b G) from
            ⟨hE.1,hu⟩)]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by
          intro U _ _
          unfold f
          split
          · unfold fair pwr; positivity
          exact le_rfl)
    rw [zero_mul]
    apply Finset.sum_nonneg
    intro U _
    unfold f
    split
    · unfold fair pwr; positivity
    exact le_rfl
  have hg : (∑ G ∈ allG n, ∑ U ∈ V, f G U) ≤ N * u^55998 := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _U ∈ V, N * (1/pwr (b.choose 2)) * (1/u^97000) :=
        Finset.sum_le_sum (fun U hu => L69_cond hn h U (Finset.mem_powersetCard.mp hu).2)
      _ = N * (nu n b * (1/u^97000)) := by
        rw [Finset.sum_const,nsmul_eq_mul,← L69_nu]
        simp only [V,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),← pow_add]
        exact le_trans hμ (pow_le_pow_right₀ (by linarith : 1 ≤ u) (by decide))
  have hfinal := le_trans hh hg
  change num (allG n) E / (Fintype.card (Graph n) : ℝ) ≤ 1/u^2
  have heN : (Fintype.card (Graph n) : ℝ) = N := by simp [N,allG]
  rw [heN,div_le_div_iff₀ hN (by positivity),one_mul]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < u^55998)
  rw [mul_assoc,← pow_add]
  exact hfinal
theorem L70_marginal (p : Block n → ℝ) (D : Fam n) (Q : Fam n → Prop)
    (h : ∀ R, Q R ↔ Q (R ∩ D)) :
    probBits p Q = ∑ S ∈ D.powerset with Q S,
      allOn p S * ∏ e ∈ D \ S, (1-p e) := by
  let B := (Finset.univ : Fam n) \ D
  have hx : probBits p Q =
      ∑ S ∈ D.powerset, (allOn p S * ∏ e ∈ D \ S, (1-p e)) *
        ∑ T ∈ B.powerset with Q (S ∪ T), allOn p T * ∏ e ∈ B \ T, (1-p e) := by
    unfold B
    convert L40a_split p D Q using 1 <;> congr!
  rw [hx, Finset.sum_filter Q]
  have hall : (∑ T ∈ B.powerset, allOn p T * ∏ e ∈ B \ T, (1-p e)) = 1 := by
    unfold allOn
    rw [← Finset.prod_add]
    exact Finset.prod_eq_one fun e _ => by ring
  apply Finset.sum_congr rfl
  intro S hS
  have hs := Finset.mem_powerset.mp hS
  have ht (T : Fam n) (hT : T ⊆ B) : Q (S ∪ T) ↔ Q S := by
    have he : (S ∪ T) ∩ D = S := by
      ext e
      simp only [Finset.mem_inter,Finset.mem_union]
      have h₁ : e ∈ S → e ∈ D := fun h => hs h
      have h₂ : e ∈ T → e ∉ D := fun h => (Finset.mem_sdiff.mp (hT h)).2
      tauto
    rw [h (S ∪ T),he]
  by_cases hq : Q S
  · have he : (B.powerset.filter fun T => Q (S ∪ T)) = B.powerset :=
      Finset.filter_eq_self.mpr fun T hT => (ht T (Finset.mem_powerset.mp hT)).mpr hq
    rw [he,hall,mul_one,if_pos hq]
  · have he : (B.powerset.filter fun T => Q (S ∪ T)) = ∅ := by
      ext T
      simp only [Finset.mem_filter,Finset.mem_powerset,Finset.notMem_empty]
      exact iff_of_false (fun w => hq ((ht T w.1).mp w.2)) (by simp)
    simp [he,hq]
theorem L70_free (H : Fam n) (U : Block n) :
    free H U ⊆ free H Finset.univ := by
  intro e he
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp h).2⟩,h'⟩
theorem L70_tests (b : ℕ) (H : Fam n) (W S : Fam n) :
    (∀ U ∈ tests b H, ¬ free H U ⊆ S ∪ W) ↔
    (∀ U ∈ tests b H, ¬ free H U ⊆ (S ∩ free H Finset.univ) ∪ W) := by
  constructor
  · intro h U hu he
    exact h U hu fun _ hx => (Finset.union_subset_union Finset.inter_subset_left
      (fun _ h => h)) (he hx)
  · intro h U hu he
    apply h U hu
    intro e hx
    rcases Finset.mem_union.mp (he hx) with hs | hw
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hs,L70_free H U hx⟩))
    · exact Finset.mem_union.mpr (Or.inr hw)
theorem L70_fiber (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty) (G : Graph n) :
    family b G = H ↔ proper G H ∧
      ∀ U ∈ tests b H, ¬ free H U ⊆ absent G Finset.univ := by
  constructor
  · intro h
    have ha := (L40a_family b H G).mp h
    have hp : proper G H := fun U hu => (L40a_indep G U).mpr ((ha U).mpr hu).2
    refine ⟨hp,?_⟩
    intro U hu hx
    obtain ⟨hb,hne⟩ := Finset.mem_sdiff.mp hu
    apply hne
    apply (ha U).mp
    refine ⟨(Finset.mem_powersetCard.mp hb).2,?_⟩
    intro e he
    by_cases hf : e ∈ inside H
    · exact (L40a_proper G H).mp hp hf
    exact hx (Finset.mem_sdiff.mpr ⟨he,hf⟩)
  · rintro ⟨hp,ht⟩
    obtain ⟨G₀,h₀⟩ := he
    have h₁ : family b G₀ = H := by simpa [fibers,fiber] using h₀
    apply (L40a_family b H G).mpr
    intro U
    constructor
    · rintro ⟨hc,hx⟩
      by_contra h
      exact ht U (Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,hc⟩,h⟩) fun _ he => hx (Finset.mem_sdiff.mp he).1
    · intro hu
      exact ⟨(((L40a_family b H G₀).mp h₁ U).mpr hu).1,(L40a_indep G U).mp (hp U hu)⟩
theorem L70_fair (D : Fam n) (Q : Fam n → Prop) (h : ∀ R, Q R ↔ Q (R ∩ D)) :
    probBits (fun _ : Block n => 1/2) Q * pwr D.card = num D.powerset Q := by
  rw [L70_marginal _ D Q h,Finset.sum_mul]
  unfold num
  calc
    _ = ∑ _S ∈ D.powerset with Q _S, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro S hs
      have hx := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      simp only [allOn,Finset.prod_const, show (1:ℝ)-1/2 = 1/2 by norm_num]
      rw [mul_comm (((1:ℝ)/2)^S.card),← pow_add, Finset.card_sdiff_add_card_eq_card hx,
        pwr, ← mul_pow]
      norm_num
    _ = _ := by simp
theorem L70_joint (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty)
    (Z : Fam n → Prop) (hz : ∀ S, Z S ↔ Z (S ∩ free H Finset.univ)) :
    let D := free H Finset.univ
    let Q := fun S : Fam n => ∀ U ∈ tests b H, ¬ free H U ⊆ S
    num (fibers b H) (fun G => Z (absent G Finset.univ)) =
      probBits (fun _ : Block n => 1/2) (fun S => Z S ∧ Q S) * pwr D.card := by
  intro D Q
  have hq (R : Fam n) : Q R ↔ Q (R ∩ D) := by
    simpa only [Finset.union_empty] using L70_tests b H ∅ R
  rw [L70_fair D _ (fun S => and_congr (hz S) (hq S))]
  let f := fun V : Fam n => if Z V ∧ Q V then (1:ℝ) else 0
  have hx : num (fibers b H) (fun G => Z (absent G Finset.univ)) =
      ∑ G ∈ allG n with proper G H, f (absent G Finset.univ) := by
    rw [L7]
    unfold fibers fiber allG
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro G _
    unfold f Q
    simp only [L70_fiber b H he G]
    split_ifs <;> first | rfl | tauto
  rw [hx, L40a_enum, L7]
  apply Finset.sum_congr rfl
  intro S hS
  have hs : S ⊆ D := Finset.mem_powerset.mp hS
  have hu : (S ∪ inside H) ∩ D = S := by
    ext e
    have h₁ : e ∈ S → e ∈ D := fun he => hs he
    have h₂ : e ∈ D → e ∉ inside H := fun he => (Finset.mem_sdiff.mp he).2
    simp only [Finset.mem_inter,Finset.mem_union]
    tauto
  unfold f
  have hiff : (Z (S ∪ inside H) ∧ Q (S ∪ inside H)) ↔ (Z S ∧ Q S) := by
    have hz' : Z (S ∪ inside H) ↔ Z ((S ∪ inside H) ∩ D) := hz _
    rw [hz',hq (S ∪ inside H),hu]
  split_ifs <;> first | rfl | tauto
theorem L70_cond (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty)
    (Z : Fam n → Prop) (hz : ∀ S, Z S ↔ Z (S ∩ free H Finset.univ)) :
    let Q := fun S : Fam n => ∀ U ∈ tests b H, ¬ free H U ⊆ S
    let p := fun _ : Block n => (1:ℝ)/2
    mass (fibers b H) (fun G => Z (absent G Finset.univ)) =
      probBits p (fun S => Z S ∧ Q S) / probBits p Q := by
  intro Q p
  let D := free H Finset.univ
  have hc : ((fibers b H).card : ℝ) = probBits p Q * pwr D.card := by
    have h := L70_joint b H he (fun _ => True) (fun _ => Iff.rfl)
    simpa [num,p,Q,D] using h
  unfold mass
  rw [L70_joint b H he Z hz,hc]
  exact mul_div_mul_right _ _ (by unfold pwr; positivity)
theorem L70_mvt {α : Type} (s : Finset α) (hs : s.Nonempty)
    (X : α → ℝ) (a b δ : ℝ)
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      |(∑ x ∈ s, Real.exp (t * X x) * X x) / (∑ x ∈ s, Real.exp (t * X x))
        - (a + 2*t*b)| ≤ δ) :
    |Real.log (av s (fun x => Real.exp (X x))) - (a+b)| ≤ δ := by
  let Z := fun t : ℝ => ∑ x ∈ s, Real.exp (t * X x)
  let V := fun t : ℝ => ∑ x ∈ s, Real.exp (t * X x) * X x
  let f := fun t : ℝ => Real.log (Z t) - (t*a + t^2*b)
  let g := fun t : ℝ => V t / Z t - (a + 2*t*b)
  have hz (t) : 0 < Z t := Finset.sum_pos (fun _ _ => Real.exp_pos _) hs
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have he : HasDerivAt Z (V t) t := by
      refine HasDerivAt.fun_sum (A := fun x u => Real.exp (u*X x))
        (A' := fun x => Real.exp (t*X x) * X x) ?_
      intro x _
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (X x)).exp
    have hi := hasDerivAt_id' t
    refine ((he.log (hz t).ne').sub
      ((hi.mul_const a).add ((hi.pow 2).mul_const b))).congr_deriv ?_
    simp [g]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope f g (by norm_num : (0:ℝ) < 1)
    hc.continuousOn (fun t _ => hd t)
  have hh : |g t| ≤ δ := h t ht
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hz₁ : Z 1 = ∑ x ∈ s, Real.exp (X x) := by simp [Z]
  have hz₀ : Z 0 = s.card := by simp [Z]
  have hu : g t = Real.log (av s (fun x => Real.exp (X x))) - (a+b) := by
    change g t = Real.log ((∑ x ∈ s, Real.exp (X x)) / s.card) - (a+b)
    rw [← hz₁,Real.log_div (hz 1).ne' hs'.ne',heq]
    unfold f
    rw [hz₀]
    ring
  rwa [hu] at hh
theorem L70_integrate (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty)
    (h : Block n → ℝ) (hh : ∀ e ∈ free H Finset.univ, |h e| ≤ (L n)^6/n)
    (hm : ∀ t ∈ Set.Ioo (0:ℝ) 1,
      let D := free H Finset.univ
      let W := fun G : Graph n => Real.exp (t * ∑ e ∈ D, if indep G e then h e else 0)
      let Z := ∑ G ∈ fibers b H, W G
      let m := fun e => (∑ G ∈ fibers b H with indep G e, W G) / Z
      (L n)^6/n * (∑ e ∈ D, |m e - ((1+bias b H e)/2 + t*h e/4)|) ≤ eps n/100) :
    let D := free H Finset.univ
    |Real.log (av (fibers b H) (fun G =>
        Real.exp (∑ e ∈ D, if indep G e then h e else 0))) -
      (∑ e ∈ D, (h e*(1+bias b H e)/2 + (h e)^2/8))| ≤ eps n/100 := by
  intro D
  let X := fun G : Graph n => ∑ e ∈ D, if indep G e then h e else 0
  rw [Finset.sum_add_distrib]
  apply L70_mvt (fibers b H) he X
  intro t ht
  let s := fibers b H
  let W := fun G => Real.exp (t * X G)
  let Z := ∑ G ∈ s, W G
  let m := fun e => (∑ G ∈ s with indep G e, W G) / Z
  have hsum : (∑ G ∈ s, W G * X G) / Z = ∑ e ∈ D, h e * m e := by
    unfold X
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    unfold m
    rw [Finset.sum_filter, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro G _
    split <;> ring
  let v := fun e => m e - ((1+bias b H e)/2 + t*h e/4)
  have hv : (∑ G ∈ s, W G * X G) / Z -
      ((∑ e ∈ D, h e*(1+bias b H e)/2) + 2*t*(∑ e ∈ D, (h e)^2/8)) =
      ∑ e ∈ D, h e*v e := by
    rw [hsum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold v
    ring
  rw [hv]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ (hm t ht))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he'
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hh e he') (abs_nonneg _)
theorem L70_list (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty) :
    ∃ E : Fin (tests b H).card → Fam n,
      (∀ i, (E i).Nonempty) ∧
      (∀ R, avoids E R ↔ ∀ U ∈ tests b H, ¬ free H U ⊆ R) ∧
      ∀ f : Fam n → ℝ, (∑ i, f (E i)) = ∑ U ∈ tests b H, f (free H U) := by
  let T := tests b H
  let e := T.equivFin
  let E := fun i => free H (e.symm i).val
  refine ⟨E,?_,?_,?_⟩
  · obtain ⟨G,hG⟩ := he
    have hg : family b G = H := by simpa [fibers,fiber] using hG
    have ht := ((L70_fiber b H ⟨G,hG⟩ G).mp hg).2
    intro i
    by_contra h
    apply ht _ (e.symm i).property
    have hx := Finset.not_nonempty_iff_eq_empty.mp h
    change E i ⊆ _
    rw [hx]
    exact Finset.empty_subset _
  · intro R
    constructor
    · intro h U hu
      have hx := h (e ⟨U,hu⟩)
      simpa only [E,Equiv.symm_apply_apply] using hx
    · intro h i
      exact h _ (e.symm i).property
  · intro f
    symm
    exact Finset.sum_bij' (fun U h => e ⟨U,h⟩) (fun i _ => (e.symm i).val)
      (fun _ _ => Finset.mem_univ _) (fun i _ => (e.symm i).property)
      (by simp) (by simp) (by simp [E])
theorem L70_selected (loss : BitLoss) (b : ℕ) (H : Fam n)
    (he : (fibers b H).Nonempty) (e : Block n) (he' : e ∈ free H Finset.univ)
    {m : ℕ} (E : Fin m → Fam n) (hE : ∀ i, (E i).Nonempty)
    (hlist : ∀ R, avoids E R ↔ ∀ U ∈ tests b H, ¬ free H U ⊆ R)
    (D : Finset (Fin m)) (hd : ∀ i ∈ D, e ∈ E i) :
    let q := fun i => fair (E i \ {e})
    let r := ∑ i ∈ D, q i
    let s := ∑ i ∈ (Finset.univ.filter fun i => e ∈ E i) \ D, q i
    let l := ∑ i ∈ D, q i *
      (∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (E i), fair (E j \ E i))
    |bias b H e + (∑ i ∈ D, fair (E i))| ≤ 10*(s+r^2+l) := by
  intro q r s l
  let p := fun _ : Block n => (1:ℝ)/2
  have hp : ∀ a, 0 ≤ p a ∧ p a < 1 := by intro a; norm_num [p]
  let U : Fam n := {e}
  have hd' (i) (hi : i ∈ D) : ¬ Disjoint (E i) U :=
    Finset.not_disjoint_iff.mpr ⟨e,hd i hi,Finset.mem_singleton.mpr rfl⟩
  let N := Finset.univ.filter fun i => ¬ Disjoint (E i) U
  let a := fun i => allOn p (E i \ U)
  let c := ∑ i ∈ D, (allOn p (U ∪ E i) - allOn p U * allOn p (E i))
  let k := ∑ i ∈ D, a i *
    (∑ j ∈ Finset.univ with j ≠ i ∧ ¬ Disjoint (E j) (U ∪ E i),
      allOn p (E j \ (U ∪ E i)))
  let x := probBits p (fun R => U ⊆ R ∧ avoids E R) / probBits p (avoids E)
  have ht : |allOn p U - x - c| ≤ 10*allOn p U*
      ((∑ i ∈ N \ D, a i) + (∑ i ∈ D, a i)^2 + k) := by
    unfold x c k a N
    convert (loss (Block n) p hp m E hE U D hd').2.2 using 1 <;> congr!
  have hpf (S : Fam n) : allOn p S = fair S := by
    simp [allOn,p,fair,pwr,div_pow]
  have hu : allOn p U = 1/2 := by simp [U,allOn,p]
  have ha : a = q := by funext i; exact hpf _
  have hn : N = Finset.univ.filter fun i => e ∈ E i := by
    ext i
    simp [N,U,Finset.disjoint_singleton_right]
  have hU (i) (hi : i ∈ D) : U ∪ E i = E i :=
    Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr (hd i hi))
  have hk : k = l := by
    unfold k l
    apply Finset.sum_congr rfl
    intro i hi
    rw [hU i hi,ha]
    simp only [hpf]
  have hc : c = (1/2) * ∑ i ∈ D, fair (E i) := by
    unfold c
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hU i hi,hu,hpf]
    ring
  have hx : bias b H e = 2*x-1 := by
    have hj : (fun G : Graph n => indep G e) =
        (fun G => U ⊆ absent G Finset.univ) := by
      funext G
      simp [U,absent,(Finset.mem_sdiff.mp he').1]
    have hq : avoids E = fun R => ∀ V ∈ tests b H, ¬ free H V ⊆ R :=
      funext fun R => propext (hlist R)
    unfold x
    rw [bias,hj,L70_cond b H he (fun S => U ⊆ S) (by simp [U,he']),hq]
  rw [hk,hn,ha,hu,hc,abs_le] at ht
  rw [hx,abs_le]
  unfold s r
  constructor <;> linarith only [ht.1,ht.2]
theorem L70_through (hn : cutoff ≤ n) (h : Dense n b y)
    (e : Block n) (he : e.card = 2) :
    let V := (Finset.univ : Block n).powersetCard b
    (∑ U ∈ V with e ∈ pairs U, 1/pwr (b.choose 2)) = theta n b := by
  intro V
  let D := V.filter fun U => e ∈ pairs U
  have hb := (L45_range hn h.1).1
  have hn₂ : 2 ≤ n := by
    have hx := Finset.card_le_univ e
    rw [Fintype.card_fin,he] at hx
    exact hx
  have hx : D.card = (n-2).choose (b-2) := by
    have ht : (Finset.univ \ e).card = n-2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),he,Finset.card_univ,Fintype.card_fin]
    rw [← ht,← Finset.card_powersetCard]
    refine Finset.card_bij' (fun U _ => U \ e) (fun T _ => T ∪ e) ?_ ?_ ?_ ?_
    · intro U hu
      obtain ⟨hu,he'⟩ := Finset.mem_filter.mp hu
      have hU := (Finset.mem_powersetCard.mp hu).2
      have heU := (Finset.mem_powersetCard.mp he').1
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
        (fun _ x => x),by rw [Finset.card_sdiff_of_subset heU,hU,he]⟩
    · intro T ht
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp ht
      have hd : Disjoint T e := Finset.disjoint_left.mpr fun _ hx =>
        (Finset.mem_sdiff.mp (hs hx)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
        rw [Finset.card_union_of_disjoint hd,hc,he]; omega⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right,he⟩⟩
    · intro U hu
      exact Finset.sdiff_union_of_subset
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).2).1
    · intro T ht
      have hs := (Finset.mem_powersetCard.mp ht).1
      ext x
      have hh : x ∈ T → x ∉ e := fun h => (Finset.mem_sdiff.mp (hs h)).2
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
  have hd : 0 < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn₂)
  have hm : (n.choose b:ℝ)*b.choose 2 = (n.choose 2:ℝ)*(n-2).choose (b-2) := by
    exact_mod_cast Nat.choose_mul (n := n) (show 2 ≤ b by omega)
  rw [Finset.sum_const,nsmul_eq_mul,hx,theta,← L69_nu,d,d,eq_div_iff hd.ne']
  calc
    _ = ((n.choose 2:ℝ)*(n-2).choose (b-2)) * (1/pwr (b.choose 2)) := by ring
    _ = _ := by rw [← hm]; ring
theorem L70_scales (hn : cutoff ≤ n) (h : Dense n b y) :
    let u := powN n (1/100000)
    d b ≤ u^2 ∧ 0 ≤ theta n b ∧ theta n b ≤ 1/u^48900 := by
  intro u
  obtain ⟨hu,hb,hn',hμ,_⟩ := L69_scales hn h
  change 40000 ≤ u at hu
  change (b:ℝ) ≤ u at hb
  change (n:ℝ) = u^100000 at hn'
  change nu n b ≤ u^151000 at hμ
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hn₁ : 4 ≤ (n:ℝ) := by
    rw [hn']
    exact le_trans (by linarith : 4 ≤ u)
      (le_trans (pow_one u).symm.le (pow_le_pow_right₀ hu₁ (by decide)))
  have hb' : d b ≤ u^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
    unfold d
    exact_mod_cast Nat.choose_le_pow b 2
  have hd : (n:ℝ)^2 ≤ 4*d n := by
    have ht : (n.choose 2:ℝ)*2 + n = (n:ℝ)*n := by exact_mod_cast L69_choose n
    unfold d
    nlinarith only [ht,hn₁]
  have hd₀ : 0 < d n := by nlinarith only [hd,hn₁]
  have hd' : u^199999 ≤ d n := by
    have hz : 4*u^199999 ≤ 4*d n := by
      refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ u) (by positivity)) ?_
      rw [← pow_succ']
      rw [hn',← pow_mul] at hd
      exact hd
    linarith only [hz]
  refine ⟨hb',by unfold theta nu d; positivity,?_⟩
  rw [theta,div_le_div_iff₀ hd₀ (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hμ hb' (by unfold d; positivity) (by positivity)) (by positivity)) ?_
  rw [← pow_add,← pow_add]
  exact le_trans (pow_le_pow_right₀ hu₁ (by decide)) hd'
theorem L70_unit (F : Fam n) (e : Block n) (he : e ∈ F) :
    fair (F \ {e}) = 2*fair F := by
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr he)
  rw [Finset.card_singleton] at hc
  unfold fair pwr
  rw [← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),
    one_mul,mul_comm,← pow_succ,hc]
theorem L70_card (H : Fam n) (U : Block n) (hu : U ∈ tests b H) :
    U.card = b ∧ (free H U).card ≤ b.choose 2 := by
  have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hu).1).2
  have hs : free H U ⊆ pairs U := Finset.sdiff_subset
  exact ⟨hc,le_trans (Finset.card_le_card hs) (by rw [pairs,Finset.card_powersetCard,hc])⟩
theorem L70_cost (H : Fam n) (U : Block n) (hu : U ∈ ordinary b H) :
    U ∈ tests b H ∧ (pairs U ∩ inside H).card ≤ 1 ∧
      fair (free H U) ≤ 2 * (1/pwr (b.choose 2)) := by
  obtain ⟨ht,he⟩ := Finset.mem_sdiff.mp hu
  have hh : (pairs U ∩ inside H).card ≤ 1 := by
    by_contra! h
    exact he (Finset.mem_filter.mpr ⟨ht,h⟩)
  have hs := Finset.card_sdiff_add_card_inter (pairs U) (inside H)
  have hcard : (pairs U).card = b.choose 2 := by
    rw [pairs,Finset.card_powersetCard,(L70_card H U ht).1]
  rw [hcard] at hs
  refine ⟨ht,hh,?_⟩
  unfold fair free pwr
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
theorem L70_sym (F E : Fam n) :
    fair F * fair (E \ F) = fair E * fair (F \ E) := by
  have h₁ := Finset.card_sdiff_add_card_inter E F
  have h₂ := Finset.card_sdiff_add_card_inter F E
  rw [Finset.inter_comm] at h₁
  have he : F.card + (E \ F).card = E.card + (F \ E).card := by omega
  unfold fair pwr
  rw [div_mul_div_comm,div_mul_div_comm,← pow_add,← pow_add,he]
theorem L70_near (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (V : Block n) (hv : V ∈ tests b H) :
    let u := powN n (1/100000)
    (∑ U ∈ ordinary b H with U ≠ V ∧ ¬ Disjoint (free H U) (free H V),
      fair (free H U \ free H V)) ≤ 2*(u/u^48900) := by
  intro u
  let X := (ordinary b H).filter fun U => U ≠ V ∧ ¬ Disjoint (free H U) (free H V)
  have hc := (L70_card H V hv).1
  have ht : (∑ U ∈ X, pwr ((V ∩ U).card.choose 2)/pwr (b.choose 2)) ≤ u/u^48900 := by
    refine L69_slices hn h V hc 2 48900 (by decide) (by decide) (by decide) X ?_
    intro U hu
    obtain ⟨hu,hne,hd⟩ := Finset.mem_filter.mp hu
    have hc' := (L70_card H U (L70_cost H U hu).1).1
    refine ⟨hc',?_,?_,Or.inl (by decide)⟩
    · obtain ⟨e,heU,heV⟩ := Finset.not_disjoint_iff.mp hd
      have h₁ := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp heV).1
      have h₂ := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp heU).1
      rw [← h₁.2]
      exact Finset.card_le_card (fun x hx => Finset.mem_inter.mpr ⟨h₁.1 hx,h₂.1 hx⟩)
    by_contra! hi
    have he : V ∩ U = V :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc]; exact hi)
    have he' : V ∩ U = U :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc']; exact hi)
    exact hne (he'.symm.trans he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hu
  have hz := (L70_cost H U (Finset.mem_filter.mp hu).1).2.2
  have hsub : (free H U ∩ free H V).card ≤ (V ∩ U).card.choose 2 := by
    rw [← L69_pairs,Finset.inter_comm (pairs V)]
    exact Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)
  have he := Finset.card_sdiff_add_card_inter (free H U) (free H V)
  calc
    _ ≤ pwr ((V ∩ U).card.choose 2) * fair (free H U) := by
      unfold fair pwr
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        ← pow_add]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
    _ ≤ _ := by
      refine le_trans (mul_le_mul_of_nonneg_left hz (by unfold pwr; positivity)) ?_
      exact le_of_eq (by ring)
theorem L70_index (T A : Fam n) (ha : A ⊆ T) (f : Block n → ℝ) :
    let t := T.equivFin
    let R := fun i => (t.symm i).val
    (∑ i : Fin T.card with R i ∈ A, f (R i)) = ∑ U ∈ A, f U := by
  intro t R
  symm
  refine Finset.sum_bij' (fun U h => t ⟨U,ha h⟩) (fun i _ => R i) ?_ ?_ ?_ ?_ ?_
  · intro U hu
    simp [R,hu]
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · simp [R]
  · intro i hi
    simp [R]
  simp [R]
set_option maxHeartbeats 1300000 in
theorem L70_point (loss : BitLoss) (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty)
    (e : Block n) (he' : e ∈ free H Finset.univ) :
    let F := free H
    let N := fun U => ∑ W ∈ tests b H with W ≠ U ∧ ¬ Disjoint (F W) (F U), fair (F W \ F U)
    |bias b H e + localTheta b H e| ≤ 10 * (
      2 * (∑ U ∈ exceptional b H with e ∈ F U, fair (F U)) +
      (2*localTheta b H e)^2 +
      2 * (∑ U ∈ ordinary b H with e ∈ F U, fair (F U)*N U)) := by
  intro F N
  let T := tests b H
  let t := T.equivFin
  let R := fun i => (t.symm i).val
  let E := fun i => F (R i)
  have hE : ∀ i, (E i).Nonempty := by
    obtain ⟨G,hG⟩ := he
    have hg : family b G = H := by simpa [fibers,fiber] using hG
    have ht := ((L70_fiber b H ⟨G,hG⟩ G).mp hg).2
    intro i
    by_contra h
    apply ht _ (t.symm i).property
    have hx := Finset.not_nonempty_iff_eq_empty.mp h
    change E i ⊆ _
    rw [hx]
    exact Finset.empty_subset _
  have hlist : ∀ S, avoids E S ↔ ∀ U ∈ tests b H, ¬ free H U ⊆ S := by
    intro S
    constructor
    · intro h U hu
      have hx := h (t ⟨U,hu⟩)
      simpa only [E,R,F,Equiv.symm_apply_apply] using hx
    exact fun h i => h _ (t.symm i).property
  let A := (ordinary b H).filter (fun U => e ∈ F U)
  let B := (exceptional b H).filter (fun U => e ∈ F U)
  have ha : A ⊆ T := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
  have hb : B ⊆ T := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let D := Finset.univ.filter fun i => R i ∈ A
  have hd (i) (hi : i ∈ D) : e ∈ E i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
  have hl (i) : (∑ j with j ≠ i ∧ ¬ Disjoint (E j) (E i), fair (E j \ E i)) = N (R i) := by
    let X := T.filter fun W => W ≠ R i ∧ ¬ Disjoint (F W) (F (R i))
    have heq : (Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (E j) (E i)) =
        Finset.univ.filter fun j => R j ∈ X := by
      ext j
      have hm : R j ∈ T := (t.symm j).property
      have hj : R j = R i ↔ j = i := by
        constructor
        · intro h
          have he : t.symm j = t.symm i := Subtype.ext h
          exact t.symm.injective he
        exact fun h => h ▸ rfl
      have hj' : R j ≠ R i ↔ j ≠ i :=
        ⟨fun h he => h (hj.mpr he),fun h he => h (hj.mp he)⟩
      simp only [X,Finset.mem_filter,hm,true_and,hj',E]
    rw [heq]
    exact L70_index T X (Finset.filter_subset _ _) (fun U => fair (F U \ E i))
  have hs : (Finset.univ.filter fun i => e ∈ E i) \ D =
      Finset.univ.filter fun i => R i ∈ B := by
    ext i
    have hm : R i ∈ tests b H := (t.symm i).property
    simp only [D,E,A,B,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,
      ordinary,hm]
    tauto
  have hq (C : Fam n) (hc : C ⊆ T) (hx : ∀ U ∈ C, e ∈ F U) (f : Block n → ℝ) :
      (∑ i with R i ∈ C, fair (E i \ {e}) * f (R i)) =
        2*(∑ U ∈ C, fair (F U)*f U) := by
    rw [show (∑ i with R i ∈ C, fair (E i \ {e}) * f (R i)) =
        ∑ U ∈ C, fair (F U \ {e}) * f U from
      L70_index T C hc (fun U => fair (F U \ {e}) * f U),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U hu
    rw [L70_unit _ _ (hx U hu),mul_assoc]
  have h₁ : (∑ i ∈ D, fair (E i)) = localTheta b H e :=
    L70_index T A ha (fun U => fair (F U))
  have h₂ := hq A ha (fun U hu => (Finset.mem_filter.mp hu).2) (fun _ => 1)
  have h₃ := hq B hb (fun U hu => (Finset.mem_filter.mp hu).2) (fun _ => 1)
  simp only [mul_one] at h₂ h₃
  have h₄ := hq A ha (fun U hu => (Finset.mem_filter.mp hu).2) N
  have result := L70_selected loss b H he e he' E hE hlist D hd
  dsimp only at result
  simp_rw [h₁,hl,hs] at result
  unfold D at result
  rw [h₂,h₃,h₄] at result
  exact result
theorem L70_incidence (S D : Fam n) (F : Block n → Fam n) (f : Block n → ℝ)
    (hc : ∀ U ∈ S, (F U).card ≤ b.choose 2) (hf : ∀ U ∈ S, 0 ≤ f U) :
    (∑ e ∈ D, ∑ U ∈ S with e ∈ F U, f U) ≤ d b * ∑ U ∈ S, f U := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hu
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (hf U hu)
  exact le_trans (Finset.card_le_card (show D.filter (fun e => e ∈ F U) ⊆ F U from
    fun e he => (Finset.mem_filter.mp he).2)) (hc U hu)
theorem L70_ordinary (H : Fam n) (b : ℕ) :
    (∑ U ∈ ordinary b H, fair (free H U)) ≤ 2*nu n b := by
  let V := (Finset.univ : Block n).powersetCard b
  have hs : ordinary b H ⊆ V := Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset
  calc
    _ ≤ ∑ _U ∈ ordinary b H, 2*(1/pwr (b.choose 2)) :=
      Finset.sum_le_sum (fun U hu => (L70_cost H U hu).2.2)
    _ ≤ ∑ _U ∈ V, 2*(1/pwr (b.choose 2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; unfold pwr; positivity)
    _ = _ := by
      simp only [V,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Finset.card_univ,
        Fintype.card_fin]
      rw [← L69_nu]
      ring
theorem L70_reverse (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n) :
    let u := powN n (1/100000)
    let F := free H
    let N := fun U => ∑ W ∈ tests b H with W ≠ U ∧ ¬ Disjoint (F W) (F U), fair (F W \ F U)
    (∑ U ∈ ordinary b H, fair (F U)*N U) ≤
      (∑ W ∈ tests b H, fair (F W)) * (2*(u/u^48900)) := by
  intro u F N
  unfold N
  simp_rw [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro W hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (L70_near hn h H W hw)
    (by unfold fair pwr; positivity))
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro U _
  have hiff : (W ≠ U ∧ ¬ Disjoint (F W) (F U)) ↔
      (U ≠ W ∧ ¬ Disjoint (free H U) (free H W)) := by
    unfold F
    simp only [Finset.disjoint_iff_inter_eq_empty,Finset.inter_comm (free H W)]
    constructor <;> exact fun ⟨hne,hd⟩ => ⟨fun h => hne h.symm,hd⟩
  by_cases hh : W ≠ U ∧ ¬ Disjoint (F W) (F U)
  · rw [if_pos hh,if_pos (hiff.mp hh),L70_sym]
  rw [if_neg hh,if_neg (fun h => hh (hiff.mpr h))]
theorem L70_local (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n) (e : Block n)
    (he : e ∈ free H Finset.univ) : 0 ≤ localTheta b H e ∧ localTheta b H e ≤ 2*theta n b := by
  let V := (Finset.univ : Block n).powersetCard b
  let S := (ordinary b H).filter fun U => e ∈ free H U
  let T := V.filter fun U => e ∈ pairs U
  have hs : S ⊆ T := by
    intro U hu
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (L70_cost H U hu).1).1,
      (Finset.mem_sdiff.mp he).1⟩
  have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  constructor
  · exact Finset.sum_nonneg (by intros; unfold fair pwr; positivity)
  rw [← L70_through hn h e hc,Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun U _ _ => by unfold pwr; positivity))
  exact Finset.sum_le_sum (fun U hu => (L70_cost H U (Finset.mem_filter.mp hu).1).2.2)
set_option maxHeartbeats 1000000 in
theorem L70_diff (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (e : Block n) (he : e ∈ free H Finset.univ) :
    let V := (Finset.univ : Block n).powersetCard b
    let p := 1/pwr (b.choose 2)
    |theta n b - localTheta b H e| ≤
      ∑ U ∈ V with e ∈ pairs U, (if ¬ Disjoint (pairs U) (inside H) then p else 0) := by
  intro V p
  let W := V.filter fun U => e ∈ pairs U
  let S := (ordinary b H).filter fun U => e ∈ free H U
  let w := fun U => if U ∈ S then fair (free H U) else 0
  have hw : S ⊆ W := by
    intro U hu
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (L70_cost H U hu).1).1,
      (Finset.mem_sdiff.mp he).1⟩
  have hlocal : localTheta b H e = ∑ U ∈ W, w U := by
    unfold w
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hw]
    rfl
  have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  have hp : 0 ≤ p := by unfold p pwr; positivity
  rw [← L70_through hn h e hc,hlocal,← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro U hu
  obtain ⟨hU,heU⟩ := Finset.mem_filter.mp hu
  have hv := (Finset.mem_powersetCard.mp hU).2
  have hs : e ∈ free H U := Finset.mem_sdiff.mpr ⟨heU,(Finset.mem_sdiff.mp he).2⟩
  by_cases hd : Disjoint (pairs U) (inside H)
  · have hno : U ∉ H := fun hU => (Finset.mem_sdiff.mp he).2
      (Finset.mem_biUnion.mpr ⟨U,hU,heU⟩)
    have hx : (pairs U ∩ inside H).card = 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hd,Finset.card_empty]
    have ht : U ∈ tests b H := Finset.mem_sdiff.mpr ⟨hU,hno⟩
    have hu : U ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ht,?_⟩,hs⟩
      intro hh
      have hh : 2 ≤ (pairs U ∩ inside H).card := (Finset.mem_filter.mp hh).2
      omega
    have hf : (free H U).card = b.choose 2 := by
      have hs := Finset.card_sdiff_add_card_inter (pairs U) (inside H)
      rw [hx,Nat.add_zero] at hs
      exact hs.trans (by rw [pairs,Finset.card_powersetCard,hv])
    simp [w,hu,hd,fair,hf]
  rw [if_pos hd]
  by_cases hu : U ∈ S
  · have hh : fair (free H U) ≤ 2*p := (L70_cost H U (Finset.mem_filter.mp hu).1).2.2
    have hf : 0 ≤ fair (free H U) := by unfold fair pwr; positivity
    change |p - w U| ≤ p
    unfold w
    rw [if_pos hu,abs_le]
    constructor <;> linarith only [hh,hf]
  change |p - w U| ≤ p
  unfold w
  rw [if_neg hu,sub_zero,abs_of_nonneg hp]
theorem L70_compare (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (he : (fibers b H).Nonempty) :
    (∑ e ∈ free H Finset.univ, |theta n b - localTheta b H e|) ≤
      d b * ((H.card:ℝ) * d b * theta n b) := by
  let V := (Finset.univ : Block n).powersetCard b
  let p := 1/pwr (b.choose 2)
  let f := fun U => if ¬ Disjoint (pairs U) (inside H) then p else 0
  have hp : 0 ≤ p := by unfold p pwr; positivity
  have hf (U) : 0 ≤ f U := by unfold f; split <;> first | exact hp | exact le_rfl
  have hv (U) (hu : U ∈ V) : (pairs U).card ≤ b.choose 2 := by
    rw [pairs,Finset.card_powersetCard,(Finset.mem_powersetCard.mp hu).2]
  have hc (U) (hu : U ∈ H) : (pairs U).card = b.choose 2 := by
    obtain ⟨G,hG⟩ := he
    have hg : family b G = H := by simpa [fibers,fiber] using hG
    rw [← hg] at hu
    simp only [family,Finset.mem_filter] at hu
    rw [pairs,Finset.card_powersetCard,hu.2.1]
  have hi : ((inside H).card:ℝ) ≤ (H.card:ℝ)*d b := by
    unfold d
    exact_mod_cast Finset.card_biUnion_le_card_mul H pairs (b.choose 2) (fun U hu => (hc U hu).le)
  refine le_trans (Finset.sum_le_sum (fun e he => L70_diff hn h H e he)) ?_
  refine le_trans (L70_incidence V (free H Finset.univ) pairs f hv (fun U _ => hf U))
    (mul_le_mul_of_nonneg_left ?_ (by unfold d; positivity))
  calc
    _ ≤ ∑ U ∈ V, ∑ g ∈ inside H, if g ∈ pairs U then p else 0 := by
      apply Finset.sum_le_sum
      intro U _
      have ha (g : Block n) (_ : g ∈ inside H) : 0 ≤ if g ∈ pairs U then p else 0 := by
        split
        · exact hp
        exact le_rfl
      unfold f
      split
      · rename_i hd
        obtain ⟨g,hg,hg'⟩ := Finset.not_disjoint_iff.mp hd
        refine le_trans ?_ (Finset.single_le_sum ha hg')
        rw [if_pos hg]
      exact Finset.sum_nonneg ha
    _ = ((inside H).card:ℝ)*theta n b := by
      rw [Finset.sum_comm]
      have hm (g) (hg : g ∈ inside H) : (∑ U ∈ V, if g ∈ pairs U then p else 0) = theta n b := by
        obtain ⟨U,_,hg⟩ := Finset.mem_biUnion.mp hg
        rw [← Finset.sum_filter]
        exact L70_through hn h g (Finset.mem_powersetCard.mp hg).2
      have ht := Finset.sum_congr rfl hm
      rw [ht,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (L70_scales hn h).2.1
set_option maxHeartbeats 1600000 in
theorem L70_biasBound (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (he : (fibers b H).Nonempty) (loss : BitLoss) :
    let u := powN n (1/100000)
    let E := (∑ U ∈ exceptional b H, fair (free H U))
    let T := (∑ U ∈ tests b H, fair (free H U))
    (∑ e ∈ free H Finset.univ, |bias b H e + theta n b|) ≤
      10 * (2*(d b*E) + (n:ℝ)^2 * (4*theta n b)^2 + 2*(d b*(T * (2*(u/u^48900))))) +
      d b * ((H.card:ℝ) * d b * theta n b) := by
  intro u E T
  let D := free H Finset.univ
  let F := free H
  let N := fun U => ∑ W ∈ tests b H with W ≠ U ∧ ¬ Disjoint (F W) (F U), fair (F W \ F U)
  let f := fun e => ∑ U ∈ exceptional b H with e ∈ F U, fair (F U)
  let g := fun e => (2*localTheta b H e)^2
  let l := fun e => ∑ U ∈ ordinary b H with e ∈ F U, fair (F U)*N U
  have hf : (∑ e ∈ D, f e) ≤ d b*E := L70_incidence (exceptional b H) D F
    (fun U => fair (F U)) (fun U hu => (L70_card H U (Finset.mem_filter.mp hu).1).2)
      (by intros; unfold fair pwr; positivity)
  have hl : (∑ e ∈ D, l e) ≤ d b*(T * (2*(u/u^48900))) := by
    refine le_trans (L70_incidence (ordinary b H) D F (fun U => fair (F U)*N U)
      (fun U hu => (L70_card H U (Finset.mem_sdiff.mp hu).1).2) ?_)
        (mul_le_mul_of_nonneg_left (L70_reverse hn h H) (by unfold d; positivity))
    intro U _
    exact mul_nonneg (by unfold fair pwr; positivity)
      (Finset.sum_nonneg (by intros; unfold fair pwr; positivity))
  have hg : (∑ e ∈ D, g e) ≤ (n:ℝ)^2 * (4*theta n b)^2 := by
    have hc : (D.card:ℝ) ≤ (n:ℝ)^2 := by
      have hs : D ⊆ pairs Finset.univ := Finset.sdiff_subset
      have hh := Finset.card_le_card hs
      rw [pairs,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at hh
      exact_mod_cast le_trans hh (Nat.choose_le_pow n 2)
    calc
      _ ≤ ∑ _e ∈ D, (4*theta n b)^2 := by
        apply Finset.sum_le_sum
        intro e hx
        obtain ⟨hh,hk⟩ := L70_local hn h H e hx
        exact pow_le_pow_left₀ (by linarith : 0 ≤ 2*localTheta b H e) (by linarith) 2
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  calc
    _ ≤ ∑ e ∈ D, (10*(2*f e + g e + 2*l e) + |theta n b - localTheta b H e|) := by
      apply Finset.sum_le_sum
      intro e hx
      have hid : bias b H e + theta n b = bias b H e + localTheta b H e +
          (theta n b - localTheta b H e) := by ring
      rw [hid]
      exact le_trans (abs_add_le _ _) (add_le_add (L70_point loss b H he e hx) (le_refl _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
        Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hf (by norm_num)) hg)
        (mul_le_mul_of_nonneg_left hl (by norm_num))) (by norm_num)) (L70_compare hn h H he)
set_option maxHeartbeats 1200000 in
theorem L70_budget {u d θ E T M : ℝ}
    (hu : 40000 ≤ u) (hd₀ : 0 ≤ d) (hd : d ≤ u^2)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1/u^48900) (hE : E ≤ u^56000)
    (hT : T ≤ u^151001) (hM : M ≤ u^151010) :
    10 * (2*(d*E) + (u^100000)^2 * (4*θ)^2 + 2*(d*(T * (2*(u/u^48900))))) +
      d * (M * d * θ) ≤ u^105000 := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have ha : d*E ≤ u^103000 := by
    refine le_trans (mul_le_mul_of_nonneg_left hE hd₀) ?_
    refine le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hu₁ (by decide)
  have hb : (u^100000)^2 * (4*θ)^2 ≤ 16*u^103000 := by
    have hh : (u^100000)^2*θ^2 ≤ u^103000 := by
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ₀ hθ 2)
        (sq_nonneg _)) ?_
      rw [one_div_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),
        ← pow_mul,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ hu₁ (by decide)
    linarith only [hh]
  have hc : d*(T * (2*(u/u^48900))) ≤ 2*u^103000 := by
    have hh : d*(T * (u/u^48900)) ≤ u^103000 := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hT (by positivity)) hd₀) ?_
      refine le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) ?_
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),← pow_succ,
        ← pow_add,← pow_add]
      exact pow_le_pow_right₀ hu₁ (by decide)
    linarith only [hh]
  have hm : d*(M*d*θ) ≤ u^103000 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul hM hd hd₀ (by positivity)) hθ₀) hd₀) ?_
    have hp : 0 ≤ u^151010*u^2 := mul_nonneg (pow_nonneg hu₀.le _) (sq_nonneg u)
    refine le_trans (mul_le_mul hd (mul_le_mul_of_nonneg_left hθ hp)
      (mul_nonneg hp hθ₀) (sq_nonneg u)) ?_
    rw [← mul_div_assoc,mul_one,← mul_div_assoc,div_le_iff₀ (by positivity),
      ← pow_add,← pow_add,← pow_add]
    exact pow_le_pow_right₀ hu₁ (by decide)
  refine le_trans (by linarith only [ha,hb,hc,hm] : _ ≤ 221*u^103000) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 221 ≤ u) (by positivity)) ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hu₁ (by decide)
set_option maxHeartbeats 1000000 in
theorem L70_bias (hn : cutoff ≤ n) (h : Dense n b y) (he : (fibers b H).Nonempty)
    (hr : RegularB b y H) (loss : BitLoss) :
    (∑ e ∈ free H Finset.univ, |bias b H e + theta n b|) ≤ powN n (105/100) := by
  let u := powN n (1/100000)
  obtain ⟨hu,_,hn',hμ,_⟩ := L69_scales hn h
  change 40000 ≤ u at hu
  change (n:ℝ) = u^100000 at hn'
  change nu n b ≤ u^151000 at hμ
  have hu₁ : 1 ≤ u := by linarith
  have heq : powN n (105/100) = u^105000 := by
    unfold u powN
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hM : (H.card:ℝ) ≤ u^151010 := by
    have hn₁ : 1 ≤ (n:ℝ) := by rw [hn']; exact le_trans hu₁ (le_trans (pow_one u).symm.le (pow_le_pow_right₀ hu₁ (by decide)))
    refine le_trans hr.2.1 ?_
    unfold u powN
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    norm_num
    linarith only [h.2.2.2]
  have hE : (∑ U ∈ exceptional b H, fair (free H U)) ≤ u^56000 := by
    refine le_trans hr.2.2 ?_
    unfold u powN
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hT : (∑ U ∈ tests b H, fair (free H U)) ≤ u^151001 := by
    have hs : exceptional b H ⊆ tests b H := Finset.filter_subset _ _
    have he' := Finset.sum_sdiff hs (f := fun U => fair (free H U))
    rw [← he']
    refine le_trans (add_le_add (L70_ordinary H b) hE) ?_
    have ht := pow_le_pow_right₀ hu₁ (by decide : 56000 ≤ 151000)
    refine le_trans (by linarith only [hμ,ht] : _ ≤ 3*u^151000) ?_
    rw [pow_succ' u 151000]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨hd,ht₀,ht⟩ := L70_scales hn h
  refine le_trans (L70_biasBound hn h H he loss) ?_
  rw [heq]
  have hm := L70_budget hu (by unfold d; positivity : 0 ≤ d b) hd ht₀ ht hE hT hM
  rw [← hn'] at hm
  exact hm
set_option maxHeartbeats 1000000 in
theorem L70_tilted (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty)
    (x : Block n → ℝ) (Z : Fam n → Prop) (hz : ∀ S, Z S ↔ Z (S ∩ free H Finset.univ)) :
    let D := free H Finset.univ
    let Q := fun S : Fam n => ∀ U ∈ tests b H, ¬ free H U ⊆ S
    let p := fun e => Real.exp (x e) / (1+Real.exp (x e))
    let w := fun G : Graph n => Real.exp (∑ e ∈ D, if indep G e then x e else 0)
    (∑ G ∈ fibers b H with Z (absent G Finset.univ), w G) =
      probBits p (fun S => Z S ∧ Q S) * ∏ e ∈ D, (1+Real.exp (x e)) := by
  intro D Q p w
  have hq (R : Fam n) : Q R ↔ Q (R ∩ D) := by
    simpa only [Finset.union_empty] using L70_tests b H ∅ R
  rw [L70_marginal p D _ (fun S => and_congr (hz S) (hq S))]
  let f := fun V : Fam n => if Z V ∧ Q V then Real.exp (∑ e ∈ D ∩ V, x e) else 0
  have hx : (∑ G ∈ fibers b H with Z (absent G Finset.univ), w G) =
      ∑ G ∈ allG n with proper G H, f (absent G Finset.univ) := by
    unfold fibers fiber allG
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro G _
    have hw : w G = Real.exp (∑ e ∈ D ∩ absent G Finset.univ, x e) := by
      unfold w
      rw [← Finset.sum_ite_mem]
      congr 1
      apply Finset.sum_congr rfl
      intro e he
      simp [absent,(Finset.mem_sdiff.mp he).1]
    unfold f Q
    simp only [L70_fiber b H he G,hw]
    split_ifs <;> first | rfl | tauto
  rw [hx,L40a_enum,Finset.sum_mul,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  have hs : S ⊆ D := Finset.mem_powerset.mp hS
  have hu : (S ∪ inside H) ∩ D = S := by
    ext e
    have h₁ : e ∈ S → e ∈ D := fun he => hs he
    have h₂ : e ∈ D → e ∉ inside H := fun he => (Finset.mem_sdiff.mp he).2
    simp only [Finset.mem_inter,Finset.mem_union]
    tauto
  have hiff : (Z (S ∪ inside H) ∧ Q (S ∪ inside H)) ↔ (Z S ∧ Q S) := by
    have hz' : Z (S ∪ inside H) ↔ Z ((S ∪ inside H) ∩ D) := hz _
    rw [hz',hq (S ∪ inside H),hu]
  unfold f
  rw [Finset.inter_comm D,hu]
  by_cases hZS : Z S ∧ Q S
  · rw [if_pos hZS,if_pos (hiff.mpr hZS)]
    let c := fun e => 1+Real.exp (x e)
    have hc (e) : 0 < c e := by unfold c; positivity
    have hp (e) : 1-p e = 1/c e := by
      unfold p c
      rw [one_sub_div (hc e).ne']
      ring
    have ht : (∏ e ∈ D \ S, c e) * (∏ e ∈ S, c e) = ∏ e ∈ D, c e :=
      Finset.prod_sdiff hs
    have hct : (∏ e ∈ D, c e) ≠ 0 := (Finset.prod_pos fun e _ => hc e).ne'
    simp only [hp,allOn,p,Finset.prod_div_distrib,Finset.prod_const_one,Real.exp_sum]
    change (∏ e ∈ S, Real.exp (x e)) = ((∏ e ∈ S, Real.exp (x e)) / ∏ e ∈ S, c e) *
      (1 / ∏ e ∈ D \ S, c e) * ∏ e ∈ D, c e
    rw [div_mul_div_comm,mul_one,mul_comm (∏ e ∈ S, c e),ht,div_mul_cancel₀ _ hct]
  rw [if_neg hZS,if_neg (fun h => hZS (hiff.mp h))]
theorem L70_marginalTilt (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty)
    (x : Block n → ℝ) (e : Block n) (he' : e ∈ free H Finset.univ) :
    let D := free H Finset.univ
    let Q := fun S : Fam n => ∀ U ∈ tests b H, ¬ free H U ⊆ S
    let p := fun a => Real.exp (x a) / (1+Real.exp (x a))
    let w := fun G : Graph n => Real.exp (∑ a ∈ D, if indep G a then x a else 0)
    (∑ G ∈ fibers b H with indep G e, w G) / (∑ G ∈ fibers b H, w G) =
      probBits p (fun S => e ∈ S ∧ Q S) / probBits p Q := by
  intro D Q p w
  let Z := ∏ a ∈ D, (1+Real.exp (x a))
  have hZ : Z ≠ 0 := (Finset.prod_pos (fun a _ => by positivity)).ne'
  have hd : (∑ G ∈ fibers b H, w G) = probBits p Q * Z := by
    simpa [D,Q,p,w,Z] using L70_tilted b H he x (fun _ => True) (fun _ => Iff.rfl)
  have hf : (fun G : Graph n => indep G e) = fun G => e ∈ absent G Finset.univ := by
    funext G
    simp [absent,(Finset.mem_sdiff.mp he').1]
  have hh : (fibers b H).filter (fun G => indep G e) =
      (fibers b H).filter (fun G => e ∈ absent G Finset.univ) := by
    ext G
    simp [absent,(Finset.mem_sdiff.mp he').1]
  have hnumer : (∑ G ∈ fibers b H with e ∈ absent G Finset.univ, w G) =
      probBits p (fun S => e ∈ S ∧ Q S) * Z := by
    convert L70_tilted b H he x (fun S => e ∈ S) (by simp [he']) using 1 <;> congr!
  rw [hd,hh,hnumer]
  exact mul_div_mul_right _ _ hZ
theorem L70_odds {α : Type} [Fintype α] (p : α → ℝ) (e : α) (x : ℝ)
    (hp : p e = Real.exp x / (1+Real.exp x)) (Q A : Finset α → Prop)
    (ha : ∀ R, A (insert e R) ↔ A R)
    (hb : ∀ R, e ∉ R → (A R ↔ Q R)) (hp₀ : 0 < probBits p A) :
    let r := probBits p (fun S => Q (insert e S)) / probBits p A
    probBits p (fun S => e ∈ S ∧ Q S) / probBits p Q =
      Real.exp x * r / (1+Real.exp x * r) := by
  intro r
  have hh : probBits p Q + probBits p (fun S => e ∈ S ∧ A S) =
      probBits p A + probBits p (fun S => e ∈ S ∧ Q S) := by
    unfold probBits
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : e ∈ S
    · simp [h,add_comm]
    simp [h,hb S h]
  have heq : (fun S => A (insert e S)) = A := funext fun S => propext (ha S)
  rw [L30a_one,L30a_one,heq] at hh
  have ht := Real.exp_pos x
  have hf : 1+Real.exp x ≠ 0 := by positivity
  have hr : probBits p (fun S => Q (insert e S)) = r*probBits p A :=
    (div_mul_cancel₀ _ hp₀.ne').symm
  have hc : probBits p Q = (1+Real.exp x*r) * (probBits p A/(1+Real.exp x)) := by
    rw [hr,hp] at hh
    have ht : probBits p Q = probBits p A + Real.exp x / (1+Real.exp x) *
        (r*probBits p A) - Real.exp x / (1+Real.exp x)*probBits p A := by linarith only [hh]
    rw [ht]
    field_simp
    ring
  have ht' : probBits p (fun S => e ∈ S ∧ Q S) =
      Real.exp x*r * (probBits p A/(1+Real.exp x)) := by
    rw [L30a_one,hp,hr]
    ring
  rw [ht',hc]
  exact mul_div_mul_right _ _ (by positivity)
set_option maxHeartbeats 1000000 in
theorem L70_logistic (x a c : ℝ) (hx : |x| ≤ 1) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    |Real.exp x*a / (1+Real.exp x*a) - (c/(1+c) + x/4)| ≤
      3*|a-c| + 2*x^2 + |x| * |2*(c/(1+c))-1| := by
  have hp := Real.exp_pos x
  have he := Real.abs_exp_sub_one_le hx
  have hm := Real.abs_exp_sub_one_sub_id_le hx
  have he' : Real.exp x ≤ 3 := by linarith only [hx,he,(le_abs_self (Real.exp x-1))]
  have hcmp : |Real.exp x*a / (1+Real.exp x*a) - Real.exp x*c/(1+Real.exp x*c)| ≤
      3*|a-c| := by
    rw [show Real.exp x*a / (1+Real.exp x*a) - Real.exp x*c/(1+Real.exp x*c) =
      Real.exp x*(a-c)/((1+Real.exp x*a)*(1+Real.exp x*c)) by field_simp; ring,
      abs_div,abs_mul,abs_of_pos hp]
    refine le_trans (div_le_self (by positivity) ?_) (mul_le_mul_of_nonneg_right he' (abs_nonneg _))
    rw [abs_of_pos (by positivity)]
    exact le_trans (by norm_num : (1:ℝ) ≤ 1*1) (mul_le_mul
      (by linarith [mul_nonneg hp.le ha]) (by linarith [mul_nonneg hp.le hc])
      (by norm_num) (by positivity))
  let D := (1+Real.exp x*c)*(1+c)
  have hd : 1 ≤ D := le_trans (by norm_num : (1:ℝ) ≤ 1*1) (mul_le_mul
    (by linarith [mul_nonneg hp.le hc]) (by linarith) (by norm_num) (by positivity))
  have hD : 0 < D := by linarith
  have hl : |Real.exp x*c/(1+Real.exp x*c) - (c/(1+c) + x/4)| ≤
      2*x^2 + |x| * |2*(c/(1+c))-1| := by
    have hid : Real.exp x*c/(1+Real.exp x*c) - (c/(1+c) + x/4) =
        ((Real.exp x-1-x)*c - x*(1-c)^2/4 - x*(Real.exp x-1)*(c*(1+c))/4)/D := by
      unfold D
      field_simp
      ring
    rw [hid,abs_div,abs_of_pos hD]
    refine le_trans (div_le_self (abs_nonneg _) hd) ?_
    have h₁ : |(Real.exp x-1-x)*c| ≤ x^2 := by
      rw [abs_mul,abs_of_nonneg hc]
      exact le_trans (mul_le_mul hm hc' hc (sq_nonneg _)) (by rw [mul_one])
    have h₂ : |x*(1-c)^2/4| ≤ |x| * |2*(c/(1+c))-1| := by
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (1-c)),abs_of_pos (by norm_num : (0:ℝ) < 4)]
      rw [show 2*(c/(1+c))-1 = -(1-c)/(1+c) by field_simp; ring,
        abs_div,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 1-c),abs_of_pos (by positivity : 0 < 1+c),
        mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have ht : (1-c)^2 * (1+c) ≤ (1-c)*2 :=
        mul_le_mul (by nlinarith) (by linarith) (by positivity) (by linarith)
      linarith
    have h₃ : |x*(Real.exp x-1)*(c*(1+c))/4| ≤ x^2 := by
      rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ c*(1+c)),
        abs_of_pos (by norm_num : (0:ℝ) < 4),div_le_iff₀ (by norm_num)]
      refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left he (abs_nonneg _))
        (by nlinarith : c*(1+c) ≤ 2) (by positivity) (by positivity)) ?_
      rw [← sq_abs x]
      exact le_of_eq (by ring)
    have hx' (a b : ℝ) : |a-b| ≤ |a|+|b| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
    refine le_trans (hx' _ _) ?_
    refine le_trans (add_le_add (hx' _ _) (le_refl _)) ?_
    linarith only [h₁,h₂,h₃]
  refine le_trans (abs_sub_le _ (Real.exp x*c/(1+Real.exp x*c)) _) ?_
  linarith only [hl,hcmp]
theorem L70_suppress (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty)
    (p : Block n → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e < 1)
    (e : Block n) (x : ℝ) (hx : p e = Real.exp x/(1+Real.exp x)) :
    let Q := fun S : Fam n => ∀ U ∈ tests b H, ¬ free H U ⊆ S
    let A := fun (e : Block n) (S : Fam n) => ∀ U ∈ tests b H, e ∉ free H U → ¬ free H U ⊆ S
    let r := fun (p : Block n → ℝ) (e : Block n) =>
      probBits p (fun S => Q (insert e S)) / probBits p (A e)
    0 ≤ r p e ∧ r p e ≤ 1 ∧
      probBits p (fun S => e ∈ S ∧ Q S) / probBits p Q =
      Real.exp x * r p e / (1+Real.exp x * r p e) := by
  intro Q A r
  obtain ⟨E,hE,hlist,_⟩ := L70_list b H he
  have h₀ : 0 < probBits p (A e) := by
    refine lt_of_lt_of_le (L30a_pos p hp E hE) (L30a_mono p hp ?_)
    exact fun S h U hu _ => (hlist S).mp h U hu
  have ht (R : Fam n) (U : Block n) (h : e ∉ free H U)
      (hs : free H U ⊆ insert e R) : free H U ⊆ R := by
    intro a ha
    rcases Finset.mem_insert.mp (hs ha) with rfl|hh
    · exact False.elim (h ha)
    exact hh
  refine ⟨div_nonneg ?_ h₀.le,(div_le_one h₀).mpr ?_,?_⟩
  · unfold probBits
    exact Finset.sum_nonneg fun R _ => mul_nonneg (L30a_nn p hp R)
      (Finset.prod_nonneg fun a _ => sub_nonneg.mpr (hp a).2.le)
  · exact L30a_mono p hp (fun R h U hu _ hs =>
      h U hu (Finset.Subset.trans hs (Finset.subset_insert _ _)))
  have ha : ∀ R, A e (insert e R) ↔ A e R := by
    intro R
    exact ⟨fun h U hu hn hs => h U hu hn (Finset.Subset.trans hs (Finset.subset_insert _ _)),
      fun h U hu hn hs => h U hu hn (ht R U hn hs)⟩
  have hb : ∀ R, e ∉ R → (A e R ↔ Q R) := by
    intro R hr
    exact ⟨fun h U hu hs => h U hu (fun he => hr (hs he)) hs,
      fun h U hu _ => h U hu⟩
  unfold r
  convert L70_odds p e x hx Q (A e) (by convert ha using 1 <;> congr!) hb h₀ using 1 <;> congr!
set_option maxHeartbeats 1000000 in
theorem L70_shift (b : ℕ) (H : Fam n) (he : (fibers b H).Nonempty)
    (x : Block n → ℝ) (e : Block n) (he' : e ∈ free H Finset.univ) (hx : |x e| ≤ 1) :
    let Q := fun S : Fam n => ∀ U ∈ tests b H, ¬ free H U ⊆ S
    let A := fun (e : Block n) (S : Fam n) => ∀ U ∈ tests b H, e ∉ free H U → ¬ free H U ⊆ S
    let r := fun (p : Block n → ℝ) (e : Block n) =>
      probBits p (fun S => Q (insert e S)) / probBits p (A e)
    let D := free H Finset.univ
    let p := fun a => Real.exp (x a) / (1+Real.exp (x a))
    let q := fun _ : Block n => (1:ℝ)/2
    let w := fun G : Graph n => Real.exp (∑ a ∈ D, if indep G a then x a else 0)
    let m := (∑ G ∈ fibers b H with indep G e, w G) / (∑ G ∈ fibers b H, w G)
    |m - ((1+bias b H e)/2 + x e/4)| ≤
      3*|r p e-r q e| + 2*(x e)^2 + |x e| * |bias b H e| := by
  intro Q A r D p q w m
  have hp (a) : 0 ≤ p a ∧ p a < 1 := by
    unfold p
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have hq (a) : 0 ≤ q a ∧ q a < 1 := by norm_num [q]
  obtain ⟨ha,_,h₁⟩ := L70_suppress b H he p hp e (x e) rfl
  obtain ⟨hc,hc',h₂⟩ := L70_suppress b H he q hq e 0 (by norm_num [q])
  have hm : m = Real.exp (x e)*r p e/(1+Real.exp (x e)*r p e) :=
    (L70_marginalTilt b H he x e he').trans h₁
  have hb : bias b H e = 2*(r q e/(1+r q e))-1 := by
    have hj : (fun G : Graph n => indep G e) =
        (fun G => e ∈ absent G Finset.univ) := by
      funext G
      simp [absent,(Finset.mem_sdiff.mp he').1]
    rw [bias,hj,L70_cond b H he (fun S => e ∈ S) (by simp [he'])]
    rw [Real.exp_zero,one_mul] at h₂
    change probBits q (fun S => e ∈ S ∧ Q S) / probBits q Q = r q e / (1+r q e) at h₂
    rw [h₂]
  rw [hm,hb,show (1+(2*(r q e/(1+r q e))-1))/2 = r q e/(1+r q e) by ring]
  exact L70_logistic _ _ _ hx ha hc hc'
theorem L70_field (hn : cutoff ≤ n) (h : Dense n b y) :
    let u := powN n (1/100000)
    (L n)^6/n ≤ 1/u^99994 ∧ 1/u^2 ≤ eps n/100 := by
  intro u
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu : 0 < u := by linarith
  have hl := L45_log hn
  have hp : 0 < Real.log n := by linarith
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hL : Real.log n ≤ L n := (le_div_iff₀ (by linarith [Real.log_two_gt_d9])).mpr
    (by linarith [mul_le_mul_of_nonneg_left h₂ hp.le])
  have hl' : L n ≤ u := (L69_small hn h).2.2
  have he : err n = 1 / Real.log n := min_eq_right ((div_le_iff₀ hp).mpr (by linarith))
  constructor
  · have hn' : (n:ℝ) = u^100000 := (L69_scales hn h).2.2.1
    rw [hn',div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (le_trans hp.le hL) hl' _) (by positivity)) ?_
    rw [← pow_add]
    <;> exact le_rfl
  rw [eps,he,div_div,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hh,hL,hl'])
theorem L70_domain (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n) :
    let u := powN n (1/100000)
    ((free H Finset.univ).card:ℝ) ≤ u^200000 := by
  intro u
  have hs : free H Finset.univ ⊆ pairs Finset.univ := Finset.sdiff_subset
  have hh := Finset.card_le_card hs
  rw [pairs,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] at hh
  have hc : ((free H Finset.univ).card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast le_trans hh (Nat.choose_le_pow n 2)
  rw [(L69_scales hn h).2.2.1,← pow_mul] at hc
  exact hc
theorem L70_abs (hn : cutoff ≤ n) (h : Dense n b y) (he : (fibers b H).Nonempty)
    (hr : RegularB b y H) (loss : BitLoss) :
    let u := powN n (1/100000)
    (∑ e ∈ free H Finset.univ, |bias b H e|) ≤ u^155000 := by
  intro u
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu₁ : 1 ≤ u := by linarith
  have hu : 0 < u := by linarith
  have heq : powN n (105/100) = u^105000 := by
    unfold u powN
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  obtain ⟨_,ht₀,ht⟩ := L70_scales hn h
  let D := free H Finset.univ
  have hθ : (D.card:ℝ) * theta n b ≤ u^151100 := by
    refine le_trans (mul_le_mul (L70_domain hn h H) ht ht₀ (by positivity)) ?_
    change u^200000 * (1/u^48900) ≤ _
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),← pow_add]
  have hi : (∑ e ∈ D, |bias b H e|) ≤ ∑ e ∈ D, (|bias b H e + theta n b| + theta n b) := by
    apply Finset.sum_le_sum
    intro e _
    have hx := abs_add_le (bias b H e + theta n b) (-(theta n b))
    rw [show bias b H e + theta n b + -(theta n b) = bias b H e by ring,abs_neg,
      abs_of_nonneg ht₀] at hx
    exact hx
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hi
  have hb := L70_bias hn h he hr loss
  rw [heq] at hb
  refine le_trans hi (le_trans (add_le_add hb hθ) ?_)
  have ht' := pow_le_pow_right₀ hu₁ (by decide : 105000 ≤ 151100)
  refine le_trans (by linarith only [ht'] : _ ≤ 2*u^151100) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ u) (by positivity)) ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hu₁ (by decide)
theorem L70_pay {u : ℝ} (hu : 40000 ≤ u) :
    (1/u^99994) * (3*u^99000 + u^200000*(2*(1/u^99994)^2) + (1/u^99994)*u^155000) ≤
      1/u^2 := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have h₁ : u^200000*(1/u^99994)^2 ≤ u^99000 := by
    rw [one_div_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ hu₁ (by decide)
  have h₂ : (1/u^99994)*u^155000 ≤ u^99000 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ hu₁ (by decide)
  refine le_trans (mul_le_mul_of_nonneg_left
    (by linarith only [h₁,h₂] : _ ≤ 6*u^99000) (by positivity)) ?_
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_assoc,← pow_add]
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 6 ≤ u) (by positivity)) ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hu₁ (by decide)
set_option maxHeartbeats 1400000 in
theorem L70_end (hn : cutoff ≤ n) (h : Dense n b y) (he : (fibers b H).Nonempty)
    (hr : RegularB b y H) (loss : BitLoss) :
    let u := powN n (1/100000)
    let Q := fun S : Fam n => ∀ U ∈ tests b H, ¬ free H U ⊆ S
    let A := fun (e : Block n) (S : Fam n) => ∀ U ∈ tests b H, e ∉ free H U → ¬ free H U ⊆ S
    let r := fun (p : Block n → ℝ) (e : Block n) =>
      probBits p (fun S => Q (insert e S)) / probBits p (A e)
    let D := free H Finset.univ
    (∀ x : Block n → ℝ, (∀ e ∈ D, |x e| ≤ 1/u^99994) →
      let p := fun a => Real.exp (x a) / (1+Real.exp (x a))
      let q := fun _ : Block n => (1:ℝ)/2
      (∑ e ∈ D, |r p e-r q e|) ≤ u^99000) → bitTilt b H := by
  intro u Q A r D hstable
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu₁ : 1 ≤ u := by linarith
  have hu : 0 < u := by linarith
  have hB : 0 ≤ (L n)^6/n := by positivity
  obtain ⟨hB',hε⟩ := L70_field hn h
  let z := 1/u^99994
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hu₁)
  refine ⟨L70_bias hn h he hr loss,?_⟩
  intro g hg
  apply L70_integrate b H he g hg
  intro t ht
  let x := fun a => t * g a
  let p := fun a => Real.exp (x a) / (1+Real.exp (x a))
  let q := fun _ : Block n => (1:ℝ)/2
  have hx (e) (he : e ∈ D) : |x e| ≤ z := by
    unfold x
    rw [abs_mul,abs_of_pos ht.1]
    refine le_trans (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)) ?_
    rw [one_mul]
    exact le_trans (hg e he) hB'
  let w := fun G : Graph n => Real.exp (t * ∑ e ∈ D, if indep G e then g e else 0)
  let m := fun e => (∑ G ∈ fibers b H with indep G e, w G) / (∑ G ∈ fibers b H, w G)
  have hw : w = fun G : Graph n => Real.exp (∑ e ∈ D, if indep G e then x e else 0) := by
    funext G
    unfold w
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    split
    · rfl
    rw [mul_zero]
  let s := fun e => |m e - ((1+bias b H e)/2 + x e/4)|
  have hs : (∑ e ∈ D, s e) ≤ ∑ e ∈ D,
      (3*|r p e-r q e| + 2*z^2 + z*|bias b H e|) := by
    apply Finset.sum_le_sum
    intro e hd
    unfold s m
    rw [hw]
    refine le_trans (L70_shift b H he x e hd (le_trans (hx e hd) hz')) ?_
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hx e hd) 2
    rw [sq_abs] at h₂
    exact add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
      (mul_le_mul_of_nonneg_right (hx e hd) (abs_nonneg _))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum] at hs
  have hs' : (∑ e ∈ D, s e) ≤ 3*u^99000 + u^200000*(2*z^2) + z*u^155000 :=
    le_trans hs (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (hstable x hx) (by norm_num)) (mul_le_mul_of_nonneg_right (L70_domain hn h H)
        (by positivity))) (mul_le_mul_of_nonneg_left (L70_abs hn h he hr loss) hz))
  have hs₀ : 0 ≤ ∑ e ∈ D, s e := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact le_trans (mul_le_mul hB' hs' hs₀ hz) (le_trans (L70_pay hh) hε)
theorem L70_slice (U : Block n) (hb : b ≤ U.card ∧ U.card ≤ 2*b) (i : ℕ) (hi : i ≤ b) :
    let V := (Finset.univ : Block n).powersetCard b
    let T := V.filter fun W => (U ∩ W).card = i
    T.card * (n+1-i)^i ≤ n.choose b * ((2*b)^3)^i := by
  intro V T
  have h₁ : T.card ≤ U.card.choose i * (n-i).choose (b-i) := by
    have he : (Finset.univ \ U).card = n-U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ,Fintype.card_fin]
    have ht : T.card ≤ (U.powersetCard i ×ˢ (Finset.univ \ U).powersetCard (b-i)).card := by
      apply Finset.card_le_card_of_injOn (fun W => (U ∩ W,W \ U))
      · intro W hw
        obtain ⟨hW,hc⟩ := Finset.mem_filter.mp hw
        have hb' := (Finset.mem_powersetCard.mp hW).2
        have hk := Finset.card_sdiff_add_card_inter W U
        rw [Finset.inter_comm,hc] at hk
        exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left,hc⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
            (fun _ h => h),by dsimp; omega⟩⟩
      · intro W _ Z _ h
        have h₁ : U ∩ W = U ∩ Z := congrArg Prod.fst h
        have h₂ : W \ U = Z \ U := congrArg Prod.snd h
        have hh := Finset.sdiff_union_inter W U
        rw [h₂, Finset.inter_comm W U,h₁, Finset.inter_comm U Z,Finset.sdiff_union_inter] at hh
        exact hh.symm
    rw [Finset.card_product,Finset.card_powersetCard,Finset.card_powersetCard,he] at ht
    exact le_trans ht (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
  have h₂ := Nat.pow_sub_le_descFactorial n i
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h₂
  have h₃ := Nat.choose_mul (n := n) hi
  have hf : i.factorial ≤ b^i := le_trans (Nat.factorial_le_pow _) (Nat.pow_le_pow_left hi _)
  have hc := le_trans (Nat.choose_le_pow b i) (Nat.pow_le_pow_left (show b ≤ 2*b by omega) i)
  have hc' := le_trans (Nat.choose_le_pow U.card i) (Nat.pow_le_pow_left hb.2 i)
  have hf' := le_trans hf (Nat.pow_le_pow_left (show b ≤ 2*b by omega) i)
  calc
    _ ≤ U.card.choose i * (n-i).choose (b-i) * (i.factorial * n.choose i) :=
      Nat.mul_le_mul h₁ h₂
    _ = n.choose b * b.choose i * (U.card.choose i * i.factorial) := by rw [h₃]; ring
    _ ≤ n.choose b * (2*b)^i * ((2*b)^i*(2*b)^i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul hc' hf')
    _ = _ := by rw [← pow_mul, Nat.mul_comm 3 i,pow_mul]; ring
theorem L70_low (hn : cutoff ≤ n) (h : Dense n b y)
    (U : Block n) (hb : b ≤ U.card ∧ U.card ≤ 2*b)
    (i : ℕ) (hi : i ≤ b) (hi' : 2 ≤ i) :
    let u := powN n (1/100000)
    let V := (Finset.univ : Block n).powersetCard b
    let T := V.filter fun W => (U ∩ W).card = i
    (T.card:ℝ) * (u^2*(u^95000)^(i-2)) * u^40000 ≤ pwr (b.choose 2) := by
  intro u V T
  obtain ⟨hu,hb',hn',hμ,hp,hp'⟩ := L69_scales hn h
  have hu' : 40000 ≤ u := hu
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have ht : 0 < pwr (b.choose 2) := by unfold pwr; positivity
  have hb₀ := (L45_range hn h.1).1
  have ht₂ := L70_slice U hb i hi
  have hd : (2*b:ℝ) ≤ u^2 := by
    rw [pow_two]
    exact mul_le_mul (by linarith) hb' (by positivity) (by positivity)
  · have hn₂ : u^99999 ≤ ((n+1-i:ℕ):ℝ) := by
      have hu₂ : u ≤ u^99999 := by
        exact le_trans (le_of_eq (pow_one u).symm) (pow_le_pow_right₀ hu₁ (by decide))
      have hcast : (i:ℝ) ≤ b := Nat.cast_le.mpr hi
      have hn₃ : (n:ℝ) ≤ ((n+1-i:ℕ):ℝ) + i := by exact_mod_cast (by omega : n ≤ n+1-i+i)
      have hu₃ : 2 * u^99999 ≤ (n:ℝ) := by
        rw [hn']
        change 2 * u^99999 ≤ u^(99999+1)
        rw [pow_succ' u 99999]
        exact mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ u) (by positivity)
      linarith
    have hcost : (T.card:ℝ) * (u^99993)^i ≤ (n.choose b:ℝ) := by
      apply le_of_mul_le_mul_right _ (show 0 < ((u^2)^3)^i by positivity)
      rw [mul_assoc,← mul_pow,← pow_mul,← pow_add]
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn₂ _)
        (Nat.cast_nonneg _)) ?_
      have hm : (T.card:ℝ) * (((n+1-i:ℕ):ℝ)^i) ≤ (n.choose b:ℝ) * ((2*b:ℝ)^3)^i := by
        exact_mod_cast ht₂
      rw [pow_mul u 2 3]
      exact le_trans hm (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) hd _) _) (by positivity))
    have hμ' : (n.choose b:ℝ) ≤ pwr (b.choose 2) * u^151000 := by
      rw [nu,d,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,
        ← div_eq_mul_inv] at hμ
      rw [mul_comm]
      exact (div_le_iff₀ ht).mp hμ
    have hh : u^2*(u^95000)^(i-2) * u^40000 * u^151000 ≤ (u^99993)^i := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
      exact pow_le_pow_right₀ hu₁ (by omega)
    apply le_of_mul_le_mul_right _ (show 0 < u^151000 by positivity)
    rw [mul_assoc (T.card:ℝ),mul_assoc (T.card:ℝ)]
    exact le_trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) (le_trans hcost hμ')
theorem L70_high (hn : cutoff ≤ n) (h : Dense n b y)
    (U : Block n) (hb : U.card = b)
    (i : ℕ) (hi : i < b) (hl : 9*b < 10*i) :
    let u := powN n (1/100000)
    let V := (Finset.univ : Block n).powersetCard b
    let T := V.filter fun W => (U ∩ W).card = i
    (T.card:ℝ) * (pwr (i.choose 2) * (u^30000)^(b-i)) * u^40000 ≤ pwr (b.choose 2) := by
  intro u V T
  obtain ⟨hu,hb',hn',hμ,hp,hp'⟩ := L69_scales hn h
  have hu' : 40000 ≤ u := hu
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have ht : 0 < pwr (b.choose 2) := by unfold pwr; positivity
  have hb₀ := (L45_range hn h.1).1
  obtain ⟨ht₁,ht₂⟩ := L69_slice U hb i hi.le
  have hT : (T.card:ℝ) ≤ (u^100001)^(b-i) := by
    have h₀ : T.card ≤ b^(b-i)*n^(b-i) := by
      refine le_trans ht₁ (Nat.mul_le_mul ?_ ?_)
      · rw [← Nat.choose_symm hi.le]
        exact Nat.choose_le_pow _ _
      · exact le_trans (Nat.choose_le_pow _ _) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    have h₁ : (T.card:ℝ) ≤ (b:ℝ)^(b-i)*(n:ℝ)^(b-i) := by exact_mod_cast h₀
    rw [hn',← mul_pow] at h₁
    refine le_trans h₁ (pow_le_pow_left₀ (by positivity) ?_ _)
    change (b:ℝ) * u^100000 ≤ u^(100000+1)
    rw [pow_succ' u 100000]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have hh : (u^100001)^(b-i) * (u^30000)^(b-i) * u^40000 ≤ pwr (b.choose 2-i.choose 2) := by
    refine le_trans ?_ (L69_shrink hu₁ hb₀ hp hi.le hl)
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ hu₁ (by omega)
  have hd : pwr (b.choose 2-i.choose 2) * pwr (i.choose 2) = pwr (b.choose 2) := by
    unfold pwr
    rw [← pow_add,Nat.sub_add_cancel (Nat.choose_le_choose _ hi.le)]
  have he : (T.card:ℝ) * (pwr (i.choose 2) * (u^30000)^(b-i)) * u^40000 =
      (T.card:ℝ) * (u^30000)^(b-i) * u^40000 * pwr (i.choose 2) := by ring
  rw [he,← hd]
  exact mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hT (by positivity)) (by positivity)) hh)
      (by unfold pwr; positivity)
theorem L70_factor (hn : cutoff ≤ n) (h : Dense n b y)
    (i j : ℕ) (hi : i < b) (hl : 9*b < 10*i) (hj : i+j ≤ b+2) :
    let u := powN n (1/100000)
    pwr (j.choose 2) ≤ (u^30000)^(b-i) := by
  intro u
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu : 1 ≤ u := by linarith
  have hp : pwr b ≤ u^200010 := (L69_scales hn h).2.2.2.2.2
  have hb := (L45_range hn h.1).1
  have ht : j.choose 2 * 10 ≤ b * (b-i) := by
    have h₁ := L69_choose j
    have h₂ : j*j ≤ (b-i+2)*(b-i+2) := Nat.mul_le_mul (by omega) (by omega)
    have h₃ := Nat.mul_le_mul_right (b-i) (show 5*((b-i)+8) ≤ b by omega)
    have h₄ : 1 ≤ b-i := by omega
    generalize b-i = t at h₂ h₃ h₄ ⊢
    nlinarith only [h₁,h₂,h₃,h₄,Nat.zero_le j]
  apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by positivity)
  unfold pwr
  rw [← pow_mul]
  refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht) ?_
  rw [pow_mul]
  refine le_trans (pow_le_pow_left₀ (by unfold pwr; positivity) hp _) ?_
  rw [← pow_mul,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ hu (by omega)
theorem L70_both (hn : cutoff ≤ n) (h : Dense n b y)
    (i j r : ℕ) (hi : 10*i ≤ 9*b) (hj : 10*j ≤ 9*b)
    (hr : 2 ≤ r) (hr' : i+j ≤ r+2) (hi' : i ≤ r) (hj' : j ≤ r) :
    let u := powN n (1/100000)
    pwr (i.choose 2) * pwr (j.choose 2) ≤ u^2*(u^95000)^(r-2) := by
  intro u
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu : 1 ≤ u := by linarith
  have hp : pwr b ≤ u^200010 := (L69_scales hn h).2.2.2.2.2
  have hb := (L45_range hn h.1).1
  have h₁ := L69_growth (u := u) (by linarith) hb hp
    (show min i 2 ≤ 4 by omega) (show min i 2 ≤ i by omega) hi
  have h₂ := L69_growth (u := u) (by linarith) hb hp
    (show min j 2 ≤ 4 by omega) (show min j 2 ≤ j by omega) hj
  refine le_trans (mul_le_mul h₁ h₂ (by unfold pwr; positivity) (by positivity)) ?_
  rw [show ∀ a c : ℝ, u*a*(u*c)=u^2*(a*c) from fun a c => by ring,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hu) (by omega)) (sq_nonneg _)
theorem L70_bySize (hn : cutoff ≤ n) (h : Dense n b y) (X : Fam n)
    (U : Block n) (f : Block n → ℝ) (hx : ∀ W ∈ X, W.card = b)
    (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hw : ∀ W ∈ X, f W ≤ r (U ∩ W).card / pwr (b.choose 2))
    (ha : ∀ W ∈ X,
      let i := (U ∩ W).card
      let V := (Finset.univ : Block n).powersetCard b
      let T := V.filter fun Z => (U ∩ Z).card = i
      (T.card:ℝ) * r i * (powN n (1/100000))^40000 ≤ pwr (b.choose 2)) :
    let u := powN n (1/100000)
    (∑ W ∈ X, f W) ≤ 2*u/u^40000 := by
  intro u
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu : 0 < u := by linarith
  have hb : (b:ℝ) ≤ u := (L69_scales hn h).2.1
  let g := fun W => (U ∩ W).card
  have hg (W) (hw : W ∈ X) : g W ∈ Finset.range (b+1) := by
    have hh : g W ≤ W.card := Finset.card_le_card Finset.inter_subset_right
    rw [hx W hw] at hh
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  have hv : (∑ _i ∈ Finset.range (b+1), 1/u^40000) ≤ 2*u/u^40000 := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,← mul_div_assoc,mul_one,
      Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine le_trans (Finset.sum_le_sum ?_) hv
  intro i _
  let D := X.filter fun W => g W = i
  by_cases hd : D.Nonempty
  · obtain ⟨W,hw'⟩ := hd
    obtain ⟨hw₁,hw₂⟩ := Finset.mem_filter.mp hw'
    have hv' := ha W hw₁
    dsimp only at hv'
    change (U ∩ W).card = i at hw₂
    rw [hw₂] at hv'
    have hs : D ⊆ ((Finset.univ : Block n).powersetCard b).filter
        (fun W => (U ∩ W).card = i) := by
      intro Z hZ
      obtain ⟨hh,hf⟩ := Finset.mem_filter.mp hZ
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,hx Z hh⟩,hf⟩
    calc
      _ ≤ ∑ _Z ∈ D, r i / pwr (b.choose 2) := by
        apply Finset.sum_le_sum
        intro Z hZ
        obtain ⟨hz,hf⟩ := Finset.mem_filter.mp hZ
        rw [← hf]
        exact hw Z hz
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀
          (by unfold pwr; positivity) (by positivity),one_mul]
        refine le_trans ?_ hv'
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card hs)) (hr i)) (by positivity)
  · have hD := Finset.not_nonempty_iff_eq_empty.mp hd
    unfold D at hD
    rw [hD,Finset.sum_empty]
    positivity
set_option maxHeartbeats 1600000 in
theorem L70_two (hn : cutoff ≤ n) (h : Dense n b y) (U V : Block n)
    (hu : U.card = b) (hv : V.card = b) (hd : (U ∩ V).card ≤ 2)
    (X : Fam n) (hx : ∀ W ∈ X, W.card = b ∧ W ≠ U ∧ W ≠ V ∧
      2 ≤ ((U ∪ V) ∩ W).card) :
    let u := powN n (1/100000)
    (∑ W ∈ X, pwr ((U ∩ W).card.choose 2) * pwr ((V ∩ W).card.choose 2) /
      pwr (b.choose 2)) ≤ 6*u/u^40000 := by
  intro u
  let i := fun W : Block n => (U ∩ W).card
  let j := fun W : Block n => (V ∩ W).card
  let r := fun W : Block n => ((U ∪ V) ∩ W).card
  let f := fun W => pwr ((i W).choose 2) * pwr ((j W).choose 2) / pwr (b.choose 2)
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu₀ : 0 < u := by linarith
  have ht (W) (hw : W ∈ X) :
      i W < b ∧ j W < b ∧ i W ≤ r W ∧ j W ≤ r W ∧ i W + j W ≤ r W + 2 ∧ r W ≤ b := by
    obtain ⟨hc,h₁,h₂,h₃⟩ := hx W hw
    have hl (T : Block n) (hc' : T.card = b) (hne : W ≠ T) : (T ∩ W).card < b := by
      by_contra! hi
      have he : T ∩ W = T :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc']; exact hi)
      have he' : T ∩ W = W :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc]; exact hi)
      exact hne (he'.symm.trans he)
    have hr : r W = ((U ∩ W) ∪ (V ∩ W)).card := by
      unfold r
      rw [Finset.union_inter_distrib_right]
    have hs : ((U ∩ W) ∩ (V ∩ W)).card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) hd
      intro a ha
      simp only [Finset.mem_inter] at ha ⊢
      tauto
    have hcard := Finset.card_union_add_card_inter (U ∩ W) (V ∩ W)
    refine ⟨hl U hu h₁,hl V hv h₂,?_,?_,?_,?_⟩
    · rw [hr]; exact Finset.card_le_card Finset.subset_union_left
    · rw [hr]; exact Finset.card_le_card Finset.subset_union_right
    · unfold i j; omega
    exact le_trans (Finset.card_le_card Finset.inter_subset_right) hc.le
  let A := X.filter fun W => 9*b < 10*i W
  let B := X.filter fun W => ¬ 9*b < 10*i W
  let C := B.filter fun W => 9*b < 10*j W
  let D := B.filter fun W => ¬ 9*b < 10*j W
  have hhx : (∑ W ∈ X, f W) = (∑ W ∈ A, f W) + ((∑ W ∈ C, f W) + ∑ W ∈ D, f W) := by
    rw [show (∑ W ∈ C, f W) + (∑ W ∈ D, f W) = ∑ W ∈ B, f W from
      Finset.sum_filter_add_sum_filter_not B (fun W => 9*b < 10*j W) f]
    exact (Finset.sum_filter_add_sum_filter_not X (fun W => 9*b < 10*i W) f).symm
  let z := fun k : ℕ => pwr (k.choose 2) * (u^30000)^(b-k)
  have hz (k) : 0 ≤ z k := by unfold z pwr; positivity
  have hA : (∑ W ∈ A, f W) ≤ 2*u/u^40000 := by
    refine L70_bySize hn h A U f (fun W hw => (hx W (Finset.mem_filter.mp hw).1).1) z hz ?_ ?_
    · intro W hw
      obtain ⟨hw,hg⟩ := Finset.mem_filter.mp hw
      obtain ⟨hi,_,_,_,hl,hm⟩ := ht W hw
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (L70_factor hn h (i W) (j W) hi hg (by omega)) (by unfold pwr; positivity))
        (by unfold pwr; positivity)
    intro W hw
    obtain ⟨hw,hg⟩ := Finset.mem_filter.mp hw
    exact L70_high hn h U hu _ (ht W hw).1 hg
  have hC : (∑ W ∈ C, f W) ≤ 2*u/u^40000 := by
    have hs : B ⊆ X := Finset.filter_subset _ _
    refine L70_bySize hn h C V f (fun W hw => (hx W (hs (Finset.mem_filter.mp hw).1)).1)
      z hz ?_ ?_
    · intro W hw
      obtain ⟨hw,hg⟩ := Finset.mem_filter.mp hw
      obtain ⟨_,hj,_,_,hl,hm⟩ := ht W (hs hw)
      unfold f
      rw [mul_comm]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (L70_factor hn h (j W) (i W) hj hg (by omega)) (by unfold pwr; positivity))
        (by unfold pwr; positivity)
    intro W hw
    obtain ⟨hw,hg⟩ := Finset.mem_filter.mp hw
    exact L70_high hn h V hv _ (ht W (hs hw)).2.1 hg
  have hD : (∑ W ∈ D, f W) ≤ 2*u/u^40000 := by
    have hs : D ⊆ X := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    refine L70_bySize hn h D (U ∪ V) f (fun W hw => (hx W (hs hw)).1)
      (fun k => u^2*(u^95000)^(k-2)) (by intro k; positivity) ?_ ?_
    · intro W hw
      obtain ⟨_,_,hi,hj,hl,_⟩ := ht W (hs hw)
      have hr := (hx W (hs hw)).2.2.2
      obtain ⟨hw,hg⟩ := Finset.mem_filter.mp hw
      have hq := (Finset.mem_filter.mp hw).2
      exact div_le_div_of_nonneg_right
        (L70_both hn h (i W) (j W) (r W) (le_of_not_gt hq) (le_of_not_gt hg) hr hl hi hj)
        (by unfold pwr; positivity)
    intro W hw
    have hc := Finset.card_union_le U V
    have hu' : U.card ≤ (U ∪ V).card := Finset.card_le_card Finset.subset_union_left
    exact L70_low hn h (U ∪ V) (by omega) (r W) (ht W (hs hw)).2.2.2.2.2
      (hx W (hs hw)).2.2.2
  change (∑ W ∈ X, f W) ≤ _
  rw [hhx]
  refine le_trans (add_le_add hA (add_le_add hC hD)) ?_
  exact le_of_eq (by ring)
set_option maxHeartbeats 1200000 in
theorem L70_apply (loss : BitLoss) (p : Block n → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a < 1)
    (T : Fam n) (F : Block n → Fam n) (hF : ∀ U ∈ T, (F U).Nonempty)
    (X : Fam n) (D : Fam n) (hd : D ⊆ T) (hh : ∀ U ∈ D, ¬ Disjoint (F U) X) :
    let N := T.filter fun U => ¬ Disjoint (F U) X
    let q := fun U => allOn p (F U \ X)
    let M := fun U => ∑ W ∈ T with W ≠ U ∧ ¬ Disjoint (F W) (X ∪ F U),
      allOn p (F W \ (X ∪ F U))
    let Q := fun S => ∀ U ∈ T, ¬ F U ⊆ S
    let m := probBits p (fun S => X ⊆ S ∧ Q S) / probBits p Q
    let c := ∑ U ∈ D, (allOn p (X ∪ F U) - allOn p X * allOn p (F U))
    |allOn p X - m - c| ≤ 10*allOn p X*
      ((∑ U ∈ N \ D, q U) + (∑ U ∈ D, q U)^2 + ∑ U ∈ D, q U * M U) := by
  intro N q M Q m c
  let t := T.equivFin
  let R := fun i => (t.symm i).val
  let E := fun i => F (R i)
  have hE (i) : (E i).Nonempty := hF _ (t.symm i).property
  have hlist : avoids E = Q := by
    funext S
    apply propext
    constructor
    · intro h U hu
      have hx := h (t ⟨U,hu⟩)
      simpa only [E,R,Equiv.symm_apply_apply] using hx
    exact fun h i => h _ (t.symm i).property
  let A := Finset.univ.filter fun i => R i ∈ D
  have ha (i) (hi : i ∈ A) : ¬ Disjoint (E i) X := hh _ (Finset.mem_filter.mp hi).2
  have hl (i) : (∑ j with j ≠ i ∧ ¬ Disjoint (E j) (X ∪ E i),
      allOn p (E j \ (X ∪ E i))) = M (R i) := by
    let B := T.filter fun W => W ≠ R i ∧ ¬ Disjoint (F W) (X ∪ F (R i))
    have heq : (Finset.univ.filter fun j => j ≠ i ∧ ¬ Disjoint (E j) (X ∪ E i)) =
        Finset.univ.filter fun j => R j ∈ B := by
      ext j
      have hm : R j ∈ T := (t.symm j).property
      have hj : R j ≠ R i ↔ j ≠ i :=
        ⟨fun h he => h (he ▸ rfl),fun h he => h (t.symm.injective (Subtype.ext he))⟩
      simp only [B,Finset.mem_filter,hm,true_and,hj,E]
    rw [heq]
    exact L70_index T B (Finset.filter_subset _ _) (fun U => allOn p (F U \ (X ∪ E i)))
  have hs : (Finset.univ.filter fun i => ¬ Disjoint (E i) X) \ A =
      Finset.univ.filter fun i => R i ∈ N \ D := by
    ext i
    have hm : R i ∈ T := (t.symm i).property
    simp only [A,E,N,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,hm]
  have h₁ : (∑ i ∈ A, (allOn p (X ∪ E i) - allOn p X * allOn p (E i))) = c :=
    L70_index T D hd (fun U => allOn p (X ∪ F U) - allOn p X * allOn p (F U))
  have h₂ : (∑ i ∈ A, allOn p (E i \ X)) = ∑ U ∈ D, q U := L70_index T D hd q
  have h₃ : (∑ i with R i ∈ N \ D, allOn p (E i \ X)) = ∑ U ∈ N \ D, q U :=
    L70_index T (N \ D) (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _)) q
  have h₄ : (∑ i ∈ A, allOn p (E i \ X) * M (R i)) = ∑ U ∈ D, q U * M U :=
    L70_index T D hd (fun U => q U * M U)
  have ht : |allOn p X - probBits p (fun S => X ⊆ S ∧ avoids E S) / probBits p (avoids E)
      - (∑ i ∈ A, (allOn p (X ∪ E i) - allOn p X * allOn p (E i)))| ≤ 10*allOn p X*
        ((∑ i ∈ (Finset.univ.filter fun i => ¬ Disjoint (E i) X) \ A, allOn p (E i \ X)) +
          (∑ i ∈ A, allOn p (E i \ X))^2 +
          ∑ i ∈ A, allOn p (E i \ X) *
            ∑ j with j ≠ i ∧ ¬ Disjoint (E j) (X ∪ E i), allOn p (E j \ (X ∪ E i))) := by
    convert (loss (Block n) p hp T.card E hE X A ha).2.2 using 1 <;> congr!
  simp_rw [hlist,h₁,hs,h₂,h₃,hl,h₄] at ht
  exact ht
theorem L70_product (p : Block n → ℝ) (T : Fam n) (a : ℝ) (ha : 0 ≤ a)
    (hp : ∀ e ∈ T, |2*p e-1| ≤ a) (ht : T.card*a ≤ 1/2) :
    |allOn p T - fair T| ≤ 2*T.card*a*fair T := by
  have h (S : Fam n) (hs : S ⊆ T) :
      |(∏ e ∈ S, 2*p e)-1| ≤ 2*S.card*a := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S he ih =>
      have hs' := Finset.insert_subset_iff.mp hs
      have hh := ih hs'.2
      have hl := le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card hs'.2) : (S.card:ℝ) ≤ T.card) ha) ht
      let z := ∏ e ∈ S, 2*p e
      have hz : |z| ≤ 2 := by
        change |z-1| ≤ _ at hh
        have h1 := abs_add_le (z-1) 1
        rw [sub_add_cancel,abs_of_pos (by norm_num : (0:ℝ)<1)] at h1
        linarith only [h1,hh,hl]
      rw [Finset.prod_insert he,Finset.card_insert_of_notMem he,Nat.cast_add,Nat.cast_one]
      change |2*p e*z-1| ≤ _
      rw [show 2*p e*z-1 = (2*p e-1)*z+(z-1) by ring]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul]
      refine le_trans (add_le_add (mul_le_mul (hp e hs'.1) hz (abs_nonneg _) ha) hh) ?_
      exact le_of_eq (by ring)
  have hh := h T (fun _ he => he)
  rw [Finset.prod_mul_distrib,Finset.prod_const] at hh
  have hf : (∏ e ∈ T, p e) - fair T = ((2:ℝ)^T.card * (∏ e ∈ T, p e) - 1)*fair T := by
    unfold fair pwr
    field_simp
  unfold allOn
  rw [hf,abs_mul,abs_of_nonneg (by unfold fair pwr; positivity : 0 ≤ fair T)]
  exact mul_le_mul_of_nonneg_right hh (by unfold fair pwr; positivity)
theorem L70_approx (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n) (x : Block n → ℝ)
    (hx : ∀ e ∈ free H Finset.univ, |x e| ≤ 1/(powN n (1/100000))^99994) :
    let u := powN n (1/100000)
    let p := fun a => Real.exp (x a) / (1+Real.exp (x a))
    ∀ T ⊆ free H Finset.univ, T.card ≤ 2*b.choose 2 →
      |allOn p T-fair T| ≤ 1/u^90000*fair T := by
  intro u p T hs ht
  have hu : 40000 ≤ u := (L69_scales hn h).1
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  let a := 2/u^99994
  have hp (e) (he : e ∈ T) : |2*p e-1| ≤ a := by
    have hh : |x e| ≤ 1/u^99994 := hx e (hs he)
    have hl := le_trans hh (div_le_self (by norm_num) (one_le_pow₀ hu₁))
    rw [show 2*p e-1 = (Real.exp (x e)-1)/(1+Real.exp (x e)) by unfold p; field_simp; ring,
      abs_div,abs_of_pos (by positivity : 0 < 1+Real.exp (x e))]
    refine le_trans (div_le_self (abs_nonneg _) (by linarith [Real.exp_pos (x e)])) ?_
    refine le_trans (Real.abs_exp_sub_one_le hl) ?_
    unfold a
    rw [show 2/u^99994 = 2*(1/u^99994) by ring]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have ht' : (T.card:ℝ) ≤ 2*u^2 := by
    have hd : d b ≤ u^2 := (L70_scales hn h).1
    exact le_trans (by unfold d; exact_mod_cast ht : (T.card:ℝ) ≤ 2*d b)
      (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hcost : 2*T.card*a ≤ 1/u^90000 := by
    unfold a
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h₁ : 2*T.card*2 ≤ u^3 := by
      have hx' := mul_le_mul_of_nonneg_right (by linarith : 8 ≤ u) (sq_nonneg u)
      rw [pow_succ' u 2]
      linarith only [ht',hx']
    refine le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity)) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hu₁ (by decide)
  have hz : 1/u^90000 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hu₁)
  exact le_trans (L70_product p T a (by unfold a; positivity) hp (by linarith only [hcost,hz]))
    (mul_le_mul_of_nonneg_right hcost (by unfold fair pwr; positivity))
theorem L70_fairUnion (X Y : Fam n) : fair (X ∪ Y) = fair X * fair (Y \ X) := by
  have h₁ := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm] at h₁
  have h₂ := Finset.card_union_add_card_inter X Y
  have h : (X ∪ Y).card = X.card + (Y \ X).card := by omega
  unfold fair pwr
  rw [h,pow_add,div_mul_div_comm,one_mul]
theorem L70_decrease {X Y : Fam n} (hs : X ⊆ Y) : fair Y ≤ fair X :=
  one_div_le_one_div_of_le (by unfold pwr; positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Finset.card_le_card hs))
theorem L70_drift (p : Block n → ℝ) (X Y : Fam n) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : |allOn p X-fair X| ≤ a*fair X)
    (hy : |allOn p Y-fair Y| ≤ a*fair Y)
    (hu : |allOn p (X ∪ Y)-fair (X ∪ Y)| ≤ a*fair (X ∪ Y)) :
    |(allOn p (X ∪ Y) - allOn p X * allOn p Y) - (fair (X ∪ Y) - fair X * fair Y)| ≤
      4*a*fair X * fair (Y \ X) := by
  have hy' : |allOn p Y| ≤ 2*fair (Y \ X) := by
    have hy₀ : 0 ≤ fair Y := by unfold fair pwr; positivity
    have ht := abs_add_le (allOn p Y-fair Y) (fair Y)
    rw [sub_add_cancel,abs_of_nonneg hy₀] at ht
    linarith only [ht,hy,mul_le_mul_of_nonneg_right ha' hy₀,L70_decrease
      (show Y \ X ⊆ Y from Finset.sdiff_subset)]
  have h₁ : |(allOn p X-fair X)*allOn p Y| ≤ a*fair X*(2*fair (Y \ X)) := by
    rw [abs_mul]
    exact mul_le_mul hx hy' (abs_nonneg _) (by unfold fair pwr; positivity)
  have h₂ : |fair X*(allOn p Y-fair Y)| ≤ fair X*(a*fair (Y \ X)) := by
    have h₀ : 0 ≤ fair X := by unfold fair pwr; positivity
    rw [abs_mul,abs_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left (le_trans hy
      (mul_le_mul_of_nonneg_left (L70_decrease Finset.sdiff_subset) ha)) h₀
  rw [L70_fairUnion] at hu
  have h₃ := abs_le.mp hu
  have h₄ := abs_le.mp h₁
  have h₅ := abs_le.mp h₂
  rw [L70_fairUnion,abs_le]
  constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2]
set_option maxHeartbeats 1800000 in
theorem L70_step (loss : BitLoss) (p : Block n → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a < 1)
    (T : Fam n) (F : Block n → Fam n) (hF : ∀ U ∈ T, (F U).Nonempty)
    (X : Fam n) (D : Fam n) (hd : D ⊆ T) (hh : ∀ U ∈ D, ¬ Disjoint (F U) X)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : |allOn p X-fair X| ≤ a*fair X)
    (hy : ∀ U ∈ T, ∀ S ⊆ F U, |allOn p S-fair S| ≤ a*fair S)
    (hu : ∀ U ∈ D, |allOn p (X ∪ F U)-fair (X ∪ F U)| ≤ a*fair (X ∪ F U)) :
    let N := T.filter fun U => ¬ Disjoint (F U) X
    let q := fun U => fair (F U \ X)
    let M := fun U => ∑ W ∈ T with W ≠ U ∧ ¬ Disjoint (F W) (X ∪ F U),
      fair (F W \ (X ∪ F U))
    let Q := fun S => ∀ U ∈ T, ¬ F U ⊆ S
    let m := probBits p (fun S => X ⊆ S ∧ Q S) / probBits p Q
    let c := ∑ U ∈ D, (fair (X ∪ F U) - fair X * fair (F U))
    let R := ∑ U ∈ D, q U
    let S := ∑ U ∈ N \ D, q U
    let L := ∑ U ∈ D, q U * M U
    R ≤ 1 → |m - (fair X - c)| ≤ 100*fair X*(a + S + R^2 + L) := by
  intro N q M Q m c R S L hr
  let w := fun U => allOn p (F U \ X)
  let J := fun U => ∑ W ∈ T with W ≠ U ∧ ¬ Disjoint (F W) (X ∪ F U),
    allOn p (F W \ (X ∪ F U))
  let z := ∑ U ∈ D, (allOn p (X ∪ F U) - allOn p X * allOn p (F U))
  have h₀ (V : Fam n) : 0 ≤ fair V := by unfold fair pwr; positivity
  have hbound (V) (hv : |allOn p V-fair V| ≤ a*fair V) : allOn p V ≤ 2*fair V := by
    linarith only [(abs_le.mp hv).2,mul_le_mul_of_nonneg_right ha' (h₀ V)]
  have hw (U) (h : U ∈ T) : w U ≤ 2*q U := hbound _ (hy U h _ Finset.sdiff_subset)
  have hs (A : Fam n) (hA : A ⊆ T) : (∑ U ∈ A, w U) ≤ 2*∑ U ∈ A, q U := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun U h => hw U (hA h)
  have hM (U) : J U ≤ 2*M U := by
    unfold M
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun W h => hbound _ (hy W (Finset.mem_filter.mp h).1 _
      Finset.sdiff_subset)
  have hl : (∑ U ∈ D, w U*J U) ≤ 4*L := by
    unfold L
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro U h
    refine le_trans (mul_le_mul (hw U (hd h)) (hM U)
      (Finset.sum_nonneg (fun _ _ => L30a_nn p hp _)) (mul_nonneg (by norm_num) (h₀ _))) ?_
    exact le_of_eq (by ring)
  have hq : (∑ U ∈ D, w U)^2 ≤ 4*R^2 := by
    refine le_trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => L30a_nn p hp _))
      (hs D hd) 2) ?_
    change (2*R)^2 ≤ _
    exact le_of_eq (by ring)
  have hS := hs (N \ D) (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ _))
  have e₀ : 0 ≤ S := Finset.sum_nonneg fun _ _ => h₀ _
  have e₁ : 0 ≤ L := Finset.sum_nonneg fun _ _ => mul_nonneg (h₀ _)
    (Finset.sum_nonneg fun _ _ => h₀ _)
  have hdiff : |z-c| ≤ 4*a*fair X := by
    unfold z c
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ U ∈ D, 4*a*fair X*q U := Finset.sum_le_sum fun U h =>
        L70_drift p X (F U) a ha ha' hx (hy U (hd h) _ (fun _ h => h)) (hu U h)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine le_trans (mul_le_mul_of_nonneg_left hr (by unfold fair pwr; positivity)) ?_
        rw [mul_one]
  have happ : |allOn p X - m - z| ≤ 80*fair X*(S+R^2+L) := by
    have hp' : 0 ≤ (∑ U ∈ N \ D, w U)+(∑ U ∈ D, w U)^2+∑ U ∈ D, w U*J U :=
      add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => L30a_nn p hp _) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (L30a_nn p hp _)
          (Finset.sum_nonneg fun _ _ => L30a_nn p hp _))
    have hs' : (∑ U ∈ N \ D, w U) ≤ 2*S := hS
    refine le_trans (L70_apply loss p hp T F hF X D hd hh) ?_
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (hbound _ hx)
      (by norm_num : (0:ℝ) ≤ 10)) (add_le_add (add_le_add hs' hq) hl) hp'
      (by unfold fair pwr; positivity)) ?_
    linarith only [mul_nonneg (h₀ X) e₀]
  have hnn := mul_nonneg (h₀ X) (add_nonneg (add_nonneg e₀ (sq_nonneg R)) e₁)
  rw [abs_le] at happ hdiff hx ⊢
  constructor <;> linarith only [happ.1,happ.2,hdiff.1,hdiff.2,hx.1,hx.2,hnn,
    mul_nonneg ha (h₀ X)]
theorem L70_cut (F S : Fam n) (k : ℕ) (h : (F ∩ S).card ≤ k) :
    fair (F \ S) ≤ pwr k * fair F := by
  have ht := Finset.card_sdiff_add_card_inter F S
  unfold fair pwr
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
theorem L70_del (F : Fam n) (e : Block n) : fair (F \ {e}) ≤ 2*fair F := by
  simpa only [pwr,pow_one] using L70_cut F {e} 1 (le_trans (Finset.card_le_card Finset.inter_subset_right)
    (Finset.card_singleton e).le)
theorem L70_delSub (F E : Fam n) (e : Block n) :
    fair ((F \ {e}) \ (E \ {e})) ≤ 2*fair (F \ E) := by
  refine le_trans (L70_decrease ?_) (L70_del _ e)
  intro x hx
  simp only [Finset.mem_sdiff] at hx ⊢
  tauto
theorem L70_cross (U V W : Block n) (H : Fam n) (e : Block n)
    (hw : W ∈ ordinary b H) :
    let F := fun X => free H X \ {e}
    fair (F W \ (F U ∪ F V)) ≤
      4*(pwr ((U ∩ W).card.choose 2) * pwr ((V ∩ W).card.choose 2) / pwr (b.choose 2)) := by
  intro F
  have hs : (free H W ∩ (free H U ∪ free H V)).card ≤
      (U ∩ W).card.choose 2 + (V ∩ W).card.choose 2 := by
    rw [Finset.inter_union_distrib_left,← L69_pairs,← L69_pairs,Finset.inter_comm (pairs U),
      Finset.inter_comm (pairs V)]
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_)
    · exact Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)
    exact Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)
  have he : F U ∪ F V = (free H U ∪ free H V) \ {e} := by
    ext x
    simp only [F,Finset.mem_sdiff,Finset.mem_union]
    tauto
  rw [he]
  refine le_trans (L70_delSub (free H W) _ e) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (L70_cut _ _ _ hs) (by norm_num : (0:ℝ) ≤ 2)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (L70_cost H W hw).2.2 (by unfold pwr; positivity)) (by norm_num : (0:ℝ) ≤ 2)) ?_
  unfold pwr
  rw [pow_add]
  exact le_of_eq (by ring)
theorem L70_far (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (V : Block n) (hv : V ∈ tests b H) :
    let u := powN n (1/100000)
    (∑ U ∈ ordinary b H with U ≠ V ∧ 3 ≤ (V ∩ U).card,
      fair (free H U \ free H V)) ≤ 2*(u/u^99000) := by
  intro u
  let X := (ordinary b H).filter fun U => U ≠ V ∧ 3 ≤ (V ∩ U).card
  have hc := (L70_card H V hv).1
  have ht : (∑ U ∈ X, pwr ((V ∩ U).card.choose 2)/pwr (b.choose 2)) ≤ u/u^99000 := by
    refine L69_slices hn h V hc 3 99000 (by decide) (by decide) (by decide) X ?_
    intro U hu
    obtain ⟨hu,hne,hd⟩ := Finset.mem_filter.mp hu
    have hc' := (L70_card H U (L70_cost H U hu).1).1
    refine ⟨hc',?_,?_,Or.inl (by decide)⟩
    · exact hd
    by_contra! hi
    have he : V ∩ U = V :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc]; exact hi)
    have he' : V ∩ U = U :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc']; exact hi)
    exact hne (he'.symm.trans he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hu
  have hz := (L70_cost H U (Finset.mem_filter.mp hu).1).2.2
  have hsub : (free H U ∩ free H V).card ≤ (V ∩ U).card.choose 2 := by
    rw [← L69_pairs,Finset.inter_comm (pairs V)]
    exact Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)
  have he := Finset.card_sdiff_add_card_inter (free H U) (free H V)
  calc
    _ ≤ pwr ((V ∩ U).card.choose 2) * fair (free H U) := by
      unfold fair pwr
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        ← pow_add]
      exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
    _ ≤ _ := by
      refine le_trans (mul_le_mul_of_nonneg_left hz (by unfold pwr; positivity)) ?_
      exact le_of_eq (by ring)
theorem L70_reverseE (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n) :
    let u := powN n (1/100000)
    let F := free H
    let N := fun U => ∑ W ∈ exceptional b H with W ≠ U ∧ ¬ Disjoint (F W) (F U), fair (F W \ F U)
    (∑ U ∈ ordinary b H, fair (F U)*N U) ≤
      (∑ W ∈ exceptional b H, fair (F W)) * (2*(u/u^48900)) := by
  intro u F N
  unfold N
  simp_rw [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro W hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (L70_near hn h H W (Finset.mem_filter.mp hw).1)
    (by unfold fair pwr; positivity))
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro U _
  have hiff : (W ≠ U ∧ ¬ Disjoint (F W) (F U)) ↔
      (U ≠ W ∧ ¬ Disjoint (free H U) (free H W)) := by
    unfold F
    simp only [Finset.disjoint_iff_inter_eq_empty,Finset.inter_comm (free H W)]
    constructor <;> exact fun ⟨hne,hd⟩ => ⟨fun h => hne h.symm,hd⟩
  by_cases hh : W ≠ U ∧ ¬ Disjoint (F W) (F U)
  · rw [if_pos hh,if_pos (hiff.mp hh),L70_sym]
  rw [if_neg hh,if_neg (fun h => hh (hiff.mpr h))]
theorem L70_parts (b : ℕ) (H S : Fam n) (hs : S ⊆ tests b H)
    (f : Block n → ℝ) (hf : ∀ W, 0 ≤ f W) :
    (∑ W ∈ S, f W) ≤ (∑ W ∈ S with W ∈ ordinary b H, f W) +
      ∑ W ∈ S with W ∈ exceptional b H, f W := by
  have ht : S.filter (fun W => ¬ W ∈ ordinary b H) ⊆ S.filter
      (fun W => W ∈ exceptional b H) := by
    intro W hw
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hw,by by_contra h; exact he (Finset.mem_sdiff.mpr ⟨hs hw,h⟩)⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun W => W ∈ ordinary b H) f]
  exact add_le_add (le_refl _) (Finset.sum_le_sum_of_subset_of_nonneg ht (fun W _ _ => hf W))
theorem L70_mono (H : Fam n) (e : Block n) (U V : Block n)
    (hh : ¬ Disjoint (free H U \ {e}) (free H V \ {e})) :
    ¬ Disjoint (free H U) (free H V) := by
  obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp hh
  exact Finset.not_disjoint_iff.mpr ⟨a,(Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp hb).1⟩
theorem L70_link (U V W : Block n) (H : Fam n) (e : Block n)
    (hh : ¬ Disjoint (free H W \ {e}) ((free H U \ {e}) ∪ (free H V \ {e}))) :
    2 ≤ ((U ∪ V) ∩ W).card := by
  obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp hh
  have hw := Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
  have ht : a ⊆ U ∪ V := by
    rcases Finset.mem_union.mp hb with h|h
    · exact Finset.Subset.trans (Finset.mem_powersetCard.mp
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).1 Finset.subset_union_left
    exact Finset.Subset.trans (Finset.mem_powersetCard.mp
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).1 Finset.subset_union_right
  rw [← hw.2]
  exact Finset.card_le_card fun a ha => Finset.mem_inter.mpr ⟨ht ha,hw.1 ha⟩
theorem L70_jointDrop (A B C : Fam n) (he : (B ∩ A).card ≤ 1) :
    fair (B \ A) * fair (C \ (A ∪ B)) ≤
      2*fair (C \ A) * fair (B \ C) := by
  have hd : (B \ C) \ A = (B \ A) \ (C \ A) := by
    ext x
    simp only [Finset.mem_sdiff]
    tauto
  have hc : C \ (A ∪ B) = (C \ A) \ (B \ A) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  rw [hc,L70_sym,← hd,mul_comm (2:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold fair pwr; positivity)
  simpa only [pwr,pow_one] using L70_cut (B \ C) A 1 (le_trans (Finset.card_le_card
    (Finset.inter_subset_inter Finset.sdiff_subset (fun _ h => h))) he)
theorem L70_doubleE (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (U : Block n) (hu : U ∈ ordinary b H) (e : Block n) (D : Fam n)
    (hd : ∀ V ∈ D, V ∈ ordinary b H ∧ V ≠ U ∧ ¬ Disjoint (free H V) (free H U) ∧
      (U ∩ V).card ≤ 2) :
    let u := powN n (1/100000)
    let F := fun W => free H W \ {e}
    let E := exceptional b H
    let K := fun V => ∑ W ∈ E with W ≠ V ∧ ¬ Disjoint (free H W) (free H V),
      fair (free H W \ free H V)
    (∑ V ∈ D, fair (F V \ F U) *
      ∑ W ∈ E with ¬ Disjoint (free H W) (free H U), fair (F W \ (F U ∪ F V))) ≤
      K U * (32*(u/u^48900)) := by
  intro u F E K
  let A := E.filter fun W => ¬ Disjoint (free H W) (free H U)
  have hdiff (W) (hw : W ∈ E) (V) (hv : V ∈ ordinary b H) : V ≠ W :=
    fun he => (Finset.mem_sdiff.mp hv).2 (he.symm ▸ hw)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he : (E.filter (fun W => W ≠ U ∧ ¬ Disjoint (free H W) (free H U))) = A := by
    ext W
    simp only [A,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun he => hdiff W h.1 U hu he.symm,h.2⟩⟩
  unfold K
  rw [he,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro W hw
  have hw' := (Finset.mem_filter.mp hw).1
  let B := (ordinary b H).filter fun V => V ≠ W ∧ ¬ Disjoint (free H V) (free H W)
  have hne : (∑ V ∈ B, fair (free H V \ free H W)) ≤ 2*(u/u^48900) :=
    L70_near hn h H W (Finset.mem_filter.mp hw').1
  let C := D.filter fun V => ¬ Disjoint (free H V) (free H W)
  have hs : C ⊆ B := by
    intro V hv
    obtain ⟨hv,hh⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(hd V hv).1,hdiff W hw' V (hd V hv).1,hh⟩
  have h₁ : (∑ V ∈ D, fair (free H V \ free H U)) ≤ 2*(u/u^48900) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun V _ _ => by unfold fair pwr; positivity)) (L70_near hn h H U (Finset.mem_sdiff.mp hu).1)
    intro V hv
    obtain ⟨hv,hne,hh,_⟩ := hd V hv
    exact Finset.mem_filter.mpr ⟨hv,hne,hh⟩
  have h₂ : (∑ V ∈ C, fair (free H V \ free H W)) ≤ 2*(u/u^48900) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; unfold fair pwr; positivity)) hne
  have h₃ : (∑ V ∈ D, fair (F V \ F W)) ≤ 8*(u/u^48900) := by
    have hh : (∑ V ∈ D, fair (free H V \ free H W)) ≤ 4*(u/u^48900) := by
      calc
        _ ≤ ∑ V ∈ D, (fair (free H V \ free H U) +
            if ¬ Disjoint (free H V) (free H W) then fair (free H V \ free H W) else 0) := by
          apply Finset.sum_le_sum
          intro V _
          split
          · linarith only [show 0 ≤ fair (free H V \ free H U) by unfold fair pwr; positivity]
          rename_i hh
          have he : free H V \ free H W = free H V := by
            ext x
            simp only [Finset.mem_sdiff]
            exact ⟨fun h => h.1,fun h => ⟨h,Finset.disjoint_left.mp (by by_contra hf; exact hh hf : Disjoint
              (free H V) (free H W)) h⟩⟩
          rw [he,add_zero]
          exact L70_decrease Finset.sdiff_subset
        _ ≤ _ := by
          rw [Finset.sum_add_distrib,← Finset.sum_filter]
          refine le_trans (add_le_add h₁ h₂) ?_
          exact le_of_eq (by ring)
    refine le_trans (Finset.sum_le_sum (fun V _ => L70_delSub (free H V) (free H W) e)) ?_
    rw [← Finset.mul_sum]
    linarith only [hh]
  have hw₀ : 0 ≤ fair (free H W \ free H U) := by unfold fair pwr; positivity
  calc
    _ ≤ ∑ V ∈ D, 2*fair (F W \ F U)*fair (F V \ F W) := by
      apply Finset.sum_le_sum
      intro V hv
      apply L70_jointDrop
      have hs : F V ∩ F U ⊆ pairs V ∩ pairs U := by
        apply Finset.inter_subset_inter
        · exact Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset
        exact Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset
      refine le_trans (Finset.card_le_card hs) ?_
      rw [Finset.inter_comm,L69_pairs]
      exact le_trans (Nat.choose_le_choose _ (hd V hv).2.2.2) (by decide)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (L70_delSub (free H W) (free H U) e) (by norm_num : (0:ℝ) ≤ 2)) h₃
        (Finset.sum_nonneg (by intros; unfold fair pwr; positivity))
          (by positivity)) ?_
      exact le_of_eq (by ring)
set_option maxHeartbeats 1400000 in
theorem L70_inner (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (U V : Block n) (hu : U ∈ ordinary b H) (hv : V ∈ ordinary b H)
    (hd : (U ∩ V).card ≤ 2) (e : Block n) (T : Fam n)
    (ht : T ⊆ tests b H) (hno : U ∉ T) :
    let u := powN n (1/100000)
    let F := fun W => free H W \ {e}
    let K := fun V => ∑ W ∈ exceptional b H with W ≠ V ∧ ¬ Disjoint (free H W) (free H V),
      fair (free H W \ free H V)
    (∑ W ∈ T with W ≠ V ∧ ¬ Disjoint (F W) (F U ∪ F V), fair (F W \ (F U ∪ F V))) ≤
      4*(6*u/u^40000) + (2*K V + (∑ W ∈ exceptional b H with ¬ Disjoint (free H W)
        (free H U), fair (F W \ (F U ∪ F V)))) := by
  intro u F K
  let S := T.filter fun W => W ≠ V ∧ ¬ Disjoint (F W) (F U ∪ F V)
  let f := fun W => fair (F W \ (F U ∪ F V))
  have hf (W) : 0 ≤ f W := by unfold f fair pwr; positivity
  have hs : S ⊆ tests b H := Finset.Subset.trans (Finset.filter_subset _ _) ht
  refine le_trans (L70_parts b H S hs f hf) (add_le_add ?_ ?_)
  · let X := S.filter fun W => W ∈ ordinary b H
    have hx (W) (hw : W ∈ X) : W.card = b ∧ W ≠ U ∧ W ≠ V ∧ 2 ≤ ((U ∪ V) ∩ W).card := by
      obtain ⟨hw,_⟩ := Finset.mem_filter.mp hw
      obtain ⟨ht',hne,hh⟩ := Finset.mem_filter.mp hw
      exact ⟨(L70_card H W (hs hw)).1,fun he => hno (he ▸ ht'),hne,L70_link U V W H e hh⟩
    have hc := L70_two hn h U V (L70_card H U (Finset.mem_sdiff.mp hu).1).1
      (L70_card H V (Finset.mem_sdiff.mp hv).1).1 hd X hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun W hw => L70_cross U V W H e (Finset.mem_filter.mp hw).2
  let B := S.filter fun W => W ∈ exceptional b H
  let C := B.filter fun W => ¬ Disjoint (free H W) (free H U)
  let A := B.filter fun W => ¬ ¬ Disjoint (free H W) (free H U)
  have hc : C ⊆ (exceptional b H).filter
      (fun W => ¬ Disjoint (free H W) (free H U)) :=
    fun W hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2,
      (Finset.mem_filter.mp hw).2⟩
  have ha : A ⊆ (exceptional b H).filter
      (fun W => W ≠ V ∧ ¬ Disjoint (free H W) (free H V)) := by
    intro W hw
    obtain ⟨hw,hh⟩ := Finset.mem_filter.mp hw
    obtain ⟨hw,hE⟩ := Finset.mem_filter.mp hw
    obtain ⟨_,hne,hS⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨hE,hne,L70_mono H e W V ?_⟩
    rw [Finset.disjoint_union_right] at hS
    exact fun hd => hh (L70_mono H e W U (fun h => hS ⟨h,hd⟩))
  have he : (∑ W ∈ B, f W) = (∑ W ∈ A, f W) + ∑ W ∈ C, f W := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not B
      (fun W => ¬ Disjoint (free H W) (free H U)) f).symm
  rw [he]
  refine add_le_add ?_ (Finset.sum_le_sum_of_subset_of_nonneg hc (fun W _ _ => hf W))
  unfold K
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ha
    (fun W _ _ => by unfold fair pwr; positivity))
  apply Finset.sum_le_sum
  intro W hw
  have hwd : Disjoint (F W) (F U) := by
    have hh := (Finset.mem_filter.mp hw).2
    by_contra h
    exact hh (L70_mono H e W U h)
  refine le_trans (L70_decrease ?_) (L70_delSub (free H W) (free H V) e)
  intro x hx
  obtain ⟨hx,hv⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨hx,fun hh => (Finset.mem_union.mp hh).elim
    (Finset.disjoint_left.mp hwd hx) hv⟩
set_option maxHeartbeats 1600000 in
theorem L70_rsl (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (U : Block n) (hu : U ∈ ordinary b H) (e : Block n) (T : Fam n)
    (ht : T ⊆ tests b H) (hno : U ∉ T) :
    let u := powN n (1/100000)
    let K := fun V => ∑ W ∈ exceptional b H with W ≠ V ∧ ¬ Disjoint (free H W) (free H V),
      fair (free H W \ free H V)
    let G := fun U => ∑ V ∈ ordinary b H with V ≠ U ∧ ¬ Disjoint (free H V) (free H U),
      fair (free H V \ free H U) * K V
    let F := fun W => free H W \ {e}
    let N := T.filter fun W => ¬ Disjoint (F W) (F U)
    let D := N.filter fun W => W ∈ ordinary b H ∧ (U ∩ W).card ≤ 2
    let q := fun V => fair (F V \ F U)
    let M := fun V => ∑ W ∈ T with W ≠ V ∧ ¬ Disjoint (F W) (F U ∪ F V),
      fair (F W \ (F U ∪ F V))
    (∑ V ∈ D, q V) ≤ 4*(u/u^48900) ∧
    (∑ V ∈ N \ D, q V) ≤ 4*(u/u^99000) + 2*K U ∧
    (∑ V ∈ D, q V*M V) ≤ 4*(6*u/u^40000) * (4*(u/u^48900)) +
      (4*G U + K U * (32*(u/u^48900))) := by
  intro u K G F N D q M
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 40000)
    (L69_scales hn h).1
  have hd (V) (hv : V ∈ D) : V ∈ ordinary b H ∧ V ≠ U ∧ ¬ Disjoint (free H V) (free H U) ∧
      (U ∩ V).card ≤ 2 := by
    obtain ⟨hv,ho,hh⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
    exact ⟨ho,fun he => hno (he ▸ hv),L70_mono H e V U hv',hh⟩
  have hsub : D ⊆ (ordinary b H).filter
      (fun V => V ≠ U ∧ ¬ Disjoint (free H V) (free H U)) := by
    intro V hv
    obtain ⟨ho,hv,hv',_⟩ := hd V hv
    exact Finset.mem_filter.mpr ⟨ho,hv,hv'⟩
  have hq (V) : 0 ≤ q V := by unfold q fair pwr; positivity
  have hK (V) : 0 ≤ K V := Finset.sum_nonneg (by intros; unfold fair pwr; positivity)
  have hs (A B : Fam n) (hs : A ⊆ B) :
      (∑ V ∈ A, q V) ≤ 2*∑ V ∈ B, fair (free H V \ free H U) := by
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs
      (by intros; unfold fair pwr; positivity))
    exact Finset.sum_le_sum fun V _ => L70_delSub _ _ _
  have hr : (∑ V ∈ D, q V) ≤ 4*(u/u^48900) := by
    refine le_trans (hs _ _ hsub) (le_trans (mul_le_mul_of_nonneg_left
      (L70_near hn h H U (Finset.mem_sdiff.mp hu).1) (by norm_num : (0:ℝ) ≤ 2)) ?_)
    exact le_of_eq (by ring)
  refine ⟨hr,?_,?_⟩
  · have hx : N \ D ⊆ tests b H := Finset.Subset.trans Finset.sdiff_subset
      (Finset.Subset.trans (Finset.filter_subset _ _) ht)
    refine le_trans (L70_parts b H (N \ D) hx q hq) (add_le_add ?_ ?_)
    · refine le_trans (hs _ _ ?_) (le_trans (mul_le_mul_of_nonneg_left
        (L70_far hn h H U (Finset.mem_sdiff.mp hu).1) (by norm_num : (0:ℝ) ≤ 2)) ?_)
      · intro V hv
        obtain ⟨hv,ho⟩ := Finset.mem_filter.mp hv
        obtain ⟨hv,hn⟩ := Finset.mem_sdiff.mp hv
        have hv' := (Finset.mem_filter.mp hv).1
        refine Finset.mem_filter.mpr ⟨ho,fun he => hno (he ▸ hv'),?_⟩
        by_contra! hl
        exact hn (Finset.mem_filter.mpr ⟨hv,ho,by omega⟩)
      exact le_of_eq (by ring)
    apply hs
    intro V hv
    obtain ⟨hv,ho⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1
    exact Finset.mem_filter.mpr ⟨ho,fun he => hno (he ▸ hv),L70_mono H e V U hv'⟩
  let f := fun V => ∑ W ∈ exceptional b H with ¬ Disjoint (free H W) (free H U),
    fair (F W \ (F U ∪ F V))
  calc
    _ ≤ ∑ V ∈ D, (4*(6*u/u^40000)*q V + (4*(fair (free H V \ free H U)*K V) + q V*f V)) := by
      apply Finset.sum_le_sum
      intro V hv
      obtain ⟨ho,_,_,hl⟩ := hd V hv
      have hx : M V ≤ 4*(6*u/u^40000) + (2*K V + f V) :=
        L70_inner hn h H U V hu ho hl e T ht hno
      have hc : q V ≤ 2*fair (free H V \ free H U) := L70_delSub _ _ _
      linarith only [mul_le_mul_of_nonneg_left hx (hq V),
        mul_le_mul_of_nonneg_right hc (hK V)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left hr (by positivity)) (add_le_add ?_
        (L70_doubleE hn h H U hu e D hd))
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun V _ _ => mul_nonneg (by unfold fair pwr; positivity) (hK V))) (by norm_num)
theorem L70_rates {u R S L K G : ℝ} (hu : 40000 ≤ u) (hr₀ : 0 ≤ R) (hk : 0 ≤ K)
    (hg : 0 ≤ G) (hr : R ≤ 4*(u/u^48900)) (hs : S ≤ 4*(u/u^99000) + 2*K)
    (hl : L ≤ 4*(6*u/u^40000) * (4*(u/u^48900)) + (4*G + K * (32*(u/u^48900)))) :
    R ≤ 1 ∧ (1/u^90000 + S + R^2 + L) ≤ 1/u^85000 + 40*(K+G) := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have h₁ : u/u^48900 ≤ 1/u^48000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
    exact pow_le_pow_right₀ hu₁ (by decide)
  have h₂ : u/u^99000 ≤ 1/u^86000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
    exact pow_le_pow_right₀ hu₁ (by decide)
  have h₃ : 1/u^90000 ≤ 1/u^86000 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hu₁ (by decide))
  have h₄ : (u/u^40000)*(u/u^48900) ≤ 1/u^86000 := by
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_two,
      ← pow_add,← pow_add]
    exact pow_le_pow_right₀ hu₁ (by decide)
  have h₅ : 1/u^48000 ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (le_trans (by linarith : 4 ≤ u) (le_trans (pow_one u).symm.le (pow_le_pow_right₀ hu₁ (by decide))))
  have hx : R^2 ≤ 16*(1/u^86000) := by
    refine le_trans (pow_le_pow_left₀ hr₀ (le_trans hr
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))) 2) ?_
    rw [mul_pow,one_div_pow,← pow_mul,show (4:ℝ)^2 = 16 by norm_num]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hu₁ (by decide))) (by norm_num)
  have hy : 117*(1/u^86000) ≤ 1/u^85000 := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 117 ≤ u) (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hu₁ (by decide)
  refine ⟨by linarith only [hr,h₁,h₅],?_⟩
  rw [mul_div_assoc 6 u] at hl
  linarith only [hs,hl,h₂,h₃,h₄,hx,hy,hg,hk,
    mul_le_mul_of_nonneg_left (le_trans h₁ h₅) hk]
set_option maxHeartbeats 2000000 in
theorem L70_one (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (U : Block n) (hu : U ∈ ordinary b H) (e : Block n) (T : Fam n)
    (ht : T ⊆ tests b H) (hno : U ∉ T) (hF : ∀ V ∈ T, (free H V \ {e}).Nonempty)
    (loss : BitLoss) (p : Block n → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a < 1)
    (ha : ∀ X ⊆ free H Finset.univ, X.card ≤ 2*b.choose 2 →
      |allOn p X-fair X| ≤ 1/(powN n (1/100000))^90000*fair X) :
    let u := powN n (1/100000)
    let K := fun V => ∑ W ∈ exceptional b H with W ≠ V ∧ ¬ Disjoint (free H W) (free H V),
      fair (free H W \ free H V)
    let G := fun U => ∑ V ∈ ordinary b H with V ≠ U ∧ ¬ Disjoint (free H V) (free H U),
      fair (free H V \ free H U) * K V
    let F := fun W => free H W \ {e}
    let N := T.filter fun W => ¬ Disjoint (F W) (F U)
    let D := N.filter fun W => W ∈ ordinary b H ∧ (U ∩ W).card ≤ 2
    let q := fun V => fair (F V \ F U)
    let M := fun V => ∑ W ∈ T with W ≠ V ∧ ¬ Disjoint (F W) (F U ∪ F V),
      fair (F W \ (F U ∪ F V))
    let Q := fun S => ∀ V ∈ T, ¬ F V ⊆ S
    let m := probBits p (fun S => F U ⊆ S ∧ Q S) / probBits p Q
    let c := ∑ V ∈ D, (fair (F U ∪ F V) - fair (F U) * fair (F V))
    |m - (fair (F U) - c)| ≤ 200*fair (free H U)*(1/u^85000+40*(K U+G U)) := by
  intro u K G F N D q M Q m c
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hK (V) : 0 ≤ K V := Finset.sum_nonneg (by intros; unfold fair pwr; positivity)
  have hg : 0 ≤ G U := Finset.sum_nonneg fun V _ =>
    mul_nonneg (by unfold fair pwr; positivity) (hK V)
  obtain ⟨hr,hs,hl⟩ := L70_rsl hn h H U hu e T ht hno
  have hr₀ : 0 ≤ ∑ V ∈ D, q V := Finset.sum_nonneg (by intros; unfold q fair pwr; positivity)
  obtain ⟨hr',hbound⟩ := L70_rates hh hr₀ (hK U) hg hr hs hl
  have hsub (V) : F V ⊆ free H Finset.univ :=
    Finset.Subset.trans Finset.sdiff_subset (L70_free H V)
  have hc (V) (hv : V ∈ tests b H) : (F V).card ≤ b.choose 2 :=
    le_trans (Finset.card_le_card Finset.sdiff_subset) (L70_card H V hv).2
  have hU := hc U (Finset.mem_sdiff.mp hu).1
  have hd : D ⊆ T := Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  refine le_trans (L70_step loss p hp T F hF (F U) D hd (fun V hv =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2) (1/u^90000) (by positivity)
    (div_le_self (by norm_num) (one_le_pow₀ hu₁)) (ha _ (hsub U) (by omega)) ?_ ?_ hr') ?_
  · intro V hv S hv'
    have h := le_trans (Finset.card_le_card hv') (hc V (ht hv))
    exact ha _ (Finset.Subset.trans hv' (hsub V)) (by omega)
  · intro V hv
    have h := hc V (ht (hd hv))
    have hl := Finset.card_union_le (F U) (F V)
    exact ha _ (Finset.union_subset (hsub U) (hsub V)) (by omega)
  refine le_trans (mul_le_mul_of_nonneg_left hbound (by unfold fair pwr; positivity)) ?_
  have hd' : 100*fair (F U) ≤ 200*fair (free H U) := by
    unfold F
    linarith only [L70_del (free H U) e]
  exact mul_le_mul_of_nonneg_right hd' (by have := hK U; positivity)
theorem L70_avoidPos (T : Fam n) (F : Block n → Fam n)
    (hF : ∀ V ∈ T, (F V).Nonempty) (p : Block n → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a < 1) :
    0 < probBits p (fun S => ∀ V ∈ T, ¬ F V ⊆ S) := by
  unfold probBits
  apply Finset.sum_pos'
  · exact fun R _ => mul_nonneg (L30a_nn p hp R)
      (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2.le)
  refine ⟨∅, ?_, ?_⟩
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    intro V hv hs
    obtain ⟨e,he⟩ := hF V hv
    exact Finset.notMem_empty e (hs he)
  · unfold allOn
    rw [Finset.prod_empty,one_mul]
    exact Finset.prod_pos fun e _ => sub_pos.mpr (hp e).2
theorem L70_append (T : Fam n) (F : Block n → Fam n)
    (p : Block n → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a < 1) (U : Block n)
    (hF : ∀ V ∈ T, (F V).Nonempty) :
    let Q := fun S => ∀ V ∈ T, ¬ F V ⊆ S
    let m := probBits p (fun S => F U ⊆ S ∧ Q S) / probBits p Q
    let Z := probBits p (fun S => ∀ V ∈ insert U T, ¬ F V ⊆ S)
    Z = (1-m)*probBits p Q ∧ 0 ≤ 1-m ∧ 1-m ≤ 1 ∧ m ≤ allOn p (F U) := by
  intro Q m Z
  have ht : 0 < probBits p Q := L70_avoidPos T F hF p hp
  have hnn (P : Fam n → Prop) : 0 ≤ probBits p P := Finset.sum_nonneg fun R _ =>
    mul_nonneg (L30a_nn p hp R) (Finset.prod_nonneg fun e _ => sub_nonneg.mpr (hp e).2.le)
  have he : Z = (1-m)*probBits p Q := by
    unfold m
    rw [sub_mul,one_mul,div_mul_cancel₀ _ ht.ne']
    unfold Z Q probBits
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hh : F U ⊆ S <;> simp [hh]
  have hx : 0 ≤ m := div_nonneg (hnn _) ht.le
  refine ⟨he,?_,by linarith only [hx],?_⟩
  · apply le_of_mul_le_mul_right _ ht
    rw [zero_mul,← he]
    exact hnn _
  unfold m
  rw [div_le_iff₀ ht,L30a_force]
  apply mul_le_mul_of_nonneg_left _ (L30a_nn p hp _)
  apply L30a_mono p hp
  intro S h V hv hs
  apply h V hv
  intro a ha
  simp only [Finset.mem_union]
  exact Or.inl (hs ha)
set_option maxHeartbeats 1600000 in
theorem L70_chain (T S : Fam n) (F : Block n → Fam n) (w : Block n → ℝ)
    (p q : Block n → ℝ) (hp : ∀ a, 0 ≤ p a ∧ p a < 1) (hq : ∀ a, 0 ≤ q a ∧ q a < 1)
    (hF : ∀ U ∈ T, (F U).Nonempty) (hs : S ⊆ T) :
    let Q := fun A : Fam n => fun R => ∀ V ∈ A, ¬ F V ⊆ R
    let m := fun (p : Block n → ℝ) U A =>
      probBits p (fun R => F U ⊆ R ∧ Q A R) / probBits p (Q A)
    (∀ U ∈ T \ S, ∀ A ⊆ T, U ∉ A → |m p U A-m q U A| ≤ w U) →
    |probBits p (Q T)/probBits p (Q S) - probBits q (Q T)/probBits q (Q S)| ≤
      ∑ U ∈ T \ S, w U := by
  intro Q m hstep
  let r := fun (p : Block n → ℝ) A => probBits p (Q A)/probBits p (Q S)
  have aux (A : Fam n) (ha : A ⊆ T \ S) :
      |r p (A ∪ S) - r q (A ∪ S)| ≤ ∑ U ∈ A, w U := by
    induction A using Finset.induction_on with
    | empty =>
      have h₁ : 0 < probBits p (Q S) := L70_avoidPos S F (fun V h => hF V (hs h)) p hp
      have h₂ : 0 < probBits q (Q S) := L70_avoidPos S F (fun V h => hF V (hs h)) q hq
      simp [r,div_self h₁.ne',div_self h₂.ne']
    | @insert U A hu ih =>
      obtain ⟨hu',ha⟩ := Finset.insert_subset_iff.mp ha
      have ht : A ∪ S ⊆ T :=
        Finset.union_subset (Finset.Subset.trans ha Finset.sdiff_subset) hs
      have hf (V) (hv : V ∈ A ∪ S) := hF V (ht hv)
      have hu'' : U ∉ A ∪ S := by
        intro h
        exact (Finset.mem_union.mp h).elim hu (Finset.mem_sdiff.mp hu').2
      have hx := hstep U hu' (A ∪ S) ht hu''
      have hr : |r q (A ∪ S)| ≤ 1 := by
        have hc : 0 < probBits q (Q S) := L70_avoidPos S F (fun V h => hF V (hs h)) q hq
        have hd : 0 < probBits q (Q (A ∪ S)) := L70_avoidPos _ F hf q hq
        unfold r
        rw [abs_of_pos (div_pos hd hc),div_le_one hc]
        exact L30a_mono q hq (fun R h V hv => h V (Finset.mem_union.mpr (Or.inr hv)))
      have he (a : Block n → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x < 1) :
          r a (insert U (A ∪ S)) = (1-m a U (A ∪ S))*r a (A ∪ S) := by
        have h : probBits a (Q (insert U (A ∪ S))) =
            (1-m a U (A ∪ S))*probBits a (Q (A ∪ S)) := (L70_append _ F a ha U hf).1
        unfold r
        rw [h,mul_div_assoc]
      have ha' : |1-m p U (A ∪ S)| ≤ 1 := by
        obtain ⟨_,hs,ht,_⟩ := L70_append _ F p hp U hf
        rw [abs_of_nonneg hs]
        exact ht
      rw [Finset.insert_union,he p hp,he q hq,Finset.sum_insert hu]
      have hid (a b c d : ℝ) : (1-a)*c-(1-b)*d = -(a-b)*d + (1-a)*(c-d) := by ring
      rw [hid]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul,abs_neg,abs_mul]
      exact add_le_add (le_trans (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
        (by rw [mul_one]; exact hx)) (le_trans (mul_le_mul_of_nonneg_right ha' (abs_nonneg _))
          (by rw [one_mul]; exact ih ha))
  have h := aux (T \ S) (fun _ h => h)
  rw [Finset.sdiff_union_of_subset hs] at h
  exact h
set_option maxHeartbeats 2200000 in
theorem L70_compareStep (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (loss : BitLoss) (e : Block n) (U : Block n) (hu : U ∈ tests b H) (T : Fam n)
    (ht : T ⊆ tests b H) (hno : U ∉ T) (hF : ∀ V ∈ T, (free H V \ {e}).Nonempty)
    (x : Block n → ℝ) (hx : ∀ a ∈ free H Finset.univ, |x a| ≤ 1/(powN n (1/100000))^99994) :
    let u := powN n (1/100000)
    let K := fun V => ∑ W ∈ exceptional b H with W ≠ V ∧ ¬ Disjoint (free H W) (free H V),
      fair (free H W \ free H V)
    let G := fun U => ∑ V ∈ ordinary b H with V ≠ U ∧ ¬ Disjoint (free H V) (free H U),
      fair (free H V \ free H U) * K V
    let w := fun U => if U ∈ ordinary b H
      then 400*fair (free H U)*(1/u^85000+40*(K U+G U)) else 8*fair (free H U)
    let p := fun a => Real.exp (x a) / (1+Real.exp (x a))
    let q := fun _ : Block n => (1:ℝ)/2
    let F := fun W => free H W \ {e}
    let Q := fun S => ∀ V ∈ T, ¬ F V ⊆ S
    let m := fun r => probBits r (fun S => F U ⊆ S ∧ Q S) / probBits r Q
    |m p - m q| ≤ w U := by
  intro u K G w p q F Q m
  have hp (a) : 0 ≤ p a ∧ p a < 1 := by
    unfold p
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have hq (a) : 0 ≤ q a ∧ q a < 1 := by norm_num [q]
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hf (S : Fam n) : allOn q S = fair S := by simp [allOn,q,fair,pwr,div_pow]
  have ha : ∀ X ⊆ free H Finset.univ, X.card ≤ 2*b.choose 2 →
      |allOn q X - fair X| ≤ 1/u^90000 * fair X := by
    intro X _ _
    rw [hf,sub_self,abs_zero]
    unfold fair pwr
    positivity
  have h₁ := L70_approx hn h H x hx
  let R := 1/u^85000+40*(K U+G U)
  unfold w
  split
  next ho =>
    let N := T.filter fun W => ¬ Disjoint (F W) (F U)
    let D := N.filter fun W => W ∈ ordinary b H ∧ (U ∩ W).card ≤ 2
    let c := ∑ V ∈ D, (fair (F U ∪ F V) - fair (F U) * fair (F V))
    have hp' : |m p - (fair (F U)-c)| ≤ 200*fair (free H U)*R :=
      L70_one hn h H U ho e T ht hno hF loss p hp h₁
    have hq' : |m q - (fair (F U)-c)| ≤ 200*fair (free H U)*R :=
      L70_one hn h H U ho e T ht hno hF loss q hq ha
    refine le_trans (abs_sub_le _ (fair (F U)-c) _) ?_
    rw [abs_sub_comm _ (m q)]
    refine le_trans (add_le_add hp' hq') ?_
    unfold R
    exact le_of_eq (by ring)
  next ho =>
    have h₂ : F U ⊆ free H Finset.univ := Finset.Subset.trans
      Finset.sdiff_subset (L70_free H U)
    have hc : (F U).card ≤ b.choose 2 := le_trans
      (Finset.card_le_card Finset.sdiff_subset) (L70_card H U hu).2
    have h₃ : |allOn p (F U) - fair (F U)| ≤ 1/u^90000*fair (F U) :=
      h₁ (F U) h₂ (by omega)
    have h₄ : 1/u^90000 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hu₁)
    have h₅ : 0 ≤ fair (F U) := by unfold fair pwr; positivity
    have h₆ : fair (F U) ≤ 2*fair (free H U) := L70_del _ _
    have hp' : 1-m p ≤ 1 ∧ m p ≤ allOn p (F U) := (L70_append T F p hp U hF).2.2
    have hq' : 1-m q ≤ 1 ∧ m q ≤ allOn q (F U) := (L70_append T F q hq U hF).2.2
    rw [hf] at hq'
    rw [abs_le]
    constructor <;> linarith only [hp'.1,hp'.2,hq'.1,hq'.2,(abs_le.mp h₃).2,
      mul_le_mul_of_nonneg_right h₄ h₅,h₆,h₅]
set_option maxHeartbeats 1800000 in
theorem L70_ratio (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (loss : BitLoss) (e : Block n) (x : Block n → ℝ)
    (hx : ∀ a ∈ free H Finset.univ, |x a| ≤ 1/(powN n (1/100000))^99994) :
    let u := powN n (1/100000)
    let Q := fun S : Fam n => ∀ U ∈ tests b H, ¬ free H U ⊆ S
    let A := fun (e : Block n) (S : Fam n) => ∀ U ∈ tests b H, e ∉ free H U → ¬ free H U ⊆ S
    let r := fun (p : Block n → ℝ) (e : Block n) =>
      probBits p (fun S => Q (insert e S)) / probBits p (A e)
    let K := fun V => ∑ W ∈ exceptional b H with W ≠ V ∧ ¬ Disjoint (free H W) (free H V),
      fair (free H W \ free H V)
    let G := fun U => ∑ V ∈ ordinary b H with V ≠ U ∧ ¬ Disjoint (free H V) (free H U),
      fair (free H V \ free H U) * K V
    let w := fun U => if U ∈ ordinary b H
      then 400*fair (free H U)*(1/u^85000+40*(K U+G U)) else 8*fair (free H U)
    let p := fun a => Real.exp (x a) / (1+Real.exp (x a))
    let q := fun _ : Block n => (1:ℝ)/2
    |r p e-r q e| ≤ ∑ U ∈ tests b H with e ∈ free H U, w U := by
  intro u Q A r K G w p q
  let F := fun W => free H W \ {e}
  let T := tests b H
  let S := T.filter (fun U => e ∉ free H U)
  let L := fun B : Fam n => fun R => ∀ V ∈ B, ¬ F V ⊆ R
  have he (R : Fam n) (V : Block n) : free H V ⊆ insert e R ↔ F V ⊆ R := by
    constructor
    · intro h a ha
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp ha
      exact (Finset.mem_insert.mp (h ha)).resolve_left (fun h => hb (Finset.mem_singleton.mpr h))
    intro h a ha
    by_cases hx : a = e
    · exact Finset.mem_insert.mpr (Or.inl hx)
    exact Finset.mem_insert_of_mem (h (Finset.mem_sdiff.mpr
      ⟨ha,fun h => hx (Finset.mem_singleton.mp h)⟩))
  have hQ : (fun R => Q (insert e R)) = L T := by
    funext R
    simp only [Q,L,T,he]
  have hA : A e = L S := by
    funext R
    apply propext
    constructor
    · intro h V hv hs
      obtain ⟨hv,hn⟩ := Finset.mem_filter.mp hv
      exact h V hv hn fun a ha => hs (Finset.mem_sdiff.mpr
        ⟨ha,fun h => hn ((Finset.mem_singleton.mp h) ▸ ha)⟩)
    exact fun h V hv hn hs => h V (Finset.mem_filter.mpr ⟨hv,hn⟩)
      (Finset.Subset.trans Finset.sdiff_subset hs)
  have ht : T \ S = (tests b H).filter (fun U => e ∈ free H U) := by
    ext U
    simp only [S,T,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  unfold r
  rw [hQ,hA,← ht]
  have hp (a) : 0 ≤ p a ∧ p a < 1 := by
    unfold p
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have hq (a) : 0 ≤ q a ∧ q a < 1 := by norm_num [q]
  by_cases hF : ∀ U ∈ T, (F U).Nonempty
  · refine L70_chain T S F w p q hp hq hF (Finset.filter_subset _ _) ?_
    intro U hu B hb hno
    exact L70_compareStep hn h H loss e U (Finset.mem_sdiff.mp hu).1 B hb hno
      (fun V hv => hF V (hb hv)) x hx
  have hbad : ∃ U ∈ T, ¬ (F U).Nonempty := by by_contra! h; exact hF h
  obtain ⟨U,hu,he⟩ := hbad
  have hzero (a : Block n → ℝ) : probBits a (L T) = 0 := by
    apply Finset.sum_eq_zero
    intro R hR
    apply False.elim
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hR
    apply hR U hu
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact Finset.empty_subset _
  rw [hzero,hzero,zero_div,zero_div,sub_self,abs_zero]
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 40000) (L69_scales hn h).1
  have hk (V) : 0 ≤ K V := Finset.sum_nonneg (by intros; unfold fair pwr; positivity)
  have hg (V) : 0 ≤ G V := Finset.sum_nonneg fun W _ =>
    mul_nonneg (by unfold fair pwr; positivity) (hk W)
  apply Finset.sum_nonneg
  intro V _
  have := hg V
  have hh := hk V
  have hf : 0 ≤ fair (free H V) := by unfold fair pwr; positivity
  unfold w
  split <;> positivity
theorem L70_reverseG (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (K : Block n → ℝ) (hk : ∀ V, 0 ≤ K V) :
    let u := powN n (1/100000)
    let F := free H
    let G := fun U => ∑ W ∈ ordinary b H with W ≠ U ∧ ¬ Disjoint (F W) (F U),
      fair (F W \ F U) * K W
    (∑ U ∈ ordinary b H, fair (F U)*G U) ≤
      (∑ W ∈ ordinary b H, fair (F W)*K W) * (2*(u/u^48900)) := by
  intro u F G
  unfold G
  simp_rw [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro W hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (L70_near hn h H W (Finset.mem_sdiff.mp hw).1)
    (mul_nonneg (by unfold fair pwr; positivity) (hk W)))
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro U _
  have hiff : (W ≠ U ∧ ¬ Disjoint (F W) (F U)) ↔
      (U ≠ W ∧ ¬ Disjoint (free H U) (free H W)) := by
    unfold F
    simp only [Finset.disjoint_iff_inter_eq_empty,Finset.inter_comm (free H W)]
    constructor <;> exact fun ⟨hne,hd⟩ => ⟨fun h => hne h.symm,hd⟩
  by_cases hh : W ≠ U ∧ ¬ Disjoint (F W) (F U)
  · rw [if_pos hh,if_pos (hiff.mp hh),← mul_assoc,L70_sym]
    unfold F
    exact le_of_eq (by ring)
  rw [if_neg hh,if_neg (fun h => hh (hiff.mpr h))]
  <;> simp
theorem L70_bills {u E A B C : ℝ} (hu : 40000 ≤ u)
    (he : E ≤ u^56000) (ha : A ≤ 2*u^151000) (hb : B ≤ u^56000) (hc : C ≤ u^56000) :
    400*(A*(1/u^85000)+40*(B+C))+8*E ≤ u^90000 := by
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hz : A*(1/u^85000) ≤ 2*u^66000 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_assoc,← pow_add]
    exact ha
  have h₀ := pow_le_pow_right₀ hu₁ (by decide : 56000 ≤ 66000)
  refine le_trans (by linarith only [hz,h₀,hb,hc,he] : _ ≤ 32808*u^66000) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 32808 ≤ u) (by positivity)) ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hu₁ (by decide)
set_option maxHeartbeats 1600000 in
theorem L70_billed (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n) (hr : RegularB b y H) :
    let u := powN n (1/100000)
    let K := fun V => ∑ W ∈ exceptional b H with W ≠ V ∧ ¬ Disjoint (free H W) (free H V),
      fair (free H W \ free H V)
    let G := fun U => ∑ V ∈ ordinary b H with V ≠ U ∧ ¬ Disjoint (free H V) (free H U),
      fair (free H V \ free H U) * K V
    let w := fun U => if U ∈ ordinary b H
      then 400*fair (free H U)*(1/u^85000+40*(K U+G U)) else 8*fair (free H U)
    (∑ U ∈ tests b H, w U) ≤ u^90000 := by
  intro u K G w
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  let F := fun U => fair (free H U)
  let O := ordinary b H
  let E := exceptional b H
  have hk (V) : 0 ≤ K V := Finset.sum_nonneg (by intros; unfold fair pwr; positivity)
  have hf (V) : 0 ≤ F V := by unfold F fair pwr; positivity
  have hg (V) : 0 ≤ G V := Finset.sum_nonneg fun W _ =>
    mul_nonneg (by unfold fair pwr; positivity) (hk W)
  have hE : (∑ V ∈ E, F V) ≤ u^56000 := by
    refine le_trans hr.2.2 ?_
    unfold u powN
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hz : 2*(u/u^48900) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ u) hu₀.le) ?_
    rw [← pow_two]
    exact pow_le_pow_right₀ hu₁ (by decide)
  have hK : (∑ U ∈ O, F U*K U) ≤ u^56000 := by
    refine le_trans (L70_reverseE hn h H) ?_
    refine le_trans (mul_le_mul hE hz (by positivity) (by positivity)) ?_
    rw [mul_one]
  have hG : (∑ U ∈ O, F U*G U) ≤ u^56000 := by
    refine le_trans (L70_reverseG hn h H K hk) ?_
    refine le_trans (mul_le_mul hK hz (by positivity) (by positivity)) ?_
    rw [mul_one]
  have hO : (∑ U ∈ O, F U) ≤ 2*u^151000 := le_trans (L70_ordinary H b)
    (mul_le_mul_of_nonneg_left (L69_scales hn h).2.2.2.1 (by norm_num))
  refine le_trans ?_ (L70_bills hh hE hO hK hG)
  have he : (∑ U ∈ tests b H, w U) = (∑ U ∈ O, w U) + ∑ U ∈ E, w U :=
    (Finset.sum_sdiff (show E ⊆ tests b H from Finset.filter_subset _ _) (f := w)).symm
  rw [he]
  apply add_le_add
  · rw [Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro U hu
    unfold w
    rw [if_pos hu]
    unfold F
    exact le_of_eq (by ring)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U hu
  have hno : U ∉ ordinary b H := fun h => (Finset.mem_sdiff.mp h).2 hu
  unfold w
  rw [if_neg hno]
  <;> exact le_rfl
theorem L70_stable (hn : cutoff ≤ n) (h : Dense n b y) (H : Fam n)
    (hr : RegularB b y H) (loss : BitLoss) (x : Block n → ℝ)
    (hx : ∀ a ∈ free H Finset.univ, |x a| ≤ 1/(powN n (1/100000))^99994) :
    let u := powN n (1/100000)
    let Q := fun S : Fam n => ∀ U ∈ tests b H, ¬ free H U ⊆ S
    let A := fun (e : Block n) (S : Fam n) => ∀ U ∈ tests b H, e ∉ free H U → ¬ free H U ⊆ S
    let r := fun (p : Block n → ℝ) (e : Block n) =>
      probBits p (fun S => Q (insert e S)) / probBits p (A e)
    let p := fun a => Real.exp (x a) / (1+Real.exp (x a))
    let q := fun _ : Block n => (1:ℝ)/2
    (∑ e ∈ free H Finset.univ, |r p e-r q e|) ≤ u^99000 := by
  intro u Q A r p q
  let K := fun V => ∑ W ∈ exceptional b H with W ≠ V ∧ ¬ Disjoint (free H W) (free H V),
    fair (free H W \ free H V)
  let G := fun U => ∑ V ∈ ordinary b H with V ≠ U ∧ ¬ Disjoint (free H V) (free H U),
    fair (free H V \ free H U) * K V
  let w := fun U => if U ∈ ordinary b H
    then 400*fair (free H U)*(1/u^85000+40*(K U+G U)) else 8*fair (free H U)
  have hh : 40000 ≤ u := (L69_scales hn h).1
  have hu₁ : 1 ≤ u := by linarith
  have hu₀ : 0 < u := by linarith
  have hk (V) : 0 ≤ K V := Finset.sum_nonneg (by intros; unfold fair pwr; positivity)
  have hg (V) : 0 ≤ G V := Finset.sum_nonneg fun W _ =>
    mul_nonneg (by unfold fair pwr; positivity) (hk W)
  have hw (V) (_ : V ∈ tests b H) : 0 ≤ w V := by
    have := hg V
    have hh := hk V
    have hf : 0 ≤ fair (free H V) := by unfold fair pwr; positivity
    unfold w
    split <;> positivity
  refine le_trans (Finset.sum_le_sum (fun e _ => L70_ratio hn h H loss e x hx)) ?_
  have hc (V) (hv : V ∈ tests b H) := (L70_card H V hv).2
  refine le_trans (L70_incidence (tests b H) (free H Finset.univ) (free H) w hc hw) ?_
  have ht : (∑ U ∈ tests b H, w U) ≤ u^90000 := L70_billed hn h H hr
  have hd : d b ≤ u^2 := (L70_scales hn h).1
  refine le_trans (mul_le_mul hd ht (Finset.sum_nonneg hw) (sq_nonneg u)) ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hu₁ (by decide)
theorem L70 (hn : cutoff ≤ n) (h : Dense n b y) (he : (fibers b H).Nonempty)
    (hr : RegularB b y H) (loss : BitLoss) : bitTilt b H := by
  exact L70_end hn h he hr loss (fun x hx => L70_stable hn h H hr loss x hx)
set_option maxHeartbeats 750000 in
section
open Finset Real
theorem L71_s1 (e:cutoff≤n):
  1<(n:ℝ)∧0<(n:ℝ)∧0<L n∧0<log n∧1≤L n∧1000000000000≤log n∧log n≤L n∧
  log (L n)≤log n/10000∧L n≤2*log n∧err n=1/log n∧1000000*(L n)^6≤powN n (1/1000):=by
 have A (m k:ℕ) (v:42≤ m) (z:k≤2^42) (w:(fun x:ℕ=>2^x)^[5] m≤n):(k:ℝ)*log 2≤log n:=by
  have t (i:ℕ):i≤2^i:=Nat.lt_two_pow_self.le
  have u:2^2^m≤(fun x:ℕ=>2^x)^[5] m:=
   (t (2^2^m)).trans ((t (2^2^2^m)).trans (t (2^2^2^2^m)))
  have h:2^k≤n:=(Nat.pow_le_pow_right (by decide:0<2)
   (z.trans (Nat.pow_le_pow_right (by decide:0<2) v))).trans (u.trans w)
  rw[←log_pow];exact log_le_log (by positivity) (by exact_mod_cast h)
 unfold cutoff at e
 have q:=A 10000 2000000000000 (by decide) (by decide) e
 clear e A
 push_cast at q
 have a:=log_two_gt_d9
 have b:=log_two_lt_d9
 have c:1000000000000≤log n:=by linarith
 have p:1<(n:ℝ):=by linarith[log_le_self (Nat.cast_nonneg n)]
 have d:log n≤L n:=by
  unfold L;rw[le_div_iff₀ (by linarith:0<log 2)]
  nlinarith
 have u:L n≤2*log n:=by
  unfold L;rw[div_le_iff₀ (by linarith:0<log 2)]
  nlinarith
 have l:0<L n:=by linarith
 have r:log (L n)≤log n/10000:=by
  have t:=log_le_self (by positivity:0≤L n/100000)
  rw[log_div l.ne' (by norm_num)] at t
  linarith[log_le_self (by norm_num:(0:ℝ)≤100000)]
 have j:0<(n:ℝ):=by linarith
 refine ⟨p,j,l,by linarith,by linarith,c,d,r,u,min_eq_right (one_div_le_one_div_of_le (by norm_num) (by linarith)),?_⟩
 unfold powN;apply (log_le_log_iff (by positivity) (by positivity)).mp
 rw[log_mul (by norm_num) (by positivity),log_pow,log_rpow j]
 push_cast;linarith[log_le_self (by norm_num:(0:ℝ)≤1000000)]
theorem L71_s2 (m:cutoff≤n) (h:Dense n b y):
  (b:ℝ)≤2*L n∧0<b∧b≤n∧2.88*log n≤b∧10*(b:ℝ)≤n:=by
 obtain ⟨p,N,l,_,_,c,d,u,C,_⟩:=L71_s1 m
 have a:=log_two_gt_d9
 have z:=log_two_lt_d9
 have t:log 100≤log (L n):=log_le_log (by norm_num) (by linarith)
 have v:=log_le_log (by positivity:0<(2:ℝ)^6) (by norm_num:(2:ℝ)^6≤100)
 rw[log_pow] at v;push_cast at v
 have r:3≤2*log (L n)/log 2:=(le_div_iff₀ (by linarith)).mpr (by linarith)
 have s:2*log (L n)/log 2≤log n/1000:=
  (div_le_iff₀ (by linarith)).mpr (by nlinarith)
 have w:1.441*log n≤L n:=
  (le_div_iff₀ (by linarith)).mpr (by nlinarith)
 have g':=abs_le.mp h.1
 unfold g at g'
 have j:2.88*log n≤b:=by linarith
 have k:(b:ℝ)≤2*L n:=by linarith
 have i:0<b:=Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
 have M:10*(b:ℝ)≤n:=by
  have q:=log_le_self (by positivity:0≤(n:ℝ)/100)
  rw[log_div N.ne' (by norm_num)] at q
  linarith[log_le_self (by norm_num:(0:ℝ)≤100)]
 exact ⟨k,i,Nat.cast_le (α:=ℝ) |>.mp (by linarith),j,M⟩
theorem L71_s3 {p:ℝ} (a:0≤p) (b k:ℕ) (H:Fam n):0<ZZ b k H p:=by
 refine sum_pos (fun _ _=>exp_pos _) ⟨∅,?_⟩;simp only[packs,mem_filter,mem_powerset]
 exact ⟨empty_subset _,by simp[disj],by simpa[unionV] using mul_nonneg a (Nat.cast_nonneg n)⟩
theorem L71_s4 {H J:Fam n} {p q:ℝ} (h:H⊆J) (l:p≤q):
  packs b H p⊆packs b J q:=by
 simp only[packs,subset_iff,mem_filter,mem_powerset,
  available,mem_union,mem_univ,true_and] at *
 intro P a;refine ⟨?_,a.2.1,a.2.2.trans (mul_le_mul_of_nonneg_right l (by positivity))⟩
 grind
theorem L71_s5 {p:ℝ} {G:Graph n} {P:Fam n}
  (c:P∈packs b (family b G) p) (d:0<b):P.card≤n∧∀V∈P,1≤V.card∧V.card≤b+1:=by
 have a (V) (t:V∈P):1≤V.card∧V.card≤b+1:=by
  rcases mem_union.mp (mem_powerset.mp (mem_filter.mp c).1 t) with u|u <;>
   have:=(mem_filter.mp u).2.1<;>omega
 have f:=card_le_univ (unionV P)
 rw[Fintype.card_fin] at f
 exact ⟨(card_le_card_biUnion (f:=id) (mem_filter.mp c).2.1
  (fun U t=>card_pos.mp (a U t).1)).trans f,a⟩
theorem L71_s6 (b:ℕ) (a:0<b):
  log b.factorial≤((b:ℝ)+1)*log b-b+1:=by
 induction b,a using Nat.le_induction with
 | base=>simp
 | succ i c ih=>
  have p:0<(i:ℝ):=by positivity
  rw[Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_succ]
  have t:=log_le_sub_one_of_pos (by positivity:0<(i:ℝ)/(i+1))
  rw[log_div p.ne' (by positivity)] at t
  have q:=(le_div_iff₀ (by positivity:0<(i:ℝ)+1)).mp (le_sub_iff_add_le.mp t)
  linarith
theorem L71_s7 (a:cutoff≤n) (h:Dense n b y):
  0<(n.choose b:ℝ)∧(b:ℝ)*(log n-1/9)≤
  log b.factorial+log (n.choose b):=by
 obtain ⟨f,i,le,_,e⟩:=L71_s2 a h
 have c:0<(n.choose b:ℝ):=Nat.cast_pos.mpr (Nat.choose_pos le)
 have p:=(L71_s1 a).2.1
 have r:((n:ℝ)*(9/10))^b≤n.descFactorial b:=by
  refine le_trans ?_ (Nat.cast_le.mpr (Nat.pow_sub_le_descFactorial n b))
  rw[Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  gcongr;linarith
 rw[Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at r
 have z:=log_le_log (by positivity) r
 rw[log_pow,log_mul p.ne' (by norm_num),log_mul (by positivity) c.ne'] at z
 have t:=one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<9/10)
 exact ⟨c,(mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg b)).trans z⟩
theorem L71_s8 (b:ℕ) (H:Fam n) (a:(fibers b H).Nonempty)
  (D:Fam n):
  (fibers b H).card*|∑e∈D,bias b H e|≤
  ∑G∈fibers b H,|∑e∈D,if indep G e then (1:ℝ) else-1|:=by
 have c:(0:ℝ)<(fibers b H).card:=Nat.cast_pos.mpr (card_pos.mpr a)
 have d (e:Block n):(fibers b H).card*bias b H e=
   ∑G∈fibers b H,if indep G e then (1:ℝ) else-1:=by
  have f (G:Graph n):(if indep G e then (1:ℝ) else-1)=
    2*(if indep G e then (1:ℝ) else 0)-1:=by split<;>norm_num
  simp only[f,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  unfold bias mass;rw[L7,mul_sub,mul_left_comm,mul_div_cancel₀ _ c.ne']
 refine le_trans ?_ (abs_sum_le_sum_abs _ _);rw[sum_comm,←abs_of_pos c,←abs_mul,mul_sum];simp[d]
theorem L71_s9 (b:ℕ) (E:Fam n→Fam n)
  (f:Fam n→Fam n→ℝ) (h:∀H P,0≤f H P):
  (∑G:Graph n,∑P:Fam n,f (family b G) P*
    |∑e∈E P,bias b (family b G) e|)≤
  ∑G:Graph n,∑P:Fam n,f (family b G) P*
    |∑e∈E P,if indep G e then (1:ℝ) else-1|:=by
 rw[←sum_fiberwise univ (family b),
  ←sum_fiberwise univ (family b)
   (fun G=>∑P:Fam n,f (family b G) P*
    |∑e∈E P,if indep G e then (1:ℝ) else-1|)]
 apply sum_le_sum;intro H _
 have a:(univ.filter fun G:Graph n=>family b G=H)=fibers b H:=by ext;simp[fibers,fiber]
 rw[a]
 rw[sum_comm,sum_comm (f:=fun G P=>f (family b G) P*
    |∑e∈E P,if indep G e then (1:ℝ) else-1|)]
 apply sum_le_sum;intro P _
 by_cases d:(fibers b H).Nonempty
 ·refine le_trans ?_ ((mul_le_mul_of_nonneg_left (L71_s8 b H d (E P)) (h H P)).trans ?_)
  rw[mul_left_comm,←nsmul_eq_mul,←sum_const]
  all_goals
   try rw[mul_sum]
   apply sum_le_sum;intro G c;simp only[fibers,fiber,mem_filter] at c;rw[c.2]
 ·have g:=not_nonempty_iff_eq_empty.mp d
  simp[g]
theorem L71_s10 (n:ℕ) (c:0<n):
  ∃s:ℝ→ℝ,(∀x,|s x|≤1)∧(∀x,|x|≤x*s x+n)∧
   ∀x y,|x-y|≤2→|s x-s y|≤4/n:=by
 have p:(0:ℝ)<n:=by positivity
 refine ⟨fun x=>min (max (x/n) (-1)) 1,?_,?_,?_⟩
 ·intro x
  rw[abs_le];exact ⟨le_min (le_max_right ..) (by norm_num),min_le_right ..⟩
 ·intro x
  simp only[abs_le,min_def,max_def]
  have h:=sq_nonneg x
  split_ifs<;>constructor<;>field_simp at *<;> nlinarith
 intro x y h
 have m (a b:ℝ):|min a 1-min b 1|≤|a-b|:=by
  rw[abs_le,min_def,min_def]
  split_ifs<;>constructor<;>linarith[le_abs_self (a-b),neg_le_abs (a-b)]
 refine (m _ _).trans ?_;refine (abs_max_sub_max_le_abs _ _ _).trans ?_
 rw[←sub_div,abs_div,abs_of_pos p];gcongr;linarith
theorem L71_s11 {α β γ:Type} [Fintype α] [Fintype β]
  (a:α→β→ℝ) (I:α→γ→ℝ) (E T:β→Finset γ) (D:Finset γ) (k:ℝ)
  (L:0<n) (o:∀G P,0≤a G P) (A:∀G,(∑P,a G P)=1)
  (B:∀G e,I G e=1∨I G e= -1) (H:∀P,E P⊆D)
  (N:∀G P,a G P≠0→((T P).card:ℝ)≤k)
  (O:∀e∈D,∃σ:Equiv.Perm α,(∀G,I (σ G) e= -I G e)∧
   (∀G u,u∈D→u≠e→I (σ G) u=I G u)∧
   (∀G,(∀P,e∉T P→a G P≤a (σ G) P)∨
    (∀P,e∉T P→a (σ G) P≤a G P))):
  (∑G,∑P,a G P*|∑e∈E P,I G e|)≤
   (Fintype.card α:ℝ)*(n+2*k+D.card*(4/(n:ℝ))):=by
 obtain ⟨s,M,C,p⟩:=L71_s10 n L
 let X G P:=∑e∈E P,I G e
 let r e G P:=if e∈E P then s (X G P) else 0
 let w e P:ℝ:=if e∈T P then 2 else 0
 let F e G:=∑P,a G P*(I G e*r e G P-w e P-4/n)
 have b (e) (K:e∈D):(∑G,F e G)≤0:=by
  obtain ⟨σ,z,u,v⟩:=O e K
  have m G P:|r e G P|≤1:=by unfold r;split;exact M _;norm_num
  have d G P:|r e G P-r e (σ G) P|≤4/n:=by
   unfold r
   split
   ·apply p
    unfold X;rw[←sum_sub_distrib,sum_eq_single e]
    ·rcases B G e with h|h<;>rw[z,h]<;>norm_num
    ·exact fun i h j=>sub_eq_zero.mpr (u G i (H P h) j).symm
    ·grind
   ·simp;positivity
  have g G J (l:∀P,e∉T P→a G P≤a J P)
    (t:∀P,|r e G P-r e J P|≤4/n) (i:I J e= -I G e):
    F e G+F e J≤(∑P,a J P)-∑P,a G P:=by
   unfold F;rw[←sum_sub_distrib,←sum_add_distrib];apply sum_le_sum;intro P _
   have y:|I G e*r e J P|≤1:=by
    rcases B G e with h|h<;>simpa[h] using m J P
   have x:I G e*(r e G P-r e J P)≤4/n:=by
    rcases B G e with h|h<;>rw[h]<;>linarith[abs_le.mp (t P)]
   rw[i]
   have p:0≤(4:ℝ)/n:=by positivity
   unfold w
   split
   ·nlinarith only[abs_le.mp y,x,o G P,o J P,p]
   next h=>nlinarith only[abs_le.mp y,x,o G P,o J P,p,l P h]
  have f G:F e G+F e (σ G)≤0:=by
   rcases v G with h|h
   ·simpa only[A,sub_self] using g G _ h (d G) (z G)
   rw[add_comm]
   simpa only[A,sub_self] using g _ G h (fun P=>by rw[abs_sub_comm];exact d G P)
    (by rw[z,neg_neg])
  have l:=sum_nonpos (s:=univ) fun G _=>f G
  rw[sum_add_distrib,Equiv.sum_comp σ (F e)] at l;linarith
 let c:=(n:ℝ)+2*k+D.card*(4/(n:ℝ))
 have l:=sum_nonpos b
 rw[sum_comm] at l
 have z:(∑G,∑P,a G P*c)=(Fintype.card α:ℝ)*c:=by simp[←sum_mul,A]
 refine sub_nonpos.mp (le_trans ?_ l);rw[←z,←sum_sub_distrib]
 apply sum_le_sum;intro G _;unfold F;rw[sum_comm,←sum_sub_distrib];apply sum_le_sum;intro P _
 by_cases h:a G P=0
 ·simp[h]
 rw[←mul_sum,←mul_sub];apply mul_le_mul_of_nonneg_left _ (o G P)
 have t:(∑e∈D,w e P)≤2*k:=by
  unfold w;rw[←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  gcongr
  rw[filter_mem_eq_inter]
  exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (N G P h)
 have q:(∑e∈D,I G e*r e G P)=X G P*s (X G P):=by
  simp only[r,mul_ite,mul_zero,←sum_filter,←sum_mul]
  rw[filter_mem_eq_of_subset (H P)]
 rw[sum_sub_distrib,sum_sub_distrib,q,sum_const,nsmul_eq_mul]
 change |X G P|-c≤_;unfold c;linarith[C (X G P)]
theorem L71_s12 {e:Block n} (c:e.card=2):
  ∃σ:Equiv.Perm (Graph n),(∀G,indep (σ G) e↔¬indep G e)∧
   (∀G U,¬e⊆U→(indep (σ G) U↔indep G U)):=by
 let T (G:Graph n):Graph n:=
  {Adj:=fun u v=>if e={u,v} then ¬G.Adj u v else G.Adj u v
   symm:=by
    constructor
    intro u v h;rw[pair_comm v u]
    split_ifs at h ⊢
    ·exact fun a=>h a.symm
    ·exact h.symm
   loopless:=by
    constructor
    intro u;simp[show e≠{u} by intro h;simp[h] at c] }
 have f:Function.Involutive T:=by
  intro G;apply SimpleGraph.ext
  funext u v
  simp only[T]
  split<;>simp
 refine ⟨Function.Involutive.toPerm T f,?_,?_⟩
 ·intro G
  change indep (T G) e↔_
  obtain ⟨i,j,d,rfl⟩:=card_eq_two.mp c
  simp[indep,T,d,show ({i,j}:Block n)≠{i} by intro e;rw[e] at c;simp at c,pair_comm j i,(show G.Adj j i↔G.Adj i j from ⟨fun a=>a.symm,fun a=>a.symm⟩)]
 intro G U h;change indep (T G) U↔_
 have l (u) (a:u∈U) (v) (b:v∈U):e≠{u,v}:=by
  rintro rfl;exact h (by intro w g;simp at g;grind)
 simp+contextual [indep,T,l]
theorem L71_s13 {G G':Graph n} {e:Block n} (t:e.card=2)
  (q:¬indep G' e)
  (l:∀U:Block n,¬e⊆U→(indep G' U↔indep G U))
  (b k:ℕ) (p:ℝ) (x:0≤p) (P:Fam n) (y:e∉inside P):
  (if P∈packs b (family b G) p then exp (logWt b k P)/ZZ b k (family b G) p else 0)≤
  (if P∈packs b (family b G') p then exp (logWt b k P)/ZZ b k (family b G') p else 0):=by
 have c:family b G'⊆family b G:=by
  intro U j
  have f:=(mem_filter.mp j).2
  have g:¬e⊆U:=fun h=>q fun u i v a=>f.2 u (h i) v (h a)
  exact mem_filter.mpr ⟨mem_univ _,f.1,(l U g).mp f.2⟩
 have z:ZZ b k (family b G') p≤ZZ b k (family b G) p:=
  sum_le_sum_of_subset_of_nonneg (L71_s4 c le_rfl) (fun _ _ _=>(exp_pos _).le)
 have m (U:Block n) (g:¬e⊆U):U∈family b G↔U∈family b G':=by
  simp[family,l U g]
 by_cases d:P∈packs b (family b G) p
 ·have s:P∈packs b (family b G') p:=by
   simp only[packs,mem_filter,mem_powerset] at d ⊢;refine ⟨?_,d.2⟩;intro U i
   have g:¬e⊆U:=fun h=>y (mem_biUnion.mpr
    ⟨U,i,mem_powersetCard.mpr ⟨h,t⟩⟩)
   have a:=d.1 i
   simp[available] at a ⊢
   rcases a with a|⟨j,r⟩
   ·exact Or.inl ((m U g).mp a)
   refine Or.inr ⟨j,?_⟩
   intro V a;exact (m V (fun h=>g (Finset.Subset.trans h (mem_powersetCard.mp a).1))).mp (r a)
  rw[if_pos d,if_pos s];exact div_le_div_of_nonneg_left (exp_pos _).le (L71_s3 x _ _ _) z
 ·rw[if_neg d,if_neg (fun o=>d (L71_s4 c le_rfl o))]
theorem L71_s14 (P:Fam n) (f:Graph n→ℝ)
  (b:∀G G' (e:Block n),e.card=2→e∉inside P→
   ¬indep G' e→(∀U,¬e⊆U→(indep G' U↔indep G U))→f G≤f G')
  (D:Fam n) (d:∀e∈D,e.card=2∧e∉inside P):
  (∑G:Graph n,if ∀e∈D,indep G e then f G else 0)≤
   (∑G,f G)*fair D:=by
 induction D using Finset.induction_on with
 | empty=>simp[fair,pwr]
 | @insert e D j ih=>
  obtain ⟨i,o⟩:=d e (mem_insert_self ..)
  obtain ⟨σ,hσ,hσ'⟩:=L71_s12 i
  let F:=fun G=>if ∀u∈insert e D,indep G u then f G else 0
  have k (G:Graph n):
    F G+F (σ G)≤ if ∀u∈D,indep G u then f G else 0:=by
   have l:(∀u∈D,indep (σ G) u)↔(∀u∈D,indep G u):=by
    have q (u:Block n) (c:u∈D):indep (σ G) u↔indep G u:=by
     apply hσ';intro m
     have p:=(d u (mem_insert_of_mem c)).1
     have a:=eq_of_subset_of_card_le m (by omega)
     exact j (a.symm ▸ c)
    exact forall_congr' fun u=>forall_congr' (q u)
   simp only[F,forall_mem_insert,l,hσ]
   by_cases h:indep G e
   ·simp[h]
   have := b (σ G) G e i o h (fun U c=>(hσ' G U c).symm)
   split_ifs<;>grind
  have g:=(sum_le_sum (s:=univ) (fun G _=>k G)).trans
   (ih (fun u c=>d u (mem_insert_of_mem c)))
  rw[sum_add_distrib,Equiv.sum_comp σ F] at g;change (∑G,F G)≤_;unfold fair pwr at *
  rw[card_insert_of_notMem j,pow_succ,←div_div];linarith
section
variable
  (a:Graph n→Fam n→ℝ)
  (q:∀G P,0≤a G P) (p:∀G,(∑P,a G P)=1)
  (o:∀G J (e:Block n),e.card=2→¬indep J e→
   (∀U,¬e⊆U→(indep J U↔indep G U))→∀P,e∉inside P→a G P≤a J P)
include q p o
theorem L71_s15 (g:cutoff≤n) (h:Dense n b y)
  (s:∀G P,a G P≠0→P∈packs b (family b G) (pad y)):
  (∑G,∑P,a G P*|∑e∈pairs (leftV P),if indep G e then (1:ℝ) else-1|)≤
   (Fintype.card (Graph n):ℝ)*(n+2*(n*((b:ℝ)+1)^2)+
    (pairs (univ:Block n)).card*(4/(n:ℝ))):=by
 obtain ⟨_,l,u,_⟩:=L71_s2 g h
 let I (G:Graph n) (e:Block n):ℝ:=if indep G e then 1 else-1
 let D:=pairs (univ:Block n)
 refine L71_s11 a I (fun P=>pairs (leftV P)) inside D
  ((n:ℝ)*((b:ℝ)+1)^2) (l.trans_le u) q p (by intros;unfold I;split<;>simp)
  (fun _=>powersetCard_mono (subset_univ _)) ?_ ?_
 ·intro G P j
  obtain ⟨c,v⟩:=L71_s5 (s G P j) l
  have k U (t:U∈P):(pairs U).card≤(b+1)^2:=by
   rw[pairs,card_powersetCard];exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (v U t).2 _)
  have f:(inside P).card≤n*(b+1)^2:=by
   refine card_biUnion_le.trans ((sum_le_sum k).trans ?_)
   rw[sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ c
  exact_mod_cast f
 ·intro e r
  have c:=(mem_powersetCard.mp r).2
  obtain ⟨σ,hσ,hτ⟩:=L71_s12 c;refine ⟨σ,?_,?_,?_⟩
  ·intro G
   unfold I;rw[hσ]
   split_ifs<;>norm_num
  ·intro G u k i
   have x:=(mem_powersetCard.mp k).2
   have d:¬e⊆u:=fun h=>i (eq_of_subset_of_card_le h (by omega)).symm
   unfold I;simp only[hτ G u d]
  ·intro G
   by_cases m:indep G e
   ·exact Or.inl (o _ _ e c (fun a=>(hσ G).mp a m) (hτ G))
   exact Or.inr (o _ _ e c m (fun U g=>(hτ G U g).symm))
theorem L71_s16 (b:ℕ)
  (Q:Fam n→Block n→Prop) {r:ℝ}
  (i:∀G P,a G P≠0→
   (∑U∈(univ:Block n).powersetCard b with Q P U,
    fair (pairs U\inside P))≤r):
  (∑G,∑P,a G P*num (family b G) (Q P))≤
   (Fintype.card (Graph n):ℝ)*r:=by
 have z:(∑G,∑P,a G P*r)=(Fintype.card (Graph n):ℝ)*r:=by
  simp[←sum_mul,p]
 rw[←z,sum_comm,sum_comm (f:=fun G P=>a G P*r)];apply sum_le_sum;intro P _
 let D:=((univ:Block n).powersetCard b).filter (Q P)
 let f G:=a G P
 have k G:a G P*num (family b G) (Q P)=
   ∑U∈D,if indep G U then f G else 0:=by
  have j:D.filter (indep G)=(family b G).filter (Q P):=by
   ext U;simp[D,family,mem_powersetCard,and_right_comm]
  rw[←sum_filter,j,sum_const,nsmul_eq_mul,mul_comm];rfl
 simp only[k];rw[sum_comm];refine le_trans (b:=∑U∈D,(∑G,f G)*fair (pairs U\inside P)) ?_ ?_
 ·refine sum_le_sum fun U _=>?_
  refine le_trans ?_ (L71_s14 P f (fun G J e c w h l=>o G J e c h l P w) _
   (fun e c=>⟨(mem_powersetCard.mp (Finset.mem_sdiff.mp c).1).2,
    (Finset.mem_sdiff.mp c).2⟩))
  refine sum_le_sum fun G _=>?_
  split
  next h=>
   exact le_of_eq (Eq.symm (if_pos (fun e c=>
    let t:=(mem_powersetCard.mp (Finset.mem_sdiff.mp c).1).1
    fun u p v q=>h u (t p) v (t q))))
  split
  ·exact q G P
  exact le_rfl
 rw[←mul_sum,sum_mul];refine sum_le_sum fun G _=>?_
 by_cases h:a G P=0
 ·simp[f,h]
 exact mul_le_mul_of_nonneg_left (i G P h) (q G P)
end
theorem L71_s17 (V R:Block n) (a:V⊆R)
  (f g:Block n→ℝ):
  (∑U∈R.powerset,f (U∩V)*g (U\V))=
   (∑S∈V.powerset,f S)*(∑T∈(R\V).powerset,g T):=by
 suffices (∑U∈R.powerset,f (U∩V)*g (U\V))=
   ∑z∈V.powerset×ˢ(R\V).powerset,f z.1*g z.2 by
  rw[this,sum_product];simp only[←mul_sum,←sum_mul]
 refine sum_nbij' (fun U=>(U∩V,U\V)) (fun z=>z.2∪z.1) ?_ ?_
  (fun U _=>sdiff_union_inter U V) ?_ (fun _ _=>rfl)
 ·simp only[mem_product,mem_powerset,subset_iff]
  grind
 ·simp only[mem_product,mem_powerset,subset_iff] at *
  grind
 ·rintro ⟨S,T⟩ h
  simp only[mem_product,mem_powerset,subset_iff] at h;apply Prod.ext<;>ext<;>grind
theorem L71_s18 (x:ℝ) (G:0≤x) (W:ℕ→ℝ) (F:∀j,0≤W j)
  (δ:ℝ) (P:Fam n) (R:Block n) (m:disj P) (d:unionV P⊆R)
  (o:∀V∈P,(∑S∈V.powerset,x^S.card*W S.card)≤
   exp (8*x*V.card+δ)):
  (∑U∈R.powerset,x^U.card*∏V∈P,W (U∩V).card)≤
   exp (x*(R.card+7*((unionV P).card:ℝ))+P.card*δ):=by
 induction P using Finset.induction_on generalizing R with
 | empty=>
  simp[unionV]
  have h:(∑U∈R.powerset,x^U.card)=(x+1)^R.card:=by
   simpa[add_comm] using (prod_one_add (f:=fun _=>x) R).symm
  rw[h,mul_comm,exp_nat_mul];exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
 | @insert V P q ih=>
  have c:=mem_insert_self V P
  have t (T) (a:T∈P):T∈insert V P:=mem_insert_of_mem a
  have p (T) (a:T∈P):Disjoint V T:=
   m c (t T a) (by grind)
  have E:unionV (insert V P)=V∪unionV P:=by simp[unionV]
  rw[E] at d ⊢
  have l:=(Finset.union_subset_iff.mp d).1
  have b:Disjoint V (unionV P):=by
   simp only[disjoint_left,unionV,mem_biUnion,id_eq] at p ⊢;grind
  have e:unionV P⊆R\V:=by
   simp only[disjoint_left,subset_iff] at b d ⊢;grind
  have k:disj P:=fun A v B y D=>m (t A v) (t B y) D
  let f (S:Block n):=x^S.card*W S.card
  let g (U:Block n):=x^U.card*∏T∈P,W (U∩T).card
  have z (U:Block n):x^U.card*(∏T∈insert V P,W (U∩T).card)=
    f (U∩V)*g (U\V):=by
   have C (T) (a:T∈P):(U\V)∩T=U∩T:=by
    have:=disjoint_left.mp (p T a)
    ext
    grind
   have i:x^U.card=x^(U\V).card*x^(U∩V).card:=by
    rw[←pow_add,card_sdiff_add_card_inter]
   unfold f g
   rw[prod_insert q,i,
    prod_congr (s₁:=P) (s₂:=P) rfl (fun T a=>congrArg (fun A:Block n=>W A.card) (C T a))]
   ring
  simp only[z];rw[L71_s17 V R l f g]
  have r:=o V c
  have s:=ih (R\V) k e (fun T a=>o T (t T a))
  have u:0≤∑U∈(R\V).powerset,g U:=sum_nonneg fun U _=>
   mul_nonneg (pow_nonneg G _) (prod_nonneg fun _ _=>F _)
  refine (mul_le_mul r s u (exp_pos _).le).trans ?_
  rw[←exp_add,card_insert_of_notMem q,card_union_of_disjoint b,
   card_sdiff_of_subset l,Nat.cast_sub (card_le_card l)]
  push_cast;exact le_of_eq (congrArg exp (by ring))
theorem L71_s19 (u:cutoff≤n) (h:Dense n b y)
  {m j:ℕ} (D:m≤b+1) (C:2≤j) (l:10*j≤8*b):
  (m.choose j:ℝ)*((b:ℝ)/(2*n))^j*(8^j*pwr (j.choose 2))≤
   1/n/(3*L n):=by
 obtain ⟨q,F,B,I,_,p,v,f,_⟩:=L71_s1 u
 obtain ⟨s,G,_,_⟩:=L71_s2 u h
 have r:0<log 2:=log_pos (by norm_num)
 have i:0<(b:ℝ):=by positivity
 have e:(2:ℝ)≤j:=by exact_mod_cast C
 have o:10*(j:ℝ)≤8*(b:ℝ):=by exact_mod_cast l
 have a:(m.choose j:ℝ)≤(3*L n)^j:=by
  refine le_trans (by exact_mod_cast Nat.choose_le_pow m j:(m.choose j:ℝ)≤(m:ℝ)^j) ?_
  have g:(m:ℝ)≤(b:ℝ)+1:=by exact_mod_cast D
  gcongr;linarith
 refine le_trans (b:=(3*L n)^j*((b:ℝ)/(2*n))^j*(8^j*pwr (j.choose 2))) ?_ ?_
 ·unfold pwr;gcongr
 unfold pwr;apply (log_le_log_iff (by positivity) (by positivity)).mp
 simp (disch:=positivity) only[log_mul,log_pow,log_div,log_one]
 have E:log b≤log 2+log (L n):=by
  rw[←log_mul (by norm_num) B.ne']
  exact log_le_log i s
 have A:log 3+log (L n)+(log b-(log 2+log n))+
   log 8≤-99/100*log n:=by
  linarith[log_le_self (by norm_num:(0:ℝ)≤3),
   log_le_self (by norm_num:(0:ℝ)≤8)]
 have z:d j≤1+((j:ℝ)-2)*(81/100*L n):=by
  have g:(j:ℝ)+1≤162/100*L n:=by linarith
  have k:d j=_:=Nat.cast_choose_two ℝ j
  linarith[mul_le_mul_of_nonneg_left g (sub_nonneg.mpr e)]
 have c:=mul_le_mul_of_nonneg_right z r.le
 have t:L n*log 2=log n:=div_mul_cancel₀ _ r.ne'
 unfold d at c
 linarith[mul_le_mul_of_nonneg_right A (Nat.cast_nonneg (α:=ℝ) j),c,
  congrArg (fun x:ℝ=>x*j) t,log_two_lt_d9,log_le_self (by norm_num:(0:ℝ)≤3),
  mul_le_mul_of_nonneg_right e I.le]
theorem L71_s20 (a:cutoff≤n) (h:Dense n b y) (V:Block n)
  (t:1≤V.card) (m:V.card≤b+1):
  let x:=(b:ℝ)/(2*n)
  let W:=fun j:ℕ=>if 10*j≤8*b then (8:ℝ)^j*pwr (j.choose 2) else 0
  (∑S∈V.powerset,x^S.card*W S.card)≤exp (8*x*V.card+1/n):=by
 intro x W
 obtain ⟨i,d,l,_,_,u,s,_⟩:=L71_s1 a
 obtain ⟨p,v,_,_⟩:=L71_s2 a h
 have z:0<x:=by unfold x;positivity
 have g:(V.card:ℝ)≤(b:ℝ)+1:=by exact_mod_cast m
 let A (j:ℕ):=(V.card.choose j:ℝ)*(x^j*W j)
 have o:A 0=1:=by norm_num[A,W,pwr]
 have e:A 1≤8*x*V.card:=by
  unfold A W
  split
  ·norm_num[pwr,Nat.choose_eq_zero_of_lt (by decide:1<2)]
   exact le_of_eq (by ring)
  ·simp
   positivity
 have k:(∑j∈Ico 2 (V.card+1),A j)≤1/n:=by
  have f (j:ℕ) (f:j∈Ico 2 (V.card+1)):A j≤1/n/(3*L n):=by
   unfold A W
   split
   next r=>
    rw[←mul_assoc];exact L71_s19 a h m (mem_Ico.mp f).1 r
   next=>
    rw[mul_zero,mul_zero];positivity
  refine (sum_le_sum f).trans ?_;rw[sum_const,nsmul_eq_mul,Nat.card_Ico]
  have q:((V.card+1-2:ℕ):ℝ)≤3*L n:=by
   refine le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) ?_
   push_cast;linarith
  refine (mul_le_mul_of_nonneg_right q (by positivity)).trans ?_
  rw[mul_div_cancel₀ _ (by positivity)]
 rw[sum_powerset_apply_card (fun j=>x^j*W j)];simp only[nsmul_eq_mul]
 change (∑j∈range (V.card+1),A j)≤_;rw[←sum_range_add_sum_Ico A (by omega:2≤V.card+1)]
 norm_num[sum_range_succ];refine le_trans ?_ (add_one_le_exp _);rw[one_div] at k;linarith
theorem L71_s21 (P:Fam n) (U:Block n):
  (8:ℝ)^(U∩unionV P).card*pwr (pairs U∩inside P).card≤
   ∏V∈P,(8:ℝ)^(U∩V).card*pwr ((U∩V).card.choose 2):=by
 induction P using Finset.induction_on with
 | empty=>simp[unionV,inside,pwr]
 | @insert V P g ih=>
  have d:unionV (insert V P)=V∪unionV P:=by simp[unionV]
  have a:inside (insert V P)=pairs V∪inside P:=by simp[inside]
  have f:pairs U∩pairs V=pairs (U∩V):=by
   ext e;simp only[pairs,mem_inter,mem_powersetCard,subset_iff];grind
  rw[prod_insert g,d,a,inter_union_distrib_left,
   inter_union_distrib_left,f]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by unfold pwr;positivity))
  unfold pwr;rw[mul_mul_mul_comm,←pow_add,←pow_add,←card_powersetCard]
  gcongr <;> first | exact card_union_le _ _ | norm_num
theorem L71_s22 (b:ℕ) (P:Fam n) (U:Block n) (d:U.card=b)
  (p:∀V∈P,10*(U∩V).card≤8*b)
  (q:68*b≤100*(U\leftV P).card) (x:ℝ) (f:0<x):
  let W:=fun j:ℕ=>if 10*j≤8*b then (8:ℝ)^j*pwr (j.choose 2) else 0
  fair (pairs U\inside P)*(pwr (b.choose 2)*x^b*exp (2*b*log 2))≤
   x^U.card*∏V∈P,W (U∩V).card:=by
 intro W
 have m:U\leftV P=U∩unionV P:=by
  ext i;simp[leftV]
 rw[m] at q
 have c:2*b≤3*(U∩unionV P).card:=by omega
 have r:exp (2*b*log 2)≤(8:ℝ)^(U∩unionV P).card:=by
  have k:(2:ℝ)*b=((2*b:ℕ):ℝ):=by push_cast;rfl
  rw[k,exp_nat_mul,exp_log (by norm_num)]
  rw[show (8:ℝ)=2^3 by norm_num,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) c
 have l:fair (pairs U\inside P)*pwr (b.choose 2)=
   pwr (pairs U∩inside P).card:=by
  have e:=card_sdiff_add_card_inter (pairs U) (inside P)
  rw[show (pairs U).card=b.choose 2 by rw[pairs,card_powersetCard,d]] at e
  unfold fair pwr;rw[←e,pow_add,←mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
 rw[d,←mul_assoc,←mul_assoc,l];unfold W;rw[prod_congr (s₂:=P) rfl (fun V h=>if_pos (p V h))]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (L71_s21 P U) (pow_nonneg f.le b))
 rw[mul_comm (pwr _),mul_assoc,mul_comm (pwr _)]
 unfold pwr;gcongr
theorem L71_s23 (f:cutoff≤n) (h:Dense n b y):
  exp ((b:ℝ)+1)≤pwr (b.choose 2)*((b:ℝ)/(2*n))^b*
   exp (2*b*log 2):=by
 obtain ⟨g,i,l,I,_,m,r,A,_⟩:=L71_s1 f
 obtain ⟨j,o,_,p,_⟩:=L71_s2 f h
 have e:0<(b:ℝ):=by positivity
 obtain ⟨k,q⟩:=L71_s7 f h
 have c:=log_le_log e j
 rw[log_mul (by norm_num) l.ne'] at c
 have a:=congrArg log h.2.1
 unfold nu powN at a;rw[log_mul k.ne' (by positivity),log_rpow (by norm_num),log_rpow i] at a
 unfold d at a;unfold pwr;apply (log_le_log_iff (by positivity) (by positivity)).mp
 simp (disch:=positivity) only[log_exp,log_mul,log_pow,log_div]
 linarith[L71_s6 b o,c,m,p,log_two_lt_d9,
  mul_le_mul_of_nonneg_left log_two_gt_d9.le e.le,
  mul_le_mul_of_nonneg_right h.2.2.2 I.le]
theorem L71_s24 (f:cutoff≤n) (h:Dense n b y)
  (P:Fam n) (r:disj P) (u:P.card≤n)
  (z:((unionV P).card:ℝ)≤142/1000*n)
  (m:∀V∈P,1≤V.card∧V.card≤b+1)
  (D:Fam n) (i:∀U∈D,U.card=b∧68*b≤100*(U\leftV P).card∧
   ∀V∈P,10*(U∩V).card≤8*b):
  (∑U∈D,fair (pairs U\inside P))≤1:=by
 have k:=(L71_s1 f).2.1
 have t:=(L71_s2 f h).2.1
 let x:=(b:ℝ)/(2*n)
 let W:=fun j:ℕ=>if 10*j≤8*b then (8:ℝ)^j*pwr (j.choose 2) else 0
 have e:0<x:=by unfold x;positivity
 have o (j:ℕ):0≤W j:=by
  unfold W pwr
  split<;>positivity
 have a:=L71_s18 x e.le W o (1/n) P univ r (subset_univ _)
  (fun V l=>L71_s20 f h V (m V l).1 (m V l).2)
 rw[card_univ,Fintype.card_fin] at a
 have d:D⊆(univ:Block n).powerset:=
  fun U _=>mem_powerset.mpr (subset_univ _)
 have v:x*(n+7*((unionV P).card:ℝ))+P.card*(1/(n:ℝ))≤(b:ℝ)+1:=by
  unfold x
  have g:(P.card:ℝ)≤n:=by exact_mod_cast u
  field_simp
  nlinarith[Nat.cast_nonneg (α:=ℝ) b]
 have c:0<pwr (b.choose 2)*x^b*exp (2*b*log 2):=by
  unfold pwr;positivity
 apply le_of_mul_le_mul_right _ c;rw[sum_mul,one_mul]
 refine le_trans (sum_le_sum (s:=D) (fun U g=>L71_s22 b P U (i U g).1
  (i U g).2.2 (i U g).2.1 x e)) ?_
 refine le_trans (sum_le_sum_of_subset_of_nonneg d ?_)
  (a.trans ((exp_le_exp_of_le v).trans (L71_s23 f h)))
 exact fun U _ _=>mul_nonneg (pow_nonneg e.le _) (prod_nonneg fun _ _=>o _)
theorem L71_s25 {P:Fam n} (k:disj P) {V:Block n} (j:V∈P) (U:Block n):
  (U∩V).card*(U\V).card≤(pairs U\inside P).card:=by
 rw[←card_product];apply card_le_card_of_injOn (fun z=>({z.1,z.2}:Block n))
 ·rintro ⟨u,v⟩ h
  simp only[mem_coe,mem_product,mem_inter,Finset.mem_sdiff] at h
  apply Finset.mem_sdiff.mpr
  refine ⟨mem_powersetCard.mpr ⟨by intro w m;simp at m;grind,card_pair (by grind)⟩,?_⟩
  intro b
  obtain ⟨T,i,l⟩:=mem_biUnion.mp b
  have e:=(mem_powersetCard.mp l).1
  have d:u∈T:=e (by simp)
  have f:v∈T:=e (by simp)
  exact disjoint_left.mp (k j i (by grind)) h.1.2 d
 ·rintro ⟨u,v⟩ h ⟨a,c⟩ g b
  simp only[mem_coe,mem_product,mem_inter,Finset.mem_sdiff] at h g
  change ({u,v}:Block n)={a,c} at b
  have d:u∈({a,c}:Block n):=b ▸ (by simp:u∈({u,v}:Block n))
  have f:v∈({a,c}:Block n):=b ▸ (by simp:v∈({u,v}:Block n))
  simp only[mem_insert,mem_singleton] at d f;grind
theorem L71_s26 (b s:ℕ) (V:Block n) (D:Fam n)
  (c:∀U∈D,(U∩V).card=b-s∧(U\V).card=s):
  D.card≤V.card.choose (b-s)*n.choose s:=by
 suffices D.card≤((V.powersetCard (b-s))×ˢ(univ:Block n).powersetCard s).card by
  simpa[card_powersetCard] using this
 refine card_le_card_of_injOn (fun U=>(U∩V,U\V)) ?_ ?_
 ·intro U a
  exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,
   (c U a).1⟩,mem_powersetCard.mpr ⟨subset_univ _,(c U a).2⟩⟩
 ·intro A _ B _ d
  change (A∩V,A\V)=(B∩V,B\V) at d
  have h:=congrArg (fun p:Block n×Block n=>p.2∪p.1) d
  simpa only[sdiff_union_inter] using h
theorem L71_s27 (k:cutoff≤n) (h:Dense n b y) {m s:ℕ}
  (x:m≤b+1) (G:1≤ s) (q:8*b<10*(b-s)):
  (m.choose (b-s):ℝ)*(n.choose s:ℝ)*(1/pwr ((b-s)*s))≤powN n (-98/100):=by
 obtain ⟨i,D,v,_,p,e,F,d,_⟩:=L71_s1 k
 obtain ⟨B,z,_,o,_⟩:=L71_s2 k h
 have t:m.choose (b-s)≤(b+1)^(s+1):=by
  refine le_trans (Nat.choose_le_choose (b-s) x) ?_
  rw[show b-s=b+1-(s+1) by omega,Nat.choose_symm (by omega:s+1≤b+1)]
  exact Nat.choose_le_pow _ _
 have g:(m.choose (b-s):ℝ)≤((b:ℝ)+1)^(s+1):=by exact_mod_cast t
 have c:(n.choose s:ℝ)≤(n:ℝ)^s:=by exact_mod_cast Nat.choose_le_pow n s
 unfold pwr powN
 refine le_trans (b:=((b:ℝ)+1)^(s+1)*n^s*(1/2^((b-s)*s))) ?_ ?_
 ·gcongr
 apply (log_le_log_iff (by positivity) (by positivity)).mp
 simp (disch:=positivity) only[log_mul,log_pow,log_div,log_rpow,log_one,Nat.cast_mul,Nat.cast_succ]
 have l:=log_le_log (by positivity:0<(b:ℝ)+1)
  (by linarith:(b:ℝ)+1≤3*L n)
 rw[log_mul (by norm_num) v.ne'] at l
 have a:log ((b:ℝ)+1)≤log n/1000:=by
  linarith[log_le_self (by norm_num:(0:ℝ)≤3)]
 by_cases u:s=1
 ·subst s
  rw[Nat.cast_one,Nat.cast_sub z,Nat.cast_one]
  nlinarith only[a,e,o,log_two_lt_d9,log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) b]
 have j:(2:ℝ)≤ s:=by exact_mod_cast (by omega:2≤ s)
 have f:8*(b:ℝ)≤10*((b-s:ℕ):ℝ):=by exact_mod_cast q.le
 have r:(3/2:ℝ)*log n≤(b-s:ℕ)*log 2:=by
  nlinarith only[f,o,e,log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (b-s)]
 nlinarith only[a,e,r,j]
theorem L71_s28 (u:cutoff≤n) (h:Dense n b y)
  {P:Fam n} (v:disj P) {V:Block n} (q:V∈P) (t:V.card≤b+1)
  (D:Fam n) (j:∀U∈D,U.card=b∧¬U⊆V∧8*b<10*(U∩V).card):
  (∑U∈D,fair (pairs U\inside P))≤((b:ℝ)+1)*powN n (-98/100):=by
 let f:=fun U:Block n=>(U\V).card
 have d:∀U∈D,f U∈range (b+1):=by
  intro U a
  exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card Finset.sdiff_subset).trans_eq (j U a).1))
 have r (s:ℕ):(∑U∈D with f U=s,fair (pairs U\inside P))≤
   powN n (-98/100):=by
  let A:=D.filter fun U=>f U=s
  have c (U:Block n) (a:U∈A):(U∩V).card=b-s∧(U\V).card=s:=by
   obtain ⟨l,p⟩:=mem_filter.mp a
   have g:=card_sdiff_add_card_inter U V
   rw[(j U l).1] at g;unfold f at p;exact ⟨by omega,p⟩
  by_cases e:A.Nonempty
  ·obtain ⟨U,a⟩:=e
   obtain ⟨F,B,o⟩:=j U (mem_filter.mp a).1
   have z:1≤ s:=by
    rw[←(c U a).2];exact card_pos.mpr (Finset.sdiff_nonempty.mpr B)
   rw[(c U a).1] at o
   have l (W:Block n) (m:W∈A):
     fair (pairs W\inside P)≤1/pwr ((b-s)*s):=by
    have g:=L71_s25 v q W
    rw[(c W m).1,(c W m).2] at g;unfold fair pwr;gcongr;norm_num
   refine (sum_le_sum l).trans ?_;rw[sum_const,nsmul_eq_mul]
   refine le_trans (mul_le_mul_of_nonneg_right ?_ (by unfold pwr;positivity))
    (L71_s27 u h t z o)
   exact_mod_cast L71_s26 b s V A c
  change (∑U∈A,fair (pairs U\inside P))≤_
  rw[not_nonempty_iff_eq_empty.mp e,sum_empty];exact rpow_nonneg (Nat.cast_nonneg n) _
 rw[←sum_fiberwise_of_maps_to d]
 refine (sum_le_sum (fun i _=>r i)).trans ?_;rw[sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
theorem L71_s29 (k:cutoff≤n) (h:Dense n b y) (x:margin y)
  (G:Graph n) (P:Fam n) (p:P∈packs b (family b G) (pad y)):
  (∑U∈(univ:Block n).powersetCard b with
   68*b≤100*(U\leftV P).card∧∀V∈P,¬U⊆V,fair (pairs U\inside P))≤
   1+n*(((b:ℝ)+1)*powN n (-98/100)):=by
 let D:=((univ:Block n).powersetCard b).filter fun U=>
  68*b≤100*(U\leftV P).card∧∀V∈P,¬U⊆V
 let q:=fun U:Block n=>∀V∈P,10*(U∩V).card≤8*b
 let f:=fun U:Block n=>fair (pairs U\inside P)
 have v (U:Block n):0≤f U:=by unfold f fair pwr;positivity
 have t:=(L71_s2 k h).2.1
 obtain ⟨m,c,B⟩:=mem_filter.mp p
 obtain ⟨o,r⟩:=L71_s5 p t
 change (∑U∈D,f U)≤_;rw[←sum_filter_add_sum_filter_not D q f];apply add_le_add
 ·refine L71_s24 k h P c o
   (B.trans (mul_le_mul_of_nonneg_right x.2.1 (Nat.cast_nonneg n))) r _ ?_
  intro U g
  obtain ⟨u,z⟩:=mem_filter.mp g
  obtain ⟨j,C,_⟩:=mem_filter.mp u;exact ⟨(mem_powersetCard.mp j).2,C,z⟩
 let A:=D.filter fun U=>¬q U
 have a:(∑U∈A,f U)≤
   ∑V∈P,∑U∈A with 8*b<10*(U∩V).card,f U:=by
  simp only[sum_filter (s:=A)];rw[sum_comm];apply sum_le_sum;intro U g
  have e:=(mem_filter.mp g).2
  unfold q at e
  push Not at e
  obtain ⟨V,i,l⟩:=e
  have j:=single_le_sum (f:=fun V:Block n=>
   if 8*b<10*(U∩V).card then f U else 0) (fun _ _=>by split;exact v _;exact le_rfl) i
  rwa [if_pos l] at j
 refine a.trans ?_
 have d (V:Block n) (i:V∈P):
   (∑U∈A with 8*b<10*(U∩V).card,f U)≤
    ((b:ℝ)+1)*powN n (-98/100):=by
  apply L71_s28 k h c i (r V i).2;intro U g
  obtain ⟨m,l⟩:=mem_filter.mp g
  have e:=mem_filter.mp (mem_filter.mp m).1
  exact ⟨(mem_powersetCard.mp e.1).2,e.2.2 V i,l⟩
 refine (sum_le_sum d).trans ?_;rw[sum_const,nsmul_eq_mul]
 unfold powN;gcongr
theorem L71_s30 (j:cutoff≤n) (h:Dense n b y):
  (n+2*(n*((b:ℝ)+1)^2)+(pairs (univ:Block n)).card*(4/(n:ℝ)))/
   powN n (109/100)+
  (1+n*(((b:ℝ)+1)*powN n (-98/100)))/powN n (6/100)≤err n/8:=by
 obtain ⟨a,c,m,i,d,x,q,_,_,g,t⟩:=L71_s1 j
 have r:=(L71_s2 j h).1
 have l:16*log n*(5+2*((b:ℝ)+1)^2)≤powN n (1/1000):=by
  have e:(b:ℝ)+1≤3*L n:=by linarith
  have f:5+2*((b:ℝ)+1)^2≤23*(L n)^2:=by
   nlinarith only[d,pow_le_pow_left₀ (by positivity) e 2]
  have s:=mul_le_mul q f (by positivity) m.le
  have g:=pow_le_pow_right₀ d (by decide:3≤6)
  linarith[pow_nonneg m.le 3]
 have o:16*log n*((b:ℝ)+2)≤powN n (1/1000):=by
  refine le_trans ?_ l;gcongr _*?_
  linarith only[sq_nonneg ((b:ℝ)+3/4)]
 have p:(pairs (univ:Block n)).card*(4/(n:ℝ))≤4*n:=by
  have f:((pairs (univ:Block n)).card:ℝ)≤(n:ℝ)^2:=by
   rw[pairs,card_powersetCard,card_univ,Fintype.card_fin]
   exact_mod_cast Nat.choose_le_pow n 2
  rw[←mul_div_assoc,div_le_iff₀ c];linarith
 rw[g,show (1/log n)/8=(1/log n)/16+(1/log n)/16 by ring]
 apply add_le_add
 ·rw[div_div,div_le_div_iff₀ (by unfold powN;positivity) (by positivity)]
  have k:(n:ℝ)*powN n (1/1000)≤powN n (109/100):=by
   unfold powN
   calc
    _=(n:ℝ)^((1:ℝ)+1/1000):=by rw[rpow_add c,rpow_one]
    _≤_:=rpow_le_rpow_of_exponent_le a.le (by norm_num)
  linarith[mul_le_mul_of_nonneg_left l c.le,
   mul_le_mul_of_nonneg_left p i.le]
 ·rw[div_div,div_le_div_iff₀ (by unfold powN;positivity) (by positivity)]
  have u:(n:ℝ)*powN n (-98/100)=powN n (2/100):=by
   unfold powN;rw[show (2:ℝ)/100=1+ -98/100 by ring,rpow_add c,rpow_one]
  have k:powN n (1/1000)*powN n (2/100)≤powN n (6/100):=by
   unfold powN;rw[←rpow_add c];exact rpow_le_rpow_of_exponent_le a.le (by norm_num)
  have v:1≤powN n (2/100):=one_le_rpow a.le (by norm_num)
  rw[mul_left_comm (n:ℝ) (_+1),u]
  linarith[mul_le_mul_of_nonneg_left v i.le,
   mul_le_mul_of_nonneg_right o (by unfold powN;positivity:0≤powN n (2/100))]
end
open Finset Real in
theorem L71 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y) (hk : Base n k) :
    av (allG n) (fun G =>
      let H := family b G
      (∑ P ∈ packs b H (pad y) with ¬ goodPack b H P, Real.exp (logWt b k P)) /
        ZZ b k H (pad y)) ≤ err n/8 := by
 let f (H P:Fam n):ℝ:=if P∈packs b H (pad y) then
  exp (logWt b k P)/ZZ b k H (pad y) else 0
 let Q:=fun (P:Fam n) (U:Block n)=>68*b≤100*(U\leftV P).card∧∀V∈P,¬U⊆V
 let A:=fun (H P:Fam n)=>∑e∈pairs (leftV P),bias b H e
 have g:0≤pad y:=by unfold pad;linarith[hm.1]
 have c:0<(n:ℝ):=Nat.cast_pos.mpr ((Nat.succ_pos k).trans_le hk.2.1)
 have i:0<powN n (109/100):=rpow_pos_of_pos c _
 have j:0<powN n (6/100):=rpow_pos_of_pos c _
 have d (H P:Fam n):0≤f H P:=by
  unfold f
  split
  ·exact div_nonneg (exp_pos _).le (L71_s3 g _ _ _).le
  exact le_rfl
 have C (H:Fam n):
   (∑P∈packs b H (pad y) with ¬goodPack b H P,exp (logWt b k P))/
    ZZ b k H (pad y)≤
   (∑P,f H P*|A H P|)/powN n (109/100)+
   (∑P,f H P*num H (Q P))/powN n (6/100):=by
  refine le_trans (b:=∑P with ¬goodPack b H P,f H P) ?_ ?_
  ·rw[sum_div];unfold f;rw[←sum_filter];apply le_of_eq;congr 1;ext;simp[and_comm]
  rw[sum_filter,sum_div,sum_div,←sum_add_distrib];apply sum_le_sum;intro P _
  have t:=d H P
  have y:0≤num H (Q P):=Nat.cast_nonneg _
  split
  next n' =>
   by_cases p:-powN n (109/100)≤A H P
   ·apply le_add_of_nonneg_of_le (by positivity)
    rw[le_div_iff₀ j];exact mul_le_mul_of_nonneg_left (le_of_not_ge fun l=>n' ⟨p,l⟩) t
   apply le_add_of_le_of_nonneg _ (by positivity)
   rw[le_div_iff₀ i];exact mul_le_mul_of_nonneg_left (by linarith[neg_le_abs (A H P)]) t
  next=>positivity
 let a (G:Graph n):=f (family b G)
 have u G:=d (family b G)
 have m G:(∑P,a G P)=1:=by
  simp only[a,f,←sum_filter,filter_mem_eq_inter,
   univ_inter,←sum_div]
  exact div_self (L71_s3 g b k _).ne'
 let v:=fun (G J:Graph n) (e:Block n) z c l=>L71_s13 (G:=G) (G':=J) (e:=e) z c l b k _ g
 have w G P (l:a G P≠0):P∈packs b (family b G) (pad y):=by
  by_contra t;simp[a,f,t] at l
 have q:=(L71_s9 b (fun P:Fam n=>pairs (leftV P)) f d).trans
  (L71_s15 a u m v hn h w)
 have x:=L71_s16 a u m v b Q (r:=1+n*(((b:ℝ)+1)*powN n (-98/100))) (by
  intro G P t
  convert L71_s29 hn h hm G P (w G P t) using 2
  first | rfl | congr 1)
 have o:=sum_le_sum (s:=univ) (fun G:Graph n=>fun _=>C (family b G))
 rw[sum_add_distrib,←sum_div,←sum_div] at o
 have B:=o.trans (add_le_add (div_le_div_of_nonneg_right q i.le)
  (div_le_div_of_nonneg_right x j.le))
 unfold av allG;rw[card_univ];apply (div_le_iff₀ (by positivity:(0:ℝ)<Fintype.card (Graph n))).mpr
 refine B.trans ?_
 rw[mul_div_assoc,mul_div_assoc (Fintype.card (Graph n):ℝ),←mul_add,
  mul_comm (err n/8)]
 exact mul_le_mul_of_nonneg_left (L71_s30 hn h) (by positivity)
theorem L71a {α : Type} (s : Finset α) (P : α → Prop) (Z : α → ℝ)
    (h : ∀ w ∈ s, (if P w then (1 : ℝ) else 0) ≤ 2*Z w) :
    mass s P ≤ 2*av s Z := by
  unfold mass av
  rw [L7, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)
theorem L71b (b k : ℕ) (y : ℝ) (H : Fam n) :
    (@ite ℝ (¬ HalfGood b k y H) (Classical.propDecidable _) 1 0) ≤ 2 *
      ((∑ P ∈ packs b H (pad y) with ¬ goodPack b H P, Real.exp (logWt b k P)) /
        ZZ b k H (pad y)) := by
  have ha := Finset.sum_filter_add_sum_filter_not (packs b H (pad y))
    (goodPack b H) (fun P => Real.exp (logWt b k P))
  have hc : 0 ≤ ∑ P ∈ chosen b k y H, Real.exp (logWt b k P) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hz : 0 ≤ ZZ b k H (pad y) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  split
  next hg =>
    have hpos : 0 < ZZ b k H (pad y) := by
      unfold HalfGood at hg
      linarith
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    unfold HalfGood chosen ZZ at hg
    unfold ZZ
    linarith only [hg, ha]
  next =>
    exact mul_nonneg (by norm_num) (div_nonneg
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hz)
theorem L72
    (hs : pr n (fun G => ¬ scarce b G) ≤ err n/16)
    (hr : pr n (fun G => ¬ RegularB b y (family b G)) ≤ err n/8)
    (hp : av (allG n) (fun G =>
      let H := family b G
      (∑ P ∈ packs b H (pad y) with ¬ goodPack b H P, Real.exp (logWt b k P)) /
        ZZ b k H (pad y)) ≤ err n/8) :
    pr n (fun G => ¬ Good b k y (family b G)) ≤ err n/2 := by
  have hw : pr n (fun G => ¬ HalfGood b k y (family b G)) ≤ err n/4 := by
    have hh := L71a (allG n) (fun G => ¬ HalfGood b k y (family b G))
      (fun G => let H := family b G
                (∑ P ∈ packs b H (pad y) with ¬ goodPack b H P, Real.exp (logWt b k P)) /
                  ZZ b k H (pad y)) (fun G _ => L71b b k y (family b G))
    refine hh.trans ?_
    linarith only [hp]
  have hu := (L2 _ _).trans (add_le_add hs ((L2 _ _).trans (add_le_add hr hw)))
  refine le_trans (L1 ?_) (hu.trans (by linarith [L11 n]))
  intro G hg
  by_contra hh
  simp only [not_or, not_not] at hh
  exact hg ⟨hh.2.1, hh.1.2.2, hh.2.2⟩
theorem L73_aux1 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (hk : Base n k) (he : (fibers b H).Nonempty)
    {P : Fam n} (hp : P ∈ chosen b k y H) :
    (leftV P).card ≤ n ∧ P.card ≤ k ∧ Params n (leftV P).card (k-P.card) (b-1) := by
  have hP := (Finset.mem_filter.mp hp).1
  obtain ⟨hs,hl,hu⟩ := L66_aux8 he hP
  have hr := hs.trans (mul_le_mul_of_nonneg_right hm.2.1 (Nat.cast_nonneg n))
  have hle : (leftV P).card ≤ n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (leftV P)
  have ht := (L66_aux7 hn h hk hle (by linarith only [hr,Nat.cast_nonneg (α := ℝ) n]) hl hu).1
  have hk' := ht.2.2.1
  exact ⟨hle, by omega,ht⟩
theorem L73_aux2 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y)
    (hk : Base n k) (he : (fibers b H).Nonempty) :
    ∃ M K, (∑ P ∈ chosen b k y H, Real.exp (logWt b k P)) ≤
      ((n : ℝ)+1)^2 * ((retained b k y H M K).card * Real.exp (S M K (b-1))) := by
  let D := (Finset.range (n+1)) ×ˢ (Finset.range (n+1))
  let f (P : Fam n) := ((leftV P).card,k-P.card)
  let Z (x : ℕ × ℕ) := (retained b k y H x.1 x.2).card * Real.exp (S x.1 x.2 (b-1))
  have hm' : ∀ P ∈ chosen b k y H, f P ∈ D := by
    intro P hp
    obtain ⟨hl,_,_⟩ := L73_aux1 hn h hm hk he hp
    have hk' : k+1 ≤ n := hk.2.1
    simp only [D, f, Finset.mem_product,Finset.mem_range]
    omega
  have hy (x : ℕ × ℕ) :
      (∑ P ∈ chosen b k y H with f P = x, Real.exp (logWt b k P)) = Z x := by
    obtain ⟨M0,K0⟩ := x
    let x := (M0,K0)
    have hset : (chosen b k y H).filter (fun P => f P = x) = retained b k y H x.1 x.2 := by
      ext P
      simp only [retained,Finset.mem_filter,f,x,Prod.mk.injEq]
      constructor
      · rintro ⟨hp,hl,hr⟩
        have hw := (L73_aux1 hn h hm hk he hp).2.1
        exact ⟨hp,hl,by omega⟩
      · rintro ⟨hp,hl,hr⟩
        exact ⟨hp,hl,by omega⟩
    unfold x at hset
    rw [hset]
    unfold Z
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro P hp
    obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp hp
    unfold logWt
    change P.card + K0 = k at hr
    rw [hl, show k - P.card = K0 by omega]
  have hne : D.Nonempty := ⟨(0,0), by simp [D]⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image D Z hne
  refine ⟨x.1,x.2,?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm']
  have ht := Finset.sum_le_sum (s := D) (fun z hz => hmax z hz)
  simp only [hy]
  rw [Finset.sum_const, nsmul_eq_mul] at ht
  have hd : (D.card : ℝ) = ((n : ℝ)+1)^2 := by
    simp [D,Finset.card_product,pow_two]
  rw [hd] at ht
  exact ht
theorem L73_aux3 (hn : cutoff ≤ n) {a c z : ℝ} (hz : 0 < z)
    (he : bigT n ≤ Real.log z) (h : z/2 ≤ ((n : ℝ)+1)^2 * (a * Real.exp c)) :
    0 < a ∧ bigT n - 4 * Real.log n ≤ Real.log a + c := by
  obtain ⟨hn',hl,_,_,_⟩ := L65_aux5 hn
  have hp : 0 < (n : ℝ) := by linarith
  have ha : 0 < a := by
    by_contra! h0
    have ht := mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos c).le
    linarith only [hz,h,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((n : ℝ)+1)) ht]
  have hs := Real.log_le_log (by positivity) h
  rw [Real.log_div hz.ne' (by norm_num),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_mul ha.ne' (Real.exp_pos c).ne',Real.log_exp] at hs
  push_cast at hs
  have ht := Real.log_le_log (by positivity : (0 : ℝ) < n+1)
    (by linarith only [hn'] : (n : ℝ)+1 ≤ 2*n)
  rw [Real.log_mul (by norm_num) hp.ne'] at ht
  exact ⟨ha,by linarith only [hs,ht,he,hl,Real.log_two_lt_d9]⟩
theorem L73 (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y) (cat : Catalog n)
    (hk : Base n k) (he : (fibers b H).Nonempty) (hg : Good b k y H)
    (hh : bigT n ≤ Real.log (ZZ b k H (pad y))) :
    ∃ M K r, Batch n b k y H M K r := by
  obtain ⟨M,K,hbound⟩ := L73_aux2 hn h hm hk he
  have hp : 0 ≤ pad y := by unfold pad; linarith only [hm.1]
  have hz := L67_aux1 hp b k H
  obtain ⟨hpos,hscore⟩ := L73_aux3 hn hz hh (hg.2.2.trans hbound)
  have hne := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨P,hP⟩ := hne
  obtain ⟨hc,hl,hr⟩ := Finset.mem_filter.mp hP
  have hparams := (L73_aux1 hn h hm hk he hc).2.2
  rw [hl,show k-P.card = K by omega] at hparams
  obtain ⟨r,hprof⟩ := (cat M K (b-1) hparams).2.2
  exact ⟨M,K,r,hk,he,hg,⟨P,hP⟩,hparams,hscore,hprof⟩
def clean (c : ℕ) (H : Fam n) (R : Block n) :=
  (R.powersetCard c).filter fun U => Disjoint (pairs U) (inside H)
def centerB (b : ℕ) (H : Fam n) (R : Block n) :=
  ∑ V ∈ clean (b-1) H R, ∑ U ∈ ordinary b H,
    (fair (pairs V ∪ free H U) - fair (pairs V) * fair (free H U))
def domainTilt (b : ℕ) (H : Fam n) (R : Block n) (q h : ℝ) (G : Graph n) :=
  let a := (clean (b-1) H R).card / pwr (Nat.choose (b-1) 2)
  let l := h * (∑ e ∈ free H R, (1+bias b H e)/2) - q*a + q*centerB b H R
  Real.exp (h * num (free H R) (indep G) - q * num (clean (b-1) H R) (indep G) - l)
def countIn (c : ℕ) (P : Fam n) (R : Block n) :=
  num P (fun U => U.card = c ∧ U ⊆ R)
def denseTrial (b k : ℕ) (y : ℝ) (H : Fam n) (M K : ℕ) (r : Profile) : Trial n :=
  let c := b-1
  let D := retained b k y H M K
  let N := d M
  let V := nu M c
  let f := edgesIn c r
  let q := if y ≤ 46/100 then (r c : ℝ)/V else 0
  let h := 2*(q*V*d c-f)/N
  let xi := -f/N
  let a := Real.exp (-f*Real.log 2 - f^2/(2*N) - (r c : ℝ)^2/(2*V) - r c*n/pwr c)
  let normal := fun i : Item n => normalizer b H K r (leftV i.1)
  { C := tokens D K c r (admB b H)
    term := fun i G => if proper G i.2 then
      min (domainTilt b H (leftV i.1) q h G) (Real.exp (powN n (1/5))) / normal i else 0
    raw := fun i => a * partWeight b H i.2 / normal i
    norm := D.card * multiplicity M c r * a
    near := fun i u => 98/100*(M : ℝ) < cores i.2 u.2
    farCost := fun i u =>
      let R := leftV i.1
      let T := leftV u.1
      let l := (R ∩ T).card
      let I := Ipair i.2 u.2
      Real.exp (I*(Real.log 2 + powN n (-45/100)) +
        xi^2*d l + q^2*nu l c +
        xi*(((inside i.2 ∩ pairs T).card : ℝ) + (inside u.2 ∩ pairs R).card) -
        q*(countIn c i.2 T + countIn c u.2 R))
    nearCost := fun i u => agreeCost H i.2 u.2
    loss := Real.exp (2*powN n (1/5))
    cap := Real.exp (powN n (1/10)) }
theorem L79_aux5 {i : Item n} (hi : i ∈ (denseTrial b k y H M K r).C) :
    i.1 ∈ retained b k y H M K ∧ (leftV i.1).card = M ∧
      i.2 ∈ shapes (leftV i.1) K (b-1) r ∧ admB b H i.2 := by
  change i ∈ tokens (retained b k y H M K) K (b-1) r (admB b H) at hi
  simp only [tokens, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hh := hi.1
  simp only [retained, Finset.mem_filter] at hh
  exact ⟨hi.1, hh.2.1, hi.2⟩
theorem L85_aux1 {G : Graph n} (hb : 2 ≤ b) (hf : family b G = H) :
    proper G (available b H) := by
  intro U hU
  rcases Finset.mem_union.mp hU with hu|hu
  · rw [← hf] at hu
    simp only [family,Finset.mem_filter] at hu
    exact hu.2.2
  obtain ⟨hc,hs⟩ := (Finset.mem_filter.mp hu).2
  intro x hx y hy hxy
  have hp : ({x,y} : Block n) ⊆ U := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> assumption
  obtain ⟨V,hsub,hV,hcV⟩ := Finset.exists_subsuperset_card_eq hp
    (by rw [Finset.card_pair hxy.ne]; exact hb) (by omega : b ≤ U.card)
  have hv := hs (Finset.mem_powersetCard.mpr ⟨hV,hcV⟩)
  rw [← hf] at hv
  simp only [family,Finset.mem_filter] at hv
  exact hv.2.2 x (hsub (by simp)) y (hsub (by simp)) hxy
theorem L85_aux2 {G : Graph n} {D : Fam n} (hp : proper G D)
    (hc : ∀ x : Fin n, ∃ U ∈ D, x ∈ U) : chi G ≤ D.card := by
  have he (x : Fin n) : ∃ U : ↥D, x ∈ U.val := by
    obtain ⟨U,hU,hx⟩ := hc x
    exact ⟨⟨U,hU⟩,hx⟩
  choose f hf using he
  have hv : ∀ {x y : Fin n}, G.Adj x y → f x ≠ f y := by
    intro x y hxy heq
    exact hp (f y).val (f y).property x (heq ▸ hf x) y (hf y) hxy
  have ht := (SimpleGraph.Coloring.mk f hv).colorable.chromaticNumber_le
  rw [Fintype.card_coe] at ht
  exact ENat.toNat_le_of_le_natCast ht
theorem L85 (hn : cutoff ≤ n) (h : Dense n b y) (u : Batch n b k y H M K r) :
    (denseTrial b k y H M K r).Valid (fibers b H) k := by
  intro G hG hbad
  have hb : 2 ≤ b := by
    have hc := u.params.2.2.2.2.1
    by_contra! h'
    rw [show b-1 = 0 by omega,Nat.cast_zero] at hc
    linarith only [hc, show (0 : ℝ) ≤ M/(K:ℝ) by positivity]
  have hf : family b G = H := by
    simp only [fibers,fiber,Finset.mem_filter] at hG
    exact hG.2
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hi1,_,hi2,_⟩ := L79_aux5 hi
  simp only [retained,chosen,packs,Finset.mem_filter,Finset.mem_powerset] at hi1
  simp only [shapes,bins,Finset.mem_filter] at hi2
  have he := hi2.1.2.2.1
  have hc := hi2.1.2.2.2.1
  have hp : ¬ proper G i.2 := by
    intro hp
    have hu : proper G (i.1 ∪ i.2) := by
      intro U hU
      rcases Finset.mem_union.mp hU with hh|hh
      · exact L85_aux1 hb hf _ (hi1.1.1.1 hh)
      exact hp _ hh
    have hcover (x : Fin n) : ∃ U ∈ i.1 ∪ i.2, x ∈ U := by
      by_cases hx : x ∈ unionV i.1
      · obtain ⟨U,hU,hx⟩ := Finset.mem_biUnion.mp hx
        exact ⟨U,Finset.mem_union.mpr (Or.inl hU),hx⟩
      have hv : x ∈ unionV i.2 := by
        rw [he]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩
      obtain ⟨U,hU,hx⟩ := Finset.mem_biUnion.mp hv
      exact ⟨U,Finset.mem_union.mpr (Or.inr hU),hx⟩
    have hle := (L85_aux2 hu hcover).trans (Finset.card_union_le _ _)
    rw [hc,hi1.2.2] at hle
    exact (not_le_of_gt hbad) hle
  simp only [denseTrial,if_neg hp]

open OMA.R_erdos_1156_R2_H3_R1 (packingScore eligibleProfiles trialData)

set_option maxHeartbeats 7000000 in
lemma packing_eq {p : ℝ} (hp : p = pad y) :
    (packingScore n b p).exists.choose = Zscore n b (pad y) := by
  subst p
  exact (packingScore n b (pad y)).exists.choose_spec

set_option maxHeartbeats 5000000 in
lemma eligible_iff {p : ℝ} (hp : p = pad y) :
    (M,K,r) ∈ (eligibleProfiles n b k y p H).exists.choose ↔
      Batch n b k y H M K r ∧ bitTilt b H ∧ BitLoss ∧ Catalog n := by
  subst p
  rw [(eligibleProfiles n b k y (pad y) H).exists.choose_spec]
  constructor
  · rintro ⟨a,b',c,d',e,f,g',rest⟩
    exact ⟨⟨a,b',c,d',e,f,g'⟩,rest⟩
  · rintro ⟨u,rest⟩
    exact ⟨u.hk,u.he,u.hg,u.ne,u.params,u.score,u.prof,rest⟩

set_option maxHeartbeats 5000000 in
lemma data_eq {p : ℝ} (hp : p = pad y) :
    (trialData n b k y p H M K r).exists.choose =
      (let t := denseTrial b k y H M K r
       ((t.C,t.term,t.raw,t.norm), (t.near,t.farCost,t.nearCost),
          (t.loss,t.cap), fibers b H)) := by
  subst p
  exact (trialData n b k y (pad y) H M K r).exists.choose_spec
theorem enough_of_batches (hn : cutoff ≤ n) (h : Dense n b y) (hm : margin y) (cat : Catalog n)
    (cond : ∀ {k : ℕ} {H : Fam n} {M K : ℕ} {r : Profile},
      Batch n b k y H M K r →
      mass (fibers b H) (fun G => bigT n ≤ Zscore n b (pad y) G k ∧ k < chi G) ≤
        err n/2) :
    Enough (Zscore n b (pad y)) (bigT n) := by
  intro k hk
  have h0 := L11 n
  have hg := L72 (L54 hn h) (L69 hn h) (L71 hn h hm hk)
  rw [← add_halves (err n)]
  apply L10 (family b) _ (Good b k y) _ (by linarith) hg
  intro H he ht
  by_cases high : bigT n ≤ Real.log (ZZ b k H (pad y))
  · obtain ⟨M,K,r,u⟩ := L73 hn h hm cat hk he ht high
    exact cond u
  unfold mass
  rw [L7]
  refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)) (by linarith)
  apply Finset.sum_nonpos
  intro G hG
  simp only [fiber, Finset.mem_filter] at hG
  apply le_of_eq
  apply if_neg
  intro hf
  have hc := hf.1
  unfold Zscore at hc
  rw [hG.2] at hc
  exact high hc

end
end OMA.S_erdos_1156

open OMA.S_erdos_1156

open OMA.R_erdos_1156_R2_H3_R1 (packingScore eligibleProfiles trialData)

set_option maxHeartbeats 7000000 in
theorem OMA.solution : OMA.R_erdos_1156_R2_H3_R1.H2 := by
  intro n b y hn h1 h2 h3 h4 p
  have h : Dense n b y := ⟨h1,h2,h3,h4⟩
  have hp : p = pad y := by
    unfold p pad rho row
    split_ifs <;> rfl
  intro estimates
  rewrite [packing_eq hp]
  refine enough_of_batches hn h (L52 h) (L25 hn) ?_
  intro k H M K r u
  have ht := L70 hn h u.he u.hg.1 L30a
  have stats := estimates k H M K r
    ((eligible_iff hp).mpr ⟨u, ht, L30a, L25 hn⟩)
  rw [data_eq hp] at stats
  let T := denseTrial b k y H M K r
  let s := fibers b H
  have all : T.ScaleOK ∧ T.First s ∧ T.Close s ∧ T.Far s ∧ T.FarSum ∧ T.CloseSum :=
    stats
  obtain ⟨hs,hf,hc,ha,hp,hq⟩ := all
  refine L30 T s u.he _ ?_ hs hf ha hp hc hq
  exact fun G hG hbad => L85 hn h u G hG hbad.2
