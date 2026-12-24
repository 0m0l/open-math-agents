import OMAStatements.S_mo_76075

open OMA.S_mo_76075

namespace OMA.P_mo_76075

/-! ### Part 1: Breakpoints via Darboux's theorem -/

noncomputable def slope {n : ℕ} (b : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, b i * (if x i then (1 : ℝ) else 0)

lemma hasDerivAt_objective {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    (x : Fin n → Bool) (t : ℝ) :
    HasDerivAt (objective a b c x) (slope b x) t := by
  unfold objective slope
  have h1 : HasDerivAt
      (fun t : ℝ => ∑ i : Fin n, (a i + b i * t) * (if x i then (1 : ℝ) else 0))
      (∑ i : Fin n, b i * (if x i then (1 : ℝ) else 0)) t := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ => (a i + b i * t) * (if x i then (1 : ℝ) else 0))
          (b i * (if x i then (1 : ℝ) else 0)) t := by
      intro i _
      have hlin : HasDerivAt (fun t : ℝ => a i + b i * t) (b i) t := by
        simpa using ((hasDerivAt_id t).const_mul (b i)).const_add (a i)
      simpa using hlin.mul_const (if x i then (1 : ℝ) else 0)
    exact HasDerivAt.fun_sum hterm
  simpa using h1.add_const (∑ i : Fin n, ∑ j : Fin n, c i j * (if x i then (1 : ℝ) else 0) * (if x j then (1 : ℝ) else 0))

lemma deriv_f_mem_range_slope {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    (t : ℝ) (h : DifferentiableAt ℝ (f a b c) t) :
    deriv (f a b c) t ∈ Set.range (slope b) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x : Fin n → Bool => objective a b c x t)
  change f a b c t = objective a b c x t at hx
  refine ⟨x, ?_⟩
  have hmin : IsLocalMin (fun s => objective a b c x s - f a b c s) t := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hle : f a b c s ≤ objective a b c x s :=
      Finset.inf'_le (fun y : Fin n → Bool => objective a b c y s) (Finset.mem_univ x)
    have heq : objective a b c x t - f a b c t = 0 := by linarith
    linarith
  have hd : HasDerivAt (fun s => objective a b c x s - f a b c s)
      (slope b x - deriv (f a b c) t) t :=
    (hasDerivAt_objective a b c x t).sub h.hasDerivAt
  have h0 : slope b x - deriv (f a b c) t = 0 := hmin.hasDerivAt_eq_zero hd
  linarith

lemma exists_breakpoint_between {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    {t₁ t₂ s₁ s₂ : ℝ} (ht : t₁ < t₂) (hs : s₂ < s₁)
    (h₁ : HasDerivAt (f a b c) s₁ t₁) (h₂ : HasDerivAt (f a b c) s₂ t₂) :
    ∃ t ∈ Set.Ioo t₁ t₂, t ∈ breakpoints a b c := by
  by_contra hnone
  push_neg at hnone
  have hdiff : ∀ t ∈ Set.Icc t₁ t₂, DifferentiableAt ℝ (f a b c) t := by
    intro t ht'
    rcases eq_or_lt_of_le ht'.1 with rfl | hlt1
    · exact h₁.differentiableAt
    rcases eq_or_lt_of_le ht'.2 with rfl | hlt2
    · exact h₂.differentiableAt
    have hmem := hnone t ⟨hlt1, hlt2⟩
    simpa [breakpoints] using hmem
  have hsub : Set.Ioo s₂ s₁ ⊆ Set.range (slope b) := by
    intro m hm
    have hderiv_w : ∀ t ∈ Set.Icc t₁ t₂,
        HasDerivWithinAt (f a b c) (deriv (f a b c) t) (Set.Icc t₁ t₂) t :=
      fun t ht' => (hdiff t ht').hasDerivAt.hasDerivWithinAt
    have hd1 : deriv (f a b c) t₁ = s₁ := h₁.deriv
    have hd2 : deriv (f a b c) t₂ = s₂ := h₂.deriv
    obtain ⟨t, ht_mem, hdt⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt ht.le hderiv_w (m := m)
      (by rw [hd1]; exact hm.2) (by rw [hd2]; exact hm.1)
    rw [← hdt]
    exact deriv_f_mem_range_slope a b c t (hdiff t (Set.Ioo_subset_Icc_self ht_mem))
  have hfin : (Set.Ioo s₂ s₁).Finite := (Set.finite_range (slope b)).subset hsub
  exact Set.Ioo_infinite hs hfin

lemma breakpoints_encard_ge {n m : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    (pts slopes : Fin (m + 1) → ℝ)
    (hpts : StrictMono pts)
    (hslopes : StrictAnti slopes)
    (hderiv : ∀ i : Fin (m + 1), HasDerivAt (f a b c) (slopes i) (pts i)) :
    (m : ℕ∞) ≤ (breakpoints a b c).encard := by
  have hex : ∀ r : Fin m, ∃ t ∈ Set.Ioo (pts r.castSucc) (pts r.succ), t ∈ breakpoints a b c := by
    intro r
    exact exists_breakpoint_between a b c
      (hpts (Fin.castSucc_lt_succ (i := r)))
      (hslopes (Fin.castSucc_lt_succ (i := r)))
      (hderiv r.castSucc) (hderiv r.succ)
  choose g hg_mem hg_bp using hex
  have hinj : Function.Injective g := by
    intro r₁ r₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : g r₁ < pts r₁.succ := (hg_mem r₁).2
      have h2 : pts r₁.succ ≤ pts r₂.castSucc := hpts.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      have h3 : pts r₂.castSucc < g r₂ := (hg_mem r₂).1
      linarith
    · have h1 : g r₂ < pts r₂.succ := (hg_mem r₂).2
      have h2 : pts r₂.succ ≤ pts r₁.castSucc := hpts.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      have h3 : pts r₁.castSucc < g r₁ := (hg_mem r₁).1
      linarith
  have hsub : Set.range g ⊆ breakpoints a b c := by
    rintro _ ⟨r, rfl⟩
    exact hg_bp r
  calc (m : ℕ∞) = (Set.univ : Set (Fin m)).encard := by simp
    _ = (g '' Set.univ).encard := (hinj.encard_image Set.univ).symm
    _ = (Set.range g).encard := by simp
    _ ≤ (breakpoints a b c).encard := Set.encard_le_encard hsub

/-! ### Part 2: General flip-difference lemma -/

noncomputable def marg {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    (x : Fin n → Bool) (t : ℝ) (p : Fin n) : ℝ :=
  a p + b p * t +
    (∑ j : Fin n, c p j * (if x j then (1 : ℝ) else 0)) +
    (∑ i : Fin n, c i p * (if x i then (1 : ℝ) else 0))

lemma objective_update_sub {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    {p : Fin n} (hdiag : c p p = 0) (x : Fin n → Bool) (t : ℝ) :
    objective a b c (Function.update x p true) t -
      objective a b c (Function.update x p false) t = marg a b c x t p := by
  unfold objective marg
  set xT := Function.update x p true
  set xF := Function.update x p false
  have hlin : (∑ i : Fin n, (a i + b i * t) * (if xT i then (1 : ℝ) else 0)) -
      (∑ i : Fin n, (a i + b i * t) * (if xF i then (1 : ℝ) else 0)) = a p + b p * t := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
    · simp [xT, xF]
    · intro i _ hip
      simp [xT, xF, hip]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n, c i j * (if xT i then (1 : ℝ) else 0) * (if xT j then (1 : ℝ) else 0)) -
      (∑ i : Fin n, ∑ j : Fin n, c i j * (if xF i then (1 : ℝ) else 0) * (if xF j then (1 : ℝ) else 0)) =
      (∑ j : Fin n, c p j * (if x j then (1 : ℝ) else 0)) +
      (∑ i : Fin n, c i p * (if x i then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin n, c i j * (if xT i then (1 : ℝ) else 0) * (if xT j then (1 : ℝ) else 0)) -
        (∑ j : Fin n, c i j * (if xF i then (1 : ℝ) else 0) * (if xF j then (1 : ℝ) else 0)) =
        if i = p then ∑ j : Fin n, c p j * (if x j then (1 : ℝ) else 0)
        else c i p * (if x i then (1 : ℝ) else 0) := by
      intro i
      rw [← Finset.sum_sub_distrib]
      by_cases hip : i = p
      · subst hip
        simp only [ite_true]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjp : j = i
        · subst hjp; simp [hdiag]
        · simp [xT, xF, hjp]
      · simp only [hip, ite_false]
        rw [Finset.sum_eq_single p]
        · simp [xT, xF, hip]
        · intro j _ hjp
          simp [xT, xF, hip, hjp]
        · intro hp; exact absurd (Finset.mem_univ p) hp
    simp_rw [hsplit]
    rw [Finset.sum_ite, Finset.filter_eq', if_pos (Finset.mem_univ p), Finset.sum_singleton]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
    simp [hdiag, Finset.filter_ne']
  linarith

lemma minimizer_eq_true_of_marg_neg {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    {p : Fin n} (hdiag : c p p = 0) {x : Fin n → Bool} {t : ℝ}
    (hmin : objective a b c x t = f a b c t) (hm : marg a b c x t p < 0) :
    x p = true := by
  by_contra hne
  have hxf : x p = false := Bool.eq_false_iff.mpr hne
  have hupf : Function.update x p false = x := by
    ext i; by_cases h : i = p <;> simp [h, hxf]
  have hdiff := objective_update_sub a b c hdiag x t
  rw [hupf] at hdiff
  have hle : f a b c t ≤ objective a b c (Function.update x p true) t :=
    Finset.inf'_le _ (Finset.mem_univ _)
  linarith

lemma minimizer_eq_false_of_marg_pos {n : ℕ} (a b : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    {p : Fin n} (hdiag : c p p = 0) {x : Fin n → Bool} {t : ℝ}
    (hmin : objective a b c x t = f a b c t) (hm : 0 < marg a b c x t p) :
    x p = false := by
  by_contra hne
  have hxt : x p = true := by cases hx : x p <;> simp_all
  have hupt : Function.update x p true = x := by
    ext i; by_cases h : i = p <;> simp [h, hxt]
  have hdiff := objective_update_sub a b c hdiag x t
  rw [hupt] at hdiff
  have hle : f a b c t ≤ objective a b c (Function.update x p false) t :=
    Finset.inf'_le _ (Finset.mem_univ _)
  linarith

/-! ### Part 3: Binary decomposition and the 2k-vertex binary counter -/

lemma nat_binary_tail {k r d : ℕ} (hr : r < 2 ^ k) (hd : d ≤ k) :
    (∑ m ∈ Finset.Ico d k, 2 ^ m * (if r.testBit m then 1 else 0)) + r % 2 ^ d = r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction s generalizing d with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact Nat.mod_eq_of_lt (by simpa using hr)
  | succ s ih =>
    have hIco : Finset.Ico d (d + (s + 1)) = insert d (Finset.Ico (d + 1) (d + (s + 1))) := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
    have hstep : 2 ^ d * (if r.testBit d then 1 else 0) + r % 2 ^ d = r % 2 ^ (d + 1) := by
      have hdiv : r % 2 ^ (d + 1) = 2 ^ d * ((r / 2 ^ d) % 2) + r % 2 ^ d := by
        have h1 : r = 2 ^ d * (r / 2 ^ d) + r % 2 ^ d := (Nat.div_add_mod r (2 ^ d)).symm
        have h2 : r / 2 ^ d = 2 * (r / 2 ^ d / 2) + (r / 2 ^ d) % 2 := (Nat.div_add_mod (r / 2 ^ d) 2).symm
        have h3 : r = 2 ^ (d + 1) * (r / 2 ^ d / 2) + (2 ^ d * ((r / 2 ^ d) % 2) + r % 2 ^ d) := by
          calc r = 2 ^ d * (r / 2 ^ d) + r % 2 ^ d := h1
            _ = 2 ^ d * (2 * (r / 2 ^ d / 2) + (r / 2 ^ d) % 2) + r % 2 ^ d := by
                exact congrArg (fun z => 2 ^ d * z + r % 2 ^ d) h2
            _ = 2 ^ (d + 1) * (r / 2 ^ d / 2) + (2 ^ d * ((r / 2 ^ d) % 2) + r % 2 ^ d) := by
                rw [pow_succ]; ring
        have hlt : 2 ^ d * ((r / 2 ^ d) % 2) + r % 2 ^ d < 2 ^ (d + 1) := by
          have hlt1 : r % 2 ^ d < 2 ^ d := Nat.mod_lt r (by positivity)
          have hlt2 : (r / 2 ^ d) % 2 ≤ 1 := by omega
          have hmul : 2 ^ d * ((r / 2 ^ d) % 2) ≤ 2 ^ d * 1 := Nat.mul_le_mul_left _ hlt2
          rw [pow_succ]; omega
        calc r % 2 ^ (d + 1)
            = (2 ^ (d + 1) * (r / 2 ^ d / 2) + (2 ^ d * ((r / 2 ^ d) % 2) + r % 2 ^ d)) % 2 ^ (d + 1) := by
                rw [← h3]
          _ = 2 ^ d * ((r / 2 ^ d) % 2) + r % 2 ^ d := by
                rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hdiv]
      congr 1
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hmod2 : (r / 2 ^ d) % 2 = 0 ∨ (r / 2 ^ d) % 2 = 1 := by omega
      rcases hmod2 with h0 | h1
      · simp [h0]
      · simp [h1]
    have h1 : d + (s + 1) = (d + 1) + s := by omega
    have ih' := ih (d := d + 1) (by rwa [← h1]) (by omega)
    rw [← h1] at ih'
    linarith

lemma nat_binary_decomp {k r j : ℕ} (hr : r < 2 ^ k) (hj : j < k) :
    r = (∑ m ∈ Finset.Ico (j + 1) k, 2 ^ m * (if r.testBit m then 1 else 0)) +
      (if r.testBit j then 2 ^ j else 0) + r % 2 ^ j := by
  have h1 := nat_binary_tail hr (Nat.le_of_lt hj)
  have hIco : Finset.Ico j k = insert j (Finset.Ico (j + 1) k) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp)] at h1
  by_cases hb : r.testBit j <;> simp [hb] at h1 ⊢ <;> omega

lemma real_pow2_sum_Ico {k d : ℕ} (hd : d ≤ k) :
    ∑ m ∈ Finset.Ico d k, (2 : ℝ) ^ m = (2 : ℝ) ^ k - (2 : ℝ) ^ d := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction s with
  | zero => simp
  | succ s ih =>
    have hIco : Finset.Ico d (d + (s + 1)) = insert (d + s) (Finset.Ico d (d + s)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih (by omega)]
    rw [show d + (s + 1) = (d + s) + 1 by omega, pow_succ]
    ring

noncomputable def M (k : ℕ) : ℝ := (2 : ℝ) ^ (k + 3)

lemma M_ge_eight (k : ℕ) : (8 : ℝ) ≤ M k := by
  unfold M
  have h : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ (k + 3) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at h
  exact h

lemma M_pos (k : ℕ) : 0 < M k := by linarith [M_ge_eight k]

lemma geom_error_bound (k j : ℕ) (hj : j < k) :
    (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i < (M k) ^ j / 4 := by
  have hM : (8 : ℝ) ≤ M k := M_ge_eight k
  have hM1 : 0 < M k - 1 := by linarith
  have hgeom : (∑ i ∈ Finset.range j, (M k) ^ i) * (M k - 1) = (M k) ^ j - 1 :=
    geom_sum_mul (M k) j
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hj)
  have h2k : 4 * (2 : ℝ) ^ k ≤ M k - 1 := by
    unfold M
    have : (2 : ℝ) ^ (k + 3) = 8 * (2 : ℝ) ^ k := by
      rw [pow_add]; ring
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hMj : 0 < (M k) ^ j := pow_pos (M_pos k) j
  have hmul : 4 * ((2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i) * (M k - 1) <
      (M k) ^ j * (M k - 1) := by
    calc 4 * ((2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i) * (M k - 1)
        = 4 * (2 : ℝ) ^ j * ((∑ i ∈ Finset.range j, (M k) ^ i) * (M k - 1)) := by ring
      _ = 4 * (2 : ℝ) ^ j * ((M k) ^ j - 1) := by rw [hgeom]
      _ < 4 * (2 : ℝ) ^ j * (M k) ^ j := by
          have hpos : 0 < 4 * (2 : ℝ) ^ j := by positivity
          nlinarith
      _ ≤ (M k - 1) * (M k) ^ j := by nlinarith
      _ = (M k) ^ j * (M k - 1) := by ring
  nlinarith

noncomputable def a₀ (k : ℕ) (i : Fin (2 * k)) : ℝ :=
  if i.val < k then -(M k) ^ i.val * (2 : ℝ) ^ i.val
  else (M k) ^ (i.val - k) * ((2 : ℝ) ^ k - (2 : ℝ) ^ (i.val - k))

noncomputable def b₀ (k : ℕ) (i : Fin (2 * k)) : ℝ :=
  if i.val < k then (M k) ^ i.val else -(M k) ^ (i.val - k)

noncomputable def c₀ (k : ℕ) (p q : Fin (2 * k)) : ℝ :=
  if p.val < k ∧ k ≤ q.val ∧ p.val < q.val - k then
    -(M k) ^ p.val * (2 : ℝ) ^ (q.val - k)
  else if k ≤ p.val ∧ q.val < k ∧ p.val - k < q.val then
    -(M k) ^ (p.val - k) * (2 : ℝ) ^ q.val
  else 0

lemma c₀_nonpos (k : ℕ) (p q : Fin (2 * k)) : c₀ k p q ≤ 0 := by
  unfold c₀
  split_ifs
  · have : 0 ≤ (M k) ^ p.val * (2 : ℝ) ^ (q.val - k) := by
      exact mul_nonneg (pow_nonneg (M_pos k).le _) (by positivity)
    linarith
  · have : 0 ≤ (M k) ^ (p.val - k) * (2 : ℝ) ^ q.val := by
      exact mul_nonneg (pow_nonneg (M_pos k).le _) (by positivity)
    linarith
  · exact le_rfl

lemma c₀_diag (k : ℕ) (p : Fin (2 * k)) : c₀ k p p = 0 := by
  unfold c₀
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

def targetVec (k r : ℕ) (i : Fin (2 * k)) : Bool :=
  if i.val < k then !(r.testBit i.val) else r.testBit (i.val - k)

lemma sum_fin2k_split {k : ℕ} (g : Fin (2 * k) → ℝ) :
    ∑ i : Fin (2 * k), g i =
      (∑ j : Fin k, g ⟨j.val, by omega⟩) + (∑ j : Fin k, g ⟨k + j.val, by omega⟩) := by
  have h0 : ∑ i : Fin (2 * k), g i =
      ∑ m ∈ Finset.range (2 * k), if h : m < 2 * k then g ⟨m, h⟩ else (0 : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => if h : m < 2 * k then g ⟨m, h⟩ else (0 : ℝ))]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have h1 : (∑ j : Fin k, g ⟨j.val, by omega⟩) =
      ∑ m ∈ Finset.range k, if h : m < k then g ⟨m, by omega⟩ else (0 : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => if h : m < k then g ⟨m, by omega⟩ else (0 : ℝ))]
    refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  have h2 : (∑ j : Fin k, g ⟨k + j.val, by omega⟩) =
      ∑ m ∈ Finset.range k, if h : m < k then g ⟨k + m, by omega⟩ else (0 : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => if h : m < k then g ⟨k + m, by omega⟩ else (0 : ℝ))]
    refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  rw [h0, h1, h2, show Finset.range (2 * k) = Finset.range (k + k) by congr 1; omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < k := Finset.mem_range.mp hm
    have hm2 : m < 2 * k := by omega
    simp [hm', hm2]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < k := Finset.mem_range.mp hm
    have hm2 : k + m < 2 * k := by omega
    simp [hm', hm2]

lemma marg_uIdx {k : ℕ} (x : Fin (2 * k) → Bool) (t : ℝ) (j : ℕ) (hj : j < k) :
    marg (a₀ k) (b₀ k) (c₀ k) x t ⟨j, by omega⟩ =
      (M k) ^ j * (t - (2 : ℝ) ^ j -
        ∑ m ∈ Finset.Ico (j + 1) k, (2 : ℝ) ^ m *
          (if h : k + m < 2 * k then (if x ⟨k + m, h⟩ then (1 : ℝ) else 0) else 0)) -
      (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
        (if h : k + i < 2 * k then (if x ⟨k + i, h⟩ then (1 : ℝ) else 0) else 0) := by
  unfold marg
  have ha : a₀ k ⟨j, by omega⟩ = -(M k) ^ j * (2 : ℝ) ^ j := by simp [a₀, hj]
  have hb : b₀ k ⟨j, by omega⟩ = (M k) ^ j := by simp [b₀, hj]
  rw [ha, hb]
  have hs1 : ∑ q : Fin (2 * k), c₀ k ⟨j, by omega⟩ q * (if x q then (1 : ℝ) else 0) =
      -(M k) ^ j * ∑ m ∈ Finset.Ico (j + 1) k, (2 : ℝ) ^ m *
        (if h : k + m < 2 * k then (if x ⟨k + m, h⟩ then (1 : ℝ) else 0) else 0) := by
    rw [sum_fin2k_split]
    have hleft : ∑ q : Fin k, c₀ k ⟨j, by omega⟩ ⟨q.val, by omega⟩ *
        (if x ⟨q.val, by omega⟩ then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hc : c₀ k ⟨j, by omega⟩ ⟨q.val, by omega⟩ = 0 := by
        unfold c₀; dsimp only; split_ifs <;> first | omega | rfl
      simp [hc]
    rw [hleft, zero_add]
    have htoRange : (∑ m : Fin k, c₀ k ⟨j, by omega⟩ ⟨k + m.val, by omega⟩ *
          (if x ⟨k + m.val, by omega⟩ then (1 : ℝ) else 0)) =
        ∑ m ∈ Finset.range k, if h : m < k then c₀ k ⟨j, by omega⟩ ⟨k + m, by omega⟩ *
          (if x ⟨k + m, by omega⟩ then (1 : ℝ) else 0) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => if h : m < k then c₀ k ⟨j, by omega⟩ ⟨k + m, by omega⟩ *
        (if x ⟨k + m, by omega⟩ then (1 : ℝ) else 0) else (0 : ℝ))]
      refine Finset.sum_congr rfl fun m _ => by simp [m.isLt]
    rw [htoRange]
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (s₁ := Finset.Ico (j + 1) k) (s₂ := Finset.range k)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : j + 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm2 : m < k := (Finset.mem_Ico.mp hm).2
      have hkm : k + m < 2 * k := by omega
      have hc : c₀ k ⟨j, by omega⟩ ⟨k + m, hkm⟩ = -(M k) ^ j * (2 : ℝ) ^ m := by
        unfold c₀; dsimp only
        have hcond : j < k ∧ k ≤ k + m ∧ j < k + m - k := by omega
        rw [if_pos hcond]
        simp
      simp only [hm2, hkm, dite_true, hc]
      ring
    · intro m hm; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
    · intro m hm hnot
      have hm2 : m < k := Finset.mem_range.mp hm
      have hle : m ≤ j := by
        simp only [Finset.mem_Ico] at hnot; omega
      have hc : c₀ k ⟨j, by omega⟩ ⟨k + m, by omega⟩ = 0 := by
        unfold c₀; dsimp only; split_ifs <;> first | omega | rfl
      simp [hm2, hc]
  have hs2 : ∑ q : Fin (2 * k), c₀ k q ⟨j, by omega⟩ * (if x q then (1 : ℝ) else 0) =
      -(2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
        (if h : k + i < 2 * k then (if x ⟨k + i, h⟩ then (1 : ℝ) else 0) else 0) := by
    rw [sum_fin2k_split]
    have hleft : ∑ q : Fin k, c₀ k ⟨q.val, by omega⟩ ⟨j, by omega⟩ *
        (if x ⟨q.val, by omega⟩ then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hc : c₀ k ⟨q.val, by omega⟩ ⟨j, by omega⟩ = 0 := by
        unfold c₀; dsimp only; split_ifs <;> first | omega | rfl
      simp [hc]
    rw [hleft, zero_add]
    have htoRange : (∑ i : Fin k, c₀ k ⟨k + i.val, by omega⟩ ⟨j, by omega⟩ *
          (if x ⟨k + i.val, by omega⟩ then (1 : ℝ) else 0)) =
        ∑ i ∈ Finset.range k, if h : i < k then c₀ k ⟨k + i, by omega⟩ ⟨j, by omega⟩ *
          (if x ⟨k + i, by omega⟩ then (1 : ℝ) else 0) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < k then c₀ k ⟨k + i, by omega⟩ ⟨j, by omega⟩ *
        (if x ⟨k + i, by omega⟩ then (1 : ℝ) else 0) else (0 : ℝ))]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [htoRange]
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (s₁ := Finset.range j) (s₂ := Finset.range k)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : i < j := Finset.mem_range.mp hi
      have hi2 : i < k := by omega
      have hki : k + i < 2 * k := by omega
      have hc : c₀ k ⟨k + i, hki⟩ ⟨j, by omega⟩ = -(M k) ^ i * (2 : ℝ) ^ j := by
        unfold c₀; dsimp only
        have h1 : ¬ (k + i < k ∧ k ≤ j ∧ k + i < j - k) := by omega
        have h2 : k ≤ k + i ∧ j < k ∧ k + i - k < j := by omega
        rw [if_neg h1, if_pos h2]
        simp
      simp only [hi2, hki, dite_true, hc]
      ring
    · intro i hi; exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hj)
    · intro i hi hnot
      have hi2 : i < k := Finset.mem_range.mp hi
      have hge : j ≤ i := by
        simp only [Finset.mem_range] at hnot; omega
      have hc : c₀ k ⟨k + i, by omega⟩ ⟨j, by omega⟩ = 0 := by
        unfold c₀; dsimp only; split_ifs <;> first | omega | rfl
      simp [hi2, hc]
  rw [hs1, hs2]
  ring

lemma marg_vIdx {k : ℕ} (x : Fin (2 * k) → Bool) (t : ℝ) (j : ℕ) (hj : j < k) :
    marg (a₀ k) (b₀ k) (c₀ k) x t ⟨k + j, by omega⟩ =
      (M k) ^ j * ((2 : ℝ) ^ k - (2 : ℝ) ^ j - t -
        ∑ m ∈ Finset.Ico (j + 1) k, (2 : ℝ) ^ m *
          (if h : m < 2 * k then (if x ⟨m, h⟩ then (1 : ℝ) else 0) else 0)) -
      (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
        (if h : i < 2 * k then (if x ⟨i, h⟩ then (1 : ℝ) else 0) else 0) := by
  unfold marg
  have ha : a₀ k ⟨k + j, by omega⟩ = (M k) ^ j * ((2 : ℝ) ^ k - (2 : ℝ) ^ j) := by
    unfold a₀; simp [show ¬ (k + j < k) by omega]
  have hb : b₀ k ⟨k + j, by omega⟩ = -(M k) ^ j := by
    unfold b₀; simp [show ¬ (k + j < k) by omega]
  rw [ha, hb]
  have hs1 : ∑ q : Fin (2 * k), c₀ k ⟨k + j, by omega⟩ q * (if x q then (1 : ℝ) else 0) =
      -(M k) ^ j * ∑ m ∈ Finset.Ico (j + 1) k, (2 : ℝ) ^ m *
        (if h : m < 2 * k then (if x ⟨m, h⟩ then (1 : ℝ) else 0) else 0) := by
    rw [sum_fin2k_split]
    have hright : ∑ q : Fin k, c₀ k ⟨k + j, by omega⟩ ⟨k + q.val, by omega⟩ *
        (if x ⟨k + q.val, by omega⟩ then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hc : c₀ k ⟨k + j, by omega⟩ ⟨k + q.val, by omega⟩ = 0 := by
        unfold c₀; dsimp only; split_ifs <;> first | omega | rfl
      simp [hc]
    rw [hright, add_zero]
    have htoRange : (∑ m : Fin k, c₀ k ⟨k + j, by omega⟩ ⟨m.val, by omega⟩ *
          (if x ⟨m.val, by omega⟩ then (1 : ℝ) else 0)) =
        ∑ m ∈ Finset.range k, if h : m < k then c₀ k ⟨k + j, by omega⟩ ⟨m, by omega⟩ *
          (if x ⟨m, by omega⟩ then (1 : ℝ) else 0) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => if h : m < k then c₀ k ⟨k + j, by omega⟩ ⟨m, by omega⟩ *
        (if x ⟨m, by omega⟩ then (1 : ℝ) else 0) else (0 : ℝ))]
      refine Finset.sum_congr rfl fun m _ => by simp [m.isLt]
    rw [htoRange]
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (s₁ := Finset.Ico (j + 1) k) (s₂ := Finset.range k)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : j + 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm2 : m < k := (Finset.mem_Ico.mp hm).2
      have hm2k : m < 2 * k := by omega
      have hc : c₀ k ⟨k + j, by omega⟩ ⟨m, hm2k⟩ = -(M k) ^ j * (2 : ℝ) ^ m := by
        unfold c₀; dsimp only
        have h1 : ¬ (k + j < k ∧ k ≤ m ∧ k + j < m - k) := by omega
        have h2 : k ≤ k + j ∧ m < k ∧ k + j - k < m := by omega
        rw [if_neg h1, if_pos h2]
        simp
      simp only [hm2, hm2k, dite_true, hc]
      ring
    · intro m hm; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
    · intro m hm hnot
      have hm2 : m < k := Finset.mem_range.mp hm
      have hle : m ≤ j := by
        simp only [Finset.mem_Ico] at hnot; omega
      have hc : c₀ k ⟨k + j, by omega⟩ ⟨m, by omega⟩ = 0 := by
        unfold c₀; dsimp only; split_ifs <;> first | omega | rfl
      simp [hm2, hc]
  have hs2 : ∑ q : Fin (2 * k), c₀ k q ⟨k + j, by omega⟩ * (if x q then (1 : ℝ) else 0) =
      -(2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
        (if h : i < 2 * k then (if x ⟨i, h⟩ then (1 : ℝ) else 0) else 0) := by
    rw [sum_fin2k_split]
    have hright : ∑ q : Fin k, c₀ k ⟨k + q.val, by omega⟩ ⟨k + j, by omega⟩ *
        (if x ⟨k + q.val, by omega⟩ then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      have hc : c₀ k ⟨k + q.val, by omega⟩ ⟨k + j, by omega⟩ = 0 := by
        unfold c₀; dsimp only; split_ifs <;> first | omega | rfl
      simp [hc]
    rw [hright, add_zero]
    have htoRange : (∑ i : Fin k, c₀ k ⟨i.val, by omega⟩ ⟨k + j, by omega⟩ *
          (if x ⟨i.val, by omega⟩ then (1 : ℝ) else 0)) =
        ∑ i ∈ Finset.range k, if h : i < k then c₀ k ⟨i, by omega⟩ ⟨k + j, by omega⟩ *
          (if x ⟨i, by omega⟩ then (1 : ℝ) else 0) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < k then c₀ k ⟨i, by omega⟩ ⟨k + j, by omega⟩ *
        (if x ⟨i, by omega⟩ then (1 : ℝ) else 0) else (0 : ℝ))]
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [htoRange]
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (s₁ := Finset.range j) (s₂ := Finset.range k)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : i < j := Finset.mem_range.mp hi
      have hi2 : i < k := by omega
      have hi2k : i < 2 * k := by omega
      have hc : c₀ k ⟨i, hi2k⟩ ⟨k + j, by omega⟩ = -(M k) ^ i * (2 : ℝ) ^ j := by
        unfold c₀; dsimp only
        have h1 : i < k ∧ k ≤ k + j ∧ i < k + j - k := by omega
        rw [if_pos h1]
        simp
      simp only [hi2, hi2k, dite_true, hc]
      ring
    · intro i hi; exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) hj)
    · intro i hi hnot
      have hi2 : i < k := Finset.mem_range.mp hi
      have hge : j ≤ i := by
        simp only [Finset.mem_range] at hnot; omega
      have hc : c₀ k ⟨i, by omega⟩ ⟨k + j, by omega⟩ = 0 := by
        unfold c₀; dsimp only; split_ifs <;> first | omega | rfl
      simp [hi2, hc]
  rw [hs1, hs2]
  ring

lemma f_a₀_eq_targetVec {k r : ℕ} (hr : r < 2 ^ k) {t : ℝ}
    (ht : t ∈ Set.Ioo ((r : ℝ) + 1 / 4) ((r : ℝ) + 3 / 4)) :
    f (a₀ k) (b₀ k) (c₀ k) t = objective (a₀ k) (b₀ k) (c₀ k) (targetVec k r) t := by
  obtain ⟨x, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun x : Fin (2 * k) → Bool => objective (a₀ k) (b₀ k) (c₀ k) x t)
  change f (a₀ k) (b₀ k) (c₀ k) t = objective (a₀ k) (b₀ k) (c₀ k) x t at hmin
  rw [hmin]
  suffices hx : x = targetVec k r by rw [hx]
  have hbits : ∀ d : ℕ, ∀ j : ℕ, (hj : j < k) → k - 1 - j = d →
      x ⟨j, by omega⟩ = !(r.testBit j) ∧ x ⟨k + j, by omega⟩ = r.testBit j := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hj hd
      have hhigher : ∀ m : ℕ, j + 1 ≤ m → (hm : m < k) →
          x ⟨m, by omega⟩ = !(r.testBit m) ∧ x ⟨k + m, by omega⟩ = r.testBit m := by
        intro m hm1 hm2
        exact ih (k - 1 - m) (by omega) m hm2 rfl
      set q : ℝ := ∑ m ∈ Finset.Ico (j + 1) k, (2 : ℝ) ^ m * (if r.testBit m then (1 : ℝ) else 0)
      have hsum_v : ∑ m ∈ Finset.Ico (j + 1) k, (2 : ℝ) ^ m *
          (if h : k + m < 2 * k then (if x ⟨k + m, h⟩ then (1 : ℝ) else 0) else 0) = q := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : j + 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm2 : m < k := (Finset.mem_Ico.mp hm).2
        have hkm : k + m < 2 * k := by omega
        simp only [hkm, dite_true, (hhigher m hm1 hm2).2]
      have hsum_u : ∑ m ∈ Finset.Ico (j + 1) k, (2 : ℝ) ^ m *
          (if h : m < 2 * k then (if x ⟨m, h⟩ then (1 : ℝ) else 0) else 0) =
          (2 : ℝ) ^ k - (2 : ℝ) ^ (j + 1) - q := by
        have h1 : ∑ m ∈ Finset.Ico (j + 1) k, (2 : ℝ) ^ m *
            (if h : m < 2 * k then (if x ⟨m, h⟩ then (1 : ℝ) else 0) else 0) =
            ∑ m ∈ Finset.Ico (j + 1) k, ((2 : ℝ) ^ m - (2 : ℝ) ^ m * (if r.testBit m then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 : j + 1 ≤ m := (Finset.mem_Ico.mp hm).1
          have hm2 : m < k := (Finset.mem_Ico.mp hm).2
          have hm2k : m < 2 * k := by omega
          simp only [hm2k, dite_true, (hhigher m hm1 hm2).1]
          cases r.testBit m <;> simp
        rw [h1, Finset.sum_sub_distrib, real_pow2_sum_Ico (by omega)]
      have hdecomp_nat := nat_binary_decomp hr hj
      have hdecomp : (r : ℝ) = q + (if r.testBit j then (2 : ℝ) ^ j else 0) + ((r % 2 ^ j : ℕ) : ℝ) := by
        have hcast := congrArg (Nat.cast (R := ℝ)) hdecomp_nat
        push_cast at hcast
        simpa [q] using hcast
      have hmod_lt : ((r % 2 ^ j : ℕ) : ℝ) ≤ (2 : ℝ) ^ j - 1 := by
        have hlt : r % 2 ^ j < 2 ^ j := Nat.mod_lt r (by positivity)
        have hle : r % 2 ^ j + 1 ≤ 2 ^ j := hlt
        have hcast : ((r % 2 ^ j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast hle
        linarith
      have hmod_nonneg : (0 : ℝ) ≤ ((r % 2 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
      have herr_v : 0 ≤ (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
          (if h : k + i < 2 * k then (if x ⟨k + i, h⟩ then (1 : ℝ) else 0) else 0) := by
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (M_pos k).le _) (by split_ifs <;> norm_num)
      have herr_u : 0 ≤ (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
          (if h : i < 2 * k then (if x ⟨i, h⟩ then (1 : ℝ) else 0) else 0) := by
        apply mul_nonneg (by positivity)
        apply Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (M_pos k).le _) (by split_ifs <;> norm_num)
      have herr_v_le : (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
          (if h : k + i < 2 * k then (if x ⟨k + i, h⟩ then (1 : ℝ) else 0) else 0) < (M k) ^ j / 4 := by
        calc (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
              (if h : k + i < 2 * k then (if x ⟨k + i, h⟩ then (1 : ℝ) else 0) else 0)
            ≤ (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum fun i _ => ?_
              have hM : 0 ≤ (M k) ^ i := pow_nonneg (M_pos k).le _
              split_ifs <;> linarith
          _ < (M k) ^ j / 4 := geom_error_bound k j hj
      have herr_u_le : (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
          (if h : i < 2 * k then (if x ⟨i, h⟩ then (1 : ℝ) else 0) else 0) < (M k) ^ j / 4 := by
        calc (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i *
              (if h : i < 2 * k then (if x ⟨i, h⟩ then (1 : ℝ) else 0) else 0)
            ≤ (2 : ℝ) ^ j * ∑ i ∈ Finset.range j, (M k) ^ i := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum fun i _ => ?_
              have hM : 0 ≤ (M k) ^ i := pow_nonneg (M_pos k).le _
              split_ifs <;> linarith
          _ < (M k) ^ j / 4 := geom_error_bound k j hj
      have hMj : 0 < (M k) ^ j := pow_pos (M_pos k) j
      have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      have hmu := marg_uIdx x t j hj
      have hmv := marg_vIdx x t j hj
      rw [hsum_v] at hmu
      rw [hsum_u] at hmv
      cases hb : r.testBit j
      · simp only [hb, Bool.false_eq_true, ite_false, add_zero] at hdecomp
        have ht_upper : t - (2 : ℝ) ^ j - q < -(1 / 4 : ℝ) := by linarith [ht.2]
        have hmu_neg : marg (a₀ k) (b₀ k) (c₀ k) x t ⟨j, by omega⟩ < 0 := by
          nlinarith
        have hmv_pos : 0 < marg (a₀ k) (b₀ k) (c₀ k) x t ⟨k + j, by omega⟩ := by
          have hv_term : (2 : ℝ) ^ k - (2 : ℝ) ^ j - t - ((2 : ℝ) ^ k - (2 : ℝ) ^ (j + 1) - q) =
              (2 : ℝ) ^ j + q - t := by linarith
          rw [hv_term] at hmv
          nlinarith
        exact ⟨minimizer_eq_true_of_marg_neg _ _ _ (c₀_diag k _) hmin.symm hmu_neg,
          minimizer_eq_false_of_marg_pos _ _ _ (c₀_diag k _) hmin.symm hmv_pos⟩
      · simp only [hb, ite_true] at hdecomp
        have ht_lower : (1 / 4 : ℝ) < t - (2 : ℝ) ^ j - q := by linarith [ht.1]
        have hmu_pos : 0 < marg (a₀ k) (b₀ k) (c₀ k) x t ⟨j, by omega⟩ := by
          nlinarith
        have hmv_neg : marg (a₀ k) (b₀ k) (c₀ k) x t ⟨k + j, by omega⟩ < 0 := by
          have hv_term : (2 : ℝ) ^ k - (2 : ℝ) ^ j - t - ((2 : ℝ) ^ k - (2 : ℝ) ^ (j + 1) - q) =
              (2 : ℝ) ^ j + q - t := by linarith
          rw [hv_term] at hmv
          nlinarith
        exact ⟨minimizer_eq_false_of_marg_pos _ _ _ (c₀_diag k _) hmin.symm hmu_pos,
          minimizer_eq_true_of_marg_neg _ _ _ (c₀_diag k _) hmin.symm hmv_neg⟩
  ext i
  unfold targetVec
  by_cases hi : i.val < k
  · simp only [hi, ite_true]
    exact (hbits (k - 1 - i.val) i.val hi rfl).1
  · simp only [hi, ite_false]
    have hj : i.val - k < k := by omega
    have hidx : (⟨k + (i.val - k), by omega⟩ : Fin (2 * k)) = i := by
      ext; dsimp only; omega
    have hres := (hbits (k - 1 - (i.val - k)) (i.val - k) hj rfl).2
    rwa [hidx] at hres

lemma slope_targetVec_eq (k r : ℕ) :
    slope (b₀ k) (targetVec k r) =
      ∑ j ∈ Finset.range k, (M k) ^ j * (if r.testBit j then (-1 : ℝ) else 1) := by
  unfold slope
  rw [sum_fin2k_split]
  rw [← Finset.sum_add_distrib]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (M k) ^ j * (if r.testBit j then (-1 : ℝ) else 1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj' : j.val < k := j.isLt
  have h1 : b₀ k ⟨j.val, by omega⟩ = (M k) ^ j.val := by simp [b₀, hj']
  have h2 : b₀ k ⟨k + j.val, by omega⟩ = -(M k) ^ j.val := by
    unfold b₀; simp [show ¬ (k + j.val < k) by omega]
  have ht1 : targetVec k r ⟨j.val, by omega⟩ = !(r.testBit j.val) := by simp [targetVec, hj']
  have ht2 : targetVec k r ⟨k + j.val, by omega⟩ = r.testBit j.val := by
    unfold targetVec; simp [show ¬ (k + j.val < k) by omega]
  simp only [h1, h2, ht1, ht2]
  cases r.testBit j.val <;> simp <;> ring

lemma slope_targetVec_strictAnti (k : ℕ) {r s : ℕ} (hrs : r < s) (hs : s < 2 ^ k) :
    slope (b₀ k) (targetVec k s) < slope (b₀ k) (targetVec k r) := by
  have hr : r < 2 ^ k := lt_trans hrs hs
  set diff := (Finset.range k).filter (fun j => r.testBit j ≠ s.testBit j)
  have hne : diff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ j < k, r.testBit j = s.testBit j := by
      intro j hj
      by_contra h
      have : j ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h⟩
      rw [hemp] at this
      exact Finset.notMem_empty j this
    have hr0 := nat_binary_tail hr (Nat.zero_le k)
    have hs0 := nat_binary_tail hs (Nat.zero_le k)
    simp only [pow_zero, Nat.mod_one, add_zero] at hr0 hs0
    have heq : r = s := by
      rw [← hr0, ← hs0]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hall j (Finset.mem_Ico.mp hj).2]
    omega
  set m := diff.max' hne
  have hm_mem : m ∈ diff := Finset.max'_mem diff hne
  have hm_lt : m < k := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_ne : r.testBit m ≠ s.testBit m := (Finset.mem_filter.mp hm_mem).2
  have habove : ∀ j ∈ Finset.Ico (m + 1) k, r.testBit j = s.testBit j := by
    intro j hj
    by_contra h
    have hj_mem : j ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2, h⟩
    have hle : j ≤ m := Finset.le_max' diff j hj_mem
    have hgt : m + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    omega
  have hm_bits : r.testBit m = false ∧ s.testBit m = true := by
    have hdr := nat_binary_decomp hr hm_lt
    have hds := nat_binary_decomp hs hm_lt
    have hsame : ∑ j ∈ Finset.Ico (m + 1) k, 2 ^ j * (if r.testBit j then 1 else 0) =
        ∑ j ∈ Finset.Ico (m + 1) k, 2 ^ j * (if s.testBit j then 1 else 0) :=
      Finset.sum_congr rfl fun j hj => by rw [habove j hj]
    have hrmod : r % 2 ^ m < 2 ^ m := Nat.mod_lt r (by positivity)
    have hsmod : s % 2 ^ m < 2 ^ m := Nat.mod_lt s (by positivity)
    cases hbr : r.testBit m <;> cases hbs : s.testBit m
    · exact absurd (hbr.trans hbs.symm) hm_ne
    · exact ⟨rfl, rfl⟩
    · simp only [hbr, hbs, Bool.false_eq_true, ite_true, ite_false] at hdr hds
      omega
    · exact absurd (hbr.trans hbs.symm) hm_ne
  rw [slope_targetVec_eq, slope_targetVec_eq]
  have hsub : (∑ j ∈ Finset.range k, (M k) ^ j * (if r.testBit j then (-1 : ℝ) else 1)) -
      (∑ j ∈ Finset.range k, (M k) ^ j * (if s.testBit j then (-1 : ℝ) else 1)) =
      2 * (M k) ^ m + ∑ j ∈ Finset.range m, (M k) ^ j *
        ((if r.testBit j then (-1 : ℝ) else 1) - (if s.testBit j then (-1 : ℝ) else 1)) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : Finset.range k = Finset.range (m + 1) ∪ Finset.Ico (m + 1) k := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) k) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ j ∈ Finset.Ico (m + 1) k,
        ((M k) ^ j * (if r.testBit j then (-1 : ℝ) else 1) -
         (M k) ^ j * (if s.testBit j then (-1 : ℝ) else 1)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [habove j hj, sub_self]
    rw [hzero, add_zero, Finset.sum_range_succ, hm_bits.1, hm_bits.2]
    have hfactor : ∑ j ∈ Finset.range m,
        ((M k) ^ j * (if r.testBit j then (-1 : ℝ) else 1) -
         (M k) ^ j * (if s.testBit j then (-1 : ℝ) else 1)) =
        ∑ j ∈ Finset.range m, (M k) ^ j *
          ((if r.testBit j then (-1 : ℝ) else 1) - (if s.testBit j then (-1 : ℝ) else 1)) := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    ring
  have hbound : -(2 * ∑ j ∈ Finset.range m, (M k) ^ j) ≤
      ∑ j ∈ Finset.range m, (M k) ^ j *
        ((if r.testBit j then (-1 : ℝ) else 1) - (if s.testBit j then (-1 : ℝ) else 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hMj : 0 ≤ (M k) ^ j := pow_nonneg (M_pos k).le _
    cases r.testBit j <;> cases s.testBit j <;> simp <;> linarith
  have hgeom_lt : ∑ j ∈ Finset.range m, (M k) ^ j < (M k) ^ m := by
    have hM := M_ge_eight k
    have hgeom : (∑ j ∈ Finset.range m, (M k) ^ j) * (M k - 1) = (M k) ^ m - 1 :=
      geom_sum_mul (M k) m
    have hMm : 0 < (M k) ^ m := pow_pos (M_pos k) m
    nlinarith
  linarith

/-! ### Part 4: Degree-3 vertex-splitting reduction -/

noncomputable def splitWeight {N : ℕ} (a b : Fin N → ℝ) (c : Fin N → Fin N → ℝ) (T : ℝ) : ℝ :=
  (∑ i : Fin N, (|a i| + |c i i| + |b i| * T)) + (∑ i : Fin N, ∑ j : Fin N, |c i j|) + 1

lemma splitWeight_ge_one {N : ℕ} (a b : Fin N → ℝ) (c : Fin N → Fin N → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ splitWeight a b c T := by
  unfold splitWeight
  have h1 : 0 ≤ ∑ i : Fin N, (|a i| + |c i i| + |b i| * T) :=
    Finset.sum_nonneg fun i _ => by positivity
  have h2 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, |c i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  linarith

noncomputable def aSplit {N : ℕ} (a b : Fin N → ℝ) (c : Fin N → Fin N → ℝ) (T : ℝ)
    (u : Fin (N * N)) : ℝ :=
  let ir := finProdFinEquiv.symm u
  let i := ir.1
  let r := ir.2
  (if r.val = 0 then a i + c i i else 0) +
  (if r.val + 1 < N then splitWeight a b c T else 0) +
  (if 0 < r.val then splitWeight a b c T else 0)

noncomputable def bSplit {N : ℕ} (b : Fin N → ℝ) (u : Fin (N * N)) : ℝ :=
  let ir := finProdFinEquiv.symm u
  if ir.2.val = 0 then b ir.1 else 0

noncomputable def cSplit {N : ℕ} (a b : Fin N → ℝ) (c : Fin N → Fin N → ℝ) (T : ℝ)
    (u v : Fin (N * N)) : ℝ :=
  let ir := finProdFinEquiv.symm u
  let js := finProdFinEquiv.symm v
  if ir.1 = js.1 ∧ ir.2.val + 1 = js.2.val then -2 * splitWeight a b c T
  else if ir.1 ≠ js.1 ∧ ir.2 = js.1 ∧ js.2 = ir.1 then c ir.1 js.1
  else 0

lemma cSplit_nonpos {N : ℕ} (a b : Fin N → ℝ) (c : Fin N → Fin N → ℝ)
    (hc : ∀ i j, c i j ≤ 0) {T : ℝ} (hT : 0 ≤ T) (u v : Fin (N * N)) :
    cSplit a b c T u v ≤ 0 := by
  unfold cSplit
  dsimp only
  have hW := splitWeight_ge_one a b c hT
  split_ifs
  · linarith
  · exact hc _ _
  · exact le_rfl

lemma cSplit_degree_le_three {N : ℕ} (a b : Fin N → ℝ) (c : Fin N → Fin N → ℝ) (T : ℝ)
    (u : Fin (N * N)) :
    {v : Fin (N * N) | cSplit a b c T u v ≠ 0 ∨ cSplit a b c T v u ≠ 0}.ncard ≤ 3 := by
  set ir := finProdFinEquiv.symm u
  set i := ir.1
  set r := ir.2
  set S1 : Finset (Fin (N * N)) := {finProdFinEquiv (r, i)}
  set S2 : Finset (Fin (N * N)) :=
    if h : r.val + 1 < N then {finProdFinEquiv (i, ⟨r.val + 1, h⟩)} else ∅
  set S3 : Finset (Fin (N * N)) :=
    if h : 0 < r.val then {finProdFinEquiv (i, ⟨r.val - 1, by omega⟩)} else ∅
  set S : Finset (Fin (N * N)) := S1 ∪ S2 ∪ S3
  have hsub : {v : Fin (N * N) | cSplit a b c T u v ≠ 0 ∨ cSplit a b c T v u ≠ 0} ⊆ (S : Set (Fin (N * N))) := by
    intro v hv
    set js := finProdFinEquiv.symm v
    have hv_eq : v = finProdFinEquiv js := (finProdFinEquiv.apply_symm_apply v).symm
    have hcase : (js.1 = i ∧ js.2.val = r.val + 1) ∨ (js.1 = i ∧ js.2.val + 1 = r.val) ∨
        (js.1 = r ∧ js.2 = i) := by
      rcases hv with h1 | h2
      · unfold cSplit at h1
        change (if ir.1 = js.1 ∧ ir.2.val + 1 = js.2.val then _ else if ir.1 ≠ js.1 ∧ ir.2 = js.1 ∧ js.2 = ir.1 then _ else 0) ≠ 0 at h1
        split_ifs at h1 with ha hb
        · left; exact ⟨ha.1.symm, ha.2.symm⟩
        · right; right; exact ⟨hb.2.1.symm, hb.2.2⟩
        · exact absurd rfl h1
      · unfold cSplit at h2
        change (if js.1 = ir.1 ∧ js.2.val + 1 = ir.2.val then _ else if js.1 ≠ ir.1 ∧ js.2 = ir.1 ∧ ir.2 = js.1 then _ else 0) ≠ 0 at h2
        split_ifs at h2 with ha hb
        · right; left; exact ⟨ha.1, ha.2⟩
        · right; right; exact ⟨hb.2.2.symm, hb.2.1⟩
        · exact absurd rfl h2
    simp only [Finset.mem_coe, S, S1, S2, S3, Finset.mem_union, Finset.mem_singleton]
    rcases hcase with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · left; right
      have hlt : r.val + 1 < N := by omega
      simp only [hlt, dite_true, Finset.mem_singleton]
      rw [hv_eq]
      congr 1; ext <;> simp [hj1, hj2, i, r]
    · right
      have hpos : 0 < r.val := by omega
      simp only [hpos, dite_true, Finset.mem_singleton]
      rw [hv_eq]
      congr 1; ext
      · simp [hj1, i]
      · simp [i, r]; omega
    · left; left
      rw [hv_eq]
      congr 1; ext <;> simp [hj1, hj2, i, r]
  have hcard : S.card ≤ 3 := by
    have h1 : S1.card ≤ 1 := by simp [S1]
    have h2 : S2.card ≤ 1 := by dsimp only [S2]; split_ifs <;> simp
    have h3 : S3.card ≤ 1 := by dsimp only [S3]; split_ifs <;> simp
    have hu1 : S.card ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le (S1 ∪ S2) S3
    have hu2 : (S1 ∪ S2).card ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    omega
  calc {v : Fin (N * N) | cSplit a b c T u v ≠ 0 ∨ cSplit a b c T v u ≠ 0}.ncard
      ≤ (S : Set (Fin (N * N))).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet S)
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ 3 := hcard

lemma objective_split_decomp {N : ℕ} (hN : 0 < N) (a b : Fin N → ℝ) (c : Fin N → Fin N → ℝ)
    (T : ℝ) (x' : Fin (N * N) → Bool) (t : ℝ) :
    let X : Fin N → Fin N → ℝ := fun i r => if x' (finProdFinEquiv (i, r)) then 1 else 0
    let W := splitWeight a b c T
    objective (aSplit a b c T) (bSplit b) (cSplit a b c T) x' t =
      (∑ i : Fin N, (a i + c i i + b i * t) * X i ⟨0, hN⟩) +
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then c i j * X i j * X j i else 0) +
      (∑ i : Fin N, ∑ r : Fin N, if h : r.val + 1 < N then W * (X i r - X i ⟨r.val + 1, h⟩) ^ 2 else 0) := by
  intro X W
  unfold objective
  have hlin : ∑ u : Fin (N * N), (aSplit a b c T u + bSplit b u * t) * (if x' u then (1 : ℝ) else 0) =
      (∑ i : Fin N, (a i + c i i + b i * t) * X i ⟨0, hN⟩) +
      (∑ i : Fin N, ∑ r : Fin N, if h : r.val + 1 < N then W * (X i r + X i ⟨r.val + 1, h⟩) else 0) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hterm : ∀ i r : Fin N,
        (aSplit a b c T (finProdFinEquiv (i, r)) + bSplit b (finProdFinEquiv (i, r)) * t) * X i r =
        (if r.val = 0 then (a i + c i i + b i * t) * X i r else 0) +
        (if r.val + 1 < N then W * X i r else 0) +
        (if 0 < r.val then W * X i r else 0) := by
      intro i r
      unfold aSplit bSplit
      simp only [Equiv.symm_apply_apply]
      split_ifs <;> ring
    simp_rw [show ∀ i r : Fin N, (if x' (finProdFinEquiv (i, r)) then (1 : ℝ) else 0) = X i r from fun _ _ => rfl]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h0 : ∀ i : Fin N, ∑ r : Fin N, (if r.val = 0 then (a i + c i i + b i * t) * X i r else 0) =
        (a i + c i i + b i * t) * X i ⟨0, hN⟩ := by
      intro i
      rw [Finset.sum_eq_single ⟨0, hN⟩]
      · simp
      · intro r _ hr
        have : r.val ≠ 0 := fun h0 => hr (Fin.ext h0)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h0]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hshift : ∑ r : Fin N, (if 0 < r.val then W * X i r else 0) =
        ∑ r : Fin N, (if h : r.val + 1 < N then W * X i ⟨r.val + 1, h⟩ else 0) := by
      cases N with
      | zero => exact (Nat.not_lt_zero 0 hN).elim
      | succ M =>
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, lt_self_iff_false, ite_false, zero_add, Fin.val_last,
          add_lt_iff_neg_right, not_lt_zero', dite_false, add_zero]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : 0 < r.succ.val := Nat.succ_pos r.val
        have h2 : r.castSucc.val + 1 < M + 1 := by simp [r.isLt]
        simp only [h1, ite_true, h2, dite_true]
        congr 2
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  have hquad : ∑ u : Fin (N * N), ∑ v : Fin (N * N),
        cSplit a b c T u v * (if x' u then (1 : ℝ) else 0) * (if x' v then (1 : ℝ) else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then c i j * X i j * X j i else 0) +
      (∑ i : Fin N, ∑ r : Fin N, if h : r.val + 1 < N then -2 * W * X i r * X i ⟨r.val + 1, h⟩ else 0) := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hinner : ∀ i r : Fin N,
        ∑ j : Fin N, ∑ s : Fin N,
          cSplit a b c T (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) * X i r * X j s =
        (if i ≠ r then c i r * X i r * X r i else 0) +
        (if h : r.val + 1 < N then -2 * W * X i r * X i ⟨r.val + 1, h⟩ else 0) := by
      intro i r
      have hsplit : ∀ j s : Fin N,
          cSplit a b c T (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) * X i r * X j s =
          (if i = j ∧ r.val + 1 = s.val then -2 * W * X i r * X j s else 0) +
          (if i ≠ j ∧ r = j ∧ s = i then c i j * X i r * X j s else 0) := by
        intro j s
        unfold cSplit
        simp only [Equiv.symm_apply_apply]
        by_cases h1 : i = j ∧ r.val + 1 = s.val
        · have h2 : ¬ (i ≠ j ∧ r = j ∧ s = i) := fun h => h.1 h1.1
          simp [h1, h2, W]
        · by_cases h2 : i ≠ j ∧ r = j ∧ s = i
          · simp [h1, h2]
          · simp [h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single i]
          · by_cases hir : i ≠ r <;> simp [hir]
          · intro s _ hsi; simp [hsi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro j _ hjr
          refine Finset.sum_eq_zero fun s _ => ?_
          have : r ≠ j := hjr.symm
          simp [this]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · rw [Finset.sum_eq_single i]
        · by_cases hlt : r.val + 1 < N
          · rw [dif_pos hlt]
            rw [Finset.sum_eq_single ⟨r.val + 1, hlt⟩]
            · simp
            · intro s _ hs
              have : r.val + 1 ≠ s.val := fun heq => hs (Fin.ext heq.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dif_neg hlt]
            refine Finset.sum_eq_zero fun s _ => ?_
            have : r.val + 1 ≠ s.val := by omega
            simp [this]
        · intro j _ hji
          refine Finset.sum_eq_zero fun s _ => ?_
          have : i ≠ j := hji.symm
          simp [this]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [show ∀ i r : Fin N, (if x' (finProdFinEquiv (i, r)) then (1 : ℝ) else 0) = X i r from fun _ _ => rfl]
    simp_rw [hinner, Finset.sum_add_distrib]
  rw [hlin, hquad]
  have hsq : ∀ i r : Fin N, ∀ h : r.val + 1 < N,
      W * (X i r + X i ⟨r.val + 1, h⟩) + -2 * W * X i r * X i ⟨r.val + 1, h⟩ =
      W * (X i r - X i ⟨r.val + 1, h⟩) ^ 2 := by
    intro i r h
    dsimp only [X]
    split_ifs <;> ring
  have hcombine :
      (∑ i : Fin N, ∑ r : Fin N, if h : r.val + 1 < N then W * (X i r + X i ⟨r.val + 1, h⟩) else 0) +
      (∑ i : Fin N, ∑ r : Fin N, if h : r.val + 1 < N then -2 * W * X i r * X i ⟨r.val + 1, h⟩ else 0) =
      ∑ i : Fin N, ∑ r : Fin N, if h : r.val + 1 < N then W * (X i r - X i ⟨r.val + 1, h⟩) ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · exact hsq i r h
    · ring
  linarith

lemma f_split_eq {N : ℕ} (hN : 0 < N) (a b : Fin N → ℝ) (c : Fin N → Fin N → ℝ)
    {T t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f (aSplit a b c T) (bSplit b) (cSplit a b c T) t = f a b c t := by
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  apply le_antisymm
  · obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun x : Fin N → Bool => objective a b c x t)
    change f a b c t = objective a b c x t at hx
    rw [hx]
    set x' : Fin (N * N) → Bool := fun u => x (finProdFinEquiv.symm u).1
    have hle : f (aSplit a b c T) (bSplit b) (cSplit a b c T) t ≤
        objective (aSplit a b c T) (bSplit b) (cSplit a b c T) x' t :=
      Finset.inf'_le _ (Finset.mem_univ x')
    have heq : objective (aSplit a b c T) (bSplit b) (cSplit a b c T) x' t = objective a b c x t := by
      rw [objective_split_decomp hN a b c T x' t]
      have hX : ∀ i r : Fin N, (if x' (finProdFinEquiv (i, r)) then (1 : ℝ) else 0) =
          (if x i then (1 : ℝ) else 0) := fun i r => by simp only [x', Equiv.symm_apply_apply]
      simp_rw [hX]
      have hzero : ∑ i : Fin N, ∑ r : Fin N,
          (if _ : r.val + 1 < N then splitWeight a b c T * ((if x i then (1 : ℝ) else 0) - (if x i then (1 : ℝ) else 0)) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
        split_ifs <;> ring
      rw [hzero, add_zero]
      unfold objective
      have hsplit_c : ∑ i : Fin N, ∑ j : Fin N,
            c i j * (if x i then (1 : ℝ) else 0) * (if x j then (1 : ℝ) else 0) =
          (∑ i : Fin N, c i i * (if x i then (1 : ℝ) else 0)) +
          (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then c i j * (if x i then (1 : ℝ) else 0) * (if x j then (1 : ℝ) else 0) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
        congr 1
        · cases x i <;> simp
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp [ne_comm]
      rw [hsplit_c, ← add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  · obtain ⟨x', _, hx'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun x' : Fin (N * N) → Bool => objective (aSplit a b c T) (bSplit b) (cSplit a b c T) x' t)
    change f (aSplit a b c T) (bSplit b) (cSplit a b c T) t =
      objective (aSplit a b c T) (bSplit b) (cSplit a b c T) x' t at hx'
    rw [hx']
    by_cases hconst : ∀ i r : Fin N, x' (finProdFinEquiv (i, r)) = x' (finProdFinEquiv (i, ⟨0, hN⟩))
    · set x : Fin N → Bool := fun i => x' (finProdFinEquiv (i, ⟨0, hN⟩))
      have hle : f a b c t ≤ objective a b c x t := Finset.inf'_le _ (Finset.mem_univ x)
      have heq : objective (aSplit a b c T) (bSplit b) (cSplit a b c T) x' t = objective a b c x t := by
        rw [objective_split_decomp hN a b c T x' t]
        have hX : ∀ i r : Fin N, (if x' (finProdFinEquiv (i, r)) then (1 : ℝ) else 0) =
            (if x i then (1 : ℝ) else 0) := fun i r => by simp [x, hconst i r]
        simp_rw [hX]
        have hzero : ∑ i : Fin N, ∑ r : Fin N,
            (if _ : r.val + 1 < N then splitWeight a b c T * ((if x i then (1 : ℝ) else 0) - (if x i then (1 : ℝ) else 0)) ^ 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
          split_ifs <;> ring
        rw [hzero, add_zero]
        unfold objective
        have hsplit_c : ∑ i : Fin N, ∑ j : Fin N,
              c i j * (if x i then (1 : ℝ) else 0) * (if x j then (1 : ℝ) else 0) =
            (∑ i : Fin N, c i i * (if x i then (1 : ℝ) else 0)) +
            (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then c i j * (if x i then (1 : ℝ) else 0) * (if x j then (1 : ℝ) else 0) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_comm]
          congr 1
          · cases x i <;> simp
          · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp [ne_comm]
        rw [hsplit_c, ← add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    · push_neg at hconst
      obtain ⟨i₀, r₀, hne⟩ := hconst
      have hex_adj : ∃ r : Fin N, ∃ h : r.val + 1 < N,
          x' (finProdFinEquiv (i₀, r)) ≠ x' (finProdFinEquiv (i₀, ⟨r.val + 1, h⟩)) := by
        by_contra hall
        push_neg at hall
        have hsame : ∀ m : ℕ, (hm : m < N) →
            x' (finProdFinEquiv (i₀, ⟨m, hm⟩)) = x' (finProdFinEquiv (i₀, ⟨0, hN⟩)) := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro hm
            have hm' : m < N := by omega
            rw [← hall ⟨m, hm'⟩ hm, ih hm']
        exact hne (hsame r₀.val r₀.isLt)
      obtain ⟨r₁, hr₁, hadj⟩ := hex_adj
      rw [objective_split_decomp hN a b c T x' t]
      set X : Fin N → Fin N → ℝ := fun i r => if x' (finProdFinEquiv (i, r)) then 1 else 0
      set W := splitWeight a b c T
      have hW : 1 ≤ W := splitWeight_ge_one a b c hT
      have hpath_ge : W ≤ ∑ i : Fin N, ∑ r : Fin N,
          if h : r.val + 1 < N then W * (X i r - X i ⟨r.val + 1, h⟩) ^ 2 else 0 := by
        have hnonneg : ∀ i r : Fin N,
            0 ≤ if h : r.val + 1 < N then W * (X i r - X i ⟨r.val + 1, h⟩) ^ 2 else 0 := by
          intro i r; split_ifs <;> positivity
        have hterm : W ≤ if h : r₁.val + 1 < N then W * (X i₀ r₁ - X i₀ ⟨r₁.val + 1, h⟩) ^ 2 else 0 := by
          rw [dif_pos hr₁]
          have hsq1 : (X i₀ r₁ - X i₀ ⟨r₁.val + 1, hr₁⟩) ^ 2 = 1 := by
            dsimp only [X]
            cases hb1 : x' (finProdFinEquiv (i₀, r₁)) <;>
            cases hb2 : x' (finProdFinEquiv (i₀, ⟨r₁.val + 1, hr₁⟩))
            · exact absurd (hb1.trans hb2.symm) hadj
            · norm_num
            · norm_num
            · exact absurd (hb1.trans hb2.symm) hadj
          rw [hsq1, mul_one]
        calc W ≤ if h : r₁.val + 1 < N then W * (X i₀ r₁ - X i₀ ⟨r₁.val + 1, h⟩) ^ 2 else 0 := hterm
          _ ≤ ∑ r : Fin N, if h : r.val + 1 < N then W * (X i₀ r - X i₀ ⟨r.val + 1, h⟩) ^ 2 else 0 :=
              Finset.single_le_sum (fun r _ => hnonneg i₀ r) (Finset.mem_univ r₁)
          _ ≤ ∑ i : Fin N, ∑ r : Fin N, if h : r.val + 1 < N then W * (X i r - X i ⟨r.val + 1, h⟩) ^ 2 else 0 :=
              Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun r _ => hnonneg i r) (Finset.mem_univ i₀)
      have hlin_ge : -(∑ i : Fin N, (|a i| + |c i i| + |b i| * T)) ≤
          ∑ i : Fin N, (a i + c i i + b i * t) * X i ⟨0, hN⟩ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : -( |a i| + |c i i| + |b i| * T ) ≤ a i + c i i + b i * t := by
          have ha := neg_abs_le (a i)
          have hc := neg_abs_le (c i i)
          have hb : -(|b i| * T) ≤ b i * t := by
            have hbt : -( |b i| * t ) ≤ b i * t := by nlinarith [neg_abs_le (b i), ht.1]
            have hle : |b i| * t ≤ |b i| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
            linarith
          linarith
        dsimp only [X]
        split_ifs
        · linarith
        · have : 0 ≤ |a i| + |c i i| + |b i| * T := by positivity
          linarith
      have hquad_ge : -(∑ i : Fin N, ∑ j : Fin N, |c i j|) ≤
          ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then c i j * X i j * X j i else 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [X]
        have hc := neg_abs_le (c i j)
        have ha := abs_nonneg (c i j)
        split_ifs <;> linarith
      have hf_le : f a b c t ≤ 0 := by
        have h0 : objective a b c (fun _ => false) t = 0 := by simp [objective]
        rw [← h0]
        exact Finset.inf'_le _ (Finset.mem_univ _)
      have hWdef : W = (∑ i : Fin N, (|a i| + |c i i| + |b i| * T)) + (∑ i : Fin N, ∑ j : Fin N, |c i j|) + 1 := rfl
      linarith

/-! ### Part 5: Combining for arbitrary k and polynomial-vs-exponential contradiction -/

lemma exists_deg3_many_breakpoints (k : ℕ) (hk : 1 ≤ k) :
    ∃ (a' b' : Fin ((2 * k) * (2 * k)) → ℝ) (c' : Fin ((2 * k) * (2 * k)) → Fin ((2 * k) * (2 * k)) → ℝ),
      (∀ u v, c' u v ≤ 0) ∧
      (∀ u, {v | c' u v ≠ 0 ∨ c' v u ≠ 0}.ncard ≤ 3) ∧
      (((2 ^ k - 1 : ℕ) : ℕ∞) ≤ (breakpoints a' b' c').encard) := by
  set N := 2 * k
  have hN : 0 < N := by omega
  set T : ℝ := (2 : ℝ) ^ k
  have hT : 0 ≤ T := by positivity
  refine ⟨aSplit (a₀ k) (b₀ k) (c₀ k) T, bSplit (b₀ k), cSplit (a₀ k) (b₀ k) (c₀ k) T,
    cSplit_nonpos _ _ _ (c₀_nonpos k) hT, cSplit_degree_le_three _ _ _ T, ?_⟩
  set m := 2 ^ k - 1
  have hm : m + 1 = 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  set pts : Fin (m + 1) → ℝ := fun r => (r.val : ℝ) + 1 / 2
  set slopes : Fin (m + 1) → ℝ := fun r => slope (b₀ k) (targetVec k r.val)
  have hpts : StrictMono pts := by
    intro r₁ r₂ hlt
    dsimp only [pts]
    have : (r₁.val : ℝ) < (r₂.val : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  have hslopes : StrictAnti slopes := by
    intro r₁ r₂ hlt
    exact slope_targetVec_strictAnti k hlt (by omega)
  have hderiv : ∀ r : Fin (m + 1),
      HasDerivAt (f (aSplit (a₀ k) (b₀ k) (c₀ k) T) (bSplit (b₀ k)) (cSplit (a₀ k) (b₀ k) (c₀ k) T))
        (slopes r) (pts r) := by
    intro r
    have hr : r.val < 2 ^ k := by omega
    have hnhds : Set.Ioo ((r.val : ℝ) + 1 / 4) ((r.val : ℝ) + 3 / 4) ∈ nhds (pts r) := by
      exact Ioo_mem_nhds (by dsimp only [pts]; linarith) (by dsimp only [pts]; linarith)
    have heq : f (aSplit (a₀ k) (b₀ k) (c₀ k) T) (bSplit (b₀ k)) (cSplit (a₀ k) (b₀ k) (c₀ k) T) =ᶠ[nhds (pts r)]
        objective (a₀ k) (b₀ k) (c₀ k) (targetVec k r.val) := by
      filter_upwards [hnhds] with t ht
      have ht_icc : t ∈ Set.Icc 0 T := by
        constructor
        · have : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
          linarith [ht.1]
        · have hle : (r.val : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hr
          linarith [ht.2]
      rw [f_split_eq hN (a₀ k) (b₀ k) (c₀ k) ht_icc]
      exact f_a₀_eq_targetVec hr ht
    exact (hasDerivAt_objective (a₀ k) (b₀ k) (c₀ k) (targetVec k r.val) (pts r)).congr_of_eventuallyEq heq
  exact breakpoints_encard_ge _ _ _ pts slopes hpts hslopes hderiv

lemma exists_exp_gt_poly (p : Polynomial ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ p.eval (4 * k ^ 2) * 8 ≤ 2 ^ k - 1 := by
  set D := p.natDegree
  set C := ∑ i ∈ Finset.range (D + 1), p.coeff i
  have hpoly : ∀ k : ℕ, 1 ≤ k →
      p.eval (4 * k ^ 2) * 8 + 1 ≤ (8 * C * 4 ^ D + 1) * k ^ (2 * D) := by
    intro k hk
    have h1 : 1 ≤ 4 * k ^ 2 := by nlinarith
    have heval : p.eval (4 * k ^ 2) ≤ C * (4 * k ^ 2) ^ D := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 hi')
    have hpow : (4 * k ^ 2) ^ D = 4 ^ D * k ^ (2 * D) := by
      rw [mul_pow, ← pow_mul]
    have hkD : 1 ≤ k ^ (2 * D) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  set A := 8 * C * 4 ^ D + 1
  have htend : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ (2 * D) / (2 : ℝ) ^ k)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt (2 * D) (by norm_num : (1 : ℝ) < 2)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ (2 * D) / (2 : ℝ) ^ k < 1 / ((A : ℝ) + 1) :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev
  set k := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hlt := hk₀ k (le_max_left _ _)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hApos : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hmul : ((A : ℝ) + 1) * (k : ℝ) ^ (2 * D) < (2 : ℝ) ^ k := by
    have := (div_lt_div_iff₀ h2pos hApos).mp hlt
    linarith
  have hnat : A * k ^ (2 * D) < 2 ^ k := by
    have hcast : ((A * k ^ (2 * D) : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      have hkD_pos : (0 : ℝ) ≤ (k : ℝ) ^ (2 * D) := by positivity
      nlinarith
    exact Nat.cast_lt.mp hcast
  refine ⟨k, hk1, ?_⟩
  have := hpoly k hk1
  omega

end OMA.P_mo_76075

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76075.main) := by
  intro ⟨p, hp⟩
  obtain ⟨k, hk, hbig⟩ := OMA.P_mo_76075.exists_exp_gt_poly p
  obtain ⟨a', b', c', hc', hdeg, hbp⟩ := OMA.P_mo_76075.exists_deg3_many_breakpoints k hk
  have hlt := hp ((2 * k) * (2 * k)) 3 a' b' c' hc' hdeg
  have hlt' : (((2 ^ k - 1 : ℕ) : ℕ∞)) < ((p.eval ((2 * k) * (2 * k)) * 2 ^ 3 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hbp hlt
  have hnat : 2 ^ k - 1 < p.eval ((2 * k) * (2 * k)) * 2 ^ 3 := Nat.cast_lt.mp hlt'
  have h4k2 : (2 * k) * (2 * k) = 4 * k ^ 2 := by ring
  rw [h4k2] at hnat
  omega
