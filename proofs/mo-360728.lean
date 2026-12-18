import OMAStatements.S_mo_360728

noncomputable section
namespace OMAW

open PowerSeries

abbrev B := PowerSeries (PowerSeries ℚ)

def cf (f : B) (i j : ℕ) : ℚ := coeff j (coeff i f)

def mono (a b : ℕ) : B := X ^ a * C (X ^ b : PowerSeries ℚ)

lemma cf_add (f g : B) (i j : ℕ) : cf (f + g) i j = cf f i j + cf g i j := by
  simp [cf]

lemma cf_sub (f g : B) (i j : ℕ) : cf (f - g) i j = cf f i j - cf g i j := by
  simp [cf]

lemma cf_neg (f : B) (i j : ℕ) : cf (-f) i j = - cf f i j := by
  simp [cf]

lemma cf_zero (i j : ℕ) : cf 0 i j = 0 := by simp [cf]

lemma cf_one (i j : ℕ) : cf 1 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  unfold cf
  rw [coeff_one]
  by_cases hi : i = 0 <;> simp [hi, coeff_one]

lemma cf_mono_mul (a b : ℕ) (f : B) (i j : ℕ) :
    cf (mono a b * f) i j = if a ≤ i ∧ b ≤ j then cf f (i - a) (j - b) else 0 := by
  unfold cf mono
  rw [mul_assoc, coeff_X_pow_mul']
  by_cases ha : a ≤ i
  · rw [if_pos ha, coeff_C_mul, coeff_X_pow_mul']
    by_cases hb : b ≤ j <;> simp [ha, hb]
  · simp [ha]

lemma cf_mul_ne_zero {f g : B} {i j : ℕ} (h : cf (f * g) i j ≠ 0) :
    ∃ i1 i2 j1 j2, i1 + i2 = i ∧ j1 + j2 = j ∧ cf f i1 j1 ≠ 0 ∧ cf g i2 j2 ≠ 0 := by
  unfold cf at h
  rw [coeff_mul, map_sum] at h
  obtain ⟨p, hp, hp2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at hp2
  obtain ⟨q, hq, hq2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp2
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
  exact ⟨p.1, p.2, q.1, q.2, hp, hq, left_ne_zero_of_mul hq2, right_ne_zero_of_mul hq2⟩

lemma B_ext {f g : B} (h : ∀ i j, cf f i j = cf g i j) : f = g := by
  ext i j
  exact h i j

def mk2 (F : ℕ → ℕ → ℚ) : B := PowerSeries.mk fun i => PowerSeries.mk fun j => F i j

@[simp] lemma cf_mk2 (F : ℕ → ℕ → ℚ) (i j : ℕ) : cf (mk2 F) i j = F i j := by
  simp [cf, mk2]


def inH (i j : ℕ) : Prop :=
  (i % 3 = 0 ∧ j % 3 = 0) ∨ (8 ≤ i ∧ 4 ≤ j ∧ i % 3 = 2 ∧ j % 3 = 1) ∨
    (4 ≤ i ∧ 8 ≤ j ∧ i % 3 = 1 ∧ j % 3 = 2)

instance (i j : ℕ) : Decidable (inH i j) := by unfold inH; infer_instance

lemma inH_add {a b c d : ℕ} (h1 : inH a b) (h2 : inH c d) : inH (a + c) (b + d) := by
  unfold inH at *; omega

lemma inH_zero : inH 0 0 := by unfold inH; omega

def Rsub : Subring B where
  carrier := {f | ∀ i j, cf f i j ≠ 0 → inH i j}
  mul_mem' := by
    intro f g hf hg i j h
    obtain ⟨i1, i2, j1, j2, hi, hj, h1, h2⟩ := cf_mul_ne_zero h
    subst hi hj
    exact inH_add (hf _ _ h1) (hg _ _ h2)
  one_mem' := by
    intro i j h
    rw [cf_one] at h
    split_ifs at h with h'
    · obtain ⟨rfl, rfl⟩ := h'; exact inH_zero
    · exact absurd rfl h
  add_mem' := by
    intro f g hf hg i j h
    rw [cf_add] at h
    by_cases h1 : cf f i j = 0
    · rw [h1, zero_add] at h; exact hg _ _ h
    · exact hf _ _ h1
  zero_mem' := by
    intro i j h; rw [cf_zero] at h; exact absurd rfl h
  neg_mem' := by
    intro f hf i j h
    rw [cf_neg, neg_ne_zero] at h
    exact hf _ _ h

abbrev RR := ↥Rsub

lemma mem_Rsub {f : B} : f ∈ Rsub ↔ ∀ i j, cf f i j ≠ 0 → inH i j := Iff.rfl

lemma cf_mono (a b i j : ℕ) : cf (mono a b) i j = if i = a ∧ j = b then 1 else 0 := by
  have := cf_mono_mul a b 1 i j
  rw [mul_one] at this
  rw [this, cf_one]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma mono_mem {a b : ℕ} (h : inH a b) : mono a b ∈ Rsub := by
  intro i j hij
  rw [cf_mono] at hij
  split_ifs at hij with h'
  · obtain ⟨rfl, rfl⟩ := h'; exact h
  · exact absurd rfl hij

lemma mono_mul_mono (a b c d : ℕ) : mono a b * mono c d = mono (a + c) (b + d) := by
  apply B_ext; intro i j
  rw [cf_mono_mul, cf_mono, cf_mono]
  split_ifs <;> first | rfl | (exfalso; omega)

def xx : RR := ⟨mono 3 0, mono_mem (by unfold inH; omega)⟩
def ww : RR := ⟨mono 0 3, mono_mem (by unfold inH; omega)⟩
def yy : RR := ⟨mono 8 4, mono_mem (by unfold inH; omega)⟩
def zz : RR := ⟨mono 4 8, mono_mem (by unfold inH; omega)⟩

lemma cfR_mul_ne_zero {f g : RR} {i j : ℕ} (h : cf ((f * g : RR) : B) i j ≠ 0) :
    ∃ i1 i2 j1 j2, i1 + i2 = i ∧ j1 + j2 = j ∧ cf f i1 j1 ≠ 0 ∧ cf g i2 j2 ≠ 0 :=
  cf_mul_ne_zero h

/-- order ideals -/
def P (n : ℕ) : Ideal RR where
  carrier := {f | ∀ i j, i + j < n → cf (f : B) i j = 0}
  add_mem' := by
    intro f g hf hg i j h
    simp only [Subring.coe_add, cf_add, hf i j h, hg i j h, add_zero]
  zero_mem' := by intro i j _; simp [cf_zero]
  smul_mem' := by
    intro c f hf i j h
    by_contra hne
    obtain ⟨i1, i2, j1, j2, hi, hj, _, h2⟩ := cfR_mul_ne_zero (f := c) (g := f) hne
    exact h2 (hf i2 j2 (by omega))

lemma mem_P {n : ℕ} {f : RR} : f ∈ P n ↔ ∀ i j, i + j < n → cf (f : B) i j = 0 := Iff.rfl

lemma P_mul {a b : ℕ} {f g : RR} (hf : f ∈ P a) (hg : g ∈ P b) : f * g ∈ P (a + b) := by
  intro i j h
  by_contra hne
  obtain ⟨i1, i2, j1, j2, hi, hj, h1, h2⟩ := cfR_mul_ne_zero (f := f) (g := g) hne
  by_cases ha : i1 + j1 < a
  · exact h1 (hf _ _ ha)
  · exact h2 (hg _ _ (by omega))

lemma P_anti {a b : ℕ} (h : a ≤ b) : P b ≤ P a := fun f hf i j hij => hf i j (by omega)

lemma cf_x_mul (g : B) (i j : ℕ) : cf (mono 3 0 * g) i j = if 3 ≤ i then cf g (i - 3) j else 0 := by
  rw [cf_mono_mul]; simp

lemma cf_w_mul (g : B) (i j : ℕ) : cf (mono 0 3 * g) i j = if 3 ≤ j then cf g i (j - 3) else 0 := by
  rw [cf_mono_mul]; simp

lemma split (f : RR)
    (hf : ∀ i j, cf (f : B) i j ≠ 0 → (3 ≤ i ∧ inH (i - 3) j) ∨ (3 ≤ j ∧ inH i (j - 3))) :
    ∃ g1 g2 : RR, f = xx * g1 + ww * g2 ∧ (∀ i j, cf (g1 : B) i j ≠ 0 → cf (f : B) (i + 3) j ≠ 0) ∧
      (∀ i j, cf (g2 : B) i j ≠ 0 → cf (f : B) i (j + 3) ≠ 0) := by
  classical
  let G1 : B := mk2 fun i j => if inH i j then cf (f : B) (i + 3) j else 0
  let G2 : B := mk2 fun i j =>
    if inH i j ∧ ¬ (3 ≤ i ∧ inH (i - 3) (j + 3)) then cf (f : B) i (j + 3) else 0
  have hG1 : G1 ∈ Rsub := by
    intro i j h; simp only [G1, cf_mk2] at h; split_ifs at h with h'; exact h'; exact absurd rfl h
  have hG2 : G2 ∈ Rsub := by
    intro i j h; simp only [G2, cf_mk2] at h; split_ifs at h with h'; exact h'.1; exact absurd rfl h
  refine ⟨⟨G1, hG1⟩, ⟨G2, hG2⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply B_ext
    intro i j
    simp only [Subring.coe_add, Subring.coe_mul, xx, ww, cf_add, cf_x_mul, cf_w_mul, G1, G2, cf_mk2]
    have key := hf i j
    rcases eq_or_ne (cf (f : B) i j) 0 with h0 | h0
    · by_cases hi : 3 ≤ i <;> by_cases hj : 3 ≤ j <;>
        simp [hi, hj, Nat.sub_add_cancel, h0]
    · have k := key h0
      by_cases hi : 3 ≤ i <;> by_cases hj : 3 ≤ j
      · rw [if_pos hi, if_pos hj, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
        by_cases hA : inH (i - 3) j <;> by_cases hB : inH i (j - 3) <;> simp [hA, hB, hi] <;> tauto
      · rw [if_pos hi, if_neg hj, Nat.sub_add_cancel hi]
        by_cases hA : inH (i - 3) j <;> simp [hA] <;> tauto
      · rw [if_neg hi, if_pos hj, Nat.sub_add_cancel hj]
        by_cases hB : inH i (j - 3) <;> simp [hB, hi] <;> tauto
      · exfalso; omega
  · intro i j h
    simp only [G1, cf_mk2] at h
    split_ifs at h; exact h; exact absurd rfl h
  · intro i j h
    simp only [G2, cf_mk2] at h
    split_ifs at h; exact h; exact absurd rfl h

lemma inH_split {i j : ℕ} (h : inH i j) (h13 : 13 ≤ i + j) :
    (3 ≤ i ∧ inH (i - 3) j) ∨ (3 ≤ j ∧ inH i (j - 3)) := by
  unfold inH at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · by_cases hi : 3 ≤ i
    · exact Or.inl ⟨hi, Or.inl ⟨by omega, by omega⟩⟩
    · exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
  · by_cases hi : 11 ≤ i
    · exact Or.inl ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)⟩
    · exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)⟩
  · by_cases hj : 11 ≤ j
    · exact Or.inr ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)⟩
    · exact Or.inl ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)⟩

lemma xx_mem_P1 : xx ∈ P 1 := by
  intro i j h; simp only [xx, cf_mono]; split_ifs <;> first | rfl | omega
lemma ww_mem_P1 : ww ∈ P 1 := by
  intro i j h; simp only [ww, cf_mono]; split_ifs <;> first | rfl | omega
lemma yy_mem_P1 : yy ∈ P 1 := by
  intro i j h; simp only [yy, cf_mono]; split_ifs <;> first | rfl | omega
lemma zz_mem_P1 : zz ∈ P 1 := by
  intro i j h; simp only [zz, cf_mono]; split_ifs <;> first | rfl | omega

lemma P_zero : P 0 = ⊤ := by
  ext f; simp [mem_P]

lemma pow_le_P (n : ℕ) : (P 1) ^ n ≤ P n := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro a ha b hb
    exact P_mul (ih ha) hb

lemma P_le_pow (n : ℕ) : P (13 * n) ≤ (P 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf
    obtain ⟨g1, g2, hfe, h1, h2⟩ := split f (by
      intro i j h
      apply inH_split (f.2 i j h)
      by_contra hlt
      exact h (hf i j (by omega)))
    have hg1 : g1 ∈ P (13 * n) := by
      intro i j hij; by_contra hne; exact h1 i j hne (hf _ _ (by omega))
    have hg2 : g2 ∈ P (13 * n) := by
      intro i j hij; by_contra hne; exact h2 i j hne (hf _ _ (by omega))
    rw [hfe, pow_succ']
    exact Ideal.add_mem _ (Ideal.mul_mem_mul xx_mem_P1 (ih hg1))
      (Ideal.mul_mem_mul ww_mem_P1 (ih hg2))

lemma smul_top_eq (I : Ideal RR) : (I • ⊤ : Submodule RR RR) = I := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]

lemma P_iInf {f : RR} (h : ∀ n, f ∈ P n) : f = 0 := by
  apply Subtype.ext; apply B_ext; intro i j
  rw [h (i + j + 1) i j (by omega)]; simp [cf_zero]

lemma cf_mem_lim (F : ℕ → RR) :
    mk2 (fun i j => cf (F (i + j + 1) : B) i j) ∈ Rsub := by
  intro i j h; rw [cf_mk2] at h; exact (F (i + j + 1)).2 i j h

instance : IsAdicComplete (P 1) RR where
  haus' x hx := by
    apply P_iInf; intro n
    have := hx n
    rw [SModEq.sub_mem, sub_zero, smul_top_eq] at this
    exact pow_le_P n this
  prec' F hF := by
    refine ⟨⟨_, cf_mem_lim F⟩, fun n => ?_⟩
    have hcauchy : ∀ {m n}, m ≤ n → F m - F n ∈ P m := by
      intro m n hmn
      have := hF hmn
      rw [SModEq.sub_mem, smul_top_eq] at this
      exact pow_le_P m this
    rw [SModEq.sub_mem, smul_top_eq]
    have e : F n - ⟨_, cf_mem_lim F⟩ = (F n - F (13 * n)) + (F (13 * n) - ⟨_, cf_mem_lim F⟩) := by ring
    rw [e]
    refine Ideal.add_mem _ (pow_le_P n |>.trans le_rfl |> fun _ => ?_) (P_le_pow n ?_)
    · have := hF (show n ≤ 13 * n by omega)
      rw [SModEq.sub_mem, smul_top_eq] at this
      exact this
    · intro i j hij
      have hc := hcauchy (show i + j + 1 ≤ 13 * n by omega) i j (by omega)
      simp only [AddSubgroupClass.coe_sub, cf_sub, cf_mk2] at hc ⊢
      rw [sub_eq_zero] at hc ⊢
      exact hc.symm

def eps : RR →+* ℚ :=
  ((PowerSeries.constantCoeff (R := ℚ)).comp (PowerSeries.constantCoeff (R := PowerSeries ℚ))).comp
    Rsub.subtype

lemma eps_apply (f : RR) : eps f = cf (f : B) 0 0 := by
  simp [eps, cf]

lemma C_mem (q : ℚ) : (C (C q) : B) ∈ Rsub := by
  intro i j h
  simp only [cf, coeff_C] at h
  split_ifs at h with h1 h2
  · subst h1; simp only [coeff_C] at h; split_ifs at h with h3
    · subst h3; exact inH_zero
    · exact absurd rfl h
  · exact absurd (by simp) h

lemma eps_surj : Function.Surjective eps := by
  intro q
  refine ⟨⟨C (C q), C_mem q⟩, ?_⟩
  rw [eps_apply]; simp [cf]

lemma ker_eps : RingHom.ker eps = P 1 := by
  ext f
  rw [RingHom.mem_ker, eps_apply, mem_P]
  constructor
  · intro h i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    exact h
  · intro h; exact h 0 0 (by omega)

instance P1_max : (P 1).IsMaximal := by
  rw [← ker_eps]; exact RingHom.ker_isMaximal_of_surjective eps eps_surj

instance : IsLocalRing RR := isLocalRing_of_isAdicComplete_maximal (P 1)

lemma maxEq : IsLocalRing.maximalIdeal RR = P 1 :=
  (IsLocalRing.eq_maximalIdeal P1_max).symm

theorem completion_reduced : IsReduced (AdicCompletion (IsLocalRing.maximalIdeal RR) RR) := by
  rw [maxEq]
  have hb : Function.Bijective (algebraMap RR (AdicCompletion (P 1) RR)) :=
    AdicCompletion.of_bijective (P 1) RR
  let e := RingEquiv.ofBijective (algebraMap RR (AdicCompletion (P 1) RR)) hb
  exact isReduced_of_injective (e.symm : AdicCompletion (P 1) RR →+* RR) e.symm.injective

theorem psNoeth (A : Type) [CommRing A] [IsNoetherianRing A] : IsNoetherianRing (PowerSeries A) := by
  apply IsNoetherianRing.of_prime
  intro I hI
  rw [PowerSeries.fg_iff_of_isPrime]
  exact Ideal.fg_of_isNoetherianRing _

instance B_noeth : IsNoetherianRing B := by
  haveI := psNoeth ℚ
  exact psNoeth (PowerSeries ℚ)

def E : B →+* B :=
  (PowerSeries.expand (R := PowerSeries ℚ) 3 (by norm_num) : B →+* B).comp
    (PowerSeries.map (PowerSeries.expand (R := ℚ) 3 (by norm_num) : PowerSeries ℚ →+* PowerSeries ℚ))

lemma cf_E (g : B) (i j : ℕ) :
    cf (E g) i j = if i % 3 = 0 ∧ j % 3 = 0 then cf g (i / 3) (j / 3) else 0 := by
  simp only [E, cf, RingHom.comp_apply, RingHom.coe_coe]
  rw [PowerSeries.coeff_expand]
  by_cases hi : 3 ∣ i
  · rw [if_pos hi, PowerSeries.coeff_map]
    rw [RingHom.coe_coe, PowerSeries.coeff_expand]
    have hi' : i % 3 = 0 := Nat.mod_eq_zero_of_dvd hi
    by_cases hj : 3 ∣ j
    · rw [if_pos hj, if_pos ⟨hi', Nat.mod_eq_zero_of_dvd hj⟩]
    · rw [if_neg hj, if_neg]; omega
  · rw [if_neg hi, if_neg]; · simp
    omega


lemma E_mem (g : B) : E g ∈ Rsub := by
  intro i j h
  rw [cf_E] at h
  split_ifs at h with h1
  · unfold inH; omega
  · exact absurd rfl h

def phi : B →+* RR := (E.codRestrict Rsub E_mem)

lemma phi_coe (g : B) : ((phi g : RR) : B) = E g := rfl

instance algBR : Algebra B RR := phi.toAlgebra

lemma algebraMap_BR (g : B) : algebraMap B RR g = phi g := rfl

lemma decomp (f : RR) : ∃ g0 g1 g2 : B, f = phi g0 + phi g1 * yy + phi g2 * zz := by
  refine ⟨mk2 fun i j => cf (f : B) (3*i) (3*j), mk2 fun i j => cf (f : B) (3*i+8) (3*j+4),
    mk2 fun i j => cf (f : B) (3*i+4) (3*j+8), ?_⟩
  apply Subtype.ext; apply B_ext; intro i j
  simp only [Subring.coe_add, Subring.coe_mul, phi_coe, yy, zz, cf_add]
  rw [mul_comm (E _), mul_comm (E _), cf_mono_mul, cf_mono_mul, cf_E, cf_E, cf_E]
  simp only [cf_mk2]
  have e : ∀ a b, a = i → b = j → cf (f : B) a b = cf (f : B) i j := by
    rintro a b rfl rfl; rfl
  by_cases h0 : cf (f : B) i j = 0
  · split_ifs <;> (try simp only [add_zero, zero_add]) <;>
      first | exact h0.symm ▸ rfl | exact h0 | exact ((e _ _ (by omega) (by omega)).trans h0).symm |
        exact h0.trans ((e _ _ (by omega) (by omega)).trans h0).symm | (exfalso; omega) |
        (rw [h0, e _ _ (by omega) (by omega), h0]; simp)
  · have hH := f.2 i j h0
    unfold inH at hH
    split_ifs <;> (try simp only [add_zero, zero_add]) <;>
      first | exact (e _ _ (by omega) (by omega)).symm | (exfalso; omega)

instance finBR : Module.Finite B RR := by
  classical
  refine ⟨⟨{1, yy, zz}, ?_⟩⟩
  rw [eq_top_iff]
  rintro f -
  obtain ⟨g0, g1, g2, rfl⟩ := decomp f
  have h1 : (1 : RR) ∈ Submodule.span B ({1, yy, zz} : Finset RR) :=
    Submodule.subset_span (by simp)
  have h2 : yy ∈ Submodule.span B ({1, yy, zz} : Finset RR) :=
    Submodule.subset_span (by simp)
  have h3 : zz ∈ Submodule.span B ({1, yy, zz} : Finset RR) :=
    Submodule.subset_span (by simp)
  have k1 := Submodule.smul_mem _ g0 h1
  have k2 := Submodule.smul_mem _ g1 h2
  have k3 := Submodule.smul_mem _ g2 h3
  rw [Algebra.smul_def, algebraMap_BR, mul_one] at k1
  rw [Algebra.smul_def, algebraMap_BR] at k2 k3
  exact Submodule.add_mem _ (Submodule.add_mem _ k1 k2) k3

instance RR_noeth : IsNoetherianRing RR := by
  have : IsNoetherian B RR := inferInstance
  exact isNoetherian_of_tower B this

instance RR_dom : IsDomain RR := inferInstance

lemma mono_ne (a b : ℕ) : mono a b ≠ 0 := by
  intro h
  have := cf_mono a b a b
  rw [h, cf_zero] at this
  simp at this

lemma xx_ne : xx ≠ 0 := fun h => mono_ne 3 0 (congrArg Subtype.val h)
lemma ww_ne : ww ≠ 0 := fun h => mono_ne 0 3 (congrArg Subtype.val h)

lemma w_reg_key (f g : RR) (h : ww * f = xx * g) : ∃ k : RR, f = xx * k := by
  have hc : ∀ i j, cf ((ww * f : RR) : B) i j = cf ((xx * g : RR) : B) i j := by
    intro i j; rw [h]
  have hf : ∀ i j, cf (f : B) (i + 3) j = cf (g : B) i (j + 3) := by
    intro i j
    have := hc (i + 3) (j + 3)
    simp only [Subring.coe_mul, xx, ww, cf_x_mul, cf_w_mul] at this
    simpa using this
  have hlow : ∀ i j, i < 3 → cf (f : B) i j = 0 := by
    intro i j hi
    have := hc i (j + 3)
    simp only [Subring.coe_mul, xx, ww, cf_x_mul, cf_w_mul] at this
    simpa [show ¬ 3 ≤ i by omega] using this
  have hmem : mk2 (fun i j => cf (f : B) (i + 3) j) ∈ Rsub := by
    intro i j hne
    rw [cf_mk2] at hne
    have h1 := f.2 _ _ hne
    rw [hf] at hne
    have h2 := g.2 _ _ hne
    unfold inH at h1 h2 ⊢; omega
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext; apply B_ext; intro i j
  simp only [Subring.coe_mul, xx, cf_x_mul, cf_mk2]
  split_ifs with hi
  · rw [Nat.sub_add_cancel hi]
  · exact hlow i j (by omega)

lemma I0_le_max : Ideal.span {xx, ww} ≤ IsLocalRing.maximalIdeal RR := by
  rw [maxEq, Ideal.span_le]
  intro a ha
  rcases ha with rfl | rfl
  · exact xx_mem_P1
  · exact ww_mem_P1

lemma I0_ne_top : Ideal.span {xx, ww} ≠ ⊤ := fun h =>
  (IsLocalRing.maximalIdeal.isMaximal RR).ne_top (top_le_iff.mp (h ▸ I0_le_max))

theorem reg : RingTheory.Sequence.IsRegular RR [xx, ww] := by
  refine ⟨?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨IsSMulRegular.of_ne_zero xx_ne, ?_, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
    rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro m hm
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists] at hm
    obtain ⟨g, -, hg⟩ := hm
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    obtain ⟨k, hk⟩ := w_reg_key f g (by rw [← smul_eq_mul, ← hg]; rfl)
    exact ⟨k, trivial, by rw [hk, smul_eq_mul]⟩
  · intro h
    apply I0_ne_top
    have : (Ideal.ofList [xx, ww] : Ideal RR) = Ideal.span {xx, ww} := by
      simp only [Ideal.ofList, List.mem_cons, List.not_mem_nil, or_false]; rfl
    rw [← this, eq_top_iff]
    intro a _
    have : a ∈ (⊤ : Submodule RR RR) := trivial
    rw [h, Ideal.smul_eq_mul, Ideal.mul_top] at this
    exact this

lemma P13_le : P 13 ≤ Ideal.span {xx, ww} := by
  intro f hf
  obtain ⟨g1, g2, hfe, -, -⟩ := split f (by
    intro i j h
    apply inH_split (f.2 i j h)
    by_contra hlt
    exact h (hf i j (by omega)))
  rw [hfe]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

lemma rad_I0 : (Ideal.span {xx, ww}).radical = IsLocalRing.maximalIdeal RR := by
  apply le_antisymm
  · exact (Ideal.radical_mono I0_le_max).trans
      (IsLocalRing.maximalIdeal.isMaximal RR).isPrime.radical.le
  · intro f hf
    refine ⟨13, P13_le (pow_le_P 13 ?_)⟩
    rw [← maxEq]
    exact Ideal.pow_mem_pow hf 13

lemma dimQ : ringKrullDim (RR ⧸ Ideal.span {xx, ww}) = 0 := by
  haveI : Nontrivial (RR ⧸ Ideal.span {xx, ww}) := Ideal.Quotient.nontrivial_iff.mpr I0_ne_top
  rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero,
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
  intro J hJ
  have hp : J.IsPrime := hJ.1.1
  have : IsLocalRing.maximalIdeal RR ≤ J := by
    rw [← rad_I0]; exact (Ideal.radical_mono hJ.1.2).trans hp.radical.le
  have heq : J = IsLocalRing.maximalIdeal RR :=
    le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top) this
  rw [heq]; exact IsLocalRing.maximalIdeal.isMaximal RR

lemma ofList_eq : (Ideal.ofList [xx, ww] : Ideal RR) = Ideal.span {xx, ww} := by
  simp only [Ideal.ofList, List.mem_cons, List.not_mem_nil, or_false]; rfl

lemma dimR : ringKrullDim RR = 2 := by
  have := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular [xx, ww] reg
  rw [ofList_eq, dimQ] at this
  rw [← this]; simp

lemma reg_len_le (rs : List RR) (h : RingTheory.Sequence.IsRegular RR rs) : (rs.length : ℕ∞) ≤ 2 := by
  have hne : Ideal.ofList rs ≠ ⊤ := by
    intro e
    apply h.top_ne_smul
    rw [e, Ideal.smul_eq_mul, Ideal.mul_top]
  haveI : Nontrivial (RR ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hne
  have := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs h
  rw [dimR] at this
  have h0 := ringKrullDim_nonneg_of_nontrivial (R := RR ⧸ Ideal.ofList rs)
  have : ((rs.length : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := by
    have e2 : ((2 : ℕ∞) : WithBot ℕ∞) = 2 := rfl
    rw [e2, ← this]
    exact le_add_of_nonneg_left h0
  exact WithBot.coe_le_coe.mp this

lemma depthR : Module.depth RR RR = 2 := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨rs, h, rfl⟩
    exact reg_len_le rs h
  · have : ((([xx, ww] : List RR).length : ℕ∞)) ≤ Module.depth RR RR :=
      le_sSup ⟨[xx, ww], reg, rfl⟩
    simpa using this

lemma CM : IsCohenMacaulayLocal RR := by
  unfold IsCohenMacaulayLocal
  rw [depthR, dimR]; rfl

lemma spanR : (Ideal.span {xx, ww} : Ideal RR).spanFinrank = 2 := by
  apply le_antisymm
  · refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (by simp)
  · have := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (Ideal.span {xx, ww} : Ideal RR)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact I0_le_max)
    rw [dimR, dimQ, zero_add] at this
    have h2 : ((2 : ℕ) : WithBot ℕ∞) ≤ (((Ideal.span {xx, ww} : Ideal RR).spanFinrank : ℕ) : WithBot ℕ∞) := by
      exact_mod_cast this
    exact_mod_cast h2

lemma param : IsParameterIdeal (Ideal.span {xx, ww} : Ideal RR) := by
  refine ⟨rad_I0, ?_⟩
  rw [spanR, dimR]; rfl

abbrev KK := FractionRing RR

lemma frac_integral (n d c : RR) (hd : d ∈ nonZeroDivisors RR) (h : n ^ 3 = d ^ 3 * c) :
    IsIntegral RR (IsLocalization.mk' KK n (⟨d, hd⟩ : nonZeroDivisors RR)) := by
  set u := IsLocalization.mk' KK n (⟨d, hd⟩ : nonZeroDivisors RR)
  have hu : u * algebraMap RR KK d = algebraMap RR KK n := IsLocalization.mk'_spec KK n ⟨d, hd⟩
  have hd0 : algebraMap RR KK d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  refine ⟨Polynomial.X ^ 3 - Polynomial.C c, Polynomial.monic_X_pow_sub_C c (by norm_num), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  have : (u ^ 3 - algebraMap RR KK c) * (algebraMap RR KK d) ^ 3 = 0 := by
    rw [sub_mul, ← mul_pow, hu, ← map_pow, ← map_pow, ← map_mul, h, mul_comm, sub_self]
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hd0)

lemma cond_eq (r n d : RR) (hd : d ∈ nonZeroDivisors RR)
    (hint : IsIntegral RR (IsLocalization.mk' KK n (⟨d, hd⟩ : nonZeroDivisors RR)))
    (hr : r ∈ integralClosureConductor RR) : ∃ y' : RR, y' * d = r * n := by
  obtain ⟨y', hy⟩ := hr ⟨_, hint⟩
  refine ⟨y', ?_⟩
  have h1 := congrArg Subtype.val hy
  have h2 : algebraMap RR KK y' = algebraMap RR KK r * IsLocalization.mk' KK n (⟨d, hd⟩ : nonZeroDivisors RR) := by
    simpa [Algebra.smul_def] using h1
  apply IsFractionRing.injective RR KK
  rw [map_mul, map_mul, h2, mul_assoc, IsLocalization.mk'_spec]

lemma mem_nzd (f : RR) (h : f ≠ 0) : f ∈ nonZeroDivisors RR := mem_nonZeroDivisors_of_ne_zero h

lemma coe_pow_mono (a b : ℕ) (n : ℕ) : (mono a b) ^ n = mono (n * a) (n * b) := by
  induction n with
  | zero => simp [mono]
  | succ n ih => rw [pow_succ, ih, mono_mul_mono]; congr 1 <;> ring

lemma cf_shift {d n : RR} (r y' : RR) (a b p q : ℕ) (hap : a ≤ p) (hbq : b ≤ q)
    (hd : ((d : RR) : B) = mono a b) (hn : ((n : RR) : B) = mono p q) (h : y' * d = r * n) (i j : ℕ) :
    cf (r : B) i j = cf (y' : B) (i + p - a) (j + q - b) := by
  have := congrArg (fun f : RR => cf (f : B) (i + p) (j + q)) h
  simp only [Subring.coe_mul, hd, hn] at this
  rw [mul_comm, cf_mono_mul, mul_comm, cf_mono_mul] at this
  simp only [show a ≤ i + p by omega, show b ≤ j + q by omega, and_self, if_true,
    show p ≤ i + p by omega, show q ≤ j + q by omega, Nat.add_sub_cancel] at this
  exact this.symm

def dU : RR := xx ^ 2 * ww
def dV : RR := xx * ww ^ 2

lemma dU_coe : ((dU : RR) : B) = mono 6 3 := by
  simp only [dU, Subring.coe_mul, Subring.coe_pow, xx, ww, coe_pow_mono, mono_mul_mono]
lemma dV_coe : ((dV : RR) : B) = mono 3 6 := by
  simp only [dV, Subring.coe_mul, Subring.coe_pow, xx, ww, coe_pow_mono, mono_mul_mono]

lemma dU_ne : dU ≠ 0 := fun h => mono_ne 6 3 (by rw [← dU_coe, h]; rfl)
lemma dV_ne : dV ≠ 0 := fun h => mono_ne 3 6 (by rw [← dV_coe, h]; rfl)

lemma eqU : yy ^ 3 = dU ^ 3 * dU := by
  apply Subtype.ext
  simp only [Subring.coe_mul, Subring.coe_pow, dU_coe, yy, coe_pow_mono, mono_mul_mono]
lemma eqV : zz ^ 3 = dV ^ 3 * dV := by
  apply Subtype.ext
  simp only [Subring.coe_mul, Subring.coe_pow, dV_coe, zz, coe_pow_mono, mono_mul_mono]

lemma arith (i j : ℕ) (a0 : inH i j) (a1 : inH (i + 8 - 6) (j + 4 - 3))
    (a2 : inH (i + 4 - 3) (j + 8 - 6)) : (3 ≤ i ∧ inH (i - 3) j) ∨ (3 ≤ j ∧ inH i (j - 3)) := by
  unfold inH at a0 a1 a2 ⊢
  rcases a0 with h | h | h <;> rcases a1 with h1 | h1 | h1 <;> rcases a2 with h2 | h2 | h2 <;>
    first | (exfalso; omega) | (left; omega) | (right; omega)

theorem conductor_sub : integralClosureConductor RR ⊆ (Ideal.span {xx, ww} : Set RR) := by
  intro r hr
  obtain ⟨y1, h1⟩ := cond_eq r yy dU (mem_nzd _ dU_ne) (frac_integral _ _ _ _ eqU) hr
  obtain ⟨y2, h2⟩ := cond_eq r zz dV (mem_nzd _ dV_ne) (frac_integral _ _ _ _ eqV) hr
  have k1 := cf_shift (d := dU) (n := yy) r y1 6 3 8 4 (by omega) (by omega) dU_coe rfl h1
  have k2 := cf_shift (d := dV) (n := zz) r y2 3 6 4 8 (by omega) (by omega) dV_coe rfl h2
  obtain ⟨g1, g2, hfe, -, -⟩ := split r (by
    intro i j h
    have a0 := r.2 i j h
    have a1 := y1.2 _ _ (by rw [← k1 i j]; exact h)
    have a2 := y2.2 _ _ (by rw [← k2 i j]; exact h)
    exact arith i j a0 a1 a2)
  show r ∈ Ideal.span {xx, ww}
  rw [hfe]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

section CIC
variable {R : Type} [CommRing R] [IsDomain R]

lemma factor_order {S : Type} [CommRing S] (φ : PowerSeries S) (h : φ ≠ 0) :
    ∃ U, φ = X ^ φ.order.toNat * U ∧ constantCoeff U ≠ 0 := by
  obtain ⟨U, hU⟩ := X_pow_order_dvd (φ := φ)
  refine ⟨U, hU, ?_⟩
  have := coeff_order h
  generalize φ.order.toNat = n at hU this
  rw [hU, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff] at this
  exact this

lemma ord_le (a b d : PowerSeries R) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : ∀ k : ℕ, b ^ k ∣ d * a ^ k) : b.order ≤ a.order := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨oa, hoa⟩ := ENat.ne_top_iff_exists.mp (mt order_eq_top.mp ha)
  obtain ⟨ob, hob⟩ := ENat.ne_top_iff_exists.mp (mt order_eq_top.mp hb)
  obtain ⟨od, hod⟩ := ENat.ne_top_iff_exists.mp (mt order_eq_top.mp hd)
  obtain ⟨c, hc⟩ := h (od + 1)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact mul_ne_zero hd (pow_ne_zero _ ha) hc
  obtain ⟨oc, hoc⟩ := ENat.ne_top_iff_exists.mp (mt order_eq_top.mp hc0)
  have := congrArg order hc
  rw [order_mul, order_mul, order_pow, order_pow, ← hoa, ← hob, ← hod, ← hoc] at this
  have e : od + (od + 1) * oa = (od + 1) * ob + oc := by
    simp only [nsmul_eq_mul] at this
    exact_mod_cast this
  rw [← hoa, ← hob]
  have : ob ≤ oa := by
    by_contra hlt
    push_neg at hlt
    nlinarith
  exact_mod_cast this

lemma dvd_of_order_le_field {k : Type} [Field k] (a b : PowerSeries k) (hb : b ≠ 0)
    (h : b.order ≤ a.order) : b ∣ a := by
  obtain ⟨U, hU, hU0⟩ := factor_order b hb
  have hUu : IsUnit U := by
    rw [isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.mpr hU0
  have hXa : (X : PowerSeries k) ^ b.order.toNat ∣ a := by
    rw [X_pow_dvd_iff]
    intro m hm
    apply coeff_of_lt_order
    calc (m : ℕ∞) < (b.order.toNat : ℕ∞) := by exact_mod_cast hm
      _ = b.order := ENat.natCast_toNat (mt order_eq_top.mp hb)
      _ ≤ a.order := h
  rw [hU]
  exact (hUu.mul_right_dvd).mpr hXa

end CIC

abbrev D := PowerSeries ℚ

lemma cancelX (u y m : B) (hu : constantCoeff u ≠ 0) (e : ℕ) (h : u * y = X ^ e * m) :
    ∃ y', y = X ^ e * y' ∧ u * y' = m := by
  have hdvd : (X : B) ^ e ∣ u * y := ⟨m, h⟩
  obtain ⟨y', hy'⟩ := (X_prime (R := D)).pow_dvd_of_dvd_mul_left e
    (by rw [X_dvd_iff]; exact hu) hdvd
  refine ⟨y', hy', ?_⟩
  rw [hy', mul_left_comm] at h
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h

lemma Gcoef (b d e : B) (hb : constantCoeff b ≠ 0) (hd : d ≠ 0) (h : ∀ k : ℕ, b ^ k ∣ d * e ^ k) :
    constantCoeff b ∣ constantCoeff e := by
  obtain ⟨d', hd', hd'0⟩ := factor_order d hd
  apply dvd_of_order_le_field _ _ hb
  apply ord_le _ _ (constantCoeff d') hb hd'0
  intro k
  obtain ⟨c, hc⟩ := h k
  rw [hd', mul_assoc] at hc
  obtain ⟨c', -, hc'⟩ := cancelX (b ^ k) c (d' * e ^ k)
    (by rw [map_pow]; exact pow_ne_zero _ hb) _ hc.symm
  refine ⟨constantCoeff c', ?_⟩
  have := congrArg constantCoeff hc'
  simp only [map_mul, map_pow] at this
  exact this.symm

lemma almost_sub (a b d q : B) (h : ∀ k : ℕ, b ^ k ∣ d * a ^ k) (k : ℕ) :
    b ^ k ∣ d * (a - q * b) ^ k := by
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  apply Finset.dvd_sum
  intro m hm
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  obtain ⟨c, hc⟩ := h m
  have hb : b ^ k = b ^ m * b ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmk]
  refine ⟨c * (-q) ^ (k - m) * (k.choose m), ?_⟩
  calc d * (a ^ m * (-(q * b)) ^ (k - m) * (k.choose m : B))
      = (d * a ^ m) * ((-q) ^ (k - m) * b ^ (k - m)) * (k.choose m : B) := by
        rw [neg_mul_eq_neg_mul, mul_pow]; ring
    _ = b ^ k * (c * (-q) ^ (k - m) * (k.choose m : B)) := by rw [hc, hb]; ring

lemma approx (a b d : B) (hb : constantCoeff b ≠ 0) (hd : d ≠ 0)
    (h : ∀ k : ℕ, b ^ k ∣ d * a ^ k) (n : ℕ) : ∃ q : B, (X : B) ^ n ∣ a - q * b := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, e, he⟩ := ih
    have he2 : ∀ k : ℕ, b ^ k ∣ d * e ^ k := by
      intro k
      obtain ⟨c, hc⟩ := almost_sub a b d q h k
      rw [he, mul_pow, ← pow_mul, mul_left_comm] at hc
      obtain ⟨c', -, hc'⟩ := cancelX (b ^ k) c (d * e ^ k)
        (by rw [map_pow]; exact pow_ne_zero _ hb) (n * k) hc.symm
      exact ⟨c', hc'.symm⟩
    obtain ⟨r, hr⟩ := Gcoef b d e hb hd he2
    refine ⟨q + X ^ n * C r, ?_⟩
    have : a - (q + X ^ n * C r) * b = X ^ n * (e - C r * b) := by
      linear_combination he
    rw [this, pow_succ]
    apply mul_dvd_mul_left
    rw [X_dvd_iff, map_sub, map_mul, constantCoeff_C, hr]; ring

lemma X_le_jac : Ideal.span {(X : B)} ≤ Ideal.jacobson ⊥ := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_jacobson_bot]
  intro y
  rw [isUnit_iff_constantCoeff]
  simp

lemma cic (a b d : B) (hb : b ≠ 0) (hd : d ≠ 0) (h : ∀ k : ℕ, b ^ k ∣ d * a ^ k) : b ∣ a := by
  have hle := ord_le a b d hb hd h
  obtain ⟨b', hb', hb'0⟩ := factor_order b hb
  have hXa : (X : B) ^ b.order.toNat ∣ a := by
    rw [X_pow_dvd_iff]
    intro m hm
    apply coeff_of_lt_order
    calc (m : ℕ∞) < (b.order.toNat : ℕ∞) := by exact_mod_cast hm
      _ = b.order := ENat.natCast_toNat (mt order_eq_top.mp hb)
      _ ≤ a.order := hle
  obtain ⟨a', ha'⟩ := hXa
  have h' : ∀ k : ℕ, b' ^ k ∣ d * a' ^ k := by
    intro k
    obtain ⟨c, hc⟩ := h k
    refine ⟨c, ?_⟩
    rw [hb', ha', mul_pow, mul_pow, mul_left_comm, mul_assoc] at hc
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) hc
  suffices hs : b' ∣ a' by rw [hb', ha']; exact mul_dvd_mul_left _ hs
  have key := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (R := B) (M := B ⧸ Ideal.span {b'})
    (I := Ideal.span {(X : B)}) X_le_jac
  have hmem : (Ideal.Quotient.mk (Ideal.span {b'}) a' : B ⧸ Ideal.span {b'}) ∈
      ⨅ i : ℕ, (Ideal.span {(X : B)}) ^ i • (⊤ : Submodule B (B ⧸ Ideal.span {b'})) := by
    rw [Submodule.mem_iInf]; intro n
    obtain ⟨q, e, he⟩ := approx a' b' d hb'0 hd h' n
    have : Ideal.Quotient.mk (Ideal.span {b'}) a' = ((X : B) ^ n) • Ideal.Quotient.mk (Ideal.span {b'}) e := by
      change Submodule.Quotient.mk a' = ((X : B) ^ n) • Submodule.Quotient.mk e
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul, Ideal.mem_span_singleton']
      exact ⟨q, by linear_combination -he⟩
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) trivial
  rw [key, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmem
  exact hmem

lemma cf_mul_sum (f g : B) (i j : ℕ) :
    cf (f * g) i j = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal j,
      cf f p.1 r.1 * cf g p.2 r.2 := by
  unfold cf
  rw [coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_mul]

def proj (k : ℕ) (q : B) : B := mk2 fun i j => if (i + j) % 3 = k then cf q i j else 0

lemma mul_proj (s q : B) (hs : ∀ i j, cf s i j ≠ 0 → (i + j) % 3 = 0) (k i j : ℕ) :
    cf (s * proj k q) i j = if (i + j) % 3 = k then cf (s * q) i j else 0 := by
  rw [cf_mul_sum, cf_mul_sum]
  split_ifs with hk
  · apply Finset.sum_congr rfl; intro p hp; apply Finset.sum_congr rfl; intro r hr
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hr
    simp only [proj, cf_mk2]
    by_cases h0 : cf s p.1 r.1 = 0
    · simp [h0]
    · have := hs _ _ h0; rw [if_pos (by omega)]
  · apply Finset.sum_eq_zero; intro p hp; apply Finset.sum_eq_zero; intro r hr
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hr
    simp only [proj, cf_mk2]
    by_cases h0 : cf s p.1 r.1 = 0
    · simp [h0]
    · have := hs _ _ h0; rw [if_neg (by omega), mul_zero]

lemma hsuppR (f : RR) (i j : ℕ) (h : cf (f : B) i j ≠ 0) : (i + j) % 3 = 0 := by
  have := f.2 i j h; unfold inH at this; omega

lemma support_q (s a : RR) (q : B) (hs : s ≠ 0) (h : (s : B) * q = a) (i j : ℕ)
    (hne : cf q i j ≠ 0) : (i + j) % 3 = 0 := by
  by_contra hk
  have hz : (s : B) * proj ((i + j) % 3) q = 0 := by
    apply B_ext; intro i' j'
    rw [mul_proj _ _ (hsuppR s), h, cf_zero]
    split_ifs with h1
    · by_contra h2; exact hk (h1 ▸ hsuppR a i' j' h2)
    · rfl
  have hs' : (s : B) ≠ 0 := fun e => hs (Subtype.ext e)
  have h3 := (mul_eq_zero.mp hz).resolve_left hs'
  have h4 := congrArg (fun f => cf f i j) h3
  simp only [proj, cf_mk2, cf_zero] at h4
  exact hne h4

lemma almost_int (f : KK) (hf : IsIntegral RR f) :
    ∃ d : nonZeroDivisors RR, ∀ k : ℕ, IsLocalization.IsInteger RR ((d : RR) • f ^ k) := by
  obtain ⟨S, hS⟩ := hf.fg_adjoin_singleton
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors RR) S
  refine ⟨d, fun k => ?_⟩
  have hk : f ^ k ∈ Submodule.span RR (S : Set KK) := by
    rw [hS]; exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton RR f) k
  generalize f ^ k = y at hk ⊢
  induction hk using Submodule.span_induction with
  | mem x hx => exact hd x hx
  | zero => rw [smul_zero]; exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    rw [smul_add]; exact Subsemiring.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_comm, Algebra.smul_def]
    exact Subsemiring.mul_mem _ ⟨r, rfl⟩ hx

def cc : RR := xx ^ 2 * ww ^ 2

lemma cc_coe : ((cc : RR) : B) = mono 6 6 := by
  simp only [cc, Subring.coe_mul, Subring.coe_pow, xx, ww, coe_pow_mono, mono_mul_mono]

lemma cc_ne : cc ≠ 0 := fun h => mono_ne 6 6 (by rw [← cc_coe, h]; rfl)

lemma int_bound (f : KK) (hf : IsIntegral RR f) :
    ∃ g : RR, f * algebraMap RR KK cc = algebraMap RR KK g := by
  obtain ⟨d, hd⟩ := almost_int f hf
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors RR) f
  have hk : ∀ k : ℕ, ((s : RR) : B) ^ k ∣ ((d : RR) : B) * ((a : RR) : B) ^ k := by
    intro k
    obtain ⟨c, hc⟩ := hd k
    have e : c * (s : RR) ^ k = d * a ^ k := by
      apply IsFractionRing.injective RR KK
      rw [map_mul, hc, map_pow, map_mul, map_pow, Algebra.smul_def, mul_assoc, ← mul_pow,
        IsLocalization.mk'_spec]
    refine ⟨c, ?_⟩
    have e2 := congrArg Subtype.val e
    simp only [Subring.coe_mul, Subring.coe_pow] at e2
    rw [← e2, mul_comm]
  have hs0 : (s : RR) ≠ 0 := nonZeroDivisors.ne_zero s.2
  have hd0 : (d : RR) ≠ 0 := nonZeroDivisors.ne_zero d.2
  obtain ⟨q, hq⟩ := cic ((a : RR) : B) ((s : RR) : B) ((d : RR) : B)
    (fun e => hs0 (Subtype.ext e)) (fun e => hd0 (Subtype.ext e)) hk
  have hsupp := support_q s a q hs0 hq.symm
  have hmem : mono 6 6 * q ∈ Rsub := by
    intro i j h
    rw [cf_mono_mul] at h
    split_ifs at h with h1
    · have := hsupp _ _ h; unfold inH; omega
    · exact absurd rfl h
  refine ⟨⟨_, hmem⟩, ?_⟩
  have hgs : (⟨_, hmem⟩ : RR) * s = cc * a := by
    apply Subtype.ext
    simp only [Subring.coe_mul, cc_coe, hq]
    ring
  apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2 :
    algebraMap RR KK s ≠ 0)
  rw [mul_right_comm, IsLocalization.mk'_spec, ← map_mul, ← map_mul, hgs, mul_comm]

theorem fin_ic : Module.Finite RR (integralClosure RR KK) := by
  let v : KK := IsLocalization.mk' KK (1 : RR) (⟨cc, mem_nzd cc cc_ne⟩ : nonZeroDivisors RR)
  have hle : Subalgebra.toSubmodule (integralClosure RR KK) ≤ Submodule.span RR {v} := by
    intro f hf
    rw [Subalgebra.mem_toSubmodule, mem_integralClosure_iff] at hf
    obtain ⟨g, hg⟩ := int_bound f hf
    rw [Submodule.mem_span_singleton]
    refine ⟨g, ?_⟩
    rw [Algebra.smul_def, ← hg, mul_assoc, mul_comm (algebraMap RR KK cc),
      IsLocalization.mk'_spec, map_one, mul_one]
  have hN : IsNoetherian RR (Submodule.span RR {v}) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span_singleton v)
  have hfg := isNoetherian_submodule.mp hN _ hle
  exact Module.Finite.iff_fg.mpr hfg

end OMAW

theorem OMA.solution : type_of% @OMA.S_mo_360728.main := by
  exact ⟨OMAW.RR, inferInstance, inferInstance, inferInstance, inferInstance, OMAW.CM,
    OMAW.completion_reduced, OMAW.fin_ic, Ideal.span {OMAW.xx, OMAW.ww}, OMAW.param,
    OMAW.conductor_sub⟩
