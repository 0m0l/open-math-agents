import OMAStatements.S_mo_360728

open OMA.S_mo_360728 IsLocalRing Ideal
open scoped Pointwise

namespace OMA.P_mo_360728

abbrev S := PowerSeries (PowerSeries ℚ)

noncomputable def c (f : S) (i j : ℕ) : ℚ :=
  PowerSeries.coeff i (PowerSeries.coeff j f)

noncomputable def mkS (a : ℕ → ℕ → ℚ) : S :=
  PowerSeries.mk fun j => PowerSeries.mk fun i => a i j

@[simp]
lemma c_mkS (a : ℕ → ℕ → ℚ) (i j : ℕ) : c (mkS a) i j = a i j := by
  simp [c, mkS]

lemma extS {f g : S} (h : ∀ i j, c f i j = c g i j) : f = g := by
  ext j i
  exact h i j

@[simp]
lemma c_zero (i j : ℕ) : c 0 i j = 0 := by
  simp [c]

@[simp]
lemma c_one (i j : ℕ) : c 1 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  unfold c
  by_cases hj : j = 0
  · subst hj
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_one, hj]

@[simp]
lemma c_add (f g : S) (i j : ℕ) : c (f + g) i j = c f i j + c g i j := by
  simp [c]

@[simp]
lemma c_sub (f g : S) (i j : ℕ) : c (f - g) i j = c f i j - c g i j := by
  simp [c]

@[simp]
lemma c_neg (f : S) (i j : ℕ) : c (-f) i j = -c f i j := by
  simp [c]

lemma c_mul (f g : S) (i j : ℕ) :
    c (f * g) i j =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i, c f q.1 p.1 * c g q.2 p.2 := by
  unfold c
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mul]

lemma c_mul_eq_zero_of_forall {f g : S} {i j : ℕ}
    (h : ∀ i₁ i₂ j₁ j₂, i₁ + i₂ = i → j₁ + j₂ = j → c f i₁ j₁ * c g i₂ j₂ = 0) :
    c (f * g) i j = 0 := by
  rw [c_mul]
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro q hq
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
  exact h q.1 q.2 p.1 p.2 hq hp

noncomputable def uS : S := PowerSeries.C PowerSeries.X
noncomputable def vS : S := PowerSeries.X

lemma c_uS_mul (f : S) (i j : ℕ) :
    c (uS * f) i j = if 1 ≤ i then c f (i - 1) j else 0 := by
  unfold c uS
  rw [PowerSeries.coeff_C_mul]
  cases i with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ i => simp [PowerSeries.coeff_succ_X_mul]

lemma c_vS_mul (f : S) (i j : ℕ) :
    c (vS * f) i j = if 1 ≤ j then c f i (j - 1) else 0 := by
  unfold c vS
  cases j with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ j => simp [PowerSeries.coeff_succ_X_mul]

lemma c_uS_sq_mul (f : S) (i j : ℕ) :
    c (uS ^ 2 * f) i j = if 2 ≤ i then c f (i - 2) j else 0 := by
  have h1 : uS ^ 2 * f = uS * (uS * f) := by ring
  rw [h1, c_uS_mul, c_uS_mul]
  by_cases h2 : 2 ≤ i
  · have h1' : 1 ≤ i := by omega
    have h1'' : 1 ≤ i - 1 := by omega
    simp [h2, h1', h1'']
    rfl
  · by_cases h1' : 1 ≤ i
    · have : ¬ 1 ≤ i - 1 := by omega
      simp [h2, h1', this]
    · simp [h2, h1']

lemma c_vS_sq_mul (f : S) (i j : ℕ) :
    c (vS ^ 2 * f) i j = if 2 ≤ j then c f i (j - 2) else 0 := by
  have h1 : vS ^ 2 * f = vS * (vS * f) := by ring
  rw [h1, c_vS_mul, c_vS_mul]
  by_cases h2 : 2 ≤ j
  · have h1' : 1 ≤ j := by omega
    have h1'' : 1 ≤ j - 1 := by omega
    simp [h2, h1', h1'']
    rfl
  · by_cases h1' : 1 ≤ j
    · have : ¬ 1 ≤ j - 1 := by omega
      simp [h2, h1', this]
    · simp [h2, h1']

lemma c_uS_vS_mul (f : S) (i j : ℕ) :
    c (uS * vS * f) i j = if 1 ≤ i ∧ 1 ≤ j then c f (i - 1) (j - 1) else 0 := by
  rw [mul_assoc, c_uS_mul, c_vS_mul]
  by_cases hi : 1 ≤ i <;> by_cases hj : 1 ≤ j <;> simp [hi, hj]

lemma c_uS_sq_vS_four_mul (f : S) (i j : ℕ) :
    c (uS ^ 2 * vS ^ 4 * f) i j = if 2 ≤ i ∧ 4 ≤ j then c f (i - 2) (j - 4) else 0 := by
  have h : uS ^ 2 * vS ^ 4 * f = uS ^ 2 * (vS ^ 2 * (vS ^ 2 * f)) := by ring
  rw [h, c_uS_sq_mul, c_vS_sq_mul, c_vS_sq_mul]
  by_cases hi : 2 ≤ i
  · by_cases hj : 4 ≤ j
    · have hj1 : 2 ≤ j := by omega
      have hj2 : 2 ≤ j - 2 := by omega
      simp [hi, hj, hj1, hj2]
      rfl
    · by_cases hj1 : 2 ≤ j
      · have hj2 : ¬ 2 ≤ j - 2 := by omega
        simp [hi, hj, hj1, hj2]
      · simp [hi, hj, hj1]
  · simp [hi]

def inE (i j : ℕ) : Prop :=
  (i % 2 = 0 ∧ j ≠ 1 ∧ j ≠ 3) ∨ (i % 2 = 1 ∧ 3 ≤ i ∧ 2 ≤ j)

instance (i j : ℕ) : Decidable (inE i j) := by
  unfold inE
  infer_instance

lemma inE_zero_zero : inE 0 0 := Or.inl ⟨rfl, by omega, by omega⟩

lemma inE_add {i₁ j₁ i₂ j₂ : ℕ} (h₁ : inE i₁ j₁) (h₂ : inE i₂ j₂) :
    inE (i₁ + i₂) (j₁ + j₂) := by
  rcases h₁ with ⟨hi₁, hj₁a, hj₁b⟩ | ⟨hi₁, hi₁3, hj₁2⟩ <;>
  rcases h₂ with ⟨hi₂, hj₂a, hj₂b⟩ | ⟨hi₂, hi₂3, hj₂2⟩
  · left; omega
  · right; omega
  · right; omega
  · left; omega

def RSub : Subring S where
  carrier := { f : S | ∀ i j, c f i j ≠ 0 → inE i j }
  zero_mem' := by simp
  one_mem' := by
    intro i j h
    rw [c_one] at h
    split_ifs at h with h0
    · rw [h0.1, h0.2]; exact inE_zero_zero
    · exact absurd rfl h
  add_mem' := by
    intro f g hf hg i j h
    rw [c_add] at h
    by_contra hn
    have h1 : c f i j = 0 := by by_contra h'; exact hn (hf i j h')
    have h2 : c g i j = 0 := by by_contra h'; exact hn (hg i j h')
    rw [h1, h2, add_zero] at h
    exact h rfl
  neg_mem' := by
    intro f hf i j h
    rw [c_neg, neg_ne_zero] at h
    exact hf i j h
  mul_mem' := by
    intro f g hf hg i j h
    by_contra hn
    apply h
    exact c_mul_eq_zero_of_forall fun i₁ i₂ j₁ j₂ hi hj => by
      by_cases h1 : c f i₁ j₁ = 0
      · rw [h1, zero_mul]
      · by_cases h2 : c g i₂ j₂ = 0
        · rw [h2, mul_zero]
        · exfalso
          have := inE_add (hf i₁ j₁ h1) (hg i₂ j₂ h2)
          rw [hi, hj] at this
          exact hn this

abbrev R := ↥RSub

lemma mem_RSub_iff {f : S} : f ∈ RSub ↔ ∀ i j, c f i j ≠ 0 → inE i j := Iff.rfl

lemma c_eq_zero_of_not_inE (f : R) {i j : ℕ} (h : ¬ inE i j) : c f.val i j = 0 := by
  by_contra hc
  exact h (f.property i j hc)

lemma isUnit_R_iff (f : R) : IsUnit f ↔ c f.val 0 0 ≠ 0 := by
  constructor
  · intro ⟨u, hu⟩
    have h1 : f.val * u.inv.val = 1 := by
      have := congr_arg Subtype.val u.val_inv
      simpa [hu] using this
    have h0 := congr_arg (fun x => c x 0 0) h1
    rw [c_mul, c_one] at h0
    have ha0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := rfl
    rw [ha0] at h0
    simp only [Finset.sum_singleton, and_self, ↓reduceIte] at h0
    intro hc
    rw [hc, zero_mul] at h0
    exact zero_ne_one h0
  · intro hc
    have huS : IsUnit f.val := by
      rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
      simpa [c, PowerSeries.coeff_zero_eq_constantCoeff] using hc
    rcases huS with ⟨u, hu⟩
    have hinv_mem : u.inv ∈ RSub := by
      have hmul : f.val * u.inv = 1 := by rw [← hu]; exact u.val_inv
      have hdeg : ∀ n i j, i + j = n → c u.inv i j ≠ 0 → inE i j := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro i j hij hne
          by_contra hnot
          have h00 : ¬ (i = 0 ∧ j = 0) := by
            intro ⟨hi, hj⟩; subst hi; subst hj; exact hnot inE_zero_zero
          have hmul_ij := congr_arg (fun x => c x i j) hmul
          rw [c_mul, c_one, if_neg h00] at hmul_ij
          have hsum :
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i,
                c f.val q.1 p.1 * c u.inv q.2 p.2 =
              c f.val 0 0 * c u.inv i j := by
            rw [Finset.sum_eq_single (0, j)]
            · rw [Finset.sum_eq_single (0, i)]
              · intro q hq hq0
                rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
                by_cases hfq : c f.val q.1 0 = 0
                · simp [hfq]
                · by_cases hgq : c u.inv q.2 j = 0
                  · rw [hgq, mul_zero]
                  · exfalso
                    have hq1 : q.1 ≠ 0 := by
                      intro h'; apply hq0; ext <;> [exact h'; omega]
                    have hlt : q.2 + j < n := by omega
                    have := inE_add (f.property q.1 0 hfq) (ih _ hlt q.2 j rfl hgq)
                    rw [hq, zero_add] at this
                    exact hnot this
              · intro hmem; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add i)) hmem
            · intro p hp hp0
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
              apply Finset.sum_eq_zero
              intro q hq
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
              by_cases hfp : c f.val q.1 p.1 = 0
              · simp [hfp]
              · by_cases hgp : c u.inv q.2 p.2 = 0
                · rw [hgp, mul_zero]
                · exfalso
                  have hp1 : p.1 ≠ 0 := by
                    intro h'; apply hp0; ext <;> [exact h'; omega]
                  have hlt : q.2 + p.2 < n := by omega
                  have := inE_add (f.property q.1 p.1 hfp) (ih _ hlt q.2 p.2 rfl hgp)
                  rw [hq, hp] at this
                  exact hnot this
            · intro hmem; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j)) hmem
          rw [hsum] at hmul_ij
          exact hne ((mul_eq_zero.mp hmul_ij).resolve_left hc)
      intro i j hne
      exact hdeg (i + j) i j rfl hne
    refine ⟨⟨f, ⟨u.inv, hinv_mem⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext; change f.val * u.inv = 1; rw [← hu]; exact u.val_inv
    · apply Subtype.ext; change u.inv * f.val = 1; rw [← hu]; exact u.inv_val

instance instIsLocalRingR : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rw [isUnit_R_iff, isUnit_R_iff]
    by_cases h : c a.val 0 0 = 0
    · right
      change c (1 - a.val) 0 0 ≠ 0
      rw [c_sub, c_one, if_pos ⟨rfl, rfl⟩, h, sub_zero]
      exact one_ne_zero
    · left; exact h

lemma mem_maximalIdeal_R_iff (f : R) : f ∈ maximalIdeal R ↔ c f.val 0 0 = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_R_iff, not_not]

-- Ring hom sqPS : PowerSeries A ->+* PowerSeries A sending X to X^2
noncomputable def sqPS {A : Type*} [CommRing A] : PowerSeries A →+* PowerSeries A where
  toFun f := PowerSeries.mk fun n => if n % 2 = 0 then PowerSeries.coeff (n / 2) f else 0
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · split_ifs with h1 h2
      · omega
      · rfl
      · rfl
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs <;> simp
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hn : n % 2 = 0
    · rw [if_pos hn]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ => p.1 % 2 = 0)]
      have hodd :
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ => ¬ p.1 % 2 = 0),
            (if x.1 % 2 = 0 then PowerSeries.coeff (x.1 / 2) f else 0) *
            (if x.2 % 2 = 0 then PowerSeries.coeff (x.2 / 2) g else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        rw [Finset.mem_filter] at hp
        simp [hp.2]
      rw [hodd, add_zero]
      refine Finset.sum_nbij (fun p : ℕ × ℕ => (p.1 / 2, p.2 / 2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro q hq
        rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hq
        refine ⟨(2 * q.1, 2 * q.2), ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
          exact ⟨by omega, by omega⟩
        · simp
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp2 : p.2 % 2 = 0 := by omega
        simp [hp.2, hp2]
    · rw [if_neg hn]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 % 2 = 0
      · have h2 : ¬ p.2 % 2 = 0 := by omega
        simp [h1, h2]
      · simp [h1]

noncomputable def phiS : S →+* S :=
  (PowerSeries.map (sqPS (A := ℚ))).comp (sqPS (A := PowerSeries ℚ))

lemma c_phiS (f : S) (i j : ℕ) :
    c (phiS f) i j = if i % 2 = 0 ∧ j % 2 = 0 then c f (i / 2) (j / 2) else 0 := by
  unfold c phiS
  simp only [RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_map, sqPS,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  by_cases hj : j % 2 = 0 <;> simp [hj]

lemma phiS_mem_RSub (f : S) : phiS f ∈ RSub := by
  intro i j h
  rw [c_phiS] at h
  split_ifs at h with hij
  · left; omega
  · exact absurd rfl h

noncomputable def phiR : S →+* R :=
  phiS.codRestrict RSub phiS_mem_RSub

lemma s_decomp (f : S) :
    ∃ g00 g10 g01 g11 : S,
      f = phiS g00 + uS * phiS g10 + vS * phiS g01 + uS * vS * phiS g11 := by
  refine ⟨mkS (fun i j => c f (2 * i) (2 * j)),
          mkS (fun i j => c f (2 * i + 1) (2 * j)),
          mkS (fun i j => c f (2 * i) (2 * j + 1)),
          mkS (fun i j => c f (2 * i + 1) (2 * j + 1)), ?_⟩
  apply extS
  intro i j
  simp only [c_add, c_uS_mul, c_vS_mul, c_uS_vS_mul, c_phiS, c_mkS]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hi2 : 2 * (i / 2) = i := by omega
    have hj2 : 2 * (j / 2) = j := by omega
    simp only [hi, hj, and_self, ↓reduceIte, hi2, hj2]
    split_ifs <;> first | tauto | omega | ring
  · have hi2 : 2 * (i / 2) = i := by omega
    have hj1 : 1 ≤ j := by omega
    have hj_ev : (j - 1) % 2 = 0 := by omega
    have hj2 : 2 * ((j - 1) / 2) + 1 = j := by omega
    simp only [hi, hj, hj1, hj_ev, hi2, hj2, and_self, ↓reduceIte]
    split_ifs <;> first | tauto | omega | ring
  · have hi1 : 1 ≤ i := by omega
    have hi_ev : (i - 1) % 2 = 0 := by omega
    have hi2 : 2 * ((i - 1) / 2) + 1 = i := by omega
    have hj2 : 2 * (j / 2) = j := by omega
    simp only [hi, hj, hi1, hi_ev, hi2, hj2, and_self, ↓reduceIte]
    split_ifs <;> first | tauto | omega | ring
  · have hi1 : 1 ≤ i := by omega
    have hj1 : 1 ≤ j := by omega
    have hi_ev : (i - 1) % 2 = 0 := by omega
    have hj_ev : (j - 1) % 2 = 0 := by omega
    have hi2 : 2 * ((i - 1) / 2) + 1 = i := by omega
    have hj2 : 2 * ((j - 1) / 2) + 1 = j := by omega
    simp only [hi, hj, hi1, hj1, hi_ev, hj_ev, hi2, hj2, and_self, ↓reduceIte]
    split_ifs <;> first | tauto | omega | ring

instance instModuleFiniteRS : Module.Finite R S := by
  classical
  rw [Module.finite_def]
  refine ⟨{1, uS, vS, uS * vS}, ?_⟩
  rw [eq_top_iff]
  intro f _
  obtain ⟨g00, g10, g01, g11, hf⟩ := s_decomp f
  rw [hf]
  have h1 : (1 : S) ∈ Submodule.span R ({1, uS, vS, uS * vS} : Set S) :=
    Submodule.subset_span (by simp)
  have hu : uS ∈ Submodule.span R ({1, uS, vS, uS * vS} : Set S) :=
    Submodule.subset_span (by simp)
  have hv : vS ∈ Submodule.span R ({1, uS, vS, uS * vS} : Set S) :=
    Submodule.subset_span (by simp)
  have huv : uS * vS ∈ Submodule.span R ({1, uS, vS, uS * vS} : Set S) :=
    Submodule.subset_span (by simp)
  have smul_eq : ∀ (r : R) (x : S), r • x = r.val * x := fun _ _ => rfl
  simp only [Finset.coe_insert, Finset.coe_singleton]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · have : phiS g00 = phiR g00 • (1 : S) := by rw [smul_eq, mul_one]; rfl
    rw [this]; exact Submodule.smul_mem _ _ h1
  · have : uS * phiS g10 = phiR g10 • uS := by rw [smul_eq, mul_comm]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hu
  · have : vS * phiS g01 = phiR g01 • vS := by rw [smul_eq, mul_comm]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hv
  · have : uS * vS * phiS g11 = phiR g11 • (uS * vS) := by rw [smul_eq, mul_comm]; rfl
    rw [this]; exact Submodule.smul_mem _ _ huv

lemma phiS_injective : Function.Injective phiS := by
  intro f g h
  apply extS
  intro i j
  have hij := congr_arg (fun x => c x (2 * i) (2 * j)) h
  rw [c_phiS, c_phiS] at hij
  have h1 : (2 * i) % 2 = 0 ∧ (2 * j) % 2 = 0 := ⟨by omega, by omega⟩
  rw [if_pos h1, if_pos h1] at hij
  simpa using hij

instance instIsNoetherianRingR : IsNoetherianRing R := by
  let A := phiS.range
  let e : S ≃+* A :=
    RingEquiv.ofBijective phiS.rangeRestrict
      ⟨fun x y h => phiS_injective (congr_arg Subtype.val h), phiS.rangeRestrict_surjective⟩
  haveI : IsNoetherianRing A := isNoetherianRing_of_ringEquiv S e
  have hfinS : Module.Finite A S := by
    classical
    rw [Module.finite_def]
    refine ⟨{1, uS, vS, uS * vS}, ?_⟩
    rw [eq_top_iff]
    intro f _
    obtain ⟨g00, g10, g01, g11, hf⟩ := s_decomp f
    rw [hf]
    have h1 : (1 : S) ∈ Submodule.span A ({1, uS, vS, uS * vS} : Set S) :=
      Submodule.subset_span (by simp)
    have hu : uS ∈ Submodule.span A ({1, uS, vS, uS * vS} : Set S) :=
      Submodule.subset_span (by simp)
    have hv : vS ∈ Submodule.span A ({1, uS, vS, uS * vS} : Set S) :=
      Submodule.subset_span (by simp)
    have huv : uS * vS ∈ Submodule.span A ({1, uS, vS, uS * vS} : Set S) :=
      Submodule.subset_span (by simp)
    simp only [Finset.coe_insert, Finset.coe_singleton]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · have : phiS g00 = (⟨phiS g00, ⟨g00, rfl⟩⟩ : A) • (1 : S) := by
        change phiS g00 = phiS g00 * 1; simp
      rw [this]; exact Submodule.smul_mem _ _ h1
    · have : uS * phiS g10 = (⟨phiS g10, ⟨g10, rfl⟩⟩ : A) • uS := by
        change uS * phiS g10 = phiS g10 * uS; exact mul_comm _ _
      rw [this]; exact Submodule.smul_mem _ _ hu
    · have : vS * phiS g01 = (⟨phiS g01, ⟨g01, rfl⟩⟩ : A) • vS := by
        change vS * phiS g01 = phiS g01 * vS; exact mul_comm _ _
      rw [this]; exact Submodule.smul_mem _ _ hv
    · have : uS * vS * phiS g11 = (⟨phiS g11, ⟨g11, rfl⟩⟩ : A) • (uS * vS) := by
        change uS * vS * phiS g11 = phiS g11 * (uS * vS); exact mul_comm _ _
      rw [this]; exact Submodule.smul_mem _ _ huv
  have hnoethS : IsNoetherian A S := isNoetherian_of_isNoetherianRing_of_finite A S
  let homAR : A →+* R :=
    { toFun := fun a => ⟨a.val, by obtain ⟨g, hg⟩ := a.property; rw [← hg]; exact phiS_mem_RSub g⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra A R := homAR.toAlgebra
  let incl : R →ₗ[A] S :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnoethR_mod : IsNoetherian A R :=
    isNoetherian_of_injective incl Subtype.val_injective
  exact isNoetherian_of_tower A hnoethR_mod

-- Key elements of R
noncomputable def u2R : R := ⟨uS ^ 2, by
  intro i j h
  have h1 : uS ^ 2 = uS ^ 2 * 1 := (mul_one _).symm
  rw [h1, c_uS_sq_mul, c_one] at h
  split_ifs at h with h2 h3
  · left; omega
  · exact absurd rfl h
  · exact absurd rfl h⟩

noncomputable def v2R : R := ⟨vS ^ 2, by
  intro i j h
  have h1 : vS ^ 2 = vS ^ 2 * 1 := (mul_one _).symm
  rw [h1, c_vS_sq_mul, c_one] at h
  split_ifs at h with h2 h3
  · left; omega
  · exact absurd rfl h
  · exact absurd rfl h⟩

lemma d_mul_mem_RSub (s : S) : uS ^ 2 * vS ^ 4 * s ∈ RSub := by
  intro i j h
  rw [c_uS_sq_vS_four_mul] at h
  split_ifs at h with hij
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · left; omega
    · right; omega
  · exact absurd rfl h

noncomputable def dR : R := ⟨uS ^ 2 * vS ^ 4, by
  have := d_mul_mem_RSub 1
  simpa using this⟩

lemma dR_ne_zero : dR ≠ 0 := by
  intro h
  have h1 := congr_arg (fun x : R => c x.val 2 4) h
  change c (uS ^ 2 * vS ^ 4) 2 4 = c 0 2 4 at h1
  have h2 : uS ^ 2 * vS ^ 4 = uS ^ 2 * vS ^ 4 * 1 := (mul_one _).symm
  rw [h2, c_uS_sq_vS_four_mul, c_one, c_zero] at h1
  simp at h1

lemma u2R_ne_zero : u2R ≠ 0 := by
  intro h
  have h1 := congr_arg (fun x : R => c x.val 2 0) h
  change c (uS ^ 2) 2 0 = c 0 2 0 at h1
  have h2 : uS ^ 2 = uS ^ 2 * 1 := (mul_one _).symm
  rw [h2, c_uS_sq_mul, c_one, c_zero] at h1
  simp at h1

-- Embed S into FractionRing R
lemma algebraMap_dR_ne_zero : algebraMap R (FractionRing R) dR ≠ 0 :=
  (map_ne_zero_iff (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))).mpr dR_ne_zero

lemma dR_mul_mem_RSub (s : S) : dR.val * s ∈ RSub := d_mul_mem_RSub s

noncomputable def embSFun (s : S) : FractionRing R :=
  algebraMap R (FractionRing R) ⟨dR.val * s, dR_mul_mem_RSub s⟩ /
    algebraMap R (FractionRing R) dR

lemma embSFun_one : embSFun 1 = 1 := by
  unfold embSFun
  have h1 : (⟨dR.val * 1, dR_mul_mem_RSub 1⟩ : R) = dR := Subtype.ext (mul_one dR.val)
  rw [h1, div_self algebraMap_dR_ne_zero]

lemma embSFun_zero : embSFun 0 = 0 := by
  unfold embSFun
  have h0 : (⟨dR.val * 0, dR_mul_mem_RSub 0⟩ : R) = 0 := Subtype.ext (mul_zero dR.val)
  rw [h0, map_zero, zero_div]

lemma embSFun_add (s₁ s₂ : S) : embSFun (s₁ + s₂) = embSFun s₁ + embSFun s₂ := by
  unfold embSFun
  have ha : (⟨dR.val * (s₁ + s₂), dR_mul_mem_RSub (s₁ + s₂)⟩ : R) =
      ⟨dR.val * s₁, dR_mul_mem_RSub s₁⟩ + ⟨dR.val * s₂, dR_mul_mem_RSub s₂⟩ :=
    Subtype.ext (mul_add dR.val s₁ s₂)
  rw [ha, map_add, add_div]

lemma embSFun_mul (s₁ s₂ : S) : embSFun (s₁ * s₂) = embSFun s₁ * embSFun s₂ := by
  unfold embSFun
  have hd := algebraMap_dR_ne_zero
  have hsub : (⟨dR.val * (s₁ * s₂), dR_mul_mem_RSub (s₁ * s₂)⟩ : R) * dR =
      ⟨dR.val * s₁, dR_mul_mem_RSub s₁⟩ * ⟨dR.val * s₂, dR_mul_mem_RSub s₂⟩ := by
    apply Subtype.ext
    show dR.val * (s₁ * s₂) * dR.val = dR.val * s₁ * (dR.val * s₂)
    calc dR.val * (s₁ * s₂) * dR.val
        = dR.val * s₁ * s₂ * dR.val := by rw [mul_assoc dR.val s₁ s₂]
      _ = dR.val * s₁ * (s₂ * dR.val) := by rw [mul_assoc]
      _ = dR.val * s₁ * (dR.val * s₂) := by rw [mul_comm s₂ dR.val]
  have hmap := congr_arg (algebraMap R (FractionRing R)) hsub
  rw [map_mul, map_mul] at hmap
  rw [div_mul_div_comm, ← hmap, mul_div_mul_right _ _ hd]

noncomputable def embS : S →+* FractionRing R where
  toFun := embSFun
  map_one' := embSFun_one
  map_zero' := embSFun_zero
  map_add' := embSFun_add
  map_mul' := embSFun_mul

lemma embS_apply_coe (r : R) : embS r.val = algebraMap R (FractionRing R) r := by
  have hd := algebraMap_dR_ne_zero
  change algebraMap R (FractionRing R) ⟨dR.val * r.val, dR_mul_mem_RSub r.val⟩ /
    algebraMap R (FractionRing R) dR = algebraMap R (FractionRing R) r
  have hm : (⟨dR.val * r.val, dR_mul_mem_RSub r.val⟩ : R) = dR * r := Subtype.ext rfl
  rw [hm, map_mul, mul_div_cancel_left₀ _ hd]

lemma embS_injective : Function.Injective embS := by
  intro s₁ s₂ h
  have hd := algebraMap_dR_ne_zero
  simp only [embS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, embSFun] at h
  have h1 : algebraMap R (FractionRing R) ⟨dR.val * s₁, dR_mul_mem_RSub s₁⟩ =
      algebraMap R (FractionRing R) ⟨dR.val * s₂, dR_mul_mem_RSub s₂⟩ := by
    have hm := congr_arg (· * algebraMap R (FractionRing R) dR) h
    rwa [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd] at hm
  have h2 := IsFractionRing.injective R (FractionRing R) h1
  have h3 : dR.val * s₁ = dR.val * s₂ := congr_arg Subtype.val h2
  have hdS : dR.val ≠ 0 := fun h0 => dR_ne_zero (Subtype.ext h0)
  exact mul_left_cancel₀ hdS h3

noncomputable def embSAlg : S →ₐ[R] FractionRing R :=
  { embS with commutes' := fun r => embS_apply_coe r }

lemma isFractionRing_S :
    @IsFractionRing S _ (FractionRing R) _ embS.toAlgebra := by
  letI : Algebra S (FractionRing R) := embS.toAlgebra
  have hmap : ∀ x : S, algebraMap S (FractionRing R) x = embS x := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hs : (s : S) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.property
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff embS embS_injective).mpr hs)
  · intro z
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors R) z
    refine ⟨⟨a.val, ⟨b.val, mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩⟩, ?_⟩
    · intro h0
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) (Subtype.ext h0)
    · change z * embS b.val = embS a.val
      rw [embS_apply_coe, embS_apply_coe]
      exact hz
  · intro x y h
    exact ⟨1, by simp [embS_injective h]⟩

lemma integralClosure_eq_range_embS :
    (integralClosure R (FractionRing R)).toSubring = embS.range := by
  ext z
  constructor
  · intro hz
    letI : Algebra S (FractionRing R) := embS.toAlgebra
    haveI : IsFractionRing S (FractionRing R) := isFractionRing_S
    have htower : IsScalarTower R S (FractionRing R) :=
      IsScalarTower.of_algebraMap_eq fun r => (embS_apply_coe r).symm
    have hzS : IsIntegral S z := IsIntegral.tower_top hz
    obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzS
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    have hs : IsIntegral R s := Algebra.IsIntegral.isIntegral s
    exact hs.map embSAlg

noncomputable def equivIntegralClosure : S ≃ₐ[R] integralClosure R (FractionRing R) :=
  AlgEquiv.ofBijective
    { toFun := fun s => ⟨embS s, by
        change embS s ∈ (integralClosure R (FractionRing R)).toSubring
        rw [integralClosure_eq_range_embS]
        exact ⟨s, rfl⟩⟩
      map_one' := Subtype.ext (map_one embS)
      map_mul' := fun x y => Subtype.ext (map_mul embS x y)
      map_zero' := Subtype.ext (map_zero embS)
      map_add' := fun x y => Subtype.ext (map_add embS x y)
      commutes' := fun r => Subtype.ext (embS_apply_coe r) }
    ⟨fun s₁ s₂ h => embS_injective (congr_arg Subtype.val h),
     fun ⟨z, hz⟩ => by
       have hz' : z ∈ embS.range := by
         rw [← integralClosure_eq_range_embS]; exact hz
       obtain ⟨s, hs⟩ := hz'
       exact ⟨s, Subtype.ext hs⟩⟩

lemma moduleFinite_integralClosure :
    Module.Finite R (integralClosure R (FractionRing R)) :=
  Module.Finite.equiv equivIntegralClosure.toLinearEquiv

lemma mem_conductor_imp_mul_mem {r : R} (hr : r ∈ integralClosureConductor R) (s : S) :
    r.val * s ∈ RSub := by
  obtain ⟨y, hy⟩ := hr (equivIntegralClosure s)
  have h1 : algebraMap R (FractionRing R) y =
      algebraMap R (FractionRing R) r * embS s := by
    have := congr_arg Subtype.val hy
    have heq : (equivIntegralClosure s : FractionRing R) = embS s := rfl
    simpa [Algebra.smul_def, heq] using this
  rw [← embS_apply_coe, ← embS_apply_coe, ← map_mul] at h1
  have h2 : y.val = r.val * s := embS_injective h1
  rw [← h2]
  exact y.property

-- The parameter ideal I = (u^2, v^2)
noncomputable def paramI : Ideal R := Ideal.span {u2R, v2R}

lemma conductor_coeff_bounds {r : R} (hr : r ∈ integralClosureConductor R)
    {i j : ℕ} (hc : c r.val i j ≠ 0) : 2 ≤ i ∧ 4 ≤ j := by
  have h0 : inE i j := r.property i j hc
  have hu : inE (i + 1) j := by
    have hmem := mem_conductor_imp_mul_mem hr uS
    apply hmem (i + 1) j
    rw [mul_comm, c_uS_mul]
    simpa using hc
  have hv : inE i (j + 1) := by
    have hmem := mem_conductor_imp_mul_mem hr vS
    apply hmem i (j + 1)
    rw [mul_comm, c_vS_mul]
    simpa using hc
  have huv : inE (i + 1) (j + 1) := by
    have hmem := mem_conductor_imp_mul_mem hr (uS * vS)
    apply hmem (i + 1) (j + 1)
    rw [mul_comm, c_uS_vS_mul]
    simpa using hc
  unfold inE at h0 hu hv huv
  omega

lemma mem_paramI_of_conductor_bounds (r : R)
    (h : ∀ i j, c r.val i j ≠ 0 → 2 ≤ i ∧ 4 ≤ j) : r ∈ paramI := by
  let aS : S := mkS fun i j => if i % 2 = 0 ∧ 4 ≤ j then c r.val (i + 2) j else 0
  let bS : S := mkS fun i j => if i % 2 = 1 ∧ 3 ≤ i ∧ 2 ≤ j then c r.val i (j + 2) else 0
  have ha : aS ∈ RSub := by
    intro i j hne
    dsimp only [aS] at hne
    rw [c_mkS] at hne
    split_ifs at hne with hij
    · left; omega
    · exact absurd rfl hne
  have hb : bS ∈ RSub := by
    intro i j hne
    dsimp only [bS] at hne
    rw [c_mkS] at hne
    split_ifs at hne with hij
    · right; exact hij
    · exact absurd rfl hne
  have heq : r = u2R * ⟨aS, ha⟩ + v2R * ⟨bS, hb⟩ := by
    apply Subtype.ext
    apply extS
    intro i j
    change c r.val i j = c (uS ^ 2 * aS + vS ^ 2 * bS) i j
    rw [c_add, c_uS_sq_mul, c_vS_sq_mul]
    dsimp only [aS, bS]
    by_cases hne : c r.val i j = 0
    · rw [hne]
      by_cases hi2 : 2 ≤ i
      · by_cases hj2 : 2 ≤ j
        · simp only [hi2, hj2, ↓reduceIte, c_mkS]
          split_ifs <;>
          · try (have : i - 2 + 2 = i := by omega)
            try (have : j - 2 + 2 = j := by omega)
            simp_all
        · simp only [hi2, hj2, ↓reduceIte, c_mkS, add_zero]
          split_ifs
          · have : i - 2 + 2 = i := by omega
            simp_all
          · rfl
      · by_cases hj2 : 2 ≤ j
        · simp only [hi2, hj2, ↓reduceIte, c_mkS, zero_add]
          split_ifs
          · omega
          · rfl
        · simp [hi2, hj2]
    · obtain ⟨hi2, hj4⟩ := h i j hne
      have hj2 : 2 ≤ j := by omega
      simp only [hi2, hj2, ↓reduceIte, c_mkS]
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi
      · have h1 : (i - 2) % 2 = 0 ∧ 4 ≤ j := by omega
        have h2 : ¬ (i % 2 = 1 ∧ 3 ≤ i ∧ 2 ≤ j - 2) := by omega
        have hi_eq : i - 2 + 2 = i := by omega
        rw [if_pos h1, if_neg h2, hi_eq, add_zero]
      · have h1 : ¬ ((i - 2) % 2 = 0 ∧ 4 ≤ j) := by omega
        have h2 : i % 2 = 1 ∧ 3 ≤ i ∧ 2 ≤ j - 2 := by omega
        have hj_eq : j - 2 + 2 = j := by omega
        rw [if_neg h1, if_pos h2, hj_eq, zero_add]
  rw [heq]
  have hu2 : u2R ∈ paramI := Ideal.subset_span (by simp)
  have hv2 : v2R ∈ paramI := Ideal.subset_span (by simp)
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hu2) (Ideal.mul_mem_right _ _ hv2)

lemma conductor_subset_paramI : integralClosureConductor R ⊆ (paramI : Set R) := by
  intro r hr
  exact mem_paramI_of_conductor_bounds r fun i j hc => conductor_coeff_bounds hr hc

-- Degree vanishing -> membership in paramI^n
lemma split_of_deg_ge_7 (r : R) (k : ℕ) (hk : 7 ≤ k)
    (h : ∀ i j, i + j < k → c r.val i j = 0) :
    ∃ a b : R, r = u2R * a + v2R * b ∧
      (∀ i j, i + j < k - 2 → c a.val i j = 0) ∧
      (∀ i j, i + j < k - 2 → c b.val i j = 0) := by
  let aS : S := mkS fun i j =>
    if (i % 2 = 0 ∧ j ≠ 1 ∧ j ≠ 3) ∨ (i % 2 = 1 ∧ 3 ≤ i ∧ 2 ≤ j) then c r.val (i + 2) j else 0
  let bS : S := mkS fun i j =>
    if (i = 0 ∧ 5 ≤ j) ∨ (i = 3 ∧ 2 ≤ j) then c r.val i (j + 2) else 0
  have ha : aS ∈ RSub := by
    intro i j hne
    dsimp only [aS] at hne
    rw [c_mkS] at hne
    split_ifs at hne with hij
    · exact hij
    · exact absurd rfl hne
  have hb : bS ∈ RSub := by
    intro i j hne
    dsimp only [bS] at hne
    rw [c_mkS] at hne
    split_ifs at hne with hij
    · rcases hij with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
      · left; omega
      · right; omega
    · exact absurd rfl hne
  refine ⟨⟨aS, ha⟩, ⟨bS, hb⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext
    apply extS
    intro i j
    change c r.val i j = c (uS ^ 2 * aS + vS ^ 2 * bS) i j
    rw [c_add, c_uS_sq_mul, c_vS_sq_mul]
    dsimp only [aS, bS]
    by_cases hne : c r.val i j = 0
    · rw [hne]
      by_cases hi2 : 2 ≤ i
      · by_cases hj2 : 2 ≤ j
        · simp only [hi2, hj2, ↓reduceIte, c_mkS]
          split_ifs <;>
          · try (have : i - 2 + 2 = i := by omega)
            try (have : j - 2 + 2 = j := by omega)
            simp_all
        · simp only [hi2, hj2, ↓reduceIte, c_mkS, add_zero]
          split_ifs
          · have : i - 2 + 2 = i := by omega
            simp_all
          · rfl
      · by_cases hj2 : 2 ≤ j
        · simp only [hi2, hj2, ↓reduceIte, c_mkS, zero_add]
          split_ifs
          · have : j - 2 + 2 = j := by omega
            simp_all
          · rfl
        · simp [hi2, hj2]
    · have hge : k ≤ i + j := by
        by_contra hlt; push_neg at hlt; exact hne (h i j hlt)
      have hin := r.property i j hne
      unfold inE at hin
      rcases hin with ⟨hi, hj1, hj3⟩ | ⟨hi, hi3, hj2⟩
      · by_cases hi0 : i = 0
        · subst hi0
          have hj7 : 7 ≤ j := by omega
          have hj2 : 2 ≤ j := by omega
          have hcond : (0 = 0 ∧ 5 ≤ j - 2) ∨ (0 = 3 ∧ 2 ≤ j - 2) := Or.inl ⟨rfl, by omega⟩
          have hj_eq : j - 2 + 2 = j := by omega
          have hi2 : ¬ (2 ≤ (0 : ℕ)) := by omega
          rw [if_neg hi2, if_pos hj2, c_mkS, if_pos hcond, hj_eq, zero_add]
        · have hi2 : 2 ≤ i := by omega
          have hcondA : ((i - 2) % 2 = 0 ∧ j ≠ 1 ∧ j ≠ 3) ∨
              ((i - 2) % 2 = 1 ∧ 3 ≤ i - 2 ∧ 2 ≤ j) := Or.inl ⟨by omega, hj1, hj3⟩
          have hcondB : ¬ ((i = 0 ∧ 5 ≤ j - 2) ∨ (i = 3 ∧ 2 ≤ j - 2)) := by omega
          have hi_eq : i - 2 + 2 = i := by omega
          by_cases hj2 : 2 ≤ j
          · rw [if_pos hi2, if_pos hj2, c_mkS, c_mkS, if_pos hcondA, if_neg hcondB, hi_eq, add_zero]
          · rw [if_pos hi2, if_neg hj2, c_mkS, if_pos hcondA, hi_eq, add_zero]
      · by_cases hi3' : i = 3
        · subst hi3'
          have hj4 : 4 ≤ j := by omega
          have hi2 : 2 ≤ (3 : ℕ) := by omega
          have hcondA : ¬ (((3 - 2) % 2 = 0 ∧ j ≠ 1 ∧ j ≠ 3) ∨
              ((3 - 2) % 2 = 1 ∧ 3 ≤ 3 - 2 ∧ 2 ≤ j)) := by omega
          have hcondB : (3 = 0 ∧ 5 ≤ j - 2) ∨ (3 = 3 ∧ 2 ≤ j - 2) := Or.inr ⟨rfl, by omega⟩
          have hj_eq : j - 2 + 2 = j := by omega
          rw [if_pos hi2, if_pos hj2, c_mkS, c_mkS, if_neg hcondA, if_pos hcondB, hj_eq, zero_add]
        · have hi5 : 5 ≤ i := by omega
          have hi2 : 2 ≤ i := by omega
          have hcondA : ((i - 2) % 2 = 0 ∧ j ≠ 1 ∧ j ≠ 3) ∨
              ((i - 2) % 2 = 1 ∧ 3 ≤ i - 2 ∧ 2 ≤ j) := Or.inr ⟨by omega, by omega, hj2⟩
          have hcondB : ¬ ((i = 0 ∧ 5 ≤ j - 2) ∨ (i = 3 ∧ 2 ≤ j - 2)) := by omega
          have hi_eq : i - 2 + 2 = i := by omega
          rw [if_pos hi2, if_pos hj2, c_mkS, c_mkS, if_pos hcondA, if_neg hcondB, hi_eq, add_zero]
  · intro i j hij
    change c aS i j = 0
    dsimp only [aS]
    rw [c_mkS]
    split_ifs
    · exact h (i + 2) j (by omega)
    · rfl
  · intro i j hij
    change c bS i j = 0
    dsimp only [bS]
    rw [c_mkS]
    split_ifs
    · exact h i (j + 2) (by omega)
    · rfl

lemma mem_paramI_pow_of_deg_ge (n : ℕ) :
    ∀ r : R, (∀ i j, i + j < 2 * n + 7 → c r.val i j = 0) → r ∈ paramI ^ n := by
  induction n with
  | zero =>
    intro r _
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  | succ n ih =>
    intro r hr
    obtain ⟨a, b, heq, ha, hb⟩ := split_of_deg_ge_7 r (2 * (n + 1) + 7) (by omega) hr
    have ha_mem : a ∈ paramI ^ n := ih a fun i j hij => ha i j (by omega)
    have hb_mem : b ∈ paramI ^ n := ih b fun i j hij => hb i j (by omega)
    rw [heq, pow_succ']
    have hu2 : u2R ∈ paramI := Ideal.subset_span (by simp)
    have hv2 : v2R ∈ paramI := Ideal.subset_span (by simp)
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hu2 ha_mem) (Ideal.mul_mem_mul hv2 hb_mem)

lemma mem_maximalIdeal_c_deg_ge_2 {r : R} (hr : r ∈ maximalIdeal R) {i j : ℕ} (h : i + j < 2) :
    c r.val i j = 0 := by
  by_cases h0 : i = 0 ∧ j = 0
  · rw [h0.1, h0.2]; exact (mem_maximalIdeal_R_iff r).mp hr
  · apply c_eq_zero_of_not_inE r
    unfold inE
    omega

def degIdeal (k : ℕ) : Ideal R where
  carrier := { r : R | ∀ i j, i + j < k → c r.val i j = 0 }
  add_mem' ha hb i j hij := by
    change c (_ + _) i j = 0
    rw [c_add, ha i j hij, hb i j hij, add_zero]
  zero_mem' i j _ := c_zero i j
  smul_mem' s r hr i j hij :=
    c_mul_eq_zero_of_forall fun _ i₂ _ j₂ hi hj => by
      rw [hr i₂ j₂ (by omega), mul_zero]

lemma maximalIdeal_pow_le_degIdeal (n : ℕ) : maximalIdeal R ^ n ≤ degIdeal n := by
  induction n with
  | zero =>
    intro r _ i j hij
    omega
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro x hx y hy i j hij
    exact c_mul_eq_zero_of_forall fun i₁ i₂ j₁ j₂ hi hj => by
      by_cases h1 : i₁ + j₁ < n
      · rw [ih hx i₁ j₁ h1, zero_mul]
      · rw [mem_maximalIdeal_c_deg_ge_2 hy (by omega), mul_zero]

lemma mem_maximalIdeal_pow_c_zero (n : ℕ) :
    ∀ r : R, r ∈ maximalIdeal R ^ n → ∀ i j, i + j < n → c r.val i j = 0 :=
  fun _ hr => maximalIdeal_pow_le_degIdeal n hr

lemma paramI_le_maximalIdeal : paramI ≤ maximalIdeal R := by
  rw [paramI, Ideal.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · rw [SetLike.mem_coe, mem_maximalIdeal_R_iff]
    change c (uS ^ 2) 0 0 = 0
    have h1 : uS ^ 2 = uS ^ 2 * 1 := (mul_one _).symm
    rw [h1, c_uS_sq_mul]; simp
  · rw [SetLike.mem_coe, mem_maximalIdeal_R_iff]
    change c (vS ^ 2) 0 0 = 0
    have h1 : vS ^ 2 = vS ^ 2 * 1 := (mul_one _).symm
    rw [h1, c_vS_sq_mul]; simp

lemma paramI_radical : paramI.radical = maximalIdeal R := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_radical_iff] at hx
    obtain ⟨n, hn⟩ := hx
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance n (paramI_le_maximalIdeal hn)
  · intro f hf
    rw [Ideal.mem_radical_iff]
    refine ⟨9, ?_⟩
    have hpow : f ^ 9 ∈ maximalIdeal R ^ 9 := Ideal.pow_mem_pow hf 9
    have h1 : f ^ 9 ∈ paramI ^ 1 :=
      mem_paramI_pow_of_deg_ge 1 (f ^ 9) (mem_maximalIdeal_pow_c_zero 9 (f ^ 9) hpow)
    simpa using h1

-- Adic completeness -> AdicCompletion is reduced
instance instIsPrecompleteR : IsPrecomplete (maximalIdeal R) R where
  prec' f hf := by
    have hconst : ∀ i j m n, i + j + 1 ≤ m → m ≤ n →
        c (f m).val i j = c (f n).val i j := by
      intro i j m n hm hmn
      have hsub : f m - f n ∈ maximalIdeal R ^ m := by
        have h1 := hf hmn
        rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at h1
        exact h1
      have h0 := mem_maximalIdeal_pow_c_zero m (f m - f n) hsub i j (by omega)
      change c ((f m).val - (f n).val) i j = 0 at h0
      rw [c_sub, sub_eq_zero] at h0
      exact h0
    let LS : S := mkS fun i j => c (f (i + j + 1)).val i j
    have hL : LS ∈ RSub := by
      intro i j hne
      dsimp only [LS] at hne
      rw [c_mkS] at hne
      exact (f (i + j + 1)).property i j hne
    refine ⟨⟨LS, hL⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    set N := 2 * n + 7
    have h1 : f n - f N ∈ maximalIdeal R ^ n := by
      have := hf (show n ≤ N by omega)
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at this
      exact this
    have h2 : f N - ⟨LS, hL⟩ ∈ paramI ^ n := by
      apply mem_paramI_pow_of_deg_ge n
      intro i j hij
      change c ((f N).val - LS) i j = 0
      dsimp only [LS]
      rw [c_sub, c_mkS, sub_eq_zero]
      exact (hconst i j (i + j + 1) N le_rfl (by omega)).symm
    have h2' : f N - ⟨LS, hL⟩ ∈ maximalIdeal R ^ n := by
      have hpow : ∀ m, paramI ^ m ≤ maximalIdeal R ^ m := fun m => by
        induction m with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ]
          exact Ideal.mul_mono ih paramI_le_maximalIdeal
      exact hpow n h2
    have hsum : f n - ⟨LS, hL⟩ = (f n - f N) + (f N - ⟨LS, hL⟩) := by ring
    rw [hsum]
    exact Ideal.add_mem _ h1 h2'

instance instIsAdicCompleteR : IsAdicComplete (maximalIdeal R) R where

lemma isReduced_adicCompletion : IsReduced (AdicCompletion (maximalIdeal R) R) := by
  have hbij : Function.Bijective (AdicCompletion.of (maximalIdeal R) R) :=
    AdicCompletion.of_bijective_iff.mpr instIsAdicCompleteR
  let e : R ≃+* AdicCompletion (maximalIdeal R) R :=
    RingEquiv.ofBijective (algebraMap R (AdicCompletion (maximalIdeal R) R)) hbij
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  have h0 : e (e.symm x ^ n) = 0 := by rw [map_pow, e.apply_symm_apply, hn]
  have h1 : e.symm x ^ n = 0 := e.injective (by rw [h0, map_zero])
  have h2 : e.symm x = 0 := eq_zero_of_pow_eq_zero h1
  rw [← e.apply_symm_apply x, h2, map_zero]

-- Regular sequence [u2R, v2R]
lemma isRegular_u2R_v2R : RingTheory.Sequence.IsRegular R [u2R, v2R] := by
  rw [RingTheory.Sequence.isRegular_cons_iff]
  refine ⟨?_, ?_⟩
  · exact IsSMulRegular.of_right_eq_zero_of_smul fun r hr =>
      (mul_eq_zero.mp hr).resolve_left u2R_ne_zero
  · rw [RingTheory.Sequence.isRegular_cons_iff]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with | _ x =>
      induction y using Submodule.Quotient.induction_on with | _ y =>
      dsimp only at hxy
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hxy
      rw [Submodule.Quotient.eq]
      have hmem : v2R • (x - y) ∈ (u2R • (⊤ : Submodule R R)) := by
        simpa [mul_sub] using hxy
      rw [Submodule.mem_smul_pointwise_iff_exists] at hmem
      obtain ⟨q, -, hq'⟩ := hmem
      have hq : v2R * (x - y) = u2R * q := hq'.symm
      have hdiv : ∃ r : R, x - y = u2R * r := by
        let rS : S := mkS fun i j => c (x - y).val (i + 2) j
        have hrS : rS ∈ RSub := by
          intro i j hne
          dsimp only [rS] at hne
          rw [c_mkS] at hne
          have hin := (x - y).property (i + 2) j hne
          have hq_ij : c (vS ^ 2 * (x - y).val) (i + 2) (j + 2) = c (uS ^ 2 * q.val) (i + 2) (j + 2) := by
            have := congr_arg Subtype.val hq
            exact congr_arg (fun z => c z (i + 2) (j + 2)) this
          rw [c_vS_sq_mul, c_uS_sq_mul] at hq_ij
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hq_ij
          have hq_ne : c q.val i (j + 2) ≠ 0 := by rw [← hq_ij]; exact hne
          have hinq := q.property i (j + 2) hq_ne
          unfold inE at hin hinq ⊢
          omega
        refine ⟨⟨rS, hrS⟩, ?_⟩
        apply Subtype.ext
        apply extS
        intro i j
        change c (x - y).val i j = c (uS ^ 2 * rS) i j
        rw [c_uS_sq_mul]
        dsimp only [rS]
        by_cases hi2 : 2 ≤ i
        · simp only [hi2, ↓reduceIte, c_mkS]
          have : i - 2 + 2 = i := by omega
          rw [this]
        · simp only [hi2, ↓reduceIte]
          have hq_ij : c (vS ^ 2 * (x - y).val) i (j + 2) = c (uS ^ 2 * q.val) i (j + 2) := by
            have := congr_arg Subtype.val hq
            exact congr_arg (fun z => c z i (j + 2)) this
          rw [c_vS_sq_mul, c_uS_sq_mul] at hq_ij
          simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, hi2] at hq_ij
          exact hq_ij
      obtain ⟨r, hr⟩ := hdiv
      have : x - y = u2R • r := hr
      rw [this]
      exact Submodule.smul_mem_pointwise_smul r u2R ⊤ trivial
    · haveI : Nontrivial (QuotSMulTop v2R (QuotSMulTop u2R R)) := by
        refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk (1 : R)), 0, ?_⟩
        intro h0
        rw [Submodule.Quotient.mk_eq_zero] at h0
        rw [Submodule.mem_smul_pointwise_iff_exists] at h0
        obtain ⟨y, -, hy⟩ := h0
        induction y using Submodule.Quotient.induction_on with | _ y =>
        have hy' : Submodule.Quotient.mk (1 - v2R * y) = (0 : QuotSMulTop u2R R) := by
          rw [Submodule.Quotient.mk_sub]
          have hvy : Submodule.Quotient.mk (v2R * y) = (v2R • Submodule.Quotient.mk y : QuotSMulTop u2R R) :=
            Submodule.Quotient.mk_smul (u2R • ⊤) v2R y
          rw [hvy, hy, sub_self]
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hy'
        obtain ⟨x, -, hx⟩ := hy'
        have h1mem : (1 : R) ∈ paramI := by
          have heq : (1 : R) = u2R * x + v2R * y := by
            have hx' : u2R * x = 1 - v2R * y := hx
            linear_combination -hx'
          rw [heq]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        have h1m : (1 : R) ∈ maximalIdeal R := paramI_le_maximalIdeal h1mem
        exact (Ideal.IsPrime.ne_top' (I := maximalIdeal R)) (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      exact RingTheory.Sequence.IsRegular.nil R (QuotSMulTop v2R (QuotSMulTop u2R R))

lemma paramI_ne_top : paramI ≠ ⊤ :=
  ne_top_of_le_ne_top (Ideal.IsPrime.ne_top') paramI_le_maximalIdeal

lemma ringKrullDim_quot_paramI : ringKrullDim (R ⧸ paramI) = 0 := by
  haveI : Nontrivial (R ⧸ paramI) := Ideal.Quotient.nontrivial_iff.mpr paramI_ne_top
  have hsub : Subsingleton (PrimeSpectrum (R ⧸ paramI)) := by
    refine ⟨fun P Q => ?_⟩
    apply PrimeSpectrum.ext
    have hP : Ideal.comap (Ideal.Quotient.mk paramI) P.asIdeal = maximalIdeal R := by
      haveI : (Ideal.comap (Ideal.Quotient.mk paramI) P.asIdeal).IsPrime :=
        Ideal.IsPrime.comap _
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top')
      · rw [← paramI_radical]
        intro x hx
        rw [Ideal.mem_radical_iff] at hx
        obtain ⟨n, hn⟩ := hx
        apply Ideal.IsPrime.mem_of_pow_mem inferInstance n
        change Ideal.Quotient.mk paramI (x ^ n) ∈ P.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hn]
        exact P.asIdeal.zero_mem
    have hQ : Ideal.comap (Ideal.Quotient.mk paramI) Q.asIdeal = maximalIdeal R := by
      haveI : (Ideal.comap (Ideal.Quotient.mk paramI) Q.asIdeal).IsPrime :=
        Ideal.IsPrime.comap _
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top')
      · rw [← paramI_radical]
        intro x hx
        rw [Ideal.mem_radical_iff] at hx
        obtain ⟨n, hn⟩ := hx
        apply Ideal.IsPrime.mem_of_pow_mem inferInstance n
        change Ideal.Quotient.mk paramI (x ^ n) ∈ Q.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hn]
        exact Q.asIdeal.zero_mem
    have heq : Ideal.comap (Ideal.Quotient.mk paramI) P.asIdeal =
        Ideal.comap (Ideal.Quotient.mk paramI) Q.asIdeal := hP.trans hQ.symm
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective heq
  apply le_antisymm _ ringKrullDim_nonneg_of_nontrivial
  rw [ringKrullDim, Order.krullDim]
  apply iSup_le
  intro l
  cases hl : l.length with
  | zero => simp
  | succ k =>
    exfalso
    have hlt : l ⟨0, by omega⟩ < l ⟨1, by omega⟩ :=
      l.strictMono (show (⟨0, by omega⟩ : Fin (l.length + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
    exact absurd (Subsingleton.elim _ _) (ne_of_lt hlt)

lemma ringKrullDim_R : ringKrullDim R = 2 := by
  have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular [u2R, v2R] isRegular_u2R_v2R
  have hof : Ideal.ofList [u2R, v2R] = paramI := by
    simp only [Ideal.ofList, paramI]
    congr 1
    ext r
    simp
  rw [hof, ringKrullDim_quot_paramI] at h
  simpa using h.symm

lemma depth_R : Module.depth R R = 2 := by
  unfold Module.depth
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨rs, hreg, rfl⟩
    have h := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hreg
    rw [ringKrullDim_R] at h
    haveI hnt : Nontrivial (R ⧸ Ideal.ofList rs) := by
      haveI hnt0 := hreg.quot_ofList_smul_nontrivial
      have heq : Ideal.ofList rs • (⊤ : Ideal R) = Ideal.ofList rs := by simp
      exact (Submodule.quotEquivOfEq _ _ heq).symm.toEquiv.nontrivial
    have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.ofList rs) :=
      ringKrullDim_nonneg_of_nontrivial
    have hle : (rs.length : WithBot ℕ∞) ≤ 2 := by
      calc (rs.length : WithBot ℕ∞) = 0 + rs.length := (zero_add _).symm
        _ ≤ ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length := add_le_add hnonneg le_rfl
        _ = 2 := h
    exact WithBot.coe_le_coe.mp hle
  · apply le_sSup
    exact ⟨[u2R, v2R], isRegular_u2R_v2R, by simp⟩

lemma isCohenMacaulayLocal_R : IsCohenMacaulayLocal R := by
  unfold IsCohenMacaulayLocal
  rw [depth_R, ringKrullDim_R]
  rfl

lemma paramI_not_principal : ¬ paramI.IsPrincipal := by
  rintro ⟨x, hx⟩
  have hu2 : u2R ∈ paramI := Ideal.subset_span (by simp)
  have hv2 : v2R ∈ paramI := Ideal.subset_span (by simp)
  rw [hx, Ideal.mem_span_singleton] at hu2 hv2
  obtain ⟨a, ha⟩ := hu2
  obtain ⟨b, hb⟩ := hv2
  have hx_mem : x ∈ maximalIdeal R := by
    apply paramI_le_maximalIdeal
    rw [hx]
    exact Ideal.mem_span_singleton_self x
  have hx00 : c x.val 0 0 = 0 := (mem_maximalIdeal_R_iff x).mp hx_mem
  have ha0 : PowerSeries.coeff 0 (x.val * a.val) = PowerSeries.X ^ 2 := by
    have : x.val * a.val = uS ^ 2 := (congr_arg Subtype.val ha).symm
    rw [this]
    ext i
    change c (uS ^ 2) i 0 = PowerSeries.coeff i (PowerSeries.X ^ 2)
    have h1 : uS ^ 2 = uS ^ 2 * 1 := (mul_one _).symm
    rw [h1, c_uS_sq_mul, c_one]
    by_cases hi : i = 2
    · subst hi; simp [PowerSeries.coeff_X_pow]
    · by_cases hi2 : 2 ≤ i
      · have : i - 2 ≠ 0 := by omega
        simp [hi2, this, PowerSeries.coeff_X_pow, hi]
      · simp [hi2, PowerSeries.coeff_X_pow, hi]
  have hx0_ne : PowerSeries.coeff 0 x.val ≠ 0 := by
    intro h0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, h0, zero_mul] at ha0
    have := congr_arg (PowerSeries.coeff 2) ha0
    simp [PowerSeries.coeff_X_pow] at this
  have hb0 : PowerSeries.coeff 0 (x.val * b.val) = 0 := by
    have : x.val * b.val = vS ^ 2 := (congr_arg Subtype.val hb).symm
    rw [this]; simp [vS, PowerSeries.coeff_X_pow]
  have hb0' : PowerSeries.coeff 0 b.val = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff] at hb0
    exact (mul_eq_zero.mp hb0).resolve_left hx0_ne
  have hb1 : PowerSeries.coeff 1 (x.val * b.val) = 0 := by
    have : x.val * b.val = vS ^ 2 := (congr_arg Subtype.val hb).symm
    rw [this]; simp [vS, PowerSeries.coeff_X_pow]
  have hb1' : PowerSeries.coeff 1 b.val = 0 := by
    rw [PowerSeries.coeff_mul] at hb1
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (1 : ℕ),
        PowerSeries.coeff p.1 x.val * PowerSeries.coeff p.2 b.val =
        PowerSeries.coeff 0 x.val * PowerSeries.coeff 1 b.val := by
      rw [Finset.sum_eq_single ((0 : ℕ), (1 : ℕ))]
      · intro p hp hpne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp2 : p.2 = 0 := by
          by_contra h
          apply hpne
          ext <;> omega
        rw [hp2, hb0', mul_zero]
      · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h
    rw [hsum] at hb1
    exact (mul_eq_zero.mp hb1).resolve_left hx0_ne
  have hb2 : PowerSeries.coeff 2 (x.val * b.val) = 1 := by
    have : x.val * b.val = vS ^ 2 := (congr_arg Subtype.val hb).symm
    rw [this]; simp [vS, PowerSeries.coeff_X_pow]
  rw [PowerSeries.coeff_mul] at hb2
  have hsum2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 : ℕ),
      PowerSeries.coeff p.1 x.val * PowerSeries.coeff p.2 b.val =
      PowerSeries.coeff 0 x.val * PowerSeries.coeff 2 b.val := by
    rw [Finset.sum_eq_single ((0 : ℕ), (2 : ℕ))]
    · intro p hp hpne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp2 : p.2 = 0 ∨ p.2 = 1 := by
        by_contra h
        apply hpne
        ext <;> omega
      rcases hp2 with h0 | h1
      · rw [h0, hb0', mul_zero]
      · rw [h1, hb1', mul_zero]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h
  rw [hsum2] at hb2
  have h00 := congr_arg (PowerSeries.coeff 0) hb2
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_one] at h00
  simp only [↓reduceIte] at h00
  change c x.val 0 0 * c b.val 0 2 = 1 at h00
  rw [hx00, zero_mul] at h00
  exact zero_ne_one h00

lemma paramI_spanFinrank : paramI.spanFinrank = 2 := by
  have hle : paramI.spanFinrank ≤ 2 := by
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (M := R)
      (s := ({u2R, v2R} : Set R)) (Set.toFinite _)
    have h2 : ({u2R, v2R} : Set R).ncard ≤ 2 := by
      calc ({u2R, v2R} : Set R).ncard ≤ ({v2R} : Set R).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp
    exact le_trans h1 h2
  have hne0 : paramI.spanFinrank ≠ 0 := by
    intro hbot
    rw [Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)] at hbot
    have hu2 : u2R ∈ paramI := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at hu2
    exact u2R_ne_zero hu2
  have hne1 : paramI.spanFinrank ≠ 1 := by
    intro h1
    rw [Submodule.spanFinrank_eq_one_iff] at h1
    exact paramI_not_principal h1.1
  omega

lemma isParameterIdeal_paramI : IsParameterIdeal paramI := by
  refine ⟨paramI_radical, ?_⟩
  rw [paramI_spanFinrank, ringKrullDim_R]
  rfl

end OMA.P_mo_360728

theorem OMA.solution : type_of% @OMA.S_mo_360728.main :=
  ⟨OMA.P_mo_360728.R, inferInstance, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_360728.isCohenMacaulayLocal_R,
    OMA.P_mo_360728.isReduced_adicCompletion,
    OMA.P_mo_360728.moduleFinite_integralClosure,
    OMA.P_mo_360728.paramI,
    OMA.P_mo_360728.isParameterIdeal_paramI,
    OMA.P_mo_360728.conductor_subset_paramI⟩
