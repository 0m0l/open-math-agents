import OMAStatements.S_mo_346880
import Mathlib

open Finset
namespace OMA.Aux346880

/-- orthonormal-family facts -/
lemma onb_facts {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (w : Fin m → ι → ℝ)
    (hw : ∀ t s, ∑ j, w t j * w s j = if t = s then 1 else 0) (i : ι) :
    ∑ j, (∑ t, w t i * w t j) ^ 2 = ∑ t, w t i * w t i := by
  have : ∀ j, (∑ t, w t i * w t j) ^ 2 = ∑ t, ∑ s, (w t i * w s i) * (w t j * w s j) := by
    intro j; rw [sq, Finset.sum_mul_sum]; apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro s _; ring
  simp_rw [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hw]
  simp

lemma onb_trace {ι : Type*} [Fintype ι] (m : ℕ) (w : Fin m → ι → ℝ)
    (hw : ∀ t s, ∑ j, w t j * w s j = if t = s then 1 else 0) :
    ∑ i, ∑ t, w t i * w t i = m := by
  rw [Finset.sum_comm]; simp [hw]

/-- get an orthonormal family spanning inside E -/
lemma exists_onb {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Submodule ℝ (ι → ℝ)) :
    ∃ w : Fin (Module.finrank ℝ E) → ι → ℝ, (∀ t, w t ∈ E) ∧
      ∀ t s, ∑ j, w t j * w s j = if t = s then 1 else 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (ι → ℝ))
  let E2 : Submodule ℝ (EuclideanSpace ℝ ι) := E.map e.symm.toLinearMap
  have hrank : Module.finrank ℝ E2 = Module.finrank ℝ E := by
    exact LinearEquiv.finrank_map_eq e.symm E
  let b := stdOrthonormalBasis ℝ E2
  refine ⟨fun t => e (b (Fin.cast hrank.symm t) : EuclideanSpace ℝ ι), ?_, ?_⟩
  · intro t
    obtain ⟨x, hx, hx'⟩ := Submodule.mem_map.1 (b (Fin.cast hrank.symm t)).2
    show e _ ∈ E
    rw [← hx']; simpa using hx
  · intro t s
    have := b.inner_eq_ite (Fin.cast hrank.symm s) (Fin.cast hrank.symm t)
    rw [Submodule.coe_inner, PiLp.inner_apply] at this
    simp only [Fin.cast_inj] at this
    convert this using 2
    · simp [e]
    · simp [eq_comm]

lemma spike {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Submodule ℝ (ι → ℝ))
    (hm : 0 < Module.finrank ℝ E) (η : ℝ) (hη : 0 < η) :
    ∃ y ∈ E, ∃ p, y p = 1 ∧ (∀ j, |y j| ≤ 1) ∧
      ((univ.filter (fun j => η < |y j|)).card : ℝ) * (η ^ 2 * Module.finrank ℝ E)
        ≤ Fintype.card ι := by
  obtain ⟨w, hwE, hw⟩ := exists_onb E
  let X : ι → ι → ℝ := fun i => ∑ t, w t i • w t
  have hXE : ∀ i, X i ∈ E := fun i => Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (hwE t))
  have hXapp : ∀ i j, X i j = ∑ t, w t i * w t j := by
    intro i j; simp [X, Finset.sum_apply]
  have htr := onb_trace _ w hw
  have hne : (univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at htr
    have : (0:ℝ) < Module.finrank ℝ E := by exact_mod_cast hm
    linarith
  have hcard : (0:ℝ) < Fintype.card ι := by
    have := hne.card_pos; rw [Finset.card_univ] at this; exact_mod_cast this
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => (Module.finrank ℝ E : ℝ) / Fintype.card ι) (g := fun i => ∑ t, w t i * w t i) (by
      rw [htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp; rfl)
  set g := ∑ t, w t i * w t i with hg
  have hgpos : 0 < g := lt_of_lt_of_le (div_pos (by exact_mod_cast hm) hcard) hi
  let x := X i
  have hsq : ∑ j, (x j) ^ 2 = g := by
    simp only [x, hXapp]; exact onb_facts _ w hw i
  have hxi : x i = g := by simp only [x, hXapp]; rfl
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image univ (fun j => |x j|) hne
  have hMg : g ≤ |x p| := by
    have := hp i (Finset.mem_univ _); rw [hxi, abs_of_pos hgpos] at this; exact this
  have hM : 0 < |x p| := lt_of_lt_of_le hgpos hMg
  have hxp : x p ≠ 0 := abs_pos.1 hM
  refine ⟨(x p)⁻¹ • x, Submodule.smul_mem _ _ (hXE i), p, ?_, ?_, ?_⟩
  · simp [hxp]
  · intro j
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
    rw [inv_mul_le_iff₀ hM, mul_one]; exact hp j (Finset.mem_univ _)
  · set S := univ.filter (fun j => η < |((x p)⁻¹ • x) j|)
    have hS : ∀ j ∈ S, (η * g) ^ 2 ≤ (x j) ^ 2 := by
      intro j hj
      simp only [S, Finset.mem_filter, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv] at hj
      have h1 : η * |x p| < |x j| := by
        have := hj.2; rw [inv_mul_eq_div, lt_div_iff₀ hM] at this; linarith
      have h2 : η * g < |x j| := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hMg hη.le) h1
      rw [← sq_abs (x j)]
      exact pow_le_pow_left₀ (by positivity) h2.le 2
    have h3 : (S.card : ℝ) * (η * g) ^ 2 ≤ g := by
      calc (S.card : ℝ) * (η * g) ^ 2 = ∑ j ∈ S, (η * g) ^ 2 := by simp
        _ ≤ ∑ j ∈ S, (x j) ^ 2 := Finset.sum_le_sum hS
        _ ≤ ∑ j, (x j) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)
        _ = g := hsq
    have h4 : (S.card : ℝ) * η ^ 2 * g ≤ 1 := by
      have : (S.card : ℝ) * η ^ 2 * g * g ≤ 1 * g := by nlinarith
      exact le_of_mul_le_mul_right this hgpos
    have h5 : (Module.finrank ℝ E : ℝ) ≤ g * Fintype.card ι := by
      rw [div_le_iff₀ hcard] at hi; linarith
    have h6 : 0 ≤ (S.card : ℝ) * η ^ 2 := by positivity
    calc (S.card : ℝ) * (η ^ 2 * Module.finrank ℝ E) = (S.card * η ^ 2) * Module.finrank ℝ E := by ring
      _ ≤ (S.card * η ^ 2) * (g * Fintype.card ι) := mul_le_mul_of_nonneg_left h5 h6
      _ = (S.card * η ^ 2 * g) * Fintype.card ι := by ring
      _ ≤ 1 * Fintype.card ι := mul_le_mul_of_nonneg_right h4 hcard.le
      _ = Fintype.card ι := one_mul _

lemma restrict_rank {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Submodule ℝ (ι → ℝ))
    (T : Finset ι) : ∃ E' : Submodule ℝ (ι → ℝ), (∀ x ∈ E', x ∈ E ∧ ∀ j ∈ T, x j = 0) ∧
      (Module.finrank ℝ E : ℝ) ≤ Module.finrank ℝ E' + T.card := by
  let f : E →ₗ[ℝ] (T → ℝ) := (LinearMap.pi fun j : T => LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j.1).comp E.subtype
  refine ⟨(LinearMap.ker f).map E.subtype, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    refine ⟨y.2, fun j hj => ?_⟩
    have := congrFun (LinearMap.mem_ker.1 hy) ⟨j, hj⟩
    simpa [f] using this
  · have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : Module.finrank ℝ (LinearMap.range f) ≤ T.card := by
      calc Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (T → ℝ) := Submodule.finrank_le _
        _ = T.card := by simp
    have h3 : Module.finrank ℝ ((LinearMap.ker f).map E.subtype) = Module.finrank ℝ (LinearMap.ker f) :=
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ E.injective_subtype _).symm
    rw [h3]
    have : Module.finrank ℝ E ≤ Module.finrank ℝ (LinearMap.ker f) + T.card := by omega
    exact_mod_cast this

lemma build {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (η L0 : ℝ) (hη : 0 < η)
    (hL0 : 0 < L0) : ∀ k : ℕ, (k : ℝ) * η ≤ 1 / 2 → ∀ E : Submodule ℝ (ι → ℝ),
      L0 + k * (Fintype.card ι / (η ^ 2 * L0)) ≤ Module.finrank ℝ E →
      ∃ y : Fin k → ι → ℝ, (∀ l, y l ∈ E) ∧
        (∀ α : Fin k → ℝ, ∀ j, |∑ l, α l * y l j| ≤ (1 + k * η) * ‖α‖) ∧
        (∀ α : Fin k → ℝ, ∃ j, (1 - k * η) * ‖α‖ ≤ |∑ l, α l * y l j|) := by
  have hC : 0 ≤ (Fintype.card ι : ℝ) / (η ^ 2 * L0) := by positivity
  intro k
  induction k with
  | zero =>
    intro _ E _
    refine ⟨Fin.elim0, fun l => l.elim0, fun α j => by simp, fun α => ⟨Classical.arbitrary ι, ?_⟩⟩
    have : ‖α‖ = 0 := by simp [Subsingleton.elim α 0]
    simp [this]
  | succ k ih =>
    intro hk E hE
    push_cast at hk hE
    have hk' : (k : ℝ) * η ≤ 1 / 2 := by nlinarith
    have hη1 : η < 1 := by nlinarith
    have hEpos : 0 < Module.finrank ℝ E := by
      have : (0:ℝ) < Module.finrank ℝ E := by nlinarith
      exact_mod_cast this
    obtain ⟨y0, hy0E, p, hp, hy0le, hcardT⟩ := spike E hEpos η hη
    set T := univ.filter (fun j => η < |y0 j|) with hT
    have hTC : (T.card : ℝ) ≤ Fintype.card ι / (η ^ 2 * L0) := by
      rw [le_div_iff₀ (by positivity)]
      calc (T.card : ℝ) * (η ^ 2 * L0) ≤ T.card * (η ^ 2 * Module.finrank ℝ E) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
        _ ≤ _ := hcardT
    obtain ⟨E', hE'mem, hE'rank⟩ := restrict_rank E T
    obtain ⟨y', hy'E, hup, hlow⟩ := ih hk' E' (by nlinarith)
    have hy'T : ∀ l, ∀ j ∈ T, y' l j = 0 := fun l j hj => (hE'mem _ (hy'E l)).2 j hj
    have hy0out : ∀ j ∉ T, |y0 j| ≤ η := by
      intro j hj; simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
    have hpT : p ∈ T := by simp [hT, hp]; linarith
    refine ⟨Fin.cons y0 y', ?_, ?_, ?_⟩
    · intro l; refine Fin.cases ?_ (fun l => ?_) l
      · simpa using hy0E
      · simpa using (hE'mem _ (hy'E l)).1
    · intro α j
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have ha0 : |α 0| ≤ ‖α‖ := by simpa using norm_le_pi_norm α 0
      have ha' : ‖(fun l : Fin k => α l.succ)‖ ≤ ‖α‖ := by
        apply pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2
        intro l; exact norm_le_pi_norm α l.succ
      have hn : 0 ≤ ‖α‖ := norm_nonneg _
      by_cases hj : j ∈ T
      · simp only [hy'T _ j hj, mul_zero, Finset.sum_const_zero, add_zero, abs_mul]
        have := hy0le j
        calc |α 0| * |y0 j| ≤ ‖α‖ * 1 := mul_le_mul ha0 this (abs_nonneg _) hn
          _ ≤ _ := by push_cast; nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)*η) hn]
      · have h1 := hup (fun l : Fin k => α l.succ) j
        have h2 : |α 0 * y0 j| ≤ ‖α‖ * η := by
          rw [abs_mul]; exact mul_le_mul ha0 (hy0out j hj) (abs_nonneg _) hn
        calc |α 0 * y0 j + ∑ l, α l.succ * y' l j| ≤ |α 0 * y0 j| + |∑ l, α l.succ * y' l j| :=
              abs_add_le _ _
          _ ≤ ‖α‖ * η + (1 + k * η) * ‖α‖ := by
              gcongr
              exact le_trans h1 (mul_le_mul_of_nonneg_left ha' (by nlinarith))
          _ = _ := by push_cast; ring
    · intro α
      have ha0 : |α 0| ≤ ‖α‖ := by simpa using norm_le_pi_norm α 0
      have ha' : ‖(fun l : Fin k => α l.succ)‖ ≤ ‖α‖ := by
        apply pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2
        intro l; exact norm_le_pi_norm α l.succ
      have hn : 0 ≤ ‖α‖ := norm_nonneg _
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      by_cases hc : ‖(fun l : Fin k => α l.succ)‖ ≤ |α 0|
      · refine ⟨p, ?_⟩
        simp only [hy'T _ p hpT, mul_zero, Finset.sum_const_zero, add_zero, hp, mul_one]
        have : ‖α‖ ≤ |α 0| := by
          apply pi_norm_le_iff_of_nonneg (abs_nonneg _) |>.2
          intro l; refine Fin.cases ?_ (fun l => ?_) l
          · simp
          · exact le_trans (by simpa using norm_le_pi_norm (fun l : Fin k => α l.succ) l) hc
        push_cast; nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)*η) hn]
      · rw [not_le] at hc
        have hnorm : ‖α‖ ≤ ‖(fun l : Fin k => α l.succ)‖ := by
          apply pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.2
          intro l; refine Fin.cases ?_ (fun l => ?_) l
          · simpa using hc.le
          · exact norm_le_pi_norm (fun l : Fin k => α l.succ) l
        obtain ⟨j, hj⟩ := hlow (fun l : Fin k => α l.succ)
        have hpos : 0 < ‖(fun l : Fin k => α l.succ)‖ := lt_of_le_of_lt (abs_nonneg _) hc
        have hjT : j ∉ T := by
          intro hjT
          simp only [hy'T _ j hjT, mul_zero, Finset.sum_const_zero, abs_zero] at hj
          nlinarith
        refine ⟨j, ?_⟩
        have h2 : |α 0 * y0 j| ≤ ‖α‖ * η := by
          rw [abs_mul]; exact mul_le_mul ha0 (hy0out j hjT) (abs_nonneg _) hn
        have h3 : |∑ l, α l.succ * y' l j| ≤ |α 0 * y0 j + ∑ l, α l.succ * y' l j| + |α 0 * y0 j| := by
          have := abs_add_le (α 0 * y0 j + ∑ l, α l.succ * y' l j) (-(α 0 * y0 j))
          rw [abs_neg] at this
          have e : α 0 * y0 j + ∑ l, α l.succ * y' l j + -(α 0 * y0 j) = ∑ l, α l.succ * y' l j := by ring
          rw [e] at this; exact this
        have h4 := mul_le_mul_of_nonneg_left hnorm (by nlinarith : (0:ℝ) ≤ 1 - k * η)
        push_cast; nlinarith

abbrev XS (n : ℕ) := WithLp 1 (Fin n → ℝ)

def ev (n : ℕ) (j : Fin n) : XS n := WithLp.toLp 1 (Pi.single j 1)

lemma norm_ev (n : ℕ) (j : Fin n) : ‖ev n j‖ = 1 := by
  rw [PiLp.norm_eq_of_L1]
  simp [ev, Pi.single_apply, apply_ite]

lemma xs_decomp (n : ℕ) (x : XS n) : x = ∑ j, x j • ev n j := by
  ext i
  simp [ev, Pi.single_apply, apply_ite]

def Phi (n : ℕ) : (XS n →L[ℝ] (Fin n → ℝ)) →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun T := fun ij => T (ev n ij.2) ij.1
  map_add' S T := by ext; simp
  map_smul' r T := by ext; simp

lemma Phi_le (n : ℕ) (T : XS n →L[ℝ] (Fin n → ℝ)) (ij : Fin n × Fin n) : |Phi n T ij| ≤ ‖T‖ := by
  have h1 : ‖T (ev n ij.2) ij.1‖ ≤ ‖T (ev n ij.2)‖ := norm_le_pi_norm _ _
  have h2 := T.le_opNorm (ev n ij.2)
  rw [norm_ev, mul_one] at h2
  simpa [Phi] using h1.trans h2

lemma norm_le_of_Phi (n : ℕ) (T : XS n →L[ℝ] (Fin n → ℝ)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ ij, |Phi n T ij| ≤ B) : ‖T‖ ≤ B := by
  apply T.opNorm_le_bound hB
  intro x
  rw [PiLp.norm_eq_of_L1, Finset.mul_sum]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  conv_lhs => rw [xs_decomp n x]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (by simpa [Phi] using h (i, j)) (abs_nonneg _)

lemma Phi_inj (n : ℕ) : Function.Injective (Phi n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro T hT
  have := norm_le_of_Phi n T 0 le_rfl (fun ij => by simp [hT])
  exact norm_le_zero_iff.1 this
end OMA.Aux346880

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346880.main) := by
  rintro ⟨k, d, hk, -, ⟨c, hc, N0, hgrow⟩, h⟩
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  set n := max N0 (⌈8 * (k:ℝ) ^ 2 / c⌉₊) + 1 with hn
  have hnN0 : N0 ≤ n := by omega
  have hnbig : 8 * (k:ℝ) ^ 2 / c ≤ n := by
    have h1 := Nat.le_ceil (8 * (k:ℝ) ^ 2 / c)
    have h2 : (⌈8 * (k:ℝ) ^ 2 / c⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈8 * (k:ℝ) ^ 2 / c⌉₊ ≤ n)
    linarith
  haveI : NeZero n := ⟨by omega⟩
  have hX : Module.finrank ℝ (OMA.Aux346880.XS n) = n := by
    rw [(WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).finrank_eq]; simp
  have hY : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  obtain ⟨Z, hZ, hno⟩ := h n (OMA.Aux346880.XS n) (Fin n → ℝ) hX hY
  apply hno
  let E := Z.map (OMA.Aux346880.Phi n)
  have hE : Module.finrank ℝ E = d n :=
    ((Submodule.equivMapOfInjective _ (OMA.Aux346880.Phi_inj n) Z).finrank_eq).symm.trans hZ
  have hdn := hgrow n hnN0
  have hkpos : (0:ℝ) < k := by linarith
  set η : ℝ := 1 / (4 * k) with hη
  have hηpos : 0 < η := by positivity
  have hkη : (k:ℝ) * η = 1 / 4 := by rw [hη]; field_simp
  set L0 : ℝ := c * (n:ℝ) ^ 2 / 2 with hL0
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL0pos : 0 < L0 := by positivity
  have hcardι : (Fintype.card (Fin n × Fin n) : ℝ) = (n:ℝ) ^ 2 := by simp [sq]
  have key : (Fintype.card (Fin n × Fin n) : ℝ) / (η ^ 2 * L0) = 32 * (k:ℝ) ^ 2 / c := by
    rw [hcardι, hη, hL0]; field_simp; ring
  have hcn : 8 * (k:ℝ) ^ 2 ≤ c * n := by
    rw [div_le_iff₀ hc] at hnbig; linarith
  have hbound : L0 + k * ((Fintype.card (Fin n × Fin n) : ℝ) / (η ^ 2 * L0)) ≤ Module.finrank ℝ E := by
    rw [key, hE]
    have h64 : 64 * (k:ℝ) ^ 3 ≤ (c * n) ^ 2 := by nlinarith
    have : (k:ℝ) * (32 * k ^ 2 / c) ≤ c * (n:ℝ) ^ 2 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hc]; nlinarith
    rw [hL0]; linarith
  obtain ⟨y, hyE, hup, hlow⟩ := OMA.Aux346880.build η L0 hηpos hL0pos k (by rw [hkη]; norm_num) E hbound
  choose z hzZ hzy using fun l => Submodule.mem_map.1 (hyE l)
  let T : (Fin k → ℝ) →ₗ[ℝ] Z :=
    { toFun := fun α => ∑ l, α l • (⟨z l, hzZ l⟩ : Z)
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨T, 3 / 4, by norm_num, fun α => ?_⟩
  have hPhi : ∀ ij, OMA.Aux346880.Phi n ((T α : Z) : OMA.Aux346880.XS n →L[ℝ] (Fin n → ℝ)) ij
      = ∑ l, α l * y l ij := by
    intro ij; simp [T, map_sum, hzy]
  have hnorm : ‖T α‖ = ‖((T α : Z) : OMA.Aux346880.XS n →L[ℝ] (Fin n → ℝ))‖ := rfl
  have hα := norm_nonneg α
  constructor
  · obtain ⟨j, hj⟩ := hlow α
    rw [hnorm]
    have := OMA.Aux346880.Phi_le n ((T α : Z) : OMA.Aux346880.XS n →L[ℝ] (Fin n → ℝ)) j
    rw [hPhi, hkη] at *
    linarith
  · rw [hnorm]
    have := OMA.Aux346880.norm_le_of_Phi n ((T α : Z) : OMA.Aux346880.XS n →L[ℝ] (Fin n → ℝ))
      ((5 / 4) * ‖α‖) (by positivity) (fun ij => by
        rw [hPhi]; have := hup α ij; rw [hkη] at this; linarith)
    linarith
