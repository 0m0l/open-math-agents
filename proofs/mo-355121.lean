import OMAStatements.S_mo_355121
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Cardinality

noncomputable section

namespace MO355121

open Set Filter Topology Metric unitInterval Real

section WindingAndR3

private lemma circle_exp_eq_iff (a b : ℝ) :
    Circle.exp a = Circle.exp b ↔ ∃ n : ℤ, a - b = n * (2 * π) := by
  rw [Circle.ext_iff, Circle.coe_exp, Circle.coe_exp, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((a - b : ℝ) : ℂ) * Complex.I = ((n : ℂ) * (2 * π)) * Complex.I := by
      push_cast; linear_combination hn
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h1
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((a - b : ℝ) : ℂ) = (n : ℂ) * (2 * π) := by exact_mod_cast hn
    have h2 : ((a : ℂ) - b) * Complex.I = ((n : ℂ) * (2 * π)) * Complex.I := by
      rw [show (a : ℂ) - b = ((a - b : ℝ) : ℂ) by push_cast; ring, h1]
    linear_combination h2

private lemma eq_of_continuous_div_two_pi_int {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] {f : Z → ℝ} (hf : Continuous f)
    (hint : ∀ z, ∃ n : ℤ, f z = n * (2 * π)) (z₀ z₁ : Z) : f z₀ = f z₁ := by
  classical
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  choose g hg using hint
  have hgc : Continuous (fun z => (g z : ℝ)) := by
    have : (fun z => (g z : ℝ)) = fun z => f z / (2 * π) := by
      ext z; rw [hg z, mul_div_cancel_right₀ _ hpi]
    rw [this]; exact hf.div_const _
  have hconst : g z₀ = g z₁ := by
    have hci : IsInducing ((↑) : ℤ → ℝ) := Int.isClosedEmbedding_coe_real.isInducing
    have hg' : Continuous g := hci.continuous_iff.mpr hgc
    exact IsPreconnected.constant (isPreconnected_univ) (hg'.continuousOn) trivial trivial
  rw [hg z₀, hg z₁, hconst]

private lemma loop_homotopy_lift_diff (H : C(I × I, Circle))
    (hloop : ∀ t : I, H (t, 0) = H (t, 1))
    (γ₀ γ₁ : C(I, ℝ))
    (hγ₀ : ∀ s : I, Circle.exp (γ₀ s) = H (0, s))
    (hγ₁ : ∀ s : I, Circle.exp (γ₁ s) = H (1, s)) :
    γ₀ 1 - γ₀ 0 = γ₁ 1 - γ₁ 0 := by
  let Γ := Circle.isCoveringMap_exp.liftHomotopy H γ₀ (fun s => (hγ₀ s).symm)
  have hΓ : ∀ p, Circle.exp (Γ p) = H p := fun p =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H γ₀ (fun s => (hγ₀ s).symm)) p
  have hΓ0 : ∀ s, Γ (0, s) = γ₀ s :=
    Circle.isCoveringMap_exp.liftHomotopy_zero H γ₀ (fun s => (hγ₀ s).symm)
  have hstep1 : Γ (0, 1) - Γ (0, 0) = Γ (1, 1) - Γ (1, 0) :=
    eq_of_continuous_div_two_pi_int (f := fun t => Γ (t, 1) - Γ (t, 0)) (by fun_prop)
      (fun t => (circle_exp_eq_iff _ _).mp (by rw [hΓ, hΓ, hloop])) 0 1
  have hstep2 : Γ (1, 0) - γ₁ 0 = Γ (1, 1) - γ₁ 1 :=
    eq_of_continuous_div_two_pi_int (f := fun s => Γ (1, s) - γ₁ s) (by fun_prop)
      (fun s => (circle_exp_eq_iff _ _).mp (by rw [hΓ, hγ₁])) 0 1
  rw [← hΓ0 1, ← hΓ0 0, hstep1]
  linarith

private lemma not_loop_homotopic_const_of_lift (γ : C(I, ℝ)) (hneq : γ 1 ≠ γ 0) (c : Circle)
    (H : C(I × I, Circle)) (hloop : ∀ t : I, H (t, 0) = H (t, 1))
    (h0 : ∀ s : I, H (0, s) = Circle.exp (γ s))
    (h1 : ∀ s : I, H (1, s) = c) : False := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, Circle.exp r = c := by
    refine ⟨Complex.arg (c : ℂ), Subtype.ext ?_⟩
    rw [Circle.coe_exp]
    have hc : ‖(c : ℂ)‖ = 1 := Circle.norm_coe c
    simpa [hc] using Complex.norm_mul_exp_arg_mul_I (c : ℂ)
  have hdiff := loop_homotopy_lift_diff H hloop γ (ContinuousMap.const I r)
    (fun s => (h0 s).symm) (fun s => by simp [hr, h1 s])
  simp at hdiff
  exact hneq (sub_eq_zero.mp hdiff)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma exists_unit_not_mem_spans (m : ℕ) (a b : Fin m → E3) :
    ∃ v : E3, ‖v‖ = 1 ∧ ∀ j : Fin m, -v ∉ Submodule.span ℝ ({a j, b j} : Set E3) := by
  have hfin : ∀ j : Fin m,
      Set.Finite {t : ℝ | (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, t, t ^ 2] ∈
        Submodule.span ℝ ({a j, b j} : Set E3)} := by
    intro j
    let T : Set ℝ := {t : ℝ | (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, t, t ^ 2] ∈
      Submodule.span ℝ ({a j, b j} : Set E3)}
    change T.Finite
    by_contra hinf'
    have hinf : T.Infinite := hinf'
    obtain ⟨t₁, ht₁⟩ := hinf.nonempty
    have h2 := hinf.sdiff (Set.finite_singleton t₁)
    obtain ⟨t₂, ht₂, h21⟩ := h2.nonempty
    have h3 := h2.sdiff (Set.finite_singleton t₂)
    obtain ⟨t₃, ⟨ht₃, h31⟩, h32⟩ := h3.nonempty
    have h12 : t₁ ≠ t₂ := Ne.symm h21
    have h13 : t₁ ≠ t₃ := Ne.symm h31
    have h23 : t₂ ≠ t₃ := Ne.symm h32
    let w : Fin 3 → E3 := fun i =>
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (match i with
        | 0 => ![1, t₁, t₁ ^ 2]
        | 1 => ![1, t₂, t₂ ^ 2]
        | 2 => ![1, t₃, t₃ ^ 2])
    have hli : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 + c 1 + c 2 = 0 := by
        simpa [w, Fin.sum_univ_three] using congr_arg (fun x : E3 => x 0) hc
      have h1 : c 0 * t₁ + c 1 * t₂ + c 2 * t₃ = 0 := by
        simpa [w, Fin.sum_univ_three] using congr_arg (fun x : E3 => x 1) hc
      have h2 : c 0 * t₁ ^ 2 + c 1 * t₂ ^ 2 + c 2 * t₃ ^ 2 = 0 := by
        simpa [w, Fin.sum_univ_three] using congr_arg (fun x : E3 => x 2) hc
      have hc2 : c 2 * ((t₃ - t₁) * (t₃ - t₂)) = 0 := by
        linear_combination h2 - (t₁ + t₂) * h1 + t₁ * t₂ * h0
      have hc2' : c 2 = 0 := (mul_eq_zero.mp hc2).resolve_right
        (mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm))
      have hc1 : c 1 * (t₂ - t₁) = 0 := by
        linear_combination h1 - t₁ * h0 - (t₃ - t₁) * hc2'
      have hc1' : c 1 = 0 := (mul_eq_zero.mp hc1).resolve_right (sub_ne_zero.mpr h12.symm)
      have hc0' : c 0 = 0 := by linarith
      intro i; fin_cases i <;> assumption
    let S := Submodule.span ℝ ({a j, b j} : Set E3)
    have hle : Submodule.span ℝ (Set.range w) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
    have h3' : (3 : ℕ) ≤ Module.finrank ℝ S := by
      have := Submodule.finrank_mono hle
      rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
    have h2' : Module.finrank ℝ S ≤ 2 := by
      classical
      have : S = Submodule.span ℝ (({a j, b j} : Finset E3) : Set E3) := by simp [S]
      rw [this]
      exact (finrank_span_le_card _).trans (by simpa using Finset.card_insert_le (a j) {b j})
    omega
  have hunion : (⋃ j : Fin m,
      {t : ℝ | (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, t, t ^ 2] ∈
        Submodule.span ℝ ({a j, b j} : Set E3)}).Finite := Set.finite_iUnion hfin
  obtain ⟨t, ht⟩ := hunion.exists_notMem
  let u : E3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, t, t ^ 2]
  have hu : u ≠ 0 := fun h => by
    have : (1 : ℝ) = 0 := by simpa [u] using congr_arg (fun x : E3 => x 0) h
    norm_num at this
  refine ⟨-(‖u‖⁻¹ • u), by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)], ?_⟩
  intro j hj
  rw [neg_neg] at hj
  apply ht
  refine Set.mem_iUnion.mpr ⟨j, ?_⟩
  have hmem := Submodule.smul_mem (Submodule.span ℝ ({a j, b j} : Set E3)) ‖u‖ hj
  rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul] at hmem

private def LoopHomIn {Z : Type*} [TopologicalSpace Z] (S : Set Z) (f g : C(I, Z)) : Prop :=
  ∃ H : C(I × I, Z), (∀ t : I, H (t, 0) = H (t, 1)) ∧ (∀ p, H p ∈ S) ∧
    (∀ s : I, H (0, s) = f s) ∧ (∀ s : I, H (1, s) = g s)

private lemma LoopHomIn.trans {Z : Type*} [TopologicalSpace Z] {S : Set Z} {f g h : C(I, Z)}
    (h1 : LoopHomIn S f g) (h2 : LoopHomIn S g h) : LoopHomIn S f h := by
  rcases h1 with ⟨H₁, hl₁, hs₁, h0₁, h1₁⟩
  rcases h2 with ⟨H₂, hl₂, hs₂, h0₂, h1₂⟩
  let s1 : I → I := fun t => ⟨min 1 (2 * (t : ℝ)),
    ⟨le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩⟩
  let s2 : I → I := fun t => ⟨max 0 (2 * (t : ℝ) - 1),
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩⟩
  have hs1c : Continuous s1 := by fun_prop
  have hs2c : Continuous s2 := by fun_prop
  let glue : I × I → Z := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then H₁ (s1 p.1, p.2) else H₂ (s2 p.1, p.2)
  have hcont : Continuous glue := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const ?_
    intro p hp
    have ha : s1 p.1 = 1 := Subtype.ext (by simp [s1, hp])
    have hb : s2 p.1 = 0 := Subtype.ext (by simp [s2, hp])
    rw [ha, hb, h1₁, h0₂]
  refine ⟨⟨glue, hcont⟩, ?_, ?_, ?_, ?_⟩
  · intro t; simp only [ContinuousMap.coe_mk, glue]; split_ifs <;> [exact hl₁ _; exact hl₂ _]
  · intro p; simp only [ContinuousMap.coe_mk, glue]; split_ifs <;> [exact hs₁ _; exact hs₂ _]
  · intro s
    change glue (0, s) = f s
    have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by change (0 : ℝ) ≤ 1 / 2; norm_num
    have ha : s1 0 = 0 := Subtype.ext (by simp [s1])
    simp only [glue, hle, ↓reduceIte, ha, h0₁]
  · intro s
    change glue (1, s) = h s
    have hle : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by change ¬ ((1 : ℝ) ≤ 1 / 2); norm_num
    have hb : s2 1 = 1 := Subtype.ext (by simp [s2]; norm_num)
    simp only [glue, hle, ↓reduceIte, hb, h1₂]

private lemma r3_ball_punctured_nullhom (r : ℝ) (hr : 0 < r) (γ : C(I, E3))
    (hγl : γ 0 = γ 1) (hγs : ∀ s : I, γ s ∈ ball (0 : E3) r \ {0}) :
    ∃ c : E3, LoopHomIn (ball (0 : E3) r \ {0}) γ (ContinuousMap.const I c) := by
  have hne : ∀ s : I, γ s ≠ 0 := fun s => (hγs s).2
  have hlt : ∀ s : I, ‖γ s‖ < r := fun s => by simpa using (hγs s).1
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  let u : C(I, E3) := ⟨fun s => ‖γ s‖⁻¹ • γ s,
    ((continuous_norm.comp γ.continuous).inv₀ (fun s => norm_ne_zero_iff.mpr (hne s))).smul
      γ.continuous⟩
  have hu_norm : ∀ s, ‖u s‖ = 1 := fun s => by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne s))]
  have hu_loop : u 0 = u 1 := by simp [u, hγl]
  have hstep1 : LoopHomIn (ball (0 : E3) r \ {0}) γ ⟨fun s => ρ • u s, by fun_prop⟩ := by
    let H : C(I × I, E3) := ⟨fun p =>
      (((1 - (p.1 : ℝ)) * ‖γ p.2‖ + (p.1 : ℝ) * ρ)) • u p.2,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_norm.comp (γ.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
        (u.continuous.comp continuous_snd)⟩
    refine ⟨H, ?_, ?_, ?_, ?_⟩
    · intro t; simp [H, hγl, hu_loop]
    · intro p
      have hc_pos : 0 < (1 - (p.1 : ℝ)) * ‖γ p.2‖ + (p.1 : ℝ) * ρ := by
        have h1 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have h2 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
        have hn : 0 < ‖γ p.2‖ := norm_pos_iff.mpr (hne p.2)
        rcases eq_or_lt_of_le h1 with h0 | hpos
        · nlinarith
        · nlinarith
      have hc_lt : (1 - (p.1 : ℝ)) * ‖γ p.2‖ + (p.1 : ℝ) * ρ < r := by
        have h1 : 0 ≤ (p.1 : ℝ) := p.1.2.1
        have h2 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
        rcases eq_or_lt_of_le h2 with h20 | h2p
        · have hp1 : (p.1 : ℝ) = 1 := by linarith
          rw [hp1]; linarith
        · nlinarith [hlt p.2]
      refine ⟨?_, ?_⟩
      · simp [H, norm_smul, hu_norm, abs_of_pos hc_pos, hc_lt]
      · simp [H, ne_of_gt hc_pos, show u p.2 ≠ 0 by intro h; simpa [h] using hu_norm p.2]
    · intro s
      simp [H, u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne s))]
    · intro s; simp [H]
  have huc := CompactSpace.uniformContinuous_of_continuous u.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc 1 zero_lt_one
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  let m : ℕ := M + 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos M)
  have hm_inv : 1 / (m : ℝ) < δ := by simpa [m] using hM
  have hm_div : ((M + 1 : ℕ) : ℝ) / m = 1 := div_self (ne_of_gt hm_pos)
  let pt : ℕ → E3 := fun k =>
    u ⟨min 1 ((k : ℝ) / m), ⟨by positivity, min_le_left _ _⟩⟩
  let plFun : ℝ → E3 := fun x =>
    let y := max 0 (min (m : ℝ) (x * m))
    let k := Nat.floor y
    let f := y - k
    (1 - f) • pt k + f • pt (k + 1)
  have hpl_seg : ∀ k < m, ∀ x ∈ Icc ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m),
      plFun x = (1 - (x * m - k)) • pt k + (x * m - k) • pt (k + 1) := by
    intro k hk x hx
    have hxm0 : (k : ℝ) ≤ x * m := (div_le_iff₀ hm_pos).mp hx.1
    have hxm1 : x * m ≤ (k + 1 : ℕ) := (le_div_iff₀ hm_pos).mp hx.2
    have hxm_le : x * m ≤ m := hxm1.trans (by exact_mod_cast hk)
    have hxm_ge : 0 ≤ x * m := (Nat.cast_nonneg k).trans hxm0
    have hy : max 0 (min (m : ℝ) (x * m)) = x * m := by
      rw [min_eq_right hxm_le, max_eq_right hxm_ge]
    rcases eq_or_lt_of_le hxm1 with heq | hlt'
    · dsimp only [plFun]
      rw [hy, heq, Nat.floor_natCast]
      push_cast; simp
    · have hfl : Nat.floor (x * m) = k := Nat.floor_eq_iff hxm_ge |>.mpr ⟨hxm0, by push_cast at hlt'; exact hlt'⟩
      simp only [plFun, hy, hfl]
  have hpl_cont : ContinuousOn plFun (Icc 0 1) := by
    have hcov : Icc (0 : ℝ) 1 = ⋃ k ∈ Finset.range m, Icc ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m) := by
      ext x; simp only [mem_Icc, mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨hx0, hx1⟩
        rcases eq_or_lt_of_le hx1 with rfl | hlt'
        · refine ⟨M, Nat.lt_succ_self M, ?_, hm_div.ge⟩
          rw [div_le_one hm_pos]; exact_mod_cast Nat.le_succ M
        · have hk : Nat.floor (x * m) < m := by
            rw [Nat.floor_lt (by positivity)]; nlinarith
          refine ⟨Nat.floor (x * m), hk, ?_, ?_⟩
          · rw [div_le_iff₀ hm_pos]; exact Nat.floor_le (by positivity)
          · rw [le_div_iff₀ hm_pos]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
      · rintro ⟨k, hk, h1, h2⟩
        exact ⟨le_trans (by positivity) h1, h2.trans ((div_le_one hm_pos).mpr (by exact_mod_cast hk))⟩
    have hall : ∀ S : Finset ℕ, (∀ j ∈ S, j < m) →
        ContinuousOn plFun (⋃ j ∈ S, Icc ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m)) := by
      classical
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert j S _ ih =>
        intro hS
        rw [Finset.set_biUnion_insert]
        exact (ContinuousOn.congr (by fun_prop)
          (fun z hz => hpl_seg j (hS j (Finset.mem_insert_self j S)) z hz)).union_of_isClosed
          (ih (fun i hi => hS i (Finset.mem_insert_of_mem hi)))
          isClosed_Icc (S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc)
    rw [hcov]
    exact hall (Finset.range m) (fun j hj => Finset.mem_range.mp hj)
  let pl : C(I, E3) := ⟨fun s => plFun s.1, hpl_cont.comp_continuous continuous_subtype_val (fun s => s.2)⟩
  have hpl_mem : ∀ s : I, ∃ k : Fin m, ∃ f ∈ Icc (0 : ℝ) 1,
      (s : ℝ) ∈ Icc ((k : ℝ) / m) (((k.1 + 1 : ℕ) : ℝ) / m) ∧
      pl s = (1 - f) • pt k.1 + f • pt (k.1 + 1) := by
    intro s
    rcases eq_or_lt_of_le s.2.2 with hs1 | hlt'
    · have hmemM : (s : ℝ) ∈ Icc ((M : ℝ) / m) (((M + 1 : ℕ) : ℝ) / m) :=
        ⟨by rw [hs1, div_le_one hm_pos]; exact_mod_cast Nat.le_succ M, by rw [hs1, hm_div]⟩
      refine ⟨⟨M, Nat.lt_succ_self M⟩, 1, ⟨zero_le_one, le_rfl⟩, hmemM, ?_⟩
      change plFun s.1 = _
      rw [hpl_seg M (Nat.lt_succ_self M) s.1 hmemM, hs1]
      have h1 : (m : ℝ) - M = 1 := by simp [m]
      simp [h1]
    · have hk : Nat.floor ((s : ℝ) * m) < m := by
        rw [Nat.floor_lt (mul_nonneg s.2.1 hm_pos.le)]; nlinarith
      let k := Nat.floor ((s : ℝ) * m)
      have hxs : (s : ℝ) ∈ Icc ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m) :=
        ⟨(div_le_iff₀ hm_pos).mpr (Nat.floor_le (mul_nonneg s.2.1 hm_pos.le)),
         (le_div_iff₀ hm_pos).mpr (by push_cast; exact le_of_lt (Nat.lt_floor_add_one _))⟩
      refine ⟨⟨k, hk⟩, (s : ℝ) * m - k,
        ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg s.2.1 hm_pos.le)),
         by linarith [Nat.lt_floor_add_one ((s : ℝ) * m)]⟩, hxs, hpl_seg k hk s.1 hxs⟩
  have hpl_dist : ∀ s : I, ‖pl s - u s‖ < 1 := by
    intro s
    obtain ⟨k, f, ⟨hf0, hf1⟩, ⟨hs1, hs2⟩, hps⟩ := hpl_mem s
    have hd0 : ‖pt k.1 - u s‖ < 1 := by
      apply hdist
      change |min 1 ((k.1 : ℝ) / m) - (s : ℝ)| < δ
      rw [min_eq_right ((div_le_one hm_pos).mpr (by exact_mod_cast k.2.le))]
      have hlen : ((k.1 + 1 : ℕ) : ℝ) / m - (k.1 : ℝ) / m = 1 / m := by push_cast; ring
      rw [abs_lt]; constructor <;> linarith
    have hd1 : ‖pt (k.1 + 1) - u s‖ < 1 := by
      apply hdist
      change |min 1 (((k.1 + 1 : ℕ) : ℝ) / m) - (s : ℝ)| < δ
      rw [min_eq_right ((div_le_one hm_pos).mpr (by exact_mod_cast k.2))]
      have hlen : ((k.1 + 1 : ℕ) : ℝ) / m - (k.1 : ℝ) / m = 1 / m := by push_cast; ring
      rw [abs_lt]; constructor <;> linarith
    have heq : pl s - u s = (1 - f) • (pt k.1 - u s) + f • (pt (k.1 + 1) - u s) := by
      rw [hps]; module
    rw [heq]
    calc ‖(1 - f) • (pt k.1 - u s) + f • (pt (k.1 + 1) - u s)‖
        ≤ (1 - f) * ‖pt k.1 - u s‖ + f * ‖pt (k.1 + 1) - u s‖ := by
          refine (norm_add_le _ _).trans ?_
          simp [norm_smul, abs_of_nonneg hf0, abs_of_nonneg (sub_nonneg.mpr hf1)]
      _ < (1 - f) * 1 + f * 1 := by
          rcases eq_or_lt_of_le hf0 with h0f | hfp
          · rw [← h0f]; linarith
          · nlinarith
      _ = 1 := by ring
  have hpl_le1 : ∀ s : I, ‖pl s‖ ≤ 1 := by
    intro s
    obtain ⟨k, f, ⟨hf0, hf1⟩, _, hps⟩ := hpl_mem s
    rw [hps]
    calc ‖(1 - f) • pt k.1 + f • pt (k.1 + 1)‖
        ≤ (1 - f) * ‖pt k.1‖ + f * ‖pt (k.1 + 1)‖ := by
          refine (norm_add_le _ _).trans ?_
          simp [norm_smul, abs_of_nonneg hf0, abs_of_nonneg (sub_nonneg.mpr hf1)]
      _ = 1 := by simp [pt, hu_norm]
  have hpl_loop : pl 0 = pl 1 := by
    have h0 := hpl_seg 0 (Nat.succ_pos M) 0 ⟨by simp, by positivity⟩
    have h1 := hpl_seg M (Nat.lt_succ_self M) 1
      ⟨(div_le_one hm_pos).mpr (by exact_mod_cast Nat.le_succ M), hm_div.ge⟩
    change plFun 0 = plFun 1
    rw [h0, h1]
    have hM1 : (1 : ℝ) * m - M = 1 := by simp [m]
    simp only [zero_mul, Nat.cast_zero, sub_zero, sub_self, one_smul, zero_smul, add_zero,
      hM1, zero_add, pt]
    have he0 : (⟨min 1 ((0 : ℝ) / m), ⟨by positivity, min_le_left _ _⟩⟩ : I) = 0 := by ext; simp
    have he1 : (⟨min 1 (((M + 1 : ℕ) : ℝ) / m), ⟨by positivity, min_le_left _ _⟩⟩ : I) = 1 := by
      ext; change min 1 (((M + 1 : ℕ) : ℝ) / m) = 1; rw [hm_div, min_self]
    rw [he0, he1, hu_loop]
  have hpl_ne : ∀ s : I, pl s ≠ 0 := by
    intro s hs
    have := hpl_dist s
    rw [hs, zero_sub, norm_neg, hu_norm] at this
    exact lt_irrefl 1 this
  have hstep2 : LoopHomIn (ball (0 : E3) r \ {0})
      ⟨fun s => ρ • u s, by fun_prop⟩ ⟨fun s => ρ • pl s, by fun_prop⟩ := by
    refine ⟨⟨fun p => ρ • ((1 - (p.1 : ℝ)) • u p.2 + (p.1 : ℝ) • pl p.2), by fun_prop⟩,
      ?_, ?_, ?_, ?_⟩
    · intro t; simp [hu_loop, hpl_loop]
    · intro p
      have h1 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have h2 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
      have hle : ‖(1 - (p.1 : ℝ)) • u p.2 + (p.1 : ℝ) • pl p.2‖ ≤ 1 := by
        calc ‖(1 - (p.1 : ℝ)) • u p.2 + (p.1 : ℝ) • pl p.2‖
            ≤ (1 - (p.1 : ℝ)) * ‖u p.2‖ + (p.1 : ℝ) * ‖pl p.2‖ :=
              (norm_add_le _ _).trans (by simp [norm_smul, abs_of_nonneg h1, abs_of_nonneg h2])
          _ ≤ (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 := by nlinarith [hu_norm p.2, hpl_le1 p.2]
          _ = 1 := by ring
      have hnz : (1 - (p.1 : ℝ)) • u p.2 + (p.1 : ℝ) • pl p.2 ≠ 0 := by
        intro hz
        have heq : u p.2 = -((p.1 : ℝ) • (pl p.2 - u p.2)) := by
          have : u p.2 + (p.1 : ℝ) • (pl p.2 - u p.2) = 0 := by
            convert hz using 1; module
          exact eq_neg_of_add_eq_zero_left this
        have hn := congr_arg norm heq
        rw [hu_norm, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1] at hn
        nlinarith [hpl_dist p.2, p.1.2.2, norm_nonneg (pl p.2 - u p.2)]
      refine ⟨?_, smul_ne_zero (ne_of_gt hρ) hnz⟩
      simp only [ContinuousMap.coe_mk, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ]
      nlinarith
    · intro s; simp
    · intro s; simp
  obtain ⟨v, hv_norm, hv_span⟩ :=
    exists_unit_not_mem_spans m (fun k => pt k.1) (fun k => pt (k.1 + 1))
  have hstep3 : LoopHomIn (ball (0 : E3) r \ {0})
      ⟨fun s => ρ • pl s, by fun_prop⟩ (ContinuousMap.const I (ρ • v)) := by
    refine ⟨⟨fun p => ρ • ((1 - (p.1 : ℝ)) • pl p.2 + (p.1 : ℝ) • v), by fun_prop⟩,
      ?_, ?_, ?_, ?_⟩
    · intro t; simp [hpl_loop]
    · intro p
      have h1 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have h2 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.2.2
      have hle : ‖(1 - (p.1 : ℝ)) • pl p.2 + (p.1 : ℝ) • v‖ ≤ 1 := by
        calc ‖(1 - (p.1 : ℝ)) • pl p.2 + (p.1 : ℝ) • v‖
            ≤ (1 - (p.1 : ℝ)) * ‖pl p.2‖ + (p.1 : ℝ) * ‖v‖ :=
              (norm_add_le _ _).trans (by simp [norm_smul, abs_of_nonneg h1, abs_of_nonneg h2])
          _ ≤ 1 := by nlinarith [hpl_le1 p.2, hv_norm]
      have hnz : (1 - (p.1 : ℝ)) • pl p.2 + (p.1 : ℝ) • v ≠ 0 := by
        intro hz
        rcases eq_or_lt_of_le h1 with ht0 | htp
        · simp [← ht0, hpl_ne p.2] at hz
        · obtain ⟨k, f, _, _, hps⟩ := hpl_mem p.2
          have hmem : pl p.2 ∈ Submodule.span ℝ ({pt k.1, pt (k.1 + 1)} : Set E3) := by
            rw [hps]
            exact Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          have hmv : -v = ((p.1 : ℝ)⁻¹ * (1 - (p.1 : ℝ))) • pl p.2 := by
            have : (p.1 : ℝ) • (-v) = (1 - (p.1 : ℝ)) • pl p.2 := by
              rw [smul_neg, neg_eq_iff_eq_neg]; exact eq_neg_of_add_eq_zero_right hz
            simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt htp)] using
              congr_arg ((p.1 : ℝ)⁻¹ • ·) this
          exact hv_span k (hmv ▸ Submodule.smul_mem _ _ hmem)
      refine ⟨?_, smul_ne_zero (ne_of_gt hρ) hnz⟩
      simp only [ContinuousMap.coe_mk, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos hρ]
      nlinarith
    · intro s; simp
    · intro s; simp
  exact ⟨ρ • v, (hstep1.trans hstep2).trans hstep3⟩

private def PuncturedLocSC {Z : Type*} [TopologicalSpace Z] (z : Z) : Prop :=
  ∀ U : Set Z, IsOpen U → z ∈ U → ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
    ∀ γ : C(I, Z), γ 0 = γ 1 → (∀ s, γ s ∈ V \ {z}) →
      ∃ c : Z, LoopHomIn (U \ {z}) γ (ContinuousMap.const I c)

private lemma PuncturedLocSC.map {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (h : Z ≃ₜ W) {z : Z} (hz : PuncturedLocSC z) : PuncturedLocSC (h z) := by
  intro U hU hmem
  obtain ⟨V, hV, hzV, hVU, hloop⟩ := hz (h ⁻¹' U) (hU.preimage h.continuous) hmem
  refine ⟨h.symm ⁻¹' V, hV.preimage h.symm.continuous, by simpa using hzV,
    fun w hw => by simpa using hVU hw, ?_⟩
  intro γ hγl hγs
  let γ' : C(I, Z) := ⟨fun s => h.symm (γ s), h.symm.continuous.comp γ.continuous⟩
  obtain ⟨c, H, Hloop, Hs, H0, H1⟩ := hloop γ' (by simp [γ', hγl]) (fun s => by
    refine ⟨(hγs s).1, fun heq => (hγs s).2 ?_⟩
    simpa [γ'] using congr_arg h heq)
  refine ⟨h c, ⟨fun p => h (H p), h.continuous.comp H.continuous⟩,
    fun t => by simp [Hloop t],
    fun p => ⟨by simpa using (Hs p).1, fun heq => (Hs p).2 (h.injective heq)⟩,
    fun s => by simp [H0 s, γ'],
    fun s => by simp [H1 s]⟩

private lemma puncturedLocSC_of_chart {Z : Type*} [TopologicalSpace Z] {z : Z}
    (W : Set Z) (hW : IsOpen W) (hzW : z ∈ W) (R : ℝ) (hR : 0 < R)
    (e : W ≃ₜ ball (0 : E3) R) (he0 : (e ⟨z, hzW⟩ : E3) = 0) :
    PuncturedLocSC z := by
  intro U hU hzU
  have hopen : IsOpen (Subtype.val '' (e.symm ⁻¹' {w : W | (w : Z) ∈ U})) :=
    isOpen_ball.isOpenMap_subtype_val _
      ((hU.preimage continuous_subtype_val).preimage e.symm.continuous)
  have h0mem : (0 : E3) ∈ Subtype.val '' (e.symm ⁻¹' {w : W | (w : Z) ∈ U}) :=
    ⟨e ⟨z, hzW⟩, by simpa using hzU, he0⟩
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  let r' := min r R
  have hr' : 0 < r' := lt_min hr hR
  have hsubR : ball (0 : E3) r' ⊆ ball (0 : E3) R := ball_subset_ball (min_le_right _ _)
  let Vsub : Set W := e ⁻¹' {b : ball (0 : E3) R | (b : E3) ∈ ball (0 : E3) r'}
  have hVsub : IsOpen Vsub :=
    ((isOpen_ball.preimage continuous_subtype_val).preimage e.continuous)
  let V : Set Z := Subtype.val '' Vsub
  have hV : IsOpen V := hW.isOpenMap_subtype_val _ hVsub
  have hzV : z ∈ V := ⟨⟨z, hzW⟩, by simp [Vsub, he0, hr'], rfl⟩
  have hVU : V ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    have : (e w : E3) ∈ ball (0 : E3) r := ball_subset_ball (min_le_left _ _) hw
    obtain ⟨b, hb, hbeq⟩ := hrsub this
    have hbw : b = e w := Subtype.ext hbeq
    rw [hbw] at hb; simpa using hb
  refine ⟨V, hV, hzV, hVU, ?_⟩
  intro γ hγl hγs
  have hγW : ∀ s, γ s ∈ W := fun s => by obtain ⟨w, _, hw⟩ := (hγs s).1; exact hw ▸ w.2
  let γE : C(I, E3) := ⟨fun s => (e ⟨γ s, hγW s⟩ : E3),
    continuous_subtype_val.comp (e.continuous.comp (γ.continuous.subtype_mk hγW))⟩
  have hγEs : ∀ s, γE s ∈ ball (0 : E3) r' \ {0} := by
    intro s
    obtain ⟨⟨w, hw, hweq⟩, hne⟩ := hγs s
    have hws : w = ⟨γ s, hγW s⟩ := Subtype.ext hweq
    have hw' : (e w : E3) ∈ ball (0 : E3) r' := hw
    refine ⟨by simpa [γE, ← hws] using hw', fun h0 => hne ?_⟩
    have : e ⟨γ s, hγW s⟩ = e ⟨z, hzW⟩ := Subtype.ext (by simpa [γE, he0] using h0)
    exact congr_arg Subtype.val (e.injective this)
  obtain ⟨c, H, Hl, Hs, H0, H1⟩ := r3_ball_punctured_nullhom r' hr' γE
    (by simp [γE, hγl]) hγEs
  have hHR : ∀ p, H p ∈ ball (0 : E3) R := fun p => hsubR (Hs p).1
  have hcR : c ∈ ball (0 : E3) R := by simpa [H1 0] using hHR (1, 0)
  let liftZ : C(I × I, Z) := ⟨fun p => (e.symm ⟨H p, hHR p⟩ : Z),
    continuous_subtype_val.comp (e.symm.continuous.comp (H.continuous.subtype_mk hHR))⟩
  refine ⟨(e.symm ⟨c, hcR⟩ : Z), liftZ, fun t => by simp [liftZ, Hl t], ?_, ?_, ?_⟩
  · intro p
    have hmemV : e.symm ⟨H p, hHR p⟩ ∈ Vsub := by
      show (e (e.symm ⟨H p, hHR p⟩) : E3) ∈ ball (0 : E3) r'
      simpa using (Hs p).1
    refine ⟨hVU ⟨e.symm ⟨H p, hHR p⟩, hmemV, rfl⟩, fun heq => (Hs p).2 ?_⟩
    have : e.symm ⟨H p, hHR p⟩ = ⟨z, hzW⟩ := Subtype.ext heq
    have := congr_arg (fun q => (e q : E3)) this
    simpa [he0] using this
  · intro s; simp [liftZ, H0 s, γE]
  · intro s; simp [liftZ, H1 s]

end WindingAndR3

section CWObstruction

open Topology

private lemma cw_compact_subset_finite_openCell {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CWComplex (univ : Set Y)] {K : Set Y} (hK : IsCompact K) :
    ∃ F : Finset (Σ n, RelCWComplex.cell (univ : Set Y) n),
      K ⊆ ⋃ p ∈ F, RelCWComplex.openCell (C := (univ : Set Y)) p.1 p.2 := by
  classical
  let A : Set (Σ n, RelCWComplex.cell (univ : Set Y) n) :=
    {p | (K ∩ RelCWComplex.openCell (C := (univ : Set Y)) p.1 p.2).Nonempty}
  suffices hAfin : A.Finite by
    refine ⟨hAfin.toFinset, fun y hy => ?_⟩
    have hy' : y ∈ ⋃ n, ⋃ i, RelCWComplex.openCell (C := (univ : Set Y)) n i := by
      rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ y
    simp only [mem_iUnion] at hy'
    rcases hy' with ⟨n, i, hni⟩
    have hmemF : (⟨n, i⟩ : Σ n, RelCWComplex.cell (univ : Set Y) n) ∈ hAfin.toFinset :=
      hAfin.mem_toFinset.mpr ⟨y, hy, hni⟩
    exact mem_biUnion hmemF hni
  by_contra hinf
  have : Infinite A := Set.infinite_coe_iff.mpr hinf
  let emb : ℕ ↪ A := Infinite.natEmbedding A
  choose y hyK hyC using fun k : ℕ => (emb k).2
  have hy_inj : Function.Injective y := by
    intro a b hab
    by_contra hne
    have hne' : (emb a).1 ≠ (emb b).1 := fun h => hne (emb.injective (Subtype.ext h))
    have hdisj := RelCWComplex.pairwiseDisjoint (C := (univ : Set Y))
      (mem_univ (emb a).1) (mem_univ (emb b).1) hne'
    exact Set.disjoint_left.mp hdisj (hyC a) (hab ▸ hyC b)
  have hclosed : ∀ S ⊆ range y, IsClosed S := by
    intro S hS
    refine RelCWComplex.closed (C := (univ : Set Y)) S (subset_univ S) |>.mpr ⟨fun n j => ?_, by simp⟩
    obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set Y)) n j
    have hsub : RelCWComplex.closedCell (C := (univ : Set Y)) n j ⊆
        RelCWComplex.openCell (C := (univ : Set Y)) n j ∪
          ⋃ m < n, ⋃ i ∈ J m, RelCWComplex.openCell (C := (univ : Set Y)) m i := by
      rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell, union_comm]
      exact union_subset_union_right _ hJ
    let G : Set (Σ m, RelCWComplex.cell (univ : Set Y) m) :=
      insert ⟨n, j⟩ (⋃ m ∈ Finset.range n, (fun i => (⟨m, i⟩ : Σ m, _)) '' (J m : Set _))
    have hGfin : G.Finite := Finite.insert _
      ((Finset.finite_toSet _).biUnion fun m _ => (Finset.finite_toSet _).image _)
    have hpre : (y ⁻¹' (S ∩ RelCWComplex.closedCell (C := (univ : Set Y)) n j)).Finite := by
      refine (hGfin.preimage ((Subtype.val_injective.comp emb.injective).injOn)).subset ?_
      intro k hk
      have hmem := hsub hk.2
      have huniq : ∀ p : Σ m, RelCWComplex.cell (univ : Set Y) m,
          y k ∈ RelCWComplex.openCell (C := (univ : Set Y)) p.1 p.2 → (emb k).1 = p := by
        intro p hp
        by_contra hne
        exact Set.disjoint_left.mp
          (RelCWComplex.pairwiseDisjoint (C := (univ : Set Y)) (mem_univ _) (mem_univ _) hne)
          (hyC k) hp
      rcases hmem with h1 | h2
      · exact Or.inl (huniq ⟨n, j⟩ h1)
      · simp only [mem_iUnion] at h2
        rcases h2 with ⟨m, hm, i, hi, hmi⟩
        refine Or.inr (mem_biUnion (Finset.mem_range.mpr hm) ⟨i, hi, (huniq ⟨m, i⟩ hmi).symm⟩)
    refine (hpre.image y |>.subset ?_).isClosed
    rintro z ⟨hzS, hzC⟩
    obtain ⟨k, rfl⟩ := hS hzS
    exact ⟨k, ⟨hzS, hzC⟩, rfl⟩
  have hcomp : IsCompact (range y) :=
    hK.of_isClosed_subset (hclosed (range y) Subset.rfl) (range_subset_iff.mpr hyK)
  have hopen_cover : ∀ k : ℕ, IsOpen ((range y \ {y k})ᶜ) :=
    fun k => (hclosed _ Set.sdiff_subset).isOpen_compl
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun k => (range y \ {y k})ᶜ) hopen_cover
    (fun z hz => by
      obtain ⟨k, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨k, fun h => h.2 rfl⟩)
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset F
  have := hF (mem_range_self k)
  simp only [mem_iUnion] at this
  rcases this with ⟨j, hj, hkj⟩
  apply hkj
  exact ⟨mem_range_self k, fun heq => hk (hy_inj heq ▸ hj)⟩

private lemma not_cw_homotopyEquiv_of_seq.{u, v} {H : Type u} [TopologicalSpace H]
    (h₀ : H) (T : ℕ → H) (hT : Tendsto T atTop (𝓝 h₀))
    (hsep : ∀ k m : ℕ, k ≠ m → ¬ Joined (T k) (T m))
    (Y : Type v) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
    (e : ContinuousMap.HomotopyEquiv H Y) : False := by
  classical
  have hK : IsCompact (e.toFun '' insert h₀ (range T)) :=
    hT.isCompact_insert_range.image e.toFun.continuous
  obtain ⟨F, hF⟩ := cw_compact_subset_finite_openCell hK
  have hmem : ∀ k : ℕ, ∃ p : F,
      e.toFun (T k) ∈ RelCWComplex.openCell (C := (univ : Set Y)) p.1.1 p.1.2 := by
    intro k
    have := hF ⟨T k, Or.inr (mem_range_self k), rfl⟩
    simp only [mem_iUnion] at this
    rcases this with ⟨p, hp, hpk⟩
    exact ⟨⟨p, hp⟩, hpk⟩
  choose cellOf hcellOf using hmem
  obtain ⟨k, m, hkm, hsame⟩ := Finite.exists_ne_map_eq_of_infinite cellOf
  let p := (cellOf k).1
  have hpc : IsPathConnected (RelCWComplex.openCell (C := (univ : Set Y)) p.1 p.2) :=
    ((convex_ball (0 : Fin p.1 → ℝ) 1).isPathConnected
      (Metric.nonempty_ball.mpr zero_lt_one)).image'
      ((RelCWComplex.continuousOn (C := (univ : Set Y)) p.1 p.2).mono ball_subset_closedBall)
  have hm_mem : e.toFun (T m) ∈ RelCWComplex.openCell (C := (univ : Set Y)) p.1 p.2 := by
    have := hcellOf m
    rwa [← hsame] at this
  have hjY : Joined (e.toFun (T k)) (e.toFun (T m)) :=
    (hpc.joinedIn _ (hcellOf k) _ hm_mem).joined
  obtain ⟨Hleft⟩ := e.left_inv
  have hjk : Joined (e.invFun (e.toFun (T k))) (T k) :=
    ⟨{ toFun := fun t => Hleft (t, T k)
       continuous_toFun := Hleft.continuous.comp (Continuous.prodMk_left (T k))
       source' := Hleft.apply_zero (T k)
       target' := Hleft.apply_one (T k) }⟩
  have hjm : Joined (e.invFun (e.toFun (T m))) (T m) :=
    ⟨{ toFun := fun t => Hleft (t, T m)
       continuous_toFun := Hleft.continuous.comp (Continuous.prodMk_left (T m))
       source' := Hleft.apply_zero (T m)
       target' := Hleft.apply_one (T m) }⟩
  exact hsep k m hkm (hjk.symm.trans ((hjY.map e.invFun.continuous).trans hjm))

end CWObstruction

section SpaceX0

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := sphere (0 : E4) 1
abbrev Cube3 := closedBall (0 : Fin 3 → ℝ) 1

private def mkE4 (a b c d : ℝ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![a, b, c, d]

private lemma continuous_mkE4 {Z : Type*} [TopologicalSpace Z] {a b c d : Z → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun z => mkE4 (a z) (b z) (c z) (d z)) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
    (continuous_pi fun i => by fin_cases i <;> simpa)

private lemma norm_sq_mkE4 (a b c d : ℝ) : ‖mkE4 a b c d‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp [mkE4, Fin.sum_univ_four]

private lemma mkS3_mem {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    mkE4 a b c d ∈ sphere (0 : E4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖mkE4 a b c d‖ ^ 2 = 1 := by rw [norm_sq_mkE4, h]
  nlinarith [norm_nonneg (mkE4 a b c d)]

private def pMinus : S3 := ⟨mkE4 0 0 0 (-1), mkS3_mem (by norm_num)⟩
private def pPlus : S3 := ⟨mkE4 0 0 0 1, mkS3_mem (by norm_num)⟩

private def meridN (θ : ℝ) : S3 :=
  ⟨mkE4 (sin θ) 0 0 (-cos θ), mkS3_mem (by linear_combination sin_sq_add_cos_sq θ)⟩

private def meridS (θ : ℝ) : S3 :=
  ⟨mkE4 (-sin θ) 0 0 (-cos θ), mkS3_mem (by linear_combination sin_sq_add_cos_sq θ)⟩

private def hLev (k : ℕ) : ℝ := -1 + (1 / 2 : ℝ) ^ (k + 1)

private lemma hLev_bounds (k : ℕ) : -1 < hLev k ∧ hLev k ≤ -1 / 2 := by
  refine ⟨by unfold hLev; linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) (k + 1)], ?_⟩
  unfold hLev
  have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos k)
  linarith

private lemma hLev_strictAnti : StrictAnti hLev := by
  intro j k hjk
  unfold hLev
  have : (1 / 2 : ℝ) ^ (k + 1) < (1 / 2 : ℝ) ^ (j + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_lt_succ hjk)
  linarith

private def rLev (k : ℕ) : ℝ := √(1 - hLev k ^ 2)

private lemma rLev_pos (k : ℕ) : 0 < rLev k := by
  apply Real.sqrt_pos.mpr
  obtain ⟨h1, h2⟩ := hLev_bounds k
  nlinarith

private lemma rLev_sq (k : ℕ) : rLev k ^ 2 = 1 - hLev k ^ 2 :=
  Real.sq_sqrt (by obtain ⟨h1, h2⟩ := hLev_bounds k; nlinarith)

private def θLev (k : ℕ) : ℝ := arccos (-hLev k)

private lemma θLev_pos (k : ℕ) : 0 < θLev k := by
  unfold θLev
  rw [arccos_pos]
  linarith [(hLev_bounds k).1]

private lemma θLev_lt_pi (k : ℕ) : θLev k < π := by
  unfold θLev
  rw [arccos_lt_pi]
  linarith [(hLev_bounds k).2]

private lemma cos_θLev (k : ℕ) : -cos (θLev k) = hLev k := by
  obtain ⟨h1, h2⟩ := hLev_bounds k
  unfold θLev
  rw [cos_arccos (by linarith) (by linarith), neg_neg]

private lemma sin_θLev (k : ℕ) : sin (θLev k) = rLev k := by
  obtain ⟨h1, h2⟩ := hLev_bounds k
  unfold θLev rLev
  rw [sin_arccos, neg_sq]

private def tooth (k : ℕ) (φ : ℝ) : S3 :=
  ⟨mkE4 (rLev k * cos φ) (rLev k * sin φ) 0 (hLev k), mkS3_mem (by
    calc (rLev k * cos φ) ^ 2 + (rLev k * sin φ) ^ 2 + 0 ^ 2 + hLev k ^ 2
        = rLev k ^ 2 * (sin φ ^ 2 + cos φ ^ 2) + hLev k ^ 2 := by ring
      _ = 1 := by rw [sin_sq_add_cos_sq, mul_one, rLev_sq]; ring)⟩

private def bPt (k : ℕ) : S3 := tooth k 0
private def ePt (k : ℕ) : S3 := tooth k (π / 2)

private lemma meridN_θLev (k : ℕ) : meridN (θLev k) = bPt k := by
  ext i; fin_cases i <;> simp [meridN, bPt, tooth, mkE4, sin_θLev, cos_θLev]

private def toothLoop (k : ℕ) (u : ℝ) : S3 :=
  if u ≤ 1 / 4 then meridN (4 * u * θLev k)
  else if u ≤ 1 / 2 then tooth k (2 * π * (u - 1 / 4))
  else if u ≤ 3 / 4 then tooth k (2 * π * (3 / 4 - u))
  else meridN (4 * (1 - u) * θLev k)

private lemma continuous_toothLoop (k : ℕ) : Continuous (toothLoop k) := by
  have hc1 : Continuous (fun u : ℝ => meridN (4 * u * θLev k)) :=
    Continuous.subtype_mk (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _
  have hc2 : Continuous (fun u : ℝ => tooth k (2 * π * (u - 1 / 4))) :=
    Continuous.subtype_mk (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _
  have hc3 : Continuous (fun u : ℝ => tooth k (2 * π * (3 / 4 - u))) :=
    Continuous.subtype_mk (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _
  have hc4 : Continuous (fun u : ℝ => meridN (4 * (1 - u) * θLev k)) :=
    Continuous.subtype_mk (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _
  refine Continuous.if_le hc1 ?_ continuous_id continuous_const (fun u hu => ?_)
  · refine Continuous.if_le hc2 ?_ continuous_id continuous_const (fun u hu => ?_)
    · refine Continuous.if_le hc3 hc4 continuous_id continuous_const (fun u hu => ?_)
      rw [hu]; norm_num; exact (meridN_θLev k).symm
    · rw [hu]; norm_num
  · rw [hu]; norm_num
    simpa [bPt] using meridN_θLev k

private lemma toothLoop_zero (k : ℕ) : toothLoop k 0 = pMinus := by
  simp only [toothLoop, show (0 : ℝ) ≤ 1 / 4 by norm_num, ↓reduceIte, mul_zero, zero_mul]
  ext i; fin_cases i <;> simp [meridN, pMinus, mkE4]

private lemma toothLoop_one (k : ℕ) : toothLoop k 1 = pMinus := by
  simp only [toothLoop, show ¬ ((1 : ℝ) ≤ 1 / 4) by norm_num,
    show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, show ¬ ((1 : ℝ) ≤ 3 / 4) by norm_num, ↓reduceIte,
    sub_self, mul_zero, zero_mul]
  ext i; fin_cases i <;> simp [meridN, pMinus, mkE4]

private lemma toothLoop_coord3_le (k : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (toothLoop k u).1 3 ≤ hLev k := by
  have hθ0 := (θLev_pos k).le
  have hθp := (θLev_lt_pi k).le
  simp only [toothLoop]
  split_ifs with h1 h2 h3
  · change -cos (4 * u * θLev k) ≤ hLev k
    rw [← cos_θLev k, neg_le_neg_iff]
    exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [hu.1]) hθp (by nlinarith)
  · simp [tooth, mkE4]
  · simp [tooth, mkE4]
  · change -cos (4 * (1 - u) * θLev k) ≤ hLev k
    rw [← cos_θLev k, neg_le_neg_iff]
    exact cos_le_cos_of_nonneg_of_le_pi (by nlinarith [hu.2]) hθp (by nlinarith)

private lemma s3_dist_pMinus_sq (w : S3) : dist w pMinus ^ 2 = 2 * (1 + w.1 3) := by
  change ‖w.1 - pMinus.1‖ ^ 2 = 2 * (1 + w.1 3)
  have hw : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 + w.1 3 ^ 2 = 1 := by
    have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have h2 : ‖w.1‖ ^ 2 = ∑ i : Fin 4, w.1 i ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simp
    rw [h1, one_pow, Fin.sum_univ_four] at h2; linarith
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four, PiLp.sub_apply]
  have hp0 : pMinus.1 0 = 0 := rfl
  have hp1 : pMinus.1 1 = 0 := rfl
  have hp2 : pMinus.1 2 = 0 := rfl
  have hp3 : pMinus.1 3 = -1 := rfl
  rw [hp0, hp1, hp2, hp3]; linarith

private def tEnd (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)

private lemma exists_tEnd_le {t : ℝ} (ht : 0 < t) : ∃ k : ℕ, tEnd (k + 1) ≤ t := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ht (show (1 / 2 : ℝ) < 1 by norm_num)
  exact ⟨N, le_of_lt (lt_of_le_of_lt
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hN)⟩

private noncomputable def γ0 (t : ℝ) : S3 :=
  if h0 : t ≤ 0 then pMinus
  else if _ : t < 1 / 2 then
    let k := Nat.find (exists_tEnd_le (lt_of_not_ge h0))
    toothLoop k ((t - tEnd (k + 1)) / tEnd (k + 1))
  else if t ≤ 3 / 4 then meridN (4 * π * (t - 1 / 2))
  else if t ≤ 1 then meridS (4 * π * (1 - t))
  else pMinus

private lemma γ0_on_seg (k : ℕ) {t : ℝ} (ht : t ∈ Icc (tEnd (k + 1)) (tEnd k)) :
    γ0 t = toothLoop k ((t - tEnd (k + 1)) / tEnd (k + 1)) := by
  have hpos : 0 < tEnd (k + 1) := by unfold tEnd; positivity
  have ht_pos : ¬ t ≤ 0 := not_le.mpr (lt_of_lt_of_le hpos ht.1)
  have hhalf : tEnd k ≤ 1 / 2 := by
    unfold tEnd
    simpa using pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      (Nat.succ_pos k)
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hdiv1 : (tEnd k - tEnd (k + 1)) / tEnd (k + 1) = 1 := by
      have : tEnd k = 2 * tEnd (k + 1) := by unfold tEnd; ring
      rw [this, show 2 * tEnd (k + 1) - tEnd (k + 1) = tEnd (k + 1) by ring,
        div_self (ne_of_gt hpos)]
    rw [hdiv1, toothLoop_one]
    cases k with
    | zero =>
      have ht0 : tEnd 0 = 1 / 2 := by unfold tEnd; norm_num
      rw [ht0]; simp only [γ0, show ¬ ((1 / 2 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte,
        ↓reduceDIte, show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num, sub_self, mul_zero]
      ext i; fin_cases i <;> simp [meridN, pMinus, mkE4]
    | succ j =>
      have hlt2 : tEnd (j + 1) < 1 / 2 := by
        unfold tEnd
        calc (1 / 2 : ℝ) ^ (j + 2) < (1 / 2 : ℝ) ^ 1 :=
              pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      have hfind : ∀ hex, Nat.find (p := fun m => tEnd (m + 1) ≤ tEnd (j + 1)) hex = j := by
        intro hex
        refine (Nat.find_eq_iff hex).mpr ⟨le_rfl, fun m hm => not_le.mpr ?_⟩
        unfold tEnd
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      simp only [γ0, ht_pos, hlt2, ↓reduceDIte, hfind, sub_self, zero_div, toothLoop_zero]
  · have hlt2 : t < 1 / 2 := lt_of_lt_of_le hlt hhalf
    have hfind : ∀ hex, Nat.find (p := fun m => tEnd (m + 1) ≤ t) hex = k := by
      intro hex
      refine (Nat.find_eq_iff hex).mpr ⟨ht.1, fun m hm => not_le.mpr (lt_of_lt_of_le hlt ?_)⟩
      unfold tEnd
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simp only [γ0, ht_pos, hlt2, ↓reduceDIte, hfind]

private lemma continuous_γ0 : Continuous γ0 := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
  · exact (continuousAt_const : ContinuousAt (fun _ => pMinus) t).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun s hs => by
        simp [γ0, le_of_lt (mem_Iio.mp hs)])
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hγ00 : γ0 0 = pMinus := by simp [γ0]
    rw [hγ00]
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (sq_pos_of_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨min (1 / 2) (tEnd K), lt_min (by norm_num) (by unfold tEnd; positivity), fun s hs => ?_⟩
    have hslt : s < min (1 / 2) (tEnd K) := by
      rw [Real.dist_eq, sub_zero] at hs; exact (abs_lt.mp hs).2
    rcases le_or_gt s 0 with hs0 | hsp
    · simp [γ0, hs0, hε]
    · have hsK : s < tEnd K := lt_of_lt_of_le hslt (min_le_right _ _)
      have hs2 : s < 1 / 2 := lt_of_lt_of_le hslt (min_le_left _ _)
      have hex : ∃ m, tEnd (m + 1) ≤ s := exists_tEnd_le hsp
      let k := Nat.find hex
      have hk1 : tEnd (k + 1) ≤ s := Nat.find_spec hex
      have hk2 : s ≤ tEnd k := by
        rcases Nat.eq_zero_or_pos k with hkz | hkp
        · rw [hkz]; unfold tEnd; linarith
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
          rw [hj]; exact le_of_not_ge (Nat.find_min hex (show j < k by omega))
      have hkK : K ≤ k := by
        by_contra hltK
        have : tEnd K ≤ tEnd (k + 1) := by
          unfold tEnd; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hpos : 0 < tEnd (k + 1) := by unfold tEnd; positivity
      have hu : (s - tEnd (k + 1)) / tEnd (k + 1) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.mpr hk1) hpos.le, (div_le_one hpos).mpr ?_⟩
        have : tEnd k = 2 * tEnd (k + 1) := by unfold tEnd; ring
        linarith
      rw [γ0_on_seg k ⟨hk1, hk2⟩]
      have hlev_le : hLev k ≤ hLev K := by
        rcases eq_or_lt_of_le hkK with h | h
        · rw [h]
        · exact (hLev_strictAnti h).le
      have hc3 : (toothLoop k ((s - tEnd (k + 1)) / tEnd (k + 1))).1 3 ≤ hLev K :=
        (toothLoop_coord3_le k hu).trans hlev_le
      have hd2 : dist (toothLoop k ((s - tEnd (k + 1)) / tEnd (k + 1))) pMinus ^ 2 < ε ^ 2 := by
        rw [s3_dist_pMinus_sq]
        have : 2 * (1 + hLev K) = (1 / 2 : ℝ) ^ K := by unfold hLev; ring
        linarith
      nlinarith [dist_nonneg (x := toothLoop k ((s - tEnd (k + 1)) / tEnd (k + 1))) (y := pMinus)]
  · rcases lt_or_ge t (1 / 2) with ht2 | ht2
    · have hex' : ∃ m, tEnd (m + 1) < t := by
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hgt0 (show (1 / 2 : ℝ) < 1 by norm_num)
        exact ⟨N, lt_of_le_of_lt
          (by unfold tEnd; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hN⟩
      let k := Nat.find hex'
      have hk1 : tEnd (k + 1) < t := Nat.find_spec hex'
      have hk2 : t ≤ tEnd k := by
        rcases Nat.eq_zero_or_pos k with hkz | hkp
        · rw [hkz]; unfold tEnd; linarith
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
          rw [hj]; exact le_of_not_gt (Nat.find_min hex' (show j < k by omega))
      have hc_right : ∀ m, ContinuousOn γ0 (Icc (tEnd (m + 1)) (tEnd m)) := fun m =>
        ((continuous_toothLoop m).comp (by fun_prop)).continuousOn.congr
          (fun s hs => γ0_on_seg m hs)
      rcases lt_or_eq_of_le hk2 with hlt_k | heq_k
      · exact (hc_right k).continuousAt (Icc_mem_nhds hk1 hlt_k)
      · rcases Nat.eq_zero_or_pos k with hkz | hkp
        · rw [hkz] at heq_k; unfold tEnd at heq_k; norm_num at heq_k; linarith
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
          rw [hj] at heq_k hk1
          have hunion : ContinuousOn γ0 (Icc (tEnd (j + 2)) (tEnd j)) := by
            have hle1 : tEnd (j + 2) ≤ tEnd (j + 1) := by
              unfold tEnd; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hle2 : tEnd (j + 1) ≤ tEnd j := by
              unfold tEnd; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            rw [← Icc_union_Icc_eq_Icc hle1 hle2]
            exact (hc_right (j + 1)).union_of_isClosed (hc_right j) isClosed_Icc isClosed_Icc
          refine hunion.continuousAt (Icc_mem_nhds hk1 ?_)
          rw [heq_k]; unfold tEnd
          exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    · have htop : ContinuousOn γ0 (Ici (1 / 4 : ℝ)) := by
        let gTop : ℝ → S3 := fun s =>
          if s ≤ 1 / 2 then toothLoop 0 ((s - tEnd 1) / tEnd 1)
          else if s ≤ 3 / 4 then meridN (4 * π * (s - 1 / 2))
          else if s ≤ 1 then meridS (4 * π * (1 - s))
          else pMinus
        have hgTop : Continuous gTop := by
          refine Continuous.if_le ((continuous_toothLoop 0).comp (by fun_prop)) ?_
            continuous_id continuous_const (fun s hs => ?_)
          · refine Continuous.if_le
              (Continuous.subtype_mk
                (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _) ?_
              continuous_id continuous_const (fun s hs => ?_)
            · refine Continuous.if_le
                (Continuous.subtype_mk
                  (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _)
                continuous_const continuous_id continuous_const (fun s hs => ?_)
              rw [hs]; ext i; fin_cases i <;> simp [meridS, pMinus, mkE4]
            · rw [hs]
              have h1 : 4 * π * ((3 / 4 : ℝ) - 1 / 2) = π := by ring
              have h2 : 4 * π * (1 - (3 / 4 : ℝ)) = π := by ring
              rw [h1, h2]
              ext i; fin_cases i <;> simp [meridN, meridS, mkE4, show (3 / 4 : ℝ) ≤ 1 by norm_num]
          · rw [hs]; norm_num
            have h1 : ((1 / 2 : ℝ) - tEnd 1) / tEnd 1 = 1 := by unfold tEnd; norm_num
            rw [h1, toothLoop_one]
            ext i; fin_cases i <;> simp [meridN, pMinus, mkE4]
        refine hgTop.continuousOn.congr fun s hs => ?_
        have hs' : (1 / 4 : ℝ) ≤ s := hs
        by_cases h1 : s ≤ 1 / 2
        · have hseg : s ∈ Icc (tEnd 1) (tEnd 0) := by unfold tEnd; constructor <;> linarith
          simp only [gTop, h1, ↓reduceIte, γ0_on_seg 0 hseg]
        · have hpos : ¬ s ≤ 0 := by linarith
          have hnlt : ¬ s < 1 / 2 := not_lt.mpr (le_of_not_ge h1)
          simp only [γ0, hpos, hnlt, ↓reduceDIte, gTop, h1, ↓reduceIte]
      exact htop.continuousAt (Ici_mem_nhds (by linarith))

private def Cset : Set S3 := {w | w.1 1 = 0 ∧ w.1 2 = 0}
private def S2eq : Set S3 := {w | w.1 2 = 0}
private def toothSet (k : ℕ) : Set S3 := tooth k '' Icc 0 (π / 2)
private def SigSet : Set S3 := Cset ∪ ⋃ k : ℕ, toothSet k

private lemma γ0_mem_SigSet (t : ℝ) : γ0 t ∈ SigSet := by
  have hpM : pMinus ∈ SigSet := Or.inl (by simp [Cset, pMinus, mkE4])
  have hmN : ∀ θ, meridN θ ∈ SigSet := fun θ => Or.inl (by simp [Cset, meridN, mkE4])
  have hmS : ∀ θ, meridS θ ∈ SigSet := fun θ => Or.inl (by simp [Cset, meridS, mkE4])
  have htl : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, toothLoop k u ∈ SigSet := by
    intro k u hu
    simp only [toothLoop]
    split_ifs with h1 h2 h3
    · exact hmN _
    · exact Or.inr (mem_iUnion.mpr ⟨k, 2 * π * (u - 1 / 4),
        ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩, rfl⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k, 2 * π * (3 / 4 - u),
        ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩, rfl⟩)
    · exact hmN _
  by_cases h0 : t ≤ 0
  · simp [γ0, h0, hpM]
  · by_cases h2 : t < 1 / 2
    · have hex : ∃ k, tEnd (k + 1) ≤ t := exists_tEnd_le (lt_of_not_ge h0)
      let k := Nat.find hex
      have hk1 : tEnd (k + 1) ≤ t := Nat.find_spec hex
      have hk2 : t ≤ tEnd k := by
        rcases Nat.eq_zero_or_pos k with hkz | hkp
        · rw [hkz]; unfold tEnd; linarith
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
          rw [hj]; exact le_of_not_ge (Nat.find_min hex (show j < k by omega))
      have hpos : 0 < tEnd (k + 1) := by unfold tEnd; positivity
      rw [γ0_on_seg k ⟨hk1, hk2⟩]
      exact htl k _ ⟨div_nonneg (sub_nonneg.mpr hk1) hpos.le,
        (div_le_one hpos).mpr (by have : tEnd k = 2 * tEnd (k + 1) := by unfold tEnd; ring
                                  linarith)⟩
    · simp only [γ0, h0, h2, ↓reduceDIte]
      split_ifs <;> [exact hmN _; exact hmS _; exact hpM]

private lemma SigSet_subset_S2eq : SigSet ⊆ S2eq := by
  rintro w (hw | hw)
  · exact hw.2
  · simp only [mem_iUnion, toothSet, mem_image] at hw
    rcases hw with ⟨k, φ, _, rfl⟩
    simp [S2eq, tooth, mkE4]

private lemma isClosed_SigSet : IsClosed SigSet := by
  refine isSeqClosed_iff_isClosed.mp fun x a hx hlim => ?_
  have hC : IsClosed Cset :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  have hT : ∀ k, IsClosed (toothSet k) := fun k =>
    (isCompact_Icc.image (Continuous.subtype_mk
      (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _)).isClosed
  let φ : ℕ → ℕ := id
  have hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 a) := hlim
  by_cases hCinf : ∃ᶠ n in atTop, x (φ n) ∈ Cset
  · exact Or.inl (hC.mem_of_frequently_of_tendsto hCinf hφ_lim)
  · rw [Filter.not_frequently, Filter.eventually_atTop] at hCinf
    obtain ⟨N₀, hN₀⟩ := hCinf
    have htooth : ∀ n ≥ N₀, ∃ k, x (φ n) ∈ toothSet k := by
      intro n hn
      rcases hx (φ n) with h1 | h2
      · exact False.elim (hN₀ n hn h1)
      · exact mem_iUnion.mp h2
    choose kf hkf using htooth
    by_cases hbdd : ∃ K, ∀ n, (h : n ≥ N₀) → kf n h ≤ K
    · obtain ⟨K, hK⟩ := hbdd
      have hfin : IsClosed (⋃ k ∈ Finset.range (K + 1), toothSet k) :=
        (Finset.finite_toSet _).isClosed_biUnion fun k _ => hT k
      have hmem : ∀ᶠ n in atTop, x (φ n) ∈ ⋃ k ∈ Finset.range (K + 1), toothSet k :=
        Filter.eventually_atTop.mpr ⟨N₀, fun n hn =>
          mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le (hK n hn))) (hkf n hn)⟩
      have ha' := hfin.mem_of_tendsto hφ_lim hmem
      simp only [mem_iUnion] at ha'
      rcases ha' with ⟨k, _, hak⟩
      exact Or.inr (mem_iUnion.mpr ⟨k, hak⟩)
    · push Not at hbdd
      have hap : a = pMinus := by
        apply eq_of_forall_dist_le
        intro ε hε
        obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (sq_pos_of_pos (half_pos hε))
          (show (1 / 2 : ℝ) < 1 by norm_num)
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 2) (half_pos hε)
        have hexn : ∃ n, ∃ hn : n ≥ N₀, n ≥ N₁ ∧ K ≤ kf n hn := by
          by_contra hno; push Not at hno
          let B := (Finset.Ico N₀ (max N₀ N₁)).sup fun m =>
            if hm : m ≥ N₀ then kf m hm else 0
          obtain ⟨n, hn, hgt⟩ := hbdd (max B K)
          by_cases hltN : n < max N₀ N₁
          · have hle : kf n hn ≤ B := by
              have := Finset.le_sup (f := fun m => if hm : m ≥ N₀ then kf m hm else 0)
                (Finset.mem_Ico.mpr ⟨hn, hltN⟩)
              simpa [hn] using this
            omega
          · have := hno n hn (by omega)
            omega
        obtain ⟨n, hn0, hn1, hKn⟩ := hexn
        have hc3 : (x (φ n)).1 3 = hLev (kf n hn0) := by
          rcases hkf n hn0 with ⟨_, _, heq⟩; rw [← heq]; simp [tooth, mkE4]
        have hd2 : dist (x (φ n)) pMinus ^ 2 < (ε / 2) ^ 2 := by
          rw [s3_dist_pMinus_sq, hc3]
          have hle : hLev (kf n hn0) ≤ hLev K := by
            rcases eq_or_lt_of_le hKn with rfl | h; exact le_rfl; exact (hLev_strictAnti h).le
          have : 2 * (1 + hLev K) = (1 / 2 : ℝ) ^ K := by unfold hLev; ring
          linarith
        have hd : dist (x (φ n)) pMinus < ε / 2 := by
          nlinarith [dist_nonneg (x := x (φ n)) (y := pMinus)]
        have hda : dist (x (φ n)) a < ε / 2 := hN₁ n hn1
        linarith [dist_triangle_left a pMinus (x (φ n))]
      rw [hap]; exact Or.inl (by simp [Cset, pMinus, mkE4])

private def ψ (z : Cube3) : S3 := γ0 ((z.1 0 + 1) / 2)

private lemma continuous_ψ : Continuous ψ :=
  continuous_γ0.comp (((continuous_apply 0).comp continuous_subtype_val).add continuous_const
    |>.div_const 2)

private lemma ψ_mem_SigSet (z : Cube3) : ψ z ∈ SigSet := γ0_mem_SigSet _

private def attachRel : S3 ⊕ Cube3 → S3 ⊕ Cube3 → Prop
  | .inl a, .inl b => a = b
  | .inl a, .inr z => ‖z.1‖ = 1 ∧ a = ψ z
  | .inr z, .inl a => ‖z.1‖ = 1 ∧ a = ψ z
  | .inr z₁, .inr z₂ => z₁ = z₂ ∨ (‖z₁.1‖ = 1 ∧ ‖z₂.1‖ = 1 ∧ ψ z₁ = ψ z₂)

private def attachSetoid : Setoid (S3 ⊕ Cube3) where
  r := attachRel
  iseqv := {
    refl := fun x => by cases x <;> simp [attachRel]
    symm := by
      intro x y h
      cases x <;> cases y <;> simp only [attachRel] at h ⊢
      · exact h.symm
      · exact h
      · exact h
      · rcases h with rfl | ⟨h1, h2, h3⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1, h3.symm⟩
    trans := by
      intro x y z hxy hyz
      cases x <;> cases y <;> cases z <;> simp only [attachRel] at hxy hyz ⊢
      · exact hxy.trans hyz
      · exact ⟨hyz.1, hxy.trans hyz.2⟩
      · rw [hxy.2, hyz.2]
      · rcases hyz with rfl | ⟨_, h2, h3⟩
        · exact hxy
        · exact ⟨h2, hxy.2.trans h3⟩
      · exact ⟨hxy.1, hyz.symm.trans hxy.2⟩
      · exact Or.inr ⟨hxy.1, hyz.1, hxy.2.symm.trans hyz.2⟩
      · rcases hxy with rfl | ⟨h1, _, h3⟩
        · exact hyz
        · exact ⟨h1, hyz.2.trans h3.symm⟩
      · rcases hxy with rfl | ⟨h1, h2, h3⟩
        · exact hyz
        · rcases hyz with rfl | ⟨_, h5, h6⟩
          · exact Or.inr ⟨h1, h2, h3⟩
          · exact Or.inr ⟨h1, h5, h3.trans h6⟩
  }

abbrev X0 : Type := Quotient attachSetoid

private def inlX (w : S3) : X0 := Quotient.mk attachSetoid (.inl w)
private def inrX (z : Cube3) : X0 := Quotient.mk attachSetoid (.inr z)

private lemma continuous_inlX : Continuous inlX :=
  continuous_quotient_mk'.comp continuous_inl

private lemma continuous_inrX : Continuous inrX :=
  continuous_quotient_mk'.comp continuous_inr

private lemma inlX_injective : Function.Injective inlX := fun _ _ h => Quotient.exact h

private lemma inrX_eq_inlX {z : Cube3} (hz : ‖z.1‖ = 1) : inrX z = inlX (ψ z) :=
  Quotient.sound ⟨hz, rfl⟩

private lemma inrX_eq_inlX_iff {z : Cube3} {w : S3} :
    inrX z = inlX w ↔ ‖z.1‖ = 1 ∧ w = ψ z :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private lemma inrX_inj_of_lt {z₁ z₂ : Cube3} (h1 : ‖z₁.1‖ < 1) (heq : inrX z₁ = inrX z₂) :
    z₁ = z₂ := by
  rcases Quotient.exact heq with h | ⟨hn, _, _⟩
  · exact h
  · linarith

private lemma isOpen_X0_iff (U : Set X0) :
    IsOpen U ↔ IsOpen (inlX ⁻¹' U) ∧ IsOpen (inrX ⁻¹' U) := by
  rw [isOpen_coinduced, isOpen_sum_iff]; rfl

private lemma isOpen_of_compat (US : Set S3) (UD : Set Cube3)
    (hUS : IsOpen US) (hUD : IsOpen UD)
    (hcompat : ∀ z : Cube3, ‖z.1‖ = 1 → (z ∈ UD ↔ ψ z ∈ US)) :
    ∃ U : Set X0, IsOpen U ∧ inlX ⁻¹' U = US ∧ inrX ⁻¹' U = UD := by
  let U : Set X0 := inlX '' US ∪ inrX '' UD
  have hpreS : inlX ⁻¹' U = US := by
    ext w; simp only [U, mem_preimage, mem_union, mem_image, inlX_injective.eq_iff, exists_eq_right]
    refine ⟨?_, Or.inl⟩
    rintro (h | ⟨z, hz, heq⟩)
    · exact h
    · obtain ⟨hn, rfl⟩ := inrX_eq_inlX_iff.mp heq
      exact (hcompat z hn).mp hz
  have hpreD : inrX ⁻¹' U = UD := by
    ext z; simp only [U, mem_preimage, mem_union, mem_image]
    refine ⟨?_, fun h => Or.inr ⟨z, h, rfl⟩⟩
    rintro (⟨w, hw, heq⟩ | ⟨z', hz', heq⟩)
    · obtain ⟨hn, rfl⟩ := inrX_eq_inlX_iff.mp heq.symm
      exact (hcompat z hn).mpr hw
    · rcases Quotient.exact heq with rfl | ⟨h1, h2, h3⟩
      · exact hz'
      · exact (hcompat z h2).mpr (h3 ▸ (hcompat z' h1).mp hz')
  exact ⟨U, (isOpen_X0_iff U).mpr ⟨hpreS ▸ hUS, hpreD ▸ hUD⟩, hpreS, hpreD⟩

private instance : CompactSpace X0 := Quotient.compactSpace

private instance : T2Space X0 := by
  refine ⟨fun x y hxy => ?_⟩
  have hsep_int : ∀ z : Cube3, ‖z.1‖ < 1 → ∀ q : X0, inrX z ≠ q →
      ∃ U V : Set X0, IsOpen U ∧ IsOpen V ∧ inrX z ∈ U ∧ q ∈ V ∧ Disjoint U V := by
    intro z hz q hne
    let r : ℝ := (1 - ‖z.1‖) / 2
    have hr : 0 < r := by positivity
    have hsub : ∀ w : Cube3, dist w z ≤ r → ‖w.1‖ < 1 := by
      intro w hw
      have h1 : ‖w.1 - z.1‖ ≤ r := hw
      have h2 : ‖w.1‖ - ‖z.1‖ ≤ ‖w.1 - z.1‖ := norm_sub_norm_le w.1 z.1
      have h3 : r = (1 - ‖z.1‖) / 2 := rfl
      linarith
    rcases Quotient.exists_rep q with ⟨a | w, rfl⟩
    · obtain ⟨U, hU, hpS, hpD⟩ := isOpen_of_compat ∅ {u : Cube3 | dist u z < r}
        isOpen_empty Metric.isOpen_ball (fun u hu => by
          refine ⟨fun hlt => ?_, False.elim⟩
          linarith [hsub u (le_of_lt hlt)])
      obtain ⟨V, hV, hqS, hqD⟩ := isOpen_of_compat univ {u : Cube3 | r < dist u z}
        isOpen_univ (isOpen_lt continuous_const (continuous_id.dist continuous_const))
        (fun u hu => by
          change r < dist u z ↔ True
          simp only [iff_true]
          by_contra hle; linarith [hsub u (not_lt.mp hle)])
      refine ⟨U, V, hU, hV, ?_, ?_, Set.disjoint_left.mpr fun p hpU hpV => ?_⟩
      · change z ∈ inrX ⁻¹' U; rw [hpD]; exact show dist z z < r by simp [hr]
      · change a ∈ inlX ⁻¹' V; rw [hqS]; trivial
      · rcases Quotient.exists_rep p with ⟨b | u, rfl⟩
        · have : b ∈ inlX ⁻¹' U := hpU; rw [hpS] at this; exact this
        · have h1 : u ∈ inrX ⁻¹' U := hpU
          have h2 : u ∈ inrX ⁻¹' V := hpV
          rw [hpD] at h1; rw [hqD] at h2; exact lt_asymm (show dist u z < r from h1) h2
    · have hwz : w ≠ z := fun h => hne (by subst h; rfl)
      let ε := min r (dist w z / 2)
      have hε : 0 < ε := lt_min hr (half_pos (dist_pos.mpr hwz))
      obtain ⟨U, hU, hpS, hpD⟩ := isOpen_of_compat ∅ {u : Cube3 | dist u z < ε}
        isOpen_empty Metric.isOpen_ball (fun u hu => by
          refine ⟨fun hlt => ?_, False.elim⟩
          linarith [hsub u ((le_of_lt hlt).trans (min_le_left _ _))])
      obtain ⟨V, hV, hqS, hqD⟩ := isOpen_of_compat univ {u : Cube3 | ε < dist u z}
        isOpen_univ (isOpen_lt continuous_const (continuous_id.dist continuous_const))
        (fun u hu => by
          change ε < dist u z ↔ True
          simp only [iff_true]
          by_contra hle; linarith [hsub u ((not_lt.mp hle).trans (min_le_left _ _))])
      refine ⟨U, V, hU, hV, ?_, ?_, Set.disjoint_left.mpr fun p hpU hpV => ?_⟩
      · change z ∈ inrX ⁻¹' U; rw [hpD]; exact show dist z z < ε by simp [hε]
      · change w ∈ inrX ⁻¹' V; rw [hqD]
        exact show ε < dist w z from
          lt_of_le_of_lt (min_le_right _ _) (half_lt_self (dist_pos.mpr hwz))
      · rcases Quotient.exists_rep p with ⟨b | u, rfl⟩
        · have : b ∈ inlX ⁻¹' U := hpU; rw [hpS] at this; exact this
        · have h1 : u ∈ inrX ⁻¹' U := hpU
          have h2 : u ∈ inrX ⁻¹' V := hpV
          rw [hpD] at h1; rw [hqD] at h2; exact lt_asymm (show dist u z < ε from h1) h2
  have hS3 : ∀ x : X0, (∃ w : S3, x = inlX w) ∨ (∃ z : Cube3, ‖z.1‖ < 1 ∧ x = inrX z) := by
    intro q
    rcases Quotient.exists_rep q with ⟨w | z, rfl⟩
    · exact Or.inl ⟨w, rfl⟩
    · have hle : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl ⟨ψ z, inrX_eq_inlX heq⟩
      · exact Or.inr ⟨z, hlt, rfl⟩
  rcases hS3 x with ⟨a, rfl⟩ | ⟨z, hz, rfl⟩
  · rcases hS3 y with ⟨b, rfl⟩ | ⟨z, hz, rfl⟩
    · have hab : a ≠ b := fun h => hxy (h ▸ rfl)
      obtain ⟨US, V_S, hUS, hVS, haU, hbV, hdisj⟩ := t2_separation hab
      let proj : {z : Cube3 // z.1 ≠ 0} → Cube3 := fun z =>
        ⟨‖z.1.1‖⁻¹ • z.1.1, by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)]⟩
      have hprojc : Continuous proj := Continuous.subtype_mk
        (((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
          (fun z => norm_ne_zero_iff.mpr z.2)).smul
          (continuous_subtype_val.comp continuous_subtype_val)) _
      let mkUD : Set S3 → Set Cube3 := fun W =>
        {z : Cube3 | ∃ hz : z.1 ≠ 0, ψ (proj ⟨z, hz⟩) ∈ W}
      have hmkOpen : ∀ W : Set S3, IsOpen W → IsOpen (mkUD W) := by
        intro W hW
        have hnz : IsOpen {z : Cube3 | z.1 ≠ 0} :=
          isOpen_ne.preimage continuous_subtype_val
        have hpre : IsOpen ((ψ ∘ proj) ⁻¹' W) := hW.preimage (continuous_ψ.comp hprojc)
        convert hnz.isOpenMap_subtype_val _ hpre using 1
        ext z; simp [mkUD]
      have hmkCompat : ∀ W : Set S3, ∀ z : Cube3, ‖z.1‖ = 1 → (z ∈ mkUD W ↔ ψ z ∈ W) := by
        intro W z hz
        have hnz : z.1 ≠ 0 := fun h => by simp [h] at hz
        have hpz : proj ⟨z, hnz⟩ = z := Subtype.ext (by simp [proj, hz])
        exact ⟨fun ⟨_, h⟩ => by rwa [hpz] at h, fun h => ⟨hnz, by rwa [hpz]⟩⟩
      obtain ⟨U, hU, hpS, hpD⟩ := isOpen_of_compat US (mkUD US) hUS (hmkOpen US hUS) (hmkCompat US)
      obtain ⟨V, hV, hqS, hqD⟩ := isOpen_of_compat V_S (mkUD V_S) hVS (hmkOpen V_S hVS)
        (hmkCompat V_S)
      refine ⟨U, V, hU, hV, show a ∈ inlX ⁻¹' U by rw [hpS]; exact haU,
        show b ∈ inlX ⁻¹' V by rw [hqS]; exact hbV,
        Set.disjoint_left.mpr fun p hpU hpV => ?_⟩
      rcases Quotient.exists_rep p with ⟨c | u, rfl⟩
      · have h1 : c ∈ inlX ⁻¹' U := hpU; rw [hpS] at h1
        have h2 : c ∈ inlX ⁻¹' V := hpV; rw [hqS] at h2
        exact Set.disjoint_left.mp hdisj h1 h2
      · have h1 : u ∈ inrX ⁻¹' U := hpU; rw [hpD] at h1
        have h2 : u ∈ inrX ⁻¹' V := hpV; rw [hqD] at h2
        rcases h1 with ⟨hz, h1⟩; rcases h2 with ⟨_, h2⟩
        exact Set.disjoint_left.mp hdisj h1 h2
    · obtain ⟨V, U, hV, hU, hyV, hxU, hd⟩ := hsep_int z hz (inlX a) hxy.symm
      exact ⟨U, V, hU, hV, hxU, hyV, hd.symm⟩
  · exact hsep_int z hz y hxy

private def toEucl (n : ℕ) (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  if x = 0 then 0 else
    let y : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm x
    (‖x‖ / ‖y‖) • y

private def fromEucl (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  if y = 0 then 0 else
    let x : Fin n → ℝ := WithLp.equiv 2 (Fin n → ℝ) y
    (‖y‖ / ‖x‖) • x

private lemma norm_toEucl (n : ℕ) (x : Fin n → ℝ) : ‖toEucl n x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [toEucl, hx]
  · have hy : ((WithLp.equiv 2 (Fin n → ℝ)).symm x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h =>
      hx (by simpa using congr_arg (WithLp.equiv 2 (Fin n → ℝ)) h)
    simp only [toEucl, hx, ↓reduceIte, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]

private lemma fromEucl_toEucl (n : ℕ) (x : Fin n → ℝ) : fromEucl n (toEucl n x) = x := by
  by_cases hx : x = 0
  · simp [toEucl, fromEucl, hx]
  · set y : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm x
    have hy : y ≠ 0 := fun h => hx (by simpa [y] using congr_arg (WithLp.equiv 2 (Fin n → ℝ)) h)
    have hpos : 0 < ‖x‖ / ‖y‖ := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    have hne : toEucl n x ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_toEucl]; exact norm_ne_zero_iff.mpr hx
    simp only [fromEucl, hne, ↓reduceIte, norm_toEucl]
    have hte : WithLp.equiv 2 (Fin n → ℝ) (toEucl n x) = (‖x‖ / ‖y‖) • x := by
      simp [toEucl, hx, y]
    rw [hte, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul]
    have hc : ‖x‖ / (‖x‖ / ‖y‖ * ‖x‖) * (‖x‖ / ‖y‖) = 1 := by field_simp
    rw [hc, one_smul]

private lemma toEucl_fromEucl (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    toEucl n (fromEucl n y) = y := by
  by_cases hy : y = 0
  · simp [toEucl, fromEucl, hy]
  · set x : Fin n → ℝ := WithLp.equiv 2 (Fin n → ℝ) y
    have hx : x ≠ 0 := fun h => hy (by simpa [x] using congr_arg (WithLp.equiv 2 _).symm h)
    have hpos : 0 < ‖y‖ / ‖x‖ := div_pos (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)
    have hne : fromEucl n y ≠ 0 := by simp [fromEucl, hy]
    have hfn : ‖fromEucl n y‖ = ‖y‖ := by
      simp only [fromEucl, hy, ↓reduceIte, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos hpos]
      exact div_mul_cancel₀ ‖y‖ (norm_ne_zero_iff.mpr hx)
    simp only [toEucl, hne, ↓reduceIte, hfn]
    have hfe : (WithLp.equiv 2 (Fin n → ℝ)).symm (fromEucl n y) = (‖y‖ / ‖x‖) • y := by
      simp [fromEucl, hy, x]
    rw [hfe, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul]
    have hc : ‖y‖ / (‖y‖ / ‖x‖ * ‖y‖) * (‖y‖ / ‖x‖) = 1 := by field_simp
    rw [hc, one_smul]

private lemma continuous_toEucl (n : ℕ) : Continuous (toEucl n) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx; rw [Metric.continuousAt_iff]
    intro ε hε; refine ⟨ε, hε, fun z hz => ?_⟩
    have h0e : toEucl n 0 = 0 := by simp [toEucl]
    rw [h0e, dist_zero_right, norm_toEucl]
    simpa [dist_zero_right] using hz
  · have hlin : Continuous (fun z : Fin n → ℝ =>
        ((WithLp.equiv 2 (Fin n → ℝ)).symm z : EuclideanSpace ℝ (Fin n))) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous
    have hne : ((WithLp.equiv 2 (Fin n → ℝ)).symm x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h =>
      hx (by simpa using congr_arg (WithLp.equiv 2 (Fin n → ℝ)) h)
    have hc : ContinuousAt (fun z : Fin n → ℝ =>
        (‖z‖ / ‖((WithLp.equiv 2 (Fin n → ℝ)).symm z : EuclideanSpace ℝ (Fin n))‖) •
          ((WithLp.equiv 2 (Fin n → ℝ)).symm z : EuclideanSpace ℝ (Fin n))) x :=
      (continuousAt_id.norm.div (hlin.continuousAt.norm) (norm_ne_zero_iff.mpr hne)).smul
        hlin.continuousAt
    exact hc.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun z hz =>
      (if_neg hz).symm)

private lemma continuous_fromEucl (n : ℕ) : Continuous (fromEucl n) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy; rw [Metric.continuousAt_iff]
    intro ε hε; refine ⟨ε, hε, fun z hz => ?_⟩
    by_cases h0 : z = 0
    · simp [fromEucl, h0, hε]
    · have hx : WithLp.equiv 2 (Fin n → ℝ) z ≠ 0 := fun h =>
        h0 (by simpa using congr_arg (WithLp.equiv 2 _).symm h)
      have hn : ‖fromEucl n z‖ = ‖z‖ := by
        simp only [fromEucl, h0, ↓reduceIte, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
      have h0f : fromEucl n 0 = 0 := by simp [fromEucl]
      rw [h0f, dist_zero_right, hn]
      simpa [dist_zero_right] using hz
  · have hlin : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
        (WithLp.equiv 2 (Fin n → ℝ) z : Fin n → ℝ)) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.continuous
    have hx : WithLp.equiv 2 (Fin n → ℝ) y ≠ 0 := fun h =>
      hy (by simpa using congr_arg (WithLp.equiv 2 _).symm h)
    have hc : ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) =>
        (‖z‖ / ‖(WithLp.equiv 2 (Fin n → ℝ) z : Fin n → ℝ)‖) •
          (WithLp.equiv 2 (Fin n → ℝ) z : Fin n → ℝ)) y :=
      (continuousAt_id.norm.div (hlin.continuousAt.norm) (norm_ne_zero_iff.mpr hx)).smul
        hlin.continuousAt
    exact hc.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz =>
      (if_neg hz).symm)

private def cPerm : Fin 4 → Fin 4 := ![3, 0, 1, 2]

private def s3HemiVec : (n : ℕ) → n < 4 → Bool → (Fin n → ℝ) → E4
  | 0, _, sgn, x =>
    mkE4 0 0 0 ((if sgn then (1 : ℝ) else -1) * √(max 0 (1 - ‖toEucl 0 x‖ ^ 2)))
  | 1, _, sgn, x =>
    let y := toEucl 1 x
    mkE4 ((if sgn then (1 : ℝ) else -1) * √(max 0 (1 - ‖y‖ ^ 2))) 0 0 (y 0)
  | 2, _, sgn, x =>
    let y := toEucl 2 x
    mkE4 (y 1) ((if sgn then (1 : ℝ) else -1) * √(max 0 (1 - ‖y‖ ^ 2))) 0 (y 0)
  | 3, _, sgn, x =>
    let y := toEucl 3 x
    mkE4 (y 1) (y 2) ((if sgn then (1 : ℝ) else -1) * √(max 0 (1 - ‖y‖ ^ 2))) (y 0)
  | _ + 4, hn, _, _ => absurd hn (by omega)

private def s3Hemi (n : ℕ) (hn : n < 4) (sgn : Bool) (x : Fin n → ℝ) : S3 :=
  ⟨if ‖x‖ ≤ 1 then s3HemiVec n hn sgn x else pMinus.1, by
    split_ifs with hle
    · have hyn : ‖toEucl n x‖ ≤ 1 := by simpa [norm_toEucl] using hle
      have h1 : 0 ≤ 1 - ‖toEucl n x‖ ^ 2 := by nlinarith [norm_nonneg (toEucl n x)]
      have hrsq : ((if sgn then (1 : ℝ) else -1) * √(max 0 (1 - ‖toEucl n x‖ ^ 2))) ^ 2 =
          1 - ‖toEucl n x‖ ^ 2 := by
        have hs : (if sgn then (1 : ℝ) else -1) ^ 2 = 1 := by cases sgn <;> norm_num
        rw [mul_pow, hs, one_mul, max_eq_right h1, Real.sq_sqrt h1]
      have hysum : ‖toEucl n x‖ ^ 2 = ∑ i : Fin n, (toEucl n x) i ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        simp
      match n, hn with
      | 0, _ => apply mkS3_mem; have h0 : ‖toEucl 0 x‖ = 0 := norm_eq_zero.mpr (Subsingleton.elim _ _)
                rw [h0] at hrsq ⊢; linarith
      | 1, _ => apply mkS3_mem; simp at hysum; linarith
      | 2, _ => apply mkS3_mem; simp [Fin.sum_univ_two] at hysum; linarith
      | 3, _ => apply mkS3_mem; simp [Fin.sum_univ_three] at hysum; linarith
      | _ + 4, h => omega
    · exact pMinus.2⟩

private def s3Proj (n : ℕ) (hn : n < 4) (w : S3) : Fin n → ℝ :=
  fromEucl n ((WithLp.equiv 2 (Fin n → ℝ)).symm fun i : Fin n => w.1 (cPerm ⟨i.1, by omega⟩))

private def s3OpenSet (n : ℕ) (hn : n < 4) (sgn : Bool) : Set S3 :=
  {w | (if sgn then 0 < w.1 (cPerm ⟨n, hn⟩) else w.1 (cPerm ⟨n, hn⟩) < 0) ∧
    ∀ k : Fin 4, n < k.1 → w.1 (cPerm k) = 0}

private lemma s3Hemi_continuousOn (n : ℕ) (hn : n < 4) (sgn : Bool) :
    ContinuousOn (s3Hemi n hn sgn) (closedBall 0 1) := by
  have hval : Continuous (s3HemiVec n hn sgn) := by
    have hte : ∀ k, Continuous (toEucl k) := continuous_toEucl
    have hco : ∀ k (i : Fin k), Continuous (fun x : Fin k → ℝ => (toEucl k x) i) :=
      fun k i => (PiLp.continuous_apply 2 _ i).comp (hte k)
    match n, hn with
    | 0, _ =>
      exact continuous_mkE4 continuous_const continuous_const continuous_const
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.max (continuous_const.sub (((hte 0).norm).pow 2)))))
    | 1, _ =>
      exact continuous_mkE4
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.max (continuous_const.sub (((hte 1).norm).pow 2)))))
        continuous_const continuous_const (hco 1 0)
    | 2, _ =>
      exact continuous_mkE4 (hco 2 1)
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.max (continuous_const.sub (((hte 2).norm).pow 2)))))
        continuous_const (hco 2 0)
    | 3, _ =>
      exact continuous_mkE4 (hco 3 1) (hco 3 2)
        (continuous_const.mul (Real.continuous_sqrt.comp
          (continuous_const.max (continuous_const.sub (((hte 3).norm).pow 2)))))
        (hco 3 0)
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ((hval.comp continuous_subtype_val).congr fun x => ?_) _
  have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  exact (if_pos hx).symm

private lemma s3Hemi_mem_open (n : ℕ) (hn : n < 4) (sgn : Bool) {x : Fin n → ℝ}
    (hx : x ∈ ball (0 : Fin n → ℝ) 1) : s3Hemi n hn sgn x ∈ s3OpenSet n hn sgn := by
  have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hle : ‖x‖ ≤ 1 := hlt.le
  have hpos : 0 < √(max 0 (1 - ‖toEucl n x‖ ^ 2)) := by
    rw [norm_toEucl]; apply Real.sqrt_pos.mpr; apply lt_max_of_lt_right
    nlinarith [norm_nonneg x]
  refine ⟨?_, fun k hk => ?_⟩
  · match n, hn with
    | 0, _ => cases sgn <;> simp [s3Hemi, s3HemiVec, hle, cPerm, mkE4, hpos]
    | 1, _ => cases sgn <;> simp [s3Hemi, s3HemiVec, hle, cPerm, mkE4, hpos]
    | 2, _ => cases sgn <;> simp [s3Hemi, s3HemiVec, hle, cPerm, mkE4, hpos]
    | 3, _ => cases sgn <;> simp [s3Hemi, s3HemiVec, hle, cPerm, mkE4, hpos]
  · match n, hn with
    | 0, _ => fin_cases k <;> simp_all [s3Hemi, s3HemiVec, cPerm, mkE4]
    | 1, _ => fin_cases k <;> simp_all [s3Hemi, s3HemiVec, cPerm, mkE4]
    | 2, _ => fin_cases k <;> simp_all [s3Hemi, s3HemiVec, cPerm, mkE4]
    | 3, _ => omega

private lemma s3Proj_left_inv (n : ℕ) (hn : n < 4) (sgn : Bool) {x : Fin n → ℝ}
    (hx : x ∈ ball (0 : Fin n → ℝ) 1) : s3Proj n hn (s3Hemi n hn sgn x) = x := by
  have hle : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
  unfold s3Proj
  suffices h : ((WithLp.equiv 2 (Fin n → ℝ)).symm
      fun i : Fin n => (s3Hemi n hn sgn x).1 (cPerm ⟨i.1, by omega⟩)) = toEucl n x by
    rw [h, fromEucl_toEucl]
  ext i
  match n, hn with
  | 0, _ => exact Fin.elim0 i
  | 1, _ => fin_cases i; simp [s3Hemi, s3HemiVec, hle, cPerm, mkE4]
  | 2, _ => fin_cases i <;> simp [s3Hemi, s3HemiVec, hle, cPerm, mkE4]
  | 3, _ => fin_cases i <;> simp [s3Hemi, s3HemiVec, hle, cPerm, mkE4]

private lemma s3Proj_mem_ball (n : ℕ) (hn : n < 4) (sgn : Bool) {w : S3}
    (hw : w ∈ s3OpenSet n hn sgn) :
    s3Proj n hn w ∈ ball (0 : Fin n → ℝ) 1 ∧ s3Hemi n hn sgn (s3Proj n hn w) = w := by
  have hto : ∀ k (hk : k < 4), toEucl k (s3Proj k hk w) =
      ((WithLp.equiv 2 (Fin k → ℝ)).symm fun i : Fin k => w.1 (cPerm ⟨i.1, by omega⟩)) :=
    fun k _ => toEucl_fromEucl k _
  have hwsq : w.1 3 ^ 2 + w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have h2 : ‖w.1‖ ^ 2 = ∑ i : Fin 4, w.1 i ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]; simp
    rw [h1, one_pow, Fin.sum_univ_four] at h2; linarith
  have hysq : ‖toEucl n (s3Proj n hn w)‖ ^ 2 + w.1 (cPerm ⟨n, hn⟩) ^ 2 = 1 := by
    have hys : ‖toEucl n (s3Proj n hn w)‖ ^ 2 =
        ∑ i : Fin n, w.1 (cPerm ⟨i.1, lt_trans i.2 hn⟩) ^ 2 := by
      rw [hto, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simp
    rcases hw with ⟨_, hz⟩
    match n, hn, hys, hz with
    | 0, _, hys, hz =>
      have h0 := hz 1 (by decide); have h1 := hz 2 (by decide); have h2 := hz 3 (by decide)
      simp [cPerm] at h0 h1 h2 ⊢
      have h0n : ‖toEucl 0 (s3Proj 0 (by decide) w)‖ = 0 :=
        norm_eq_zero.mpr (Subsingleton.elim _ _)
      rw [h0n]; nlinarith
    | 1, _, hys, hz =>
      have h1 := hz 2 (by decide); have h2 := hz 3 (by decide)
      simp [cPerm] at h1 h2 hys ⊢; nlinarith
    | 2, _, hys, hz =>
      have h2 := hz 3 (by decide)
      rw [Fin.sum_univ_two] at hys
      simp [cPerm] at h2 hys ⊢; nlinarith
    | 3, _, hys, _ =>
      rw [Fin.sum_univ_three] at hys
      simp [cPerm] at hys ⊢; linarith
    | _ + 4, h, _, _ => omega
  have hwnz : w.1 (cPerm ⟨n, hn⟩) ≠ 0 := by
    rcases hw with ⟨hs, _⟩; cases sgn <;> simp at hs <;> linarith
  have hylt : ‖toEucl n (s3Proj n hn w)‖ < 1 := by
    have : 0 < w.1 (cPerm ⟨n, hn⟩) ^ 2 := sq_pos_of_ne_zero hwnz
    nlinarith [norm_nonneg (toEucl n (s3Proj n hn w))]
  have hball : ‖s3Proj n hn w‖ < 1 := by rwa [norm_toEucl] at hylt
  refine ⟨mem_ball_zero_iff.mpr hball, ?_⟩
  have hr : (if sgn then (1 : ℝ) else -1) * √(max 0 (1 - ‖toEucl n (s3Proj n hn w)‖ ^ 2)) =
      w.1 (cPerm ⟨n, hn⟩) := by
    have h1 : 1 - ‖toEucl n (s3Proj n hn w)‖ ^ 2 = w.1 (cPerm ⟨n, hn⟩) ^ 2 := by linarith
    rw [h1, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rcases hw with ⟨hs, _⟩
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; rw [abs_of_neg hs]; ring
    · simp only [↓reduceIte] at hs ⊢; rw [abs_of_pos hs, one_mul]
  rcases hw with ⟨_, hz⟩
  ext j
  match n, hn, hball, hr, hz with
  | 0, _, hball, hr, hz =>
    have h0 := hz 1 (by decide); have h1 := hz 2 (by decide); have h2 := hz 3 (by decide)
    simp [cPerm] at h0 h1 h2 hr
    fin_cases j <;> simp [s3Hemi, s3HemiVec, hball.le, hr, mkE4, h0, h1, h2]
  | 1, hn, hball, hr, hz =>
    have h1 := hz 2 (by decide); have h2 := hz 3 (by decide)
    simp [cPerm] at h1 h2
    have hrc : (if sgn then (1 : ℝ) else -1) * √(max 0 (1 - ‖toEucl 1 (s3Proj 1 hn w)‖ ^ 2)) =
        w.1 0 := hr
    fin_cases j <;> simp [s3Hemi, s3HemiVec, hball.le, mkE4, h1, h2]
    · simpa using hrc
    · simp [hto, cPerm]
  | 2, hn, hball, hr, hz =>
    have h2 := hz 3 (by decide)
    simp [cPerm] at h2
    have hrc : (if sgn then (1 : ℝ) else -1) * √(max 0 (1 - ‖toEucl 2 (s3Proj 2 hn w)‖ ^ 2)) =
        w.1 1 := hr
    fin_cases j <;> simp [s3Hemi, s3HemiVec, hball.le, mkE4, h2]
    · simp [hto, cPerm]
    · simpa using hrc
    · simp [hto, cPerm]
  | 3, hn, hball, hr, _ =>
    have hrc : (if sgn then (1 : ℝ) else -1) * √(max 0 (1 - ‖toEucl 3 (s3Proj 3 hn w)‖ ^ 2)) =
        w.1 2 := hr
    fin_cases j <;> simp [s3Hemi, s3HemiVec, hball.le, mkE4]
    · simp [hto, cPerm]
    · simp [hto, cPerm]
    · simpa using hrc
    · simp [hto, cPerm]
  | _ + 4, h, _, _, _ => omega

private lemma s3_mem_cell (w : S3) {k : ℕ} (hk : k ≤ 4)
    (hz : ∀ j : Fin 4, k ≤ j.1 → w.1 (cPerm j) = 0) :
    ∃ (m : ℕ) (hm : m < k) (sgn : Bool), w ∈ s3OpenSet m (lt_of_lt_of_le hm hk) sgn := by
  induction k with
  | zero =>
    have h0 := hz 0 (by omega); have h1 := hz 1 (by omega)
    have h2 := hz 2 (by omega); have h3 := hz 3 (by omega)
    simp [cPerm] at h0 h1 h2 h3
    have : w.1 = 0 := by ext i; fin_cases i <;> assumption
    have hn := mem_sphere_zero_iff_norm.mp w.2
    simp [this] at hn
  | succ m ih =>
    by_cases hm : w.1 (cPerm ⟨m, by omega⟩) = 0
    · obtain ⟨m', hm', sgn, hmem⟩ := ih (by omega) fun j hj => by
        rcases eq_or_lt_of_le hj with heq | hlt
        · have : j = ⟨m, by omega⟩ := Fin.ext heq.symm; rwa [this]
        · exact hz j hlt
      exact ⟨m', by omega, sgn, hmem⟩
    · rcases lt_or_gt_of_ne hm with hneg | hpos
      · exact ⟨m, Nat.lt_succ_self m, false, by simp [hneg], fun j hj => hz j hj⟩
      · exact ⟨m, Nat.lt_succ_self m, true, by simp [hpos], fun j hj => hz j hj⟩

private def x0Cell : ℕ → Type
  | 0 => Bool
  | 1 => Bool
  | 2 => Bool
  | 3 => Option Bool
  | _ + 4 => PEmpty

open Classical in
private noncomputable def s3PE (n : ℕ) (hn : n < 4) (sgn : Bool) :
    PartialEquiv (Fin n → ℝ) X0 where
  toFun := fun x => inlX (s3Hemi n hn sgn x)
  invFun := fun q =>
    if h : ∃ w : S3, q = inlX w then s3Proj n hn (Classical.choose h) else 0
  source := ball 0 1
  target := inlX '' s3OpenSet n hn sgn
  map_source' := fun x hx => ⟨s3Hemi n hn sgn x, s3Hemi_mem_open n hn sgn hx, rfl⟩
  map_target' := by
    rintro _ ⟨w, hw, rfl⟩
    have hex : ∃ w' : S3, inlX w = inlX w' := ⟨w, rfl⟩
    have hch : Classical.choose hex = w := inlX_injective (Classical.choose_spec hex).symm
    simp only [hex, ↓reduceDIte, hch]
    exact (s3Proj_mem_ball n hn sgn hw).1
  left_inv' := fun x hx => by
    have hex : ∃ w' : S3, inlX (s3Hemi n hn sgn x) = inlX w' := ⟨_, rfl⟩
    have hch : Classical.choose hex = s3Hemi n hn sgn x :=
      inlX_injective (Classical.choose_spec hex).symm
    simp only [hex, ↓reduceDIte, hch, s3Proj_left_inv n hn sgn hx]
  right_inv' := by
    rintro _ ⟨w, hw, rfl⟩
    have hex : ∃ w' : S3, inlX w = inlX w' := ⟨w, rfl⟩
    have hch : Classical.choose hex = w := inlX_injective (Classical.choose_spec hex).symm
    simp only [hex, ↓reduceDIte, hch, (s3Proj_mem_ball n hn sgn hw).2]

open Classical in
private noncomputable def finPE : PartialEquiv (Fin 3 → ℝ) X0 where
  toFun := fun x => if hx : x ∈ closedBall (0 : Fin 3 → ℝ) 1 then inrX ⟨x, hx⟩ else inlX pMinus
  invFun := fun q =>
    if h : ∃ z : Cube3, ‖z.1‖ < 1 ∧ q = inrX z then (Classical.choose h).1 else 0
  source := ball 0 1
  target := (fun z : Cube3 => inrX z) '' {z : Cube3 | ‖z.1‖ < 1}
  map_source' := fun x hx => by
    have hcl := ball_subset_closedBall hx
    simp only [hcl, ↓reduceDIte]
    exact ⟨⟨x, hcl⟩, mem_ball_zero_iff.mp hx, rfl⟩
  map_target' := by
    rintro _ ⟨z, hz, rfl⟩
    have hex : ∃ z' : Cube3, ‖z'.1‖ < 1 ∧ inrX z = inrX z' := ⟨z, hz, rfl⟩
    have hch : Classical.choose hex = z :=
      (inrX_inj_of_lt hz (Classical.choose_spec hex).2).symm
    simp only [hex, ↓reduceDIte, hch, mem_ball_zero_iff]; exact hz
  left_inv' := fun x hx => by
    have hcl := ball_subset_closedBall hx
    have hlt := mem_ball_zero_iff.mp hx
    have hex : ∃ z' : Cube3, ‖z'.1‖ < 1 ∧ inrX ⟨x, hcl⟩ = inrX z' := ⟨⟨x, hcl⟩, hlt, rfl⟩
    have hch : Classical.choose hex = ⟨x, hcl⟩ :=
      (inrX_inj_of_lt hlt (Classical.choose_spec hex).2).symm
    simp only [hcl, ↓reduceDIte, hex, hch]
  right_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    have hex : ∃ z' : Cube3, ‖z'.1‖ < 1 ∧ inrX z = inrX z' := ⟨z, hz, rfl⟩
    have hch : Classical.choose hex = z :=
      (inrX_inj_of_lt hz (Classical.choose_spec hex).2).symm
    simp only [hex, ↓reduceDIte, hch, z.2]

private noncomputable def x0Map : (n : ℕ) → x0Cell n → PartialEquiv (Fin n → ℝ) X0
  | 0, b => s3PE 0 (by omega) b
  | 1, b => s3PE 1 (by omega) b
  | 2, b => s3PE 2 (by omega) b
  | 3, some b => s3PE 3 (by omega) b
  | 3, none => finPE
  | _ + 4, e => e.elim

private lemma inlX_isClosedEmbedding : IsClosedEmbedding inlX :=
  continuous_inlX.isClosedEmbedding inlX_injective

private lemma s3PE_symm_continuousOn (n : ℕ) (hn : n < 4) (sgn : Bool) :
    ContinuousOn (s3PE n hn sgn).symm (s3PE n hn sgn).target := by
  classical
  have hpc : Continuous (s3Proj n hn) :=
    (continuous_fromEucl n).comp
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (by fun_prop))
  have hsub : ContinuousOn (s3PE n hn sgn).symm (range inlX) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let eS3 : S3 ≃ₜ range inlX := inlX_isClosedEmbedding.isEmbedding.toHomeomorph
    refine (hpc.comp eS3.symm.continuous).congr fun ⟨_, w, rfl⟩ => ?_
    have hex : ∃ w' : S3, inlX w = inlX w' := ⟨w, rfl⟩
    have hch : Classical.choose hex = w := inlX_injective (Classical.choose_spec hex).symm
    have hes : eS3.symm ⟨inlX w, w, rfl⟩ = w := eS3.symm_apply_apply w
    show s3Proj n hn (eS3.symm ⟨inlX w, w, rfl⟩) = (s3PE n hn sgn).symm (inlX w)
    rw [hes]; change _ = dite _ _ _; simp [hex, hch]
  exact hsub.mono (image_subset_range _ _)

private lemma finPE_symm_continuousOn : ContinuousOn finPE.symm finPE.target := by
  classical
  rw [continuousOn_iff_continuous_domRestrict, continuous_def]
  intro U hU
  let V : Set Cube3 := {z : Cube3 | ‖z.1‖ < 1 ∧ z.1 ∈ U}
  have hV : IsOpen V := (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
    |>.inter (hU.preimage continuous_subtype_val)
  obtain ⟨W, hW, _, hpD⟩ := isOpen_of_compat ∅ V isOpen_empty hV
    (fun z hz => by simp [V, hz])
  convert hW.preimage (continuous_subtype_val : Continuous (Subtype.val : finPE.target → X0)) using 1
  ext ⟨_, z, hz, rfl⟩
  have hex : ∃ z' : Cube3, ‖z'.1‖ < 1 ∧ inrX z = inrX z' := ⟨z, hz, rfl⟩
  have hch : Classical.choose hex = z :=
    (inrX_inj_of_lt hz (Classical.choose_spec hex).2).symm
  show (finPE.symm (inrX z)) ∈ U ↔ z ∈ inrX ⁻¹' W
  rw [hpD]; change dite _ _ _ ∈ U ↔ z ∈ V
  have hz' : ‖z.1‖ < 1 := hz
  simp [hex, hch, V, hz']

private lemma s3_open_subset_map (m : ℕ) (hm : m < 4) (sgn : Bool) :
    inlX '' s3OpenSet m hm sgn ⊆ (s3PE m hm sgn) '' closedBall 0 1 := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hb, heq⟩ := s3Proj_mem_ball m hm sgn hw
  exact ⟨s3Proj m hm w, ball_subset_closedBall hb, congr_arg inlX heq⟩

private lemma x0_eventually_empty : ∀ᶠ n in atTop, IsEmpty (x0Cell n) :=
  Filter.eventually_atTop.mpr ⟨4, fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact inferInstanceAs (IsEmpty PEmpty)⟩

private lemma x0_finite_cell (n : ℕ) : _root_.Finite (x0Cell n) := by
  match n with
  | 0 | 1 | 2 => exact inferInstanceAs (_root_.Finite Bool)
  | 3 => exact inferInstanceAs (_root_.Finite (Option Bool))
  | _ + 4 => exact inferInstanceAs (_root_.Finite PEmpty)

private lemma x0_source_eq (n : ℕ) (i : x0Cell n) : (x0Map n i).source = ball 0 1 := by
  match n, i with
  | 0, _ | 1, _ | 2, _ | 3, some _ | 3, none => rfl
  | _ + 4, e => exact e.elim

private lemma x0_contOn (n : ℕ) (i : x0Cell n) :
    ContinuousOn (x0Map n i) (closedBall 0 1) := by
  match n, i with
  | 0, b => exact continuous_inlX.comp_continuousOn (s3Hemi_continuousOn 0 _ b)
  | 1, b => exact continuous_inlX.comp_continuousOn (s3Hemi_continuousOn 1 _ b)
  | 2, b => exact continuous_inlX.comp_continuousOn (s3Hemi_continuousOn 2 _ b)
  | 3, some b => exact continuous_inlX.comp_continuousOn (s3Hemi_continuousOn 3 _ b)
  | 3, none =>
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_inrX.congr fun z => by
      show inrX z = finPE z.1; change inrX z = dite _ _ _; simp [z.2]
  | _ + 4, e => exact e.elim

private lemma x0_contOn_symm (n : ℕ) (i : x0Cell n) :
    ContinuousOn (x0Map n i).symm (x0Map n i).target := by
  match n, i with
  | 0, b => exact s3PE_symm_continuousOn 0 _ b
  | 1, b => exact s3PE_symm_continuousOn 1 _ b
  | 2, b => exact s3PE_symm_continuousOn 2 _ b
  | 3, some b => exact s3PE_symm_continuousOn 3 _ b
  | 3, none => exact finPE_symm_continuousOn
  | _ + 4, e => exact e.elim

private lemma x0_pairwiseDisjoint :
    (univ : Set (Σ n, x0Cell n)).PairwiseDisjoint
      (fun ni => x0Map ni.1 ni.2 '' ball 0 1) := by
  have hs3_disj : ∀ (n₁ : ℕ) (h1 : n₁ < 4) (b₁ : Bool) (n₂ : ℕ) (h2 : n₂ < 4) (b₂ : Bool),
      n₁ ≠ n₂ ∨ b₁ ≠ b₂ →
      Disjoint (inlX '' s3OpenSet n₁ h1 b₁) (inlX '' s3OpenSet n₂ h2 b₂) := by
    intro n₁ h1 b₁ n₂ h2 b₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w, hw1, rfl⟩ ⟨w', hw2, heq⟩
    obtain rfl := inlX_injective heq
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · have hz := hw1.2 ⟨n₂, h2⟩ hlt
      have hs := hw2.1; cases b₂ <;> simp [hz] at hs
    · have hb : b₁ ≠ b₂ := hne.resolve_left (fun h => h rfl)
      have hs1 := hw1.1; have hs2 := hw2.1
      cases b₁ <;> cases b₂ <;> simp_all <;> linarith
    · have hz := hw2.2 ⟨n₁, h1⟩ hgt
      have hs := hw1.1; cases b₁ <;> simp [hz] at hs
  have hfin_disj : ∀ (n : ℕ) (hn : n < 4) (b : Bool),
      Disjoint (inlX '' s3OpenSet n hn b) (finPE '' ball 0 1) := by
    classical
    intro n hn b
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w, _, rfl⟩ ⟨x, hx, heq⟩
    have hcl := ball_subset_closedBall hx
    change dite _ _ _ = inlX w at heq
    simp only [hcl, ↓reduceDIte] at heq
    obtain ⟨hn1, _⟩ := inrX_eq_inlX_iff.mp heq
    have hlt1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    linarith
  have himg : ∀ (n : ℕ) (hn : n < 4) (b : Bool),
      s3PE n hn b '' ball 0 1 ⊆ inlX '' s3OpenSet n hn b :=
    fun n hn b => by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, s3Hemi_mem_open n hn b hx, rfl⟩
  rintro ⟨n₁, i₁⟩ _ ⟨n₂, i₂⟩ _ hne
  show Disjoint (x0Map n₁ i₁ '' ball 0 1) (x0Map n₂ i₂ '' ball 0 1)
  match n₁, i₁, n₂, i₂ with
  | 0, b₁, 0, b₂ =>
    exact (hs3_disj 0 _ b₁ 0 _ b₂ (Or.inr fun h => hne (by subst h; rfl))).mono
      (himg 0 _ b₁) (himg 0 _ b₂)
  | 1, b₁, 1, b₂ =>
    exact (hs3_disj 1 _ b₁ 1 _ b₂ (Or.inr fun h => hne (by subst h; rfl))).mono
      (himg 1 _ b₁) (himg 1 _ b₂)
  | 2, b₁, 2, b₂ =>
    exact (hs3_disj 2 _ b₁ 2 _ b₂ (Or.inr fun h => hne (by subst h; rfl))).mono
      (himg 2 _ b₁) (himg 2 _ b₂)
  | 3, some b₁, 3, some b₂ =>
    exact (hs3_disj 3 _ b₁ 3 _ b₂ (Or.inr fun h => hne (by subst h; rfl))).mono
      (himg 3 _ b₁) (himg 3 _ b₂)
  | 0, b₁, 1, b₂ => exact (hs3_disj 0 _ b₁ 1 _ b₂ (by omega)).mono (himg 0 _ b₁) (himg 1 _ b₂)
  | 0, b₁, 2, b₂ => exact (hs3_disj 0 _ b₁ 2 _ b₂ (by omega)).mono (himg 0 _ b₁) (himg 2 _ b₂)
  | 0, b₁, 3, some b₂ => exact (hs3_disj 0 _ b₁ 3 _ b₂ (by omega)).mono (himg 0 _ b₁) (himg 3 _ b₂)
  | 1, b₁, 0, b₂ => exact (hs3_disj 1 _ b₁ 0 _ b₂ (by omega)).mono (himg 1 _ b₁) (himg 0 _ b₂)
  | 1, b₁, 2, b₂ => exact (hs3_disj 1 _ b₁ 2 _ b₂ (by omega)).mono (himg 1 _ b₁) (himg 2 _ b₂)
  | 1, b₁, 3, some b₂ => exact (hs3_disj 1 _ b₁ 3 _ b₂ (by omega)).mono (himg 1 _ b₁) (himg 3 _ b₂)
  | 2, b₁, 0, b₂ => exact (hs3_disj 2 _ b₁ 0 _ b₂ (by omega)).mono (himg 2 _ b₁) (himg 0 _ b₂)
  | 2, b₁, 1, b₂ => exact (hs3_disj 2 _ b₁ 1 _ b₂ (by omega)).mono (himg 2 _ b₁) (himg 1 _ b₂)
  | 2, b₁, 3, some b₂ => exact (hs3_disj 2 _ b₁ 3 _ b₂ (by omega)).mono (himg 2 _ b₁) (himg 3 _ b₂)
  | 3, some b₁, 0, b₂ => exact (hs3_disj 3 _ b₁ 0 _ b₂ (by omega)).mono (himg 3 _ b₁) (himg 0 _ b₂)
  | 3, some b₁, 1, b₂ => exact (hs3_disj 3 _ b₁ 1 _ b₂ (by omega)).mono (himg 3 _ b₁) (himg 1 _ b₂)
  | 3, some b₁, 2, b₂ => exact (hs3_disj 3 _ b₁ 2 _ b₂ (by omega)).mono (himg 3 _ b₁) (himg 2 _ b₂)
  | 0, b, 3, none => exact (hfin_disj 0 _ b).mono_left (himg 0 _ b)
  | 1, b, 3, none => exact (hfin_disj 1 _ b).mono_left (himg 1 _ b)
  | 2, b, 3, none => exact (hfin_disj 2 _ b).mono_left (himg 2 _ b)
  | 3, some b, 3, none => exact (hfin_disj 3 _ b).mono_left (himg 3 _ b)
  | 3, none, 0, b => exact ((hfin_disj 0 _ b).mono_left (himg 0 _ b)).symm
  | 3, none, 1, b => exact ((hfin_disj 1 _ b).mono_left (himg 1 _ b)).symm
  | 3, none, 2, b => exact ((hfin_disj 2 _ b).mono_left (himg 2 _ b)).symm
  | 3, none, 3, some b => exact ((hfin_disj 3 _ b).mono_left (himg 3 _ b)).symm
  | 3, none, 3, none => exact False.elim (hne rfl)
  | _ + 4, e, _, _ => exact e.elim
  | _, _, _ + 4, e => exact e.elim

private lemma inlX_mem_skel (k : ℕ) (hk : k ≤ 4) {w : S3}
    (hz : ∀ j : Fin 4, k ≤ j.1 → w.1 (cPerm j) = 0) :
    inlX w ∈ ⋃ (m < k) (j : x0Cell m), x0Map m j '' closedBall 0 1 := by
  obtain ⟨m, hm, sgn, hmem⟩ := s3_mem_cell w hk hz
  have hm4 : m < 4 := by omega
  have hcl : inlX w ∈ s3PE m hm4 sgn '' closedBall 0 1 :=
    s3_open_subset_map m hm4 sgn ⟨w, hmem, rfl⟩
  simp only [mem_iUnion]
  match m with
  | 0 => exact ⟨0, hm, sgn, hcl⟩
  | 1 => exact ⟨1, hm, sgn, hcl⟩
  | 2 => exact ⟨2, hm, sgn, hcl⟩
  | 3 => exact ⟨3, hm, some sgn, hcl⟩
  | _ + 4 => omega

private lemma x0_mapsTo (n : ℕ) (i : x0Cell n) :
    MapsTo (x0Map n i) (sphere 0 1)
      (⋃ (m < n) (j : x0Cell m), x0Map m j '' closedBall 0 1) := by
  have hs3 : ∀ (k : ℕ) (hk : k < 4) (b : Bool),
      MapsTo (s3PE k hk b) (sphere 0 1)
        (⋃ (m < k) (j : x0Cell m), x0Map m j '' closedBall 0 1) := by
    intro k hk b x hx
    have hn1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hr0 : (if b then (1 : ℝ) else -1) * √(max 0 (1 - ‖toEucl k x‖ ^ 2)) = 0 := by
      simp [norm_toEucl, hn1]
    refine inlX_mem_skel k hk.le fun j hj => ?_
    match k, hk with
    | 0, _ => fin_cases j <;> simp [s3Hemi, s3HemiVec, hn1.le, cPerm, mkE4, hr0]
    | 1, _ => fin_cases j <;> simp_all [s3Hemi, s3HemiVec, cPerm, mkE4]
    | 2, _ => fin_cases j <;> simp_all [s3Hemi, s3HemiVec, cPerm, mkE4]
    | 3, _ => fin_cases j <;> simp_all [s3Hemi, s3HemiVec, cPerm, mkE4]
  match n, i with
  | 0, b => exact hs3 0 _ b
  | 1, b => exact hs3 1 _ b
  | 2, b => exact hs3 2 _ b
  | 3, some b => exact hs3 3 _ b
  | 3, none =>
    classical
    intro x hx
    have hcl := sphere_subset_closedBall hx
    have hn1 := mem_sphere_zero_iff_norm.mp hx
    have hf : finPE x = inlX (ψ ⟨x, hcl⟩) := by
      change dite _ _ _ = _; simp only [hcl, ↓reduceDIte]
      exact inrX_eq_inlX (z := ⟨x, hcl⟩) hn1
    show finPE x ∈ _; rw [hf]
    refine inlX_mem_skel 3 (by omega) fun j hj => ?_
    have h3 : j = 3 := by omega
    subst h3; exact SigSet_subset_S2eq (ψ_mem_SigSet ⟨x, hcl⟩)
  | _ + 4, e => exact e.elim

private lemma x0_union : ⋃ (n : ℕ) (j : x0Cell n), x0Map n j '' closedBall 0 1 = univ := by
  classical
  refine eq_univ_of_forall fun q => ?_
  rcases Quotient.exists_rep q with ⟨w | z, rfl⟩
  · have := inlX_mem_skel 4 le_rfl (w := w) (fun j hj => by omega)
    simp only [mem_iUnion] at this ⊢
    rcases this with ⟨m, _, j, hj⟩
    exact ⟨m, j, hj⟩
  · simp only [mem_iUnion]
    refine ⟨3, none, z.1, z.2, ?_⟩
    show finPE z.1 = inrX z; change dite _ _ _ = _; simp [z.2]

private noncomputable instance instCWX0 : Topology.CWComplex (univ : Set X0) :=
  Topology.CWComplex.mkFinite univ x0Cell x0Map x0_eventually_empty x0_finite_cell
    x0_source_eq x0_contOn x0_contOn_symm x0_pairwiseDisjoint x0_mapsTo x0_union

private instance instFiniteCWX0 : Topology.CWComplex.Finite (univ : Set X0) :=
  Topology.CWComplex.finite_mkFinite univ x0Cell x0Map x0_eventually_empty x0_finite_cell
    x0_source_eq x0_contOn x0_contOn_symm x0_pairwiseDisjoint x0_mapsTo x0_union

end SpaceX0

section Rigidity

private lemma s3_local_chart (w : S3) :
    ∃ (WS : Set S3) (_ : IsOpen WS) (hw : w ∈ WS) (e : WS ≃ₜ ball (0 : E3) 1),
      (e ⟨w, hw⟩ : E3) = 0 := by
  have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hon : Orthonormal ℝ (({(3 : Fin 4)} : Set (Fin 4)).domRestrict (fun _ : Fin 4 => w.1)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj; subst hi hj
    show @inner ℝ E4 _ w.1 w.1 = 1
    rw [real_inner_self_eq_norm_sq, hw1, one_pow]
  have hfr : Module.finrank ℝ E4 = Fintype.card (Fin 4) := finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hfr
  have hb3 : b 3 = w.1 := hb 3 (mem_singleton 3)
  let WS : Set S3 := {u : S3 | 0 < @inner ℝ E4 _ w.1 u.1}
  have hWS : IsOpen WS :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hwWS : w ∈ WS := by
    show 0 < @inner ℝ E4 _ w.1 w.1; rw [real_inner_self_eq_norm_sq, hw1]; norm_num
  let fwdVec : S3 → E3 := fun u =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i : Fin 3 => @inner ℝ E4 _ (b i.castSucc) u.1
  have hfwd_sq : ∀ u : S3, ‖fwdVec u‖ ^ 2 + (@inner ℝ E4 _ w.1 u.1) ^ 2 = 1 := by
    intro u
    have h1 : ‖fwdVec u‖ ^ 2 = ∑ i : Fin 3, (@inner ℝ E4 _ (b i.castSucc) u.1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      simp [fwdVec]
    have h2 := b.sum_sq_norm_inner_right u.1
    rw [Fin.sum_univ_castSucc] at h2
    have hlast : b (Fin.last 3) = w.1 := hb3
    simp only [Real.norm_eq_abs, sq_abs, mem_sphere_zero_iff_norm.mp u.2, hlast, one_pow] at h2
    linarith
  have hfwd_mem : ∀ u : WS, fwdVec u.1 ∈ ball (0 : E3) 1 := fun u => by
    rw [mem_ball_zero_iff]
    have hpos : 0 < (@inner ℝ E4 _ w.1 u.1.1) ^ 2 := sq_pos_of_pos u.2
    nlinarith [hfwd_sq u.1, norm_nonneg (fwdVec u.1)]
  let bwdVec : E3 → E4 := fun y =>
    (∑ i : Fin 3, y i • b i.castSucc) + √(max 0 (1 - ‖y‖ ^ 2)) • b 3
  have hbwd_inner : ∀ (y : E3) (j : Fin 4),
      @inner ℝ E4 _ (b j) (bwdVec y) =
        @Fin.snoc 3 (fun _ => ℝ) (fun i : Fin 3 => y i) (√(max 0 (1 - ‖y‖ ^ 2))) j := by
    intro y j
    have honb := orthonormal_iff_ite.mp b.orthonormal
    simp only [bwdVec, inner_add_right, inner_sum, inner_smul_right, honb]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hne : ∀ k : Fin 3, Fin.last 3 ≠ k.castSucc := fun k => (Fin.castSucc_lt_last k).ne'
      simp only [Fin.snoc_last, show (3 : Fin 4) = Fin.last 3 from rfl, ↓reduceIte, mul_one]
      have hs0 : ∑ x : Fin 3, y x * (if Fin.last 3 = x.castSucc then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [if_neg (hne k), mul_zero]
      linarith
    · have hne : i.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last i).ne
      simp [Fin.snoc_castSucc, hne, Fin.castSucc_inj]
  have hbwd_s3 : ∀ y : ball (0 : E3) 1, bwdVec y.1 ∈ sphere (0 : E4) 1 := fun y => by
    have hylt : ‖y.1‖ < 1 := mem_ball_zero_iff.mp y.2
    have h1 : 0 ≤ 1 - ‖y.1‖ ^ 2 := by nlinarith [norm_nonneg y.1]
    have hnorm := b.sum_sq_norm_inner_right (bwdVec y.1)
    simp only [Real.norm_eq_abs, sq_abs, hbwd_inner] at hnorm
    rw [Fin.sum_univ_castSucc] at hnorm
    simp only [Fin.snoc_castSucc, Fin.snoc_last, max_eq_right h1, Real.sq_sqrt h1] at hnorm
    have hys : ‖y.1‖ ^ 2 = ∑ i : Fin 3, y.1 i ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]; simp
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖bwdVec y.1‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (bwdVec y.1)]
  have hbwd_ws : ∀ y : ball (0 : E3) 1, (⟨bwdVec y.1, hbwd_s3 y⟩ : S3) ∈ WS := fun y => by
    show 0 < @inner ℝ E4 _ w.1 (bwdVec y.1)
    rw [← hb3, hbwd_inner]; simp only [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
    have hylt : ‖y.1‖ < 1 := mem_ball_zero_iff.mp y.2
    exact Real.sqrt_pos.mpr (lt_max_of_lt_right (by nlinarith [norm_nonneg y.1]))
  have hfwd_c : Continuous fwdVec :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun i => continuous_const.inner continuous_subtype_val)
  have hbwd_c : Continuous bwdVec := by
    have hco : ∀ i : Fin 3, Continuous (fun y : E3 => y i) :=
      fun i => (continuous_apply i).comp
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.continuous
    refine (continuous_finsetSum _ fun i _ => (hco i).smul continuous_const).add ?_
    exact (Real.continuous_sqrt.comp
      (continuous_const.max (continuous_const.sub (continuous_norm.pow 2)))).smul continuous_const
  let e : WS ≃ₜ ball (0 : E3) 1 := {
    toFun := fun u => ⟨fwdVec u.1, hfwd_mem u⟩
    invFun := fun y => ⟨⟨bwdVec y.1, hbwd_s3 y⟩, hbwd_ws y⟩
    left_inv := fun u => by
      ext1; ext1
      apply b.repr.injective; ext j; simp only [OrthonormalBasis.repr_apply_apply]
      rw [hbwd_inner]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
        have hpos : 0 < @inner ℝ E4 _ w.1 u.1.1 := u.2
        have h1 : 1 - ‖fwdVec u.1‖ ^ 2 = (@inner ℝ E4 _ w.1 u.1.1) ^ 2 := by
          linarith [hfwd_sq u.1]
        rw [h1, max_eq_right (sq_nonneg _), Real.sqrt_sq hpos.le, show Fin.last 3 = (3 : Fin 4) from rfl, hb3]
      · simp [Fin.snoc_castSucc, fwdVec]
    right_inv := fun y => by
      ext i
      have := hbwd_inner y.1 i.castSucc
      simpa [fwdVec, Fin.snoc_castSucc] using this
    continuous_toFun := Continuous.subtype_mk (hfwd_c.comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk
      (Continuous.subtype_mk (hbwd_c.comp continuous_subtype_val) _) _
  }
  refine ⟨WS, hWS, hwWS, e, ?_⟩
  ext i
  change @inner ℝ E4 _ (b i.castSucc) w.1 = 0
  have hne : i.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last i).ne
  rw [← hb3, orthonormal_iff_ite.mp b.orthonormal, if_neg hne]

private lemma r3_ball_punctured_pathConnected {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : E3) r \ {0}) := by
  have he1_norm : ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0] : E3)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  let p0 : E3 := (r / 2) • ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0] : E3)
  have hp0 : p0 ∈ ball (0 : E3) r \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, he1_norm, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · intro h
      have := congr_arg norm h
      rw [norm_smul, he1_norm, mul_one, norm_zero, Real.norm_eq_abs, abs_of_pos (half_pos hr)] at this
      linarith
  refine ⟨p0, hp0, fun y hy => ?_⟩
  have seg : ∀ a b : E3, a ∈ ball (0 : E3) r \ {0} → b ∈ ball (0 : E3) r \ {0} →
      (∀ t : I, (1 - (t : ℝ)) • a + (t : ℝ) • b ≠ 0) →
      JoinedIn (ball (0 : E3) r \ {0}) a b := by
    intro a b ha hb hnz
    refine ⟨{ toFun := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, fun t => ⟨?_, hnz t⟩⟩
    exact (convex_ball (0 : E3) r) ha.1 hb.1 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  obtain ⟨v, hvn, hvsp⟩ := exists_unit_not_mem_spans 1 (fun _ => p0) (fun _ => y)
  let q : E3 := (r / 2) • (-v)
  have hq : q ∈ ball (0 : E3) r \ {0} := by
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_neg, hvn, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · have := congr_arg norm h
      rw [show q = (r / 2) • (-v) from rfl, norm_smul, norm_neg, hvn, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_zero] at this
      linarith
  have hq_not : q ∉ Submodule.span ℝ ({p0, y} : Set E3) := fun h => hvsp 0 (by
    have hm := Submodule.smul_mem _ (r / 2)⁻¹ h
    rwa [show q = (r / 2) • (-v) from rfl, smul_smul, inv_mul_cancel₀ (ne_of_gt (half_pos hr)),
      one_smul] at hm)
  have hseg1 : JoinedIn (ball (0 : E3) r \ {0}) p0 q := seg p0 q hp0 hq fun t hz => by
    rcases eq_or_lt_of_le t.2.1 with ht0 | htp
    · have ht0' : (t : ℝ) = 0 := ht0.symm; rw [ht0'] at hz; simp at hz; exact hp0.2 hz
    · apply hq_not
      have h1 : (t : ℝ) • q = -((1 - (t : ℝ)) • p0) := eq_neg_of_add_eq_zero_right hz
      have h2 : q = -(((t : ℝ)⁻¹ * (1 - (t : ℝ))) • p0) := by
        simpa [smul_neg, smul_smul, inv_mul_cancel₀ (ne_of_gt htp)] using
          congr_arg ((t : ℝ)⁻¹ • ·) h1
      rw [h2]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hseg2 : JoinedIn (ball (0 : E3) r \ {0}) q y := (seg y q hy hq fun t hz => by
    rcases eq_or_lt_of_le t.2.1 with ht0 | htp
    · have ht0' : (t : ℝ) = 0 := ht0.symm; rw [ht0'] at hz; simp at hz; exact hy.2 hz
    · apply hq_not
      have h1 : (t : ℝ) • q = -((1 - (t : ℝ)) • y) := eq_neg_of_add_eq_zero_right hz
      have h2 : q = -(((t : ℝ)⁻¹ * (1 - (t : ℝ))) • y) := by
        simpa [smul_neg, smul_smul, inv_mul_cancel₀ (ne_of_gt htp)] using
          congr_arg ((t : ℝ)⁻¹ • ·) h1
      rw [h2]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))).symm
  exact hseg1.trans hseg2

private lemma s3_punctured_nhds_pathConnected (w : S3) {U : Set S3} (hU : IsOpen U) (hwU : w ∈ U) :
    ∃ W : Set S3, IsOpen W ∧ w ∈ W ∧ W ⊆ U ∧ IsPathConnected (W \ {w}) := by
  classical
  obtain ⟨WS, hWS, hwWS, e, he0⟩ := s3_local_chart w
  have hopen : IsOpen (Subtype.val '' (e.symm ⁻¹' {u : WS | u.1 ∈ U})) :=
    isOpen_ball.isOpenMap_subtype_val _
      ((hU.preimage continuous_subtype_val).preimage e.symm.continuous)
  obtain ⟨r0, hr0, hrsub⟩ := Metric.isOpen_iff.mp hopen 0 ⟨e ⟨w, hwWS⟩, by simpa using hwU, he0⟩
  let r := min r0 1
  have hr : 0 < r := lt_min hr0 zero_lt_one
  let Wsub : Set WS := e ⁻¹' {b : ball (0 : E3) 1 | b.1 ∈ ball (0 : E3) r}
  have hWsub : IsOpen Wsub := (isOpen_ball.preimage continuous_subtype_val).preimage e.continuous
  refine ⟨Subtype.val '' Wsub, hWS.isOpenMap_subtype_val _ hWsub,
    ⟨⟨w, hwWS⟩, by show (e ⟨w, hwWS⟩ : E3) ∈ ball 0 r; simp [he0, hr], rfl⟩, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨b, hb, hbeq⟩ := hrsub (ball_subset_ball (min_le_left _ _) hu)
    have : b = e u := Subtype.ext hbeq
    rw [this] at hb; simpa using hb
  · have hbr : ∀ x ∈ ball (0 : E3) r \ {0}, x ∈ ball (0 : E3) 1 :=
      fun x hx => ball_subset_ball (min_le_right _ _) hx.1
    let f : E3 → S3 := fun x =>
      if hx : x ∈ ball (0 : E3) 1 then (e.symm ⟨x, hx⟩).1 else w
    have hfc : ContinuousOn f (ball (0 : E3) r \ {0}) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun x : ↑(ball (0 : E3) r \ {0}) =>
          (e.symm ⟨x.1, hbr x.1 x.2⟩).1) :=
        continuous_subtype_val.comp (e.symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun x => hbr x.1 x.2))
      refine hc.congr fun x => ?_
      dsimp only [Set.domRestrict, f]
      rw [dif_pos (hbr x.1 x.2)]
    have himg : f '' (ball (0 : E3) r \ {0}) = (Subtype.val '' Wsub) \ {w} := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩
        have hx1 := hbr x hx
        simp only [f, hx1, ↓reduceDIte]
        refine ⟨⟨e.symm ⟨x, hx1⟩, by show (e (e.symm ⟨x, hx1⟩) : E3) ∈ ball 0 r; simpa using hx.1,
          rfl⟩, fun heq => hx.2 ?_⟩
        have : e.symm ⟨x, hx1⟩ = ⟨w, hwWS⟩ := Subtype.ext heq
        simpa [he0] using congr_arg (fun q => (e q : E3)) this
      · rintro ⟨⟨v, hv, rfl⟩, hne⟩
        have hv' : (e v : E3) ∈ ball (0 : E3) r := hv
        refine ⟨(e v).1, ⟨hv', fun h0 => hne ?_⟩, ?_⟩
        · have : e v = e ⟨w, hwWS⟩ := Subtype.ext (by rw [h0, he0])
          exact congr_arg Subtype.val (e.injective this)
        · dsimp only [f]; rw [dif_pos (e v).2]; simp
    rw [← himg]
    exact (r3_ball_punctured_pathConnected hr).image' hfc

private lemma puncturedLocSC_of_not_SigSet {q : X0} (hq : q ∉ inlX '' SigSet) :
    PuncturedLocSC q := by
  have hrep : (∃ w : S3, w ∉ SigSet ∧ q = inlX w) ∨ (∃ z : Cube3, ‖z.1‖ < 1 ∧ q = inrX z) := by
    rcases Quotient.exists_rep q with ⟨w | z, rfl⟩
    · exact Or.inl ⟨w, fun hw => hq ⟨w, hw, rfl⟩, rfl⟩
    · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp z.2) with heq | hlt
      · exact False.elim (hq ⟨ψ z, ψ_mem_SigSet z, (inrX_eq_inlX heq).symm⟩)
      · exact Or.inr ⟨z, hlt, rfl⟩
  rcases hrep with ⟨w, hwS, rfl⟩ | ⟨z, hz, rfl⟩
  · obtain ⟨WS, hWS, hwWS, e, he0⟩ := s3_local_chart w
    have hU : IsOpen (WS \ SigSet) := hWS.sdiff isClosed_SigSet
    obtain ⟨W, hW, _, hpD⟩ := isOpen_of_compat (WS \ SigSet) ∅ hU isOpen_empty
      (fun z _ => by simp [ψ_mem_SigSet z])
    have hopen : IsOpen (Subtype.val '' (e.symm ⁻¹' {u : WS | u.1 ∉ SigSet})) :=
      isOpen_ball.isOpenMap_subtype_val _
        ((isClosed_SigSet.isOpen_compl.preimage continuous_subtype_val).preimage e.symm.continuous)
    obtain ⟨r0, hr0, hrsub⟩ := Metric.isOpen_iff.mp hopen 0
      ⟨e ⟨w, hwWS⟩, by simpa using hwS, he0⟩
    let r := min r0 1
    have hr : 0 < r := lt_min hr0 zero_lt_one
    let US : Set S3 := Subtype.val '' (e ⁻¹' {b : ball (0 : E3) 1 | b.1 ∈ ball (0 : E3) r})
    have hUS_open : IsOpen US := hWS.isOpenMap_subtype_val _
      ((isOpen_ball.preimage continuous_subtype_val).preimage e.continuous)
    have hUS_disj : ∀ u ∈ US, u ∉ SigSet := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨b, hb, hbeq⟩ := hrsub (ball_subset_ball (min_le_left _ _) hu)
      have : b = e u := Subtype.ext hbeq
      rw [this] at hb; simpa using hb
    obtain ⟨WX, hWX, hpSX, hpDX⟩ := isOpen_of_compat US ∅ hUS_open isOpen_empty
      (fun z _ => ⟨False.elim, fun h => hUS_disj (ψ z) h (ψ_mem_SigSet z)⟩)
    have hwWX : inlX w ∈ WX := by
      change w ∈ inlX ⁻¹' WX; rw [hpSX]
      exact ⟨⟨w, hwWS⟩, by show (e ⟨w, hwWS⟩ : E3) ∈ ball 0 r; simp [he0, hr], rfl⟩
    have hWX_eq : WX = inlX '' US := by
      ext p; constructor
      · intro hp
        rcases Quotient.exists_rep p with ⟨u | u, rfl⟩
        · exact ⟨u, by change u ∈ inlX ⁻¹' WX at hp; rwa [hpSX] at hp, rfl⟩
        · have : u ∈ inrX ⁻¹' WX := hp; rw [hpDX] at this; exact this.elim
      · rintro ⟨u, hu, rfl⟩; change u ∈ inlX ⁻¹' WX; rwa [hpSX]
    let bwdX : ball (0 : E3) r → WX := fun y =>
      let y1 : ball (0 : E3) 1 := ⟨y.1, ball_subset_ball (min_le_right _ _) y.2⟩
      ⟨inlX (e.symm y1).1, by
        rw [hWX_eq]; refine ⟨(e.symm y1).1, ⟨e.symm y1, ?_, rfl⟩, rfl⟩
        show (e (e.symm y1) : E3) ∈ ball 0 r; simp [y1]⟩
    have hbwd_c : Continuous bwdX := Continuous.subtype_mk
      (continuous_inlX.comp (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)))) _
    have hbwd_bij : Function.Bijective bwdX := by
      refine ⟨fun y₁ y₂ h => ?_, fun ⟨p, hp⟩ => ?_⟩
      · have h1 := inlX_injective (congr_arg Subtype.val h)
        have h2 := e.symm.injective (Subtype.ext h1)
        exact Subtype.ext (congr_arg (fun q : ball (0 : E3) 1 => q.1) h2)
      · rw [hWX_eq] at hp
        rcases hp with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hu' : (e u : E3) ∈ ball (0 : E3) r := hu
        refine ⟨⟨(e u).1, hu'⟩, Subtype.ext ?_⟩
        change inlX (e.symm (e u)).1 = inlX u.1; simp
    have hbwd_open : IsOpenMap bwdX := by
      intro A hA
      have hA1 : IsOpen (Subtype.val '' A : Set E3) := isOpen_ball.isOpenMap_subtype_val _ hA
      let AS : Set S3 := Subtype.val '' (e ⁻¹' {b : ball (0 : E3) 1 | b.1 ∈ Subtype.val '' A})
      have hAS : IsOpen AS := hWS.isOpenMap_subtype_val _
        ((hA1.preimage continuous_subtype_val).preimage e.continuous)
      have hAS_sub : AS ⊆ US := by
        rintro _ ⟨u, ⟨y, _, hyeq⟩, rfl⟩
        exact ⟨u, by show (e u : E3) ∈ ball 0 r; rw [← hyeq]; exact y.2, rfl⟩
      obtain ⟨AX, hAX, hASp, hADp⟩ := isOpen_of_compat AS ∅ hAS isOpen_empty
        (fun z _ => ⟨False.elim, fun h => hUS_disj _ (hAS_sub h) (ψ_mem_SigSet z)⟩)
      convert hAX.preimage (continuous_subtype_val : Continuous (Subtype.val : WX → X0)) using 1
      ext ⟨p, hp⟩; constructor
      · rintro ⟨y, hy, heq⟩
        have hpeq : p = (bwdX y).1 := (congr_arg Subtype.val heq).symm
        show p ∈ AX; rw [hpeq]
        let y1 : ball (0 : E3) 1 := ⟨y.1, ball_subset_ball (min_le_right _ _) y.2⟩
        change (e.symm y1).1 ∈ inlX ⁻¹' AX; rw [hASp]
        exact ⟨e.symm y1, ⟨y, hy, by simp [y1]⟩, rfl⟩
      · intro hpA
        rw [hWX_eq] at hp; rcases hp with ⟨u, _, rfl⟩
        change u ∈ inlX ⁻¹' AX at hpA; rw [hASp] at hpA
        rcases hpA with ⟨v, ⟨y, hy, hyeq⟩, rfl⟩
        refine ⟨y, hy, Subtype.ext ?_⟩
        have : (⟨y.1, ball_subset_ball (min_le_right _ _) y.2⟩ : ball (0 : E3) 1) = e v :=
          Subtype.ext hyeq
        change inlX (e.symm _).1 = inlX v.1; rw [this, e.symm_apply_apply]
    let eqvX := Equiv.ofBijective bwdX hbwd_bij
    let chart : WX ≃ₜ ball (0 : E3) r := {
      toEquiv := eqvX.symm
      continuous_toFun := continuous_def.mpr fun A hA => by
        convert hbwd_open A hA using 1
        ext q; exact ⟨fun h => ⟨eqvX.symm q, h, eqvX.apply_symm_apply q⟩,
          by rintro ⟨y, hy, rfl⟩; change eqvX.symm (eqvX y) ∈ A; rwa [eqvX.symm_apply_apply]⟩
      continuous_invFun := hbwd_c
    }
    refine puncturedLocSC_of_chart WX hWX hwWX r hr chart ?_
    have h0r : (0 : E3) ∈ ball (0 : E3) r := mem_ball_zero_iff.mpr (by simpa using hr)
    have hb0 : bwdX ⟨0, h0r⟩ = ⟨inlX w, hwWX⟩ := by
      apply Subtype.ext
      have h0e : (⟨0, ball_subset_ball (min_le_right _ _) h0r⟩ :
          ball (0 : E3) 1) = e ⟨w, hwWS⟩ := Subtype.ext he0.symm
      change inlX (e.symm _).1 = inlX w; rw [h0e, e.symm_apply_apply]
    have hch : chart ⟨inlX w, hwWX⟩ = ⟨0, h0r⟩ := by
      rw [← hb0]; exact eqvX.symm_apply_apply ⟨0, h0r⟩
    exact congr_arg Subtype.val hch
  · let r : ℝ := (1 - ‖z.1‖) / 2
    have hr : 0 < r := by positivity
    let toL : (Fin 3 → ℝ) → E3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    have hle_norm : ∀ v : Fin 3 → ℝ, ‖v‖ ≤ ‖toL v‖ := fun v =>
      pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr fun i => by
        have : v i ^ 2 ≤ ∑ j : Fin 3, v j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        have hns : ‖toL v‖ ^ 2 = ∑ j : Fin 3, v j ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
          simp [toL]
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩
    have hsub_lt : ∀ v : Fin 3 → ℝ, ‖toL (v - z.1)‖ < r → ‖v‖ < 1 := fun v hv => by
      have h1 := (norm_sub_norm_le v z.1).trans ((hle_norm _).trans hv.le)
      have h2 : r = (1 - ‖z.1‖) / 2 := rfl
      linarith
    let UD : Set Cube3 := {u : Cube3 | ‖toL (u.1 - z.1)‖ < r}
    have htoLc : Continuous toL :=
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
    have hUD : IsOpen UD := isOpen_lt
      (continuous_norm.comp (htoLc.comp (continuous_subtype_val.sub continuous_const)))
      continuous_const
    obtain ⟨WX, hWX, hpSX, hpDX⟩ := isOpen_of_compat ∅ UD isOpen_empty hUD
      (fun u hu => ⟨fun h => by linarith [hsub_lt u.1 h], False.elim⟩)
    have hzWX : inrX z ∈ WX := by
      change z ∈ inrX ⁻¹' WX; rw [hpDX]; show ‖toL (z.1 - z.1)‖ < r; simp [toL, hr]
    let bwdD : ball (0 : E3) r → WX := fun y =>
      let v : Fin 3 → ℝ := z.1 + WithLp.equiv 2 (Fin 3 → ℝ) y.1
      have hv : ‖v‖ < 1 := hsub_lt v (by simpa [v, toL] using mem_ball_zero_iff.mp y.2)
      ⟨inrX ⟨v, mem_closedBall_zero_iff.mpr hv.le⟩, by
        change (⟨v, _⟩ : Cube3) ∈ inrX ⁻¹' WX; rw [hpDX]
        show ‖toL (v - z.1)‖ < r; simpa [v, toL] using mem_ball_zero_iff.mp y.2⟩
    have hbwd_c : Continuous bwdD := Continuous.subtype_mk
      (continuous_inrX.comp (Continuous.subtype_mk (continuous_const.add
        ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.continuous.comp
          continuous_subtype_val)) _)) _
    have hbwd_bij : Function.Bijective bwdD := by
      refine ⟨fun y₁ y₂ h => ?_, fun ⟨p, hp⟩ => ?_⟩
      · have hv1 : ‖z.1 + WithLp.equiv 2 (Fin 3 → ℝ) y₁.1‖ < 1 :=
          hsub_lt _ (by simpa [toL] using mem_ball_zero_iff.mp y₁.2)
        have heq := congr_arg Subtype.val (inrX_inj_of_lt hv1 (congr_arg Subtype.val h))
        dsimp only at heq
        exact Subtype.ext ((WithLp.equiv 2 (Fin 3 → ℝ)).injective (add_left_cancel heq))
      · rcases Quotient.exists_rep p with ⟨a | u, rfl⟩
        · have : a ∈ inlX ⁻¹' WX := hp; rw [hpSX] at this; exact this.elim
        · have hu : u ∈ UD := by change u ∈ inrX ⁻¹' WX at hp; rwa [hpDX] at hp
          refine ⟨⟨toL (u.1 - z.1), mem_ball_zero_iff.mpr hu⟩, Subtype.ext ?_⟩
          have huv : z.1 + WithLp.equiv 2 (Fin 3 → ℝ) (toL (u.1 - z.1)) = u.1 := by
            ext i; simp [toL]
          change inrX ⟨z.1 + WithLp.equiv 2 (Fin 3 → ℝ) (toL (u.1 - z.1)), _⟩ = inrX u
          congr 1; exact Subtype.ext huv
    have hbwd_open : IsOpenMap bwdD := by
      intro A hA
      have hA1 : IsOpen (Subtype.val '' A : Set E3) := isOpen_ball.isOpenMap_subtype_val _ hA
      let AD : Set Cube3 := {u : Cube3 | toL (u.1 - z.1) ∈ Subtype.val '' A}
      have hAD : IsOpen AD :=
        hA1.preimage (htoLc.comp (continuous_subtype_val.sub continuous_const))
      obtain ⟨AX, hAX, hASp, hADp⟩ := isOpen_of_compat ∅ AD isOpen_empty hAD
        (fun u hu => ⟨fun ⟨y, _, hy⟩ => by
          have : ‖toL (u.1 - z.1)‖ < r := by rw [← hy]; exact mem_ball_zero_iff.mp y.2
          linarith [hsub_lt u.1 this], False.elim⟩)
      convert hAX.preimage (continuous_subtype_val : Continuous (Subtype.val : WX → X0)) using 1
      ext ⟨p, hp⟩; constructor
      · rintro ⟨y, hy, heq⟩
        have hpeq : p = (bwdD y).1 := (congr_arg Subtype.val heq).symm
        show p ∈ AX; rw [hpeq]
        have hv : ‖z.1 + WithLp.equiv 2 (Fin 3 → ℝ) y.1‖ < 1 :=
          hsub_lt _ (by simpa [toL] using mem_ball_zero_iff.mp y.2)
        change (⟨z.1 + WithLp.equiv 2 (Fin 3 → ℝ) y.1, mem_closedBall_zero_iff.mpr hv.le⟩ : Cube3)
          ∈ inrX ⁻¹' AX
        rw [hADp]; exact ⟨y, hy, by simp [toL]⟩
      · intro hpA
        rcases Quotient.exists_rep p with ⟨a | u, rfl⟩
        · have : a ∈ inlX ⁻¹' AX := hpA; rw [hASp] at this; exact this.elim
        · have : u ∈ AD := by change u ∈ inrX ⁻¹' AX at hpA; rwa [hADp] at hpA
          rcases this with ⟨y, hy, hyeq⟩
          refine ⟨y, hy, Subtype.ext ?_⟩
          have huv : z.1 + WithLp.equiv 2 (Fin 3 → ℝ) y.1 = u.1 := by
            have := congr_arg (WithLp.equiv 2 (Fin 3 → ℝ)) hyeq
            rw [Equiv.apply_symm_apply] at this
            ext i; have hi := congr_fun this i; simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
          change inrX ⟨z.1 + WithLp.equiv 2 (Fin 3 → ℝ) y.1, _⟩ = inrX u
          congr 1; exact Subtype.ext huv
    let eqvD := Equiv.ofBijective bwdD hbwd_bij
    let chart : WX ≃ₜ ball (0 : E3) r := {
      toEquiv := eqvD.symm
      continuous_toFun := continuous_def.mpr fun A hA => by
        convert hbwd_open A hA using 1
        ext q; exact ⟨fun h => ⟨eqvD.symm q, h, eqvD.apply_symm_apply q⟩,
          by rintro ⟨y, hy, rfl⟩; change eqvD.symm (eqvD y) ∈ A; rwa [eqvD.symm_apply_apply]⟩
      continuous_invFun := hbwd_c
    }
    refine puncturedLocSC_of_chart WX hWX hzWX r hr chart ?_
    have h0r : (0 : E3) ∈ ball (0 : E3) r := mem_ball_zero_iff.mpr (by simpa using hr)
    have hb0 : bwdD ⟨0, h0r⟩ = ⟨inrX z, hzWX⟩ := by
      apply Subtype.ext; change inrX ⟨z.1 + 0, _⟩ = inrX z; congr 1; ext i; simp
    have hch : chart ⟨inrX z, hzWX⟩ = ⟨0, h0r⟩ := by
      rw [← hb0]; exact eqvD.symm_apply_apply ⟨0, h0r⟩
    exact congr_arg Subtype.val hch

private def sqUnit (u v : ℝ) : Circle :=
  if h : (u : ℂ) + (v : ℂ) * Complex.I = 0 then 1
  else
    let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    ⟨(z / (‖z‖ : ℂ)) ^ 2, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_pow, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.mpr h), one_pow])⟩

private lemma sqUnit_real_zero {u : ℝ} (hu : u ≠ 0) : sqUnit u 0 = 1 := by
  have hz : (u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I ≠ 0 := by simp [hu]
  have hd : sqUnit u 0 = ⟨(((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) /
      (‖(u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I‖ : ℂ)) ^ 2,
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_pow, norm_div, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.mpr hz), one_pow])⟩ := dif_neg hz
  rw [hd]; apply Circle.ext
  show (((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) /
    (‖(u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I‖ : ℂ)) ^ 2 = 1
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
  rw [div_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, sq_abs, div_self]
  exact_mod_cast pow_ne_zero 2 hu

private lemma sqUnit_polar {η : ℝ} (hη : 0 < η) (θ : ℝ) :
    sqUnit (η * cos θ) (η * sin θ) = Circle.exp (2 * θ) := by
  have heq : ((η * cos θ : ℝ) : ℂ) + ((η * sin θ : ℝ) : ℂ) * Complex.I =
      (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]; push_cast; ring
  have hnorm : ‖(η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = η := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnz : ((η * cos θ : ℝ) : ℂ) + ((η * sin θ : ℝ) : ℂ) * Complex.I ≠ 0 := by
    rw [heq]; intro h; have := congr_arg norm h; rw [hnorm, norm_zero] at this; linarith
  have hd : sqUnit (η * cos θ) (η * sin θ) =
      ⟨((((η * cos θ : ℝ) : ℂ) + ((η * sin θ : ℝ) : ℂ) * Complex.I) /
        (‖((η * cos θ : ℝ) : ℂ) + ((η * sin θ : ℝ) : ℂ) * Complex.I‖ : ℂ)) ^ 2,
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_pow, norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.mpr hnz), one_pow])⟩ := dif_neg hnz
  rw [hd]; apply Circle.ext; rw [Circle.coe_exp]
  show ((((η * cos θ : ℝ) : ℂ) + ((η * sin θ : ℝ) : ℂ) * Complex.I) /
    (‖((η * cos θ : ℝ) : ℂ) + ((η * sin θ : ℝ) : ℂ) * Complex.I‖ : ℂ)) ^ 2 =
    Complex.exp ((↑(2 * θ) : ℂ) * Complex.I)
  rw [heq, hnorm]
  have hηc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  rw [mul_div_cancel_left₀ _ hηc, sq, ← Complex.exp_add]; push_cast; congr 1; ring

private lemma continuousOn_sqUnit : ContinuousOn (fun p : ℝ × ℝ => sqUnit p.1 p.2) {(0, 0)}ᶜ := by
  have hz : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
  have hnz : ∀ p : ℝ × ℝ, p ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) →
      (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ 0 := by
    intro ⟨u, v⟩ hp h
    apply hp
    have hu : u = 0 := by simpa using congr_arg Complex.re h
    have hv : v = 0 := by simpa using congr_arg Complex.im h
    simp [hu, hv]
  rw [continuousOn_iff_continuous_domRestrict]
  have hval : Continuous (fun p : ↑({(0, 0)}ᶜ : Set (ℝ × ℝ)) =>
      (((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I) /
        (‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I‖ : ℂ)) ^ 2) := by
    refine Continuous.pow (Continuous.div (hz.comp continuous_subtype_val) ?_ fun p => ?_) 2
    · exact Complex.continuous_ofReal.comp (continuous_norm.comp (hz.comp continuous_subtype_val))
    · exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnz p.1 p.2))
  have hmk : Continuous (fun p : ↑({(0, 0)}ᶜ : Set (ℝ × ℝ)) =>
      (⟨(((p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I) /
          (‖(p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I‖ : ℂ)) ^ 2,
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_pow, norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.mpr (hnz p.1 p.2)), one_pow])⟩ : Circle)) :=
    Continuous.subtype_mk hval _
  refine hmk.congr fun p => ?_
  have hd : sqUnit p.1.1 p.1.2 = _ := dif_neg (hnz p.1 p.2)
  exact hd.symm

private lemma not_puncturedLocSC_of_isolated_fiber (w : S3) (hwp : w ≠ pMinus)
    (F : Finset ℝ) (t₀ : ℝ) (ht₀F : t₀ ∈ F) (hγt₀ : γ0 t₀ = w)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, γ0 t = w → t ∈ F)
    (δ : ℝ) (hδ : 0 < δ) (ht₀0 : δ < t₀) (ht₀1 : t₀ + δ < 1)
    (hsep : ∀ t₁ ∈ F, t₁ ≠ t₀ → 2 * δ ≤ |t₁ - t₀|) :
    ¬ PuncturedLocSC (inlX w) := by
  classical
  intro hpsc
  let Kbad : Set ℝ := Icc 0 1 \ ⋃ t₁ ∈ F, Ioo (t₁ - δ) (t₁ + δ)
  have hKcomp : IsCompact Kbad :=
    isCompact_Icc.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)
  have hKpos : ∀ t ∈ Kbad, 0 < dist (γ0 t) w := fun t ⟨ht1, ht2⟩ =>
    dist_pos.mpr fun heq => ht2 (mem_biUnion (hF t ht1 heq) ⟨by linarith, by linarith⟩)
  obtain ⟨ε, hε, hεp, hεK⟩ :
      ∃ ε > 0, ε < dist w pMinus ∧ ∀ t ∈ Kbad, ε ≤ dist (γ0 t) w := by
    have hdp : 0 < dist w pMinus := dist_pos.mpr hwp
    rcases Kbad.eq_empty_or_nonempty with hemp | hne
    · exact ⟨dist w pMinus / 2, half_pos hdp, half_lt_self hdp, fun _ h => (hemp ▸ h).elim⟩
    · obtain ⟨tm, htm, hmin⟩ := hKcomp.exists_isMinOn hne
        (continuous_γ0.dist continuous_const).continuousOn
      let ε := min (dist w pMinus / 2) (dist (γ0 tm) w)
      exact ⟨ε, lt_min (half_pos hdp) (hKpos tm htm),
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hdp),
        fun t ht => (min_le_right _ _).trans (hmin ht)⟩
  have hgap : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ0 t) w < ε → |t - t₀| < δ ∨ δ < |t - t₀| := by
    intro t ht hlt
    have hnotK : t ∉ Kbad := fun hk => not_lt_of_ge (hεK t hk) hlt
    have hmem : t ∈ ⋃ t₁ ∈ F, Ioo (t₁ - δ) (t₁ + δ) := by
      by_contra hn; exact hnotK ⟨ht, hn⟩
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨t₁, ht₁, h1, h2⟩
    by_cases heq : t₁ = t₀
    · subst heq; exact Or.inl (abs_lt.mpr ⟨by linarith, by linarith⟩)
    · have hs := hsep t₁ ht₁ heq
      have htri : |t₁ - t₀| ≤ |t₁ - t| + |t - t₀| := by
        simpa using abs_add_le (t₁ - t) (t - t₀)
      have htt : |t₁ - t| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      exact Or.inr (by linarith)
  let US : Set S3 := {u : S3 | dist u w < ε}
  let tCoord : Cube3 → ℝ := fun z => (z.1 0 + 1) / 2
  let ρCoord : Cube3 → ℝ := fun z => 1 - max |z.1 1| |z.1 2|
  have ht_mem : ∀ z : Cube3, tCoord z ∈ Icc (0 : ℝ) 1 := fun z => by
    have : |z.1 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm z.1 0 |>.trans (mem_closedBall_zero_iff.mp z.2)
    rw [abs_le] at this; exact ⟨by unfold tCoord; linarith, by unfold tCoord; linarith⟩
  let UD : Set Cube3 := {z : Cube3 | (1 / 2 : ℝ) < max |z.1 1| |z.1 2| ∧ dist (ψ z) w < ε}
  have hUD : IsOpen UD :=
    (isOpen_lt continuous_const
      ((continuous_abs.comp ((continuous_apply 1).comp continuous_subtype_val)).max
        (continuous_abs.comp ((continuous_apply 2).comp continuous_subtype_val)))).inter
      (isOpen_lt (continuous_ψ.dist continuous_const) continuous_const)
  have hbd_max : ∀ z : Cube3, ‖z.1‖ = 1 → dist (ψ z) w < ε → max |z.1 1| |z.1 2| = 1 := by
    intro z hz hlt
    have ha0 : |z.1 0| ≠ 1 := by
      intro h1
      have hpz : ψ z = pMinus := by
        rcases eq_or_eq_neg_of_abs_eq h1 with h | h
        · change γ0 ((z.1 0 + 1) / 2) = pMinus; rw [h]; norm_num
          simp only [γ0, show ¬ ((1 : ℝ) ≤ 0) by norm_num, show ¬ ((1 : ℝ) < 1 / 2) by norm_num,
            ↓reduceDIte, show ¬ ((1 : ℝ) ≤ 3 / 4) by norm_num, le_rfl, ↓reduceIte, sub_self,
            mul_zero]
          ext i; fin_cases i <;> simp [meridS, pMinus, mkE4]
        · change γ0 ((z.1 0 + 1) / 2) = pMinus; rw [h]; norm_num; simp [γ0]
      rw [hpz, dist_comm] at hlt; linarith
    have hle : ∀ i : Fin 3, |z.1 i| ≤ 1 := fun i => by
      simpa [Real.norm_eq_abs, hz] using norm_le_pi_norm z.1 i
    refine le_antisymm (max_le (hle 1) (hle 2)) ?_
    by_contra hlt; push Not at hlt
    have hlt1 : ‖z.1‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i => by
      fin_cases i
      · rw [Real.norm_eq_abs]; exact lt_of_le_of_ne (hle 0) ha0
      · rw [Real.norm_eq_abs]; exact lt_of_le_of_lt (le_max_left _ _) hlt
      · rw [Real.norm_eq_abs]; exact lt_of_le_of_lt (le_max_right _ _) hlt
    linarith
  obtain ⟨U0, hU0, hpS0, hpD0⟩ := isOpen_of_compat US UD Metric.isOpen_ball hUD fun z hz => by
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [hbd_max z hz h]; norm_num
  have hwU0 : inlX w ∈ U0 := by change w ∈ inlX ⁻¹' U0; rw [hpS0]; show dist w w < ε; simp [hε]
  let retSum : S3 ⊕ Cube3 → Circle
    | .inl _ => 1
    | .inr z => if |tCoord z - t₀| ≤ δ then sqUnit (tCoord z - t₀) (ρCoord z) else 1
  have hret_compat : ∀ a b : S3 ⊕ Cube3, attachSetoid.r a b →
      Quotient.mk attachSetoid a ∈ U0 \ {inlX w} → retSum a = retSum b := by
    have hbd1 : ∀ z : Cube3, ‖z.1‖ = 1 → inrX z ∈ U0 \ {inlX w} → retSum (.inr z) = 1 := by
      intro z hz ⟨hzU, hzne⟩
      have hzD : z ∈ UD := by change z ∈ inrX ⁻¹' U0 at hzU; rwa [hpD0] at hzU
      have hρ0 : ρCoord z = 0 := by simp [ρCoord, hbd_max z hz hzD.2]
      have htne : tCoord z - t₀ ≠ 0 := fun h0 => hzne (by
        rw [inrX_eq_inlX hz]; congr 1
        change γ0 (tCoord z) = w; rw [sub_eq_zero.mp h0, hγt₀])
      simp only [retSum]; split_ifs
      · rw [hρ0, sqUnit_real_zero htne]
      · rfl
    intro a b hab ha
    have hb : Quotient.mk attachSetoid b ∈ U0 \ {inlX w} := by rwa [← Quotient.sound hab]
    cases a <;> cases b <;> change attachRel _ _ at hab <;> dsimp only [attachRel] at hab
    · rfl
    · exact (hbd1 _ hab.1 hb).symm
    · exact hbd1 _ hab.1 ha
    · rcases hab with rfl | ⟨h1, h2, _⟩
      · rfl
      · rw [hbd1 _ h1 ha, hbd1 _ h2 hb]
  let ret' : X0 → Circle := Quotient.lift
    (fun a => if Quotient.mk attachSetoid a ∈ U0 \ {inlX w} then retSum a else 1)
    (fun a b hab => by
      have heq : Quotient.mk attachSetoid a = Quotient.mk attachSetoid b := Quotient.sound hab
      by_cases h : Quotient.mk attachSetoid a ∈ U0 \ {inlX w}
      · rw [if_pos h, if_pos (heq ▸ h)]; exact hret_compat a b hab h
      · rw [if_neg h, if_neg (heq ▸ h)])
  have hret_cont : ContinuousOn ret' (U0 \ {inlX w}) := by
    have hopenU : IsOpen (U0 \ {inlX w}) := hU0.sdiff isClosed_singleton
    rw [continuousOn_iff_continuous_domRestrict]
    have hqmap : IsQuotientMap (Quotient.mk attachSetoid) := isQuotientMap_quot_mk
    have hqres : IsQuotientMap ((U0 \ {inlX w}).restrictPreimage (Quotient.mk attachSetoid)) :=
      hqmap.restrictPreimage_isOpen hopenU
    rw [hqres.continuous_iff]
    refine continuous_iff_continuousAt.mpr fun ⟨a, ha⟩ => ?_
    cases a with
    | inl u =>
      have : ContinuousAt (fun _ : ↑(Quotient.mk attachSetoid ⁻¹' (U0 \ {inlX w})) => (1 : Circle))
          ⟨.inl u, ha⟩ := continuousAt_const
      refine this.congr ?_
      have hopenL : IsOpen {p : ↑(Quotient.mk attachSetoid ⁻¹' (U0 \ {inlX w})) |
          p.1 ∈ range (Sum.inl : S3 → S3 ⊕ Cube3)} :=
        isOpen_range_inl.preimage continuous_subtype_val
      refine Filter.eventually_of_mem (hopenL.mem_nhds ⟨u, rfl⟩) fun ⟨_, hp⟩ ⟨u', hu'⟩ => ?_
      subst hu'
      have hp' : inlX u' ∈ U0 \ {inlX w} := hp
      have hr : ret' (inlX u') = retSum (.inl u') := dif_pos hp'
      show (1 : Circle) = ret' (inlX u'); rw [hr]
    | inr z =>
      have hzD : z ∈ UD := by
        have : z ∈ inrX ⁻¹' U0 := ha.1; rwa [hpD0] at this
      have htC : Continuous tCoord :=
        (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2
      have hρC : Continuous ρCoord :=
        continuous_const.sub
          ((continuous_abs.comp ((continuous_apply 1).comp continuous_subtype_val)).max
            (continuous_abs.comp ((continuous_apply 2).comp continuous_subtype_val)))
      rcases hgap (tCoord z) (ht_mem z) hzD.2 with hltδ | hgtδ
      · have hpair_nz : (tCoord z - t₀, ρCoord z) ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ)) := by
          intro h0
          have ht0z : tCoord z = t₀ := by linarith [(Prod.mk.inj h0).1]
          have hρ0z : max |z.1 1| |z.1 2| = 1 := by
            have := (Prod.mk.inj h0).2; unfold ρCoord at this; linarith
          have hzn1 : ‖z.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp z.2) (by
            rcases max_choice |z.1 1| |z.1 2| with hm | hm
            · rw [hm] at hρ0z
              simpa [Real.norm_eq_abs, hρ0z] using norm_le_pi_norm z.1 1
            · rw [hm] at hρ0z
              simpa [Real.norm_eq_abs, hρ0z] using norm_le_pi_norm z.1 2)
          apply ha.2
          exact (inrX_eq_inlX hzn1).trans (congr_arg inlX (by show γ0 (tCoord z) = w; rw [ht0z, hγt₀]))
        let fR : S3 ⊕ Cube3 → Circle := fun s => match s with
          | .inl _ => 1
          | .inr z' => sqUnit (tCoord z' - t₀) (ρCoord z')
        have hfRc : ContinuousAt (fR ∘ Subtype.val) ⟨.inr z, ha⟩ := by
          have hg_c : Continuous (fun z' : Cube3 => (tCoord z' - t₀, ρCoord z')) :=
            (htC.sub continuous_const).prodMk hρC
          have h1 : ContinuousAt (fun z' : Cube3 => sqUnit (tCoord z' - t₀) (ρCoord z')) z :=
            ContinuousAt.comp (f := fun z' : Cube3 => (tCoord z' - t₀, ρCoord z'))
              (continuousOn_sqUnit.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hpair_nz))
              hg_c.continuousAt
          have h2 : ContinuousAt fR (.inr z) := by
            rw [ContinuousAt, Filter.tendsto_def]
            intro A hA
            obtain ⟨B, hBsub, hBopen, hzB⟩ := _root_.mem_nhds_iff.mp (h1 hA)
            have hBO : IsOpen (Sum.inr '' B : Set (S3 ⊕ Cube3)) := isOpenMap_inr B hBopen
            refine Filter.mem_of_superset (hBO.mem_nhds ⟨z, hzB, rfl⟩) ?_
            rintro _ ⟨z', hz'B, rfl⟩; exact hBsub hz'B
          exact ContinuousAt.comp (f := Subtype.val) h2 continuous_subtype_val.continuousAt
        refine hfRc.congr ?_
        have hlt_open : IsOpen {z' : Cube3 | |tCoord z' - t₀| < δ} :=
          isOpen_lt (continuous_abs.comp (htC.sub continuous_const)) continuous_const
        have hSumO : IsOpen (Sum.inr '' {z' : Cube3 | |tCoord z' - t₀| < δ} : Set (S3 ⊕ Cube3)) :=
          isOpenMap_inr _ hlt_open
        refine Filter.eventually_of_mem
          ((hSumO.preimage continuous_subtype_val).mem_nhds ⟨z, hltδ, rfl⟩)
          fun ⟨_, hp⟩ ⟨z', hlt', hz'⟩ => ?_
        subst hz'
        have hp' : inrX z' ∈ U0 \ {inlX w} := hp
        have h1' : ret' (inrX z') = retSum (.inr z') := dif_pos hp'
        have h2' : retSum (.inr z') = sqUnit (tCoord z' - t₀) (ρCoord z') := if_pos hlt'.le
        exact (h1'.trans h2').symm
      · have hgt_open : IsOpen {z' : Cube3 | δ < |tCoord z' - t₀|} :=
          isOpen_lt continuous_const (continuous_abs.comp (htC.sub continuous_const))
        have hSumO : IsOpen (Sum.inr '' {z' : Cube3 | δ < |tCoord z' - t₀|} : Set (S3 ⊕ Cube3)) :=
          isOpenMap_inr _ hgt_open
        refine (continuousAt_const (y := (1 : Circle))).congr ?_
        refine Filter.eventually_of_mem
          ((hSumO.preimage continuous_subtype_val).mem_nhds ⟨z, hgtδ, rfl⟩)
          fun ⟨_, hp⟩ ⟨z', hgt', hz'⟩ => ?_
        subst hz'
        have hp' : inrX z' ∈ U0 \ {inlX w} := hp
        have h1' : ret' (inrX z') = retSum (.inr z') := dif_pos hp'
        have h2' : retSum (.inr z') = 1 := if_neg (not_le.mpr hgt')
        exact (h1'.trans h2').symm
  obtain ⟨V, hV, hwV, hVU, hVloop⟩ := hpsc U0 hU0 hwU0
  obtain ⟨WS, hWS, hwWS, hWSV, hWSpc⟩ :=
    s3_punctured_nhds_pathConnected w (hV.preimage continuous_inlX) hwV
  let x₀ : ℝ := 2 * t₀ - 1
  have hx₀_abs : |x₀| < 1 - 2 * δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hz₀_mem : (![x₀, 1, 0] : Fin 3 → ℝ) ∈ closedBall (0 : Fin 3 → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp [Real.norm_eq_abs]
    linarith [abs_nonneg x₀]
  let z₀ : Cube3 := ⟨![x₀, 1, 0], hz₀_mem⟩
  have hz₀_n1 : ‖z₀.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp z₀.2)
    (by simpa [z₀] using norm_le_pi_norm z₀.1 1)
  have hz₀_eq : inrX z₀ = inlX w := by
    rw [inrX_eq_inlX hz₀_n1]; congr 1
    change γ0 ((x₀ + 1) / 2) = w; rw [show (x₀ + 1) / 2 = t₀ by linarith, hγt₀]
  obtain ⟨rD, hrD, hrDV⟩ := Metric.isOpen_iff.mp (hV.preimage continuous_inrX) z₀
    (by show inrX z₀ ∈ V; rwa [hz₀_eq])
  obtain ⟨rG, hrG, hrGW⟩ := Metric.isOpen_iff.mp (hWS.preimage continuous_γ0) t₀
    (by show γ0 t₀ ∈ WS; rwa [hγt₀])
  let η : ℝ := min (min (δ / 2) (1 / 4)) (min (rD / 3) (rG / 2))
  have hη : 0 < η := lt_min (lt_min (half_pos hδ) (by norm_num)) (lt_min (by linarith) (half_pos hrG))
  have hηδ : η < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ)
  have hη4 : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hηD : 2 * η < rD := by
    have : η ≤ rD / 3 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hηG : η < rG := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hrG)
  have hσ_mem : ∀ s : I, (![x₀ + 2 * η * cos (π * (s : ℝ)),
      1 - η * sin (π * (s : ℝ)), 0] : Fin 3 → ℝ) ∈ closedBall (0 : Fin 3 → ℝ) 1 := by
    intro s
    have hsin0 : 0 ≤ sin (π * (s : ℝ)) :=
      sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le s.2.1) (by nlinarith [pi_pos, s.2.2])
    have hsin1 : sin (π * (s : ℝ)) ≤ 1 := sin_le_one _
    have hcos : |cos (π * (s : ℝ))| ≤ 1 := abs_cos_le_one _
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i
    · change |x₀ + 2 * η * cos (π * (s : ℝ))| ≤ 1
      have : |2 * η * cos (π * (s : ℝ))| ≤ 2 * η := by
        rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
      linarith [abs_add_le x₀ (2 * η * cos (π * (s : ℝ)))]
    · change |1 - η * sin (π * (s : ℝ))| ≤ 1
      rw [abs_le]; constructor <;> nlinarith
    · change |(0 : ℝ)| ≤ 1; norm_num
  let σ0 : I → Cube3 := fun s => ⟨![x₀ + 2 * η * cos (π * (s : ℝ)), 1 - η * sin (π * (s : ℝ)), 0], hσ_mem s⟩
  have hc0 : Continuous (fun s : I => x₀ + 2 * η * cos (π * (s : ℝ))) :=
    continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)))
  have hc1 : Continuous (fun s : I => 1 - η * sin (π * (s : ℝ))) :=
    continuous_const.sub (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)))
  have hσ_c : Continuous σ0 := Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i
    · exact hc0
    · exact hc1
    · exact continuous_const) _
  have hσ_inV : ∀ s : I, inrX (σ0 s) ∈ V \ {inlX w} := by
    intro s
    refine ⟨hrDV ?_, ?_⟩
    · show ‖(σ0 s).1 - z₀.1‖ < rD
      rw [pi_norm_lt_iff hrD]
      intro i; fin_cases i
      · change |x₀ + 2 * η * cos (π * (s : ℝ)) - x₀| < rD
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (by linarith)]
        nlinarith [abs_cos_le_one (π * (s : ℝ))]
      · change |1 - η * sin (π * (s : ℝ)) - 1| < rD
        have : 1 - η * sin (π * (s : ℝ)) - 1 = -(η * sin (π * (s : ℝ))) := by ring
        rw [this, abs_neg, abs_mul, abs_of_pos hη]; nlinarith [abs_sin_le_one (π * (s : ℝ))]
      · change |(0 : ℝ) - 0| < rD; simpa using hrD
    · intro heq
      obtain ⟨hn1, hweq⟩ := inrX_eq_inlX_iff.mp heq
      have ht_in : tCoord (σ0 s) ∈ F := hF (tCoord (σ0 s)) (ht_mem (σ0 s)) hweq.symm
      have hts : tCoord (σ0 s) = t₀ + η * cos (π * (s : ℝ)) := by
        simp [tCoord, σ0, x₀]; ring
      have habs : |tCoord (σ0 s) - t₀| < 2 * δ := by
        rw [hts, add_sub_cancel_left, abs_mul, abs_of_pos hη]
        nlinarith [abs_cos_le_one (π * (s : ℝ))]
      have hteq : tCoord (σ0 s) = t₀ := by
        by_contra hne; linarith [hsep _ ht_in hne]
      have hcos0 : cos (π * (s : ℝ)) = 0 := by
        have : η * cos (π * (s : ℝ)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hη.ne'
      have hsin1 : sin (π * (s : ℝ)) = 1 := by
        have hsq := sin_sq_add_cos_sq (π * (s : ℝ))
        rw [hcos0, zero_pow (by norm_num), add_zero] at hsq
        have hnn := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le s.2.1)
          (by nlinarith [pi_pos, s.2.2])
        nlinarith
      have hlt1 : ‖(σ0 s).1‖ < 1 := by
        rw [pi_norm_lt_iff zero_lt_one]
        intro i; fin_cases i
        · change |x₀ + 2 * η * cos (π * (s : ℝ))| < 1
          rw [hcos0, mul_zero, add_zero]; linarith
        · change |1 - η * sin (π * (s : ℝ))| < 1
          rw [hsin1, mul_one, abs_of_pos (by linarith)]; linarith
        · change |(0 : ℝ)| < 1; norm_num
      linarith
  have hnotF : ∀ sgn : ℝ, |sgn| = 1 → γ0 (t₀ + sgn * η) ≠ w := by
    intro sgn hsgn heq
    have hmem : t₀ + sgn * η ∈ Icc (0 : ℝ) 1 := by
      have : |sgn * η| = η := by rw [abs_mul, hsgn, one_mul, abs_of_pos hη]
      rw [abs_eq (le_of_lt hη)] at this
      rcases this with h | h <;> constructor <;> linarith
    have hF' := hF _ hmem heq
    have hne : t₀ + sgn * η ≠ t₀ := by
      intro h; have : sgn * η = 0 := by linarith
      have := congr_arg abs this; rw [abs_mul, hsgn, one_mul, abs_of_pos hη, abs_zero] at this
      linarith
    have := hsep _ hF' hne
    rw [add_sub_cancel_left, abs_mul, hsgn, one_mul, abs_of_pos hη] at this; linarith
  have hw_plus : γ0 (t₀ + η) ∈ WS \ {w} :=
    ⟨hrGW (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]; exact hηG),
     by simpa using hnotF 1 (by norm_num)⟩
  have hw_minus : γ0 (t₀ - η) ∈ WS \ {w} :=
    ⟨hrGW (by rw [Metric.mem_ball, Real.dist_eq, show t₀ - η - t₀ = -η by ring, abs_neg,
        abs_of_pos hη]; exact hηG),
     by simpa [sub_eq_add_neg] using hnotF (-1) (by norm_num)⟩
  obtain ⟨α, hα⟩ := hWSpc.joinedIn _ hw_minus _ hw_plus
  have hσ0 : inrX (σ0 0) = inlX (γ0 (t₀ + η)) := by
    have hn1 : ‖(σ0 0).1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp (σ0 0).2)
      (by simpa [σ0] using norm_le_pi_norm (σ0 0).1 1)
    rw [inrX_eq_inlX hn1]; congr 1
    change γ0 ((x₀ + 2 * η * cos (π * 0) + 1) / 2) = _; simp [x₀]; congr 1; ring
  have hσ1 : inrX (σ0 1) = inlX (γ0 (t₀ - η)) := by
    have hn1 : ‖(σ0 1).1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp (σ0 1).2)
      (by simpa [σ0] using norm_le_pi_norm (σ0 1).1 1)
    rw [inrX_eq_inlX hn1]; congr 1
    change γ0 ((x₀ + 2 * η * cos (π * 1) + 1) / 2) = _; simp [x₀]; congr 1; ring
  let sL : I → I := fun s => ⟨min 1 (2 * (s : ℝ)),
    ⟨le_min zero_le_one (by linarith [s.2.1]), min_le_left _ _⟩⟩
  let sR : I → I := fun s => ⟨max 0 (2 * (s : ℝ) - 1),
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩⟩
  have hsLc : Continuous sL := by fun_prop
  have hsRc : Continuous sR := by fun_prop
  let loopFun : I → X0 := fun s =>
    if (s : ℝ) ≤ 1 / 2 then inrX (σ0 (sL s)) else inlX (α (sR s))
  have hloop_c : Continuous loopFun := by
    refine Continuous.if_le (continuous_inrX.comp (hσ_c.comp hsLc))
      (continuous_inlX.comp (α.continuous.comp hsRc)) continuous_subtype_val continuous_const ?_
    intro s hs
    have h1 : sL s = 1 := Subtype.ext (by simp [sL, hs])
    have h0 : sR s = 0 := Subtype.ext (by simp [sR, hs])
    rw [h1, h0, hσ1, α.source]
  let γ : C(I, X0) := ⟨loopFun, hloop_c⟩
  have hγ_closed : γ 0 = γ 1 := by
    change loopFun 0 = loopFun 1
    have hle0 : ((0 : I) : ℝ) ≤ 1 / 2 := by change (0 : ℝ) ≤ 1 / 2; norm_num
    have hle1 : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by change ¬ ((1 : ℝ) ≤ 1 / 2); norm_num
    have ha : sL 0 = 0 := Subtype.ext (by simp [sL])
    have hb : sR 1 = 1 := Subtype.ext (by simp [sR]; norm_num)
    simp only [loopFun, hle0, hle1, ↓reduceIte, ha, hb, hσ0, α.target]
  have hγ_inV : ∀ s : I, γ s ∈ V \ {inlX w} := by
    intro s; change loopFun s ∈ _; simp only [loopFun]; split_ifs
    · exact hσ_inV (sL s)
    · have hm := hα (sR s)
      exact ⟨hWSV hm.1, fun h => hm.2 (inlX_injective h)⟩
  obtain ⟨c, H, Hloop, Hs, H0, H1⟩ := hVloop γ hγ_closed hγ_inV
  let HC : C(I × I, Circle) := ⟨fun p => ret' (H p), hret_cont.comp_continuous H.continuous Hs⟩
  let lift0 : C(I, ℝ) := ⟨fun s => min (2 * π) (4 * π * (s : ℝ)), by fun_prop⟩
  have hlift_neq : lift0 1 ≠ lift0 0 := by
    have h0 : lift0 0 = 0 := by
      show min (2 * π) (4 * π * 0) = 0; simp [pi_pos.le]
    have h1 : lift0 1 = 2 * π := by
      show min (2 * π) (4 * π * 1) = 2 * π; exact min_eq_left (by linarith [pi_pos])
    rw [h0, h1]; positivity
  refine not_loop_homotopic_const_of_lift lift0 hlift_neq (ret' c) HC
    (fun t => by simp [HC, Hloop t]) (fun s => ?_) (fun s => by simp [HC, H1 s])
  show ret' (H (0, s)) = Circle.exp (min (2 * π) (4 * π * (s : ℝ)))
  rw [H0 s]
  have hγU : γ s ∈ U0 \ {inlX w} := ⟨hVU (hγ_inV s).1, (hγ_inV s).2⟩
  change ret' (loopFun s) = _
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · have hmin : min (2 * π) (4 * π * (s : ℝ)) = 4 * π * (s : ℝ) :=
      min_eq_right (by nlinarith [pi_pos])
    have hsL : (sL s : ℝ) = 2 * (s : ℝ) := min_eq_right (by linarith)
    have hγU' : inrX (σ0 (sL s)) ∈ U0 \ {inlX w} := by
      change loopFun s ∈ U0 \ {inlX w} at hγU; simpa only [loopFun, hs, ↓reduceIte] using hγU
    simp only [loopFun, hs, ↓reduceIte]
    have hr1 : ret' (inrX (σ0 (sL s))) = retSum (.inr (σ0 (sL s))) := dif_pos hγU'
    rw [hr1, hmin]; dsimp only [retSum]
    have htσ : tCoord (σ0 (sL s)) - t₀ = η * cos (π * (2 * (s : ℝ))) := by
      simp [tCoord, σ0, hsL, x₀]; ring
    have hρσ : ρCoord (σ0 (sL s)) = η * sin (π * (2 * (s : ℝ))) := by
      have hsin0 : 0 ≤ sin (π * (2 * (s : ℝ))) :=
        sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, s.2.1]) (by nlinarith [pi_pos])
      have hsin1 : sin (π * (2 * (s : ℝ))) ≤ 1 := sin_le_one _
      have hpos1 : 0 ≤ 1 - η * sin (π * (2 * (s : ℝ))) := by nlinarith
      change 1 - max |1 - η * sin (π * (sL s : ℝ))| |(0 : ℝ)| = η * sin (π * (2 * (s : ℝ)))
      rw [hsL, abs_zero, abs_of_nonneg hpos1, max_eq_left hpos1]; ring
    have hleδ : |tCoord (σ0 (sL s)) - t₀| ≤ δ := by
      rw [htσ, abs_mul, abs_of_pos hη]; nlinarith [abs_cos_le_one (π * (2 * (s : ℝ)))]
    rw [if_pos hleδ, htσ, hρσ, sqUnit_polar hη]
    congr 1; ring
  · have hmin : min (2 * π) (4 * π * (s : ℝ)) = 2 * π := min_eq_left (by nlinarith [pi_pos])
    have hγU' : inlX (α (sR s)) ∈ U0 \ {inlX w} := by
      change loopFun s ∈ U0 \ {inlX w} at hγU; simpa only [loopFun, hs, ↓reduceIte] using hγU
    simp only [loopFun, hs, ↓reduceIte]
    have hr2 : ret' (inlX (α (sR s))) = 1 := dif_pos hγU'
    rw [hr2, hmin]
    apply Circle.ext; rw [Circle.coe_exp]; simp

private lemma finite_fiber_exists {w : S3} (hwp : w ≠ pMinus)
    (F : Finset ℝ) (t₀ : ℝ) (ht₀F : t₀ ∈ F) (hγt₀ : γ0 t₀ = w)
    (ht₀I : t₀ ∈ Ioo (0 : ℝ) 1) (hF : ∀ t ∈ Icc (0 : ℝ) 1, γ0 t = w → t ∈ F) :
    ¬ PuncturedLocSC (inlX w) := by
  let S : Finset ℝ := F.erase t₀
  obtain ⟨δ, hδ, h0, h1, hsep⟩ :
      ∃ δ > 0, δ < t₀ ∧ t₀ + δ < 1 ∧ ∀ t₁ ∈ S, 2 * δ ≤ |t₁ - t₀| := by
    let d0 := min (t₀ / 2) ((1 - t₀) / 2)
    have hd0 : 0 < d0 := lt_min (half_pos ht₀I.1) (half_pos (sub_pos.mpr ht₀I.2))
    by_cases hne : S.Nonempty
    · let d1 := S.inf' hne (fun t₁ => |t₁ - t₀| / 2)
      have hd1 : 0 < d1 := (Finset.lt_inf'_iff hne).mpr fun t₁ ht₁ =>
        half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase ht₁)))
      refine ⟨min d0 d1, lt_min hd0 hd1,
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self ht₀I.1),
        by have h1 : min d0 d1 ≤ d0 := min_le_left _ _
           have h2 : d0 ≤ (1 - t₀) / 2 := min_le_right _ _
           linarith,
        fun t₁ ht₁ => ?_⟩
      have : min d0 d1 ≤ |t₁ - t₀| / 2 := (min_le_right _ _).trans (Finset.inf'_le _ ht₁)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨d0, hd0, lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht₀I.1),
        by have h2 : d0 ≤ (1 - t₀) / 2 := min_le_right _ _; linarith,
        fun _ h => by simp [hne] at h⟩
  exact not_puncturedLocSC_of_isolated_fiber w hwp F t₀ ht₀F hγt₀ hF δ hδ h0 h1
    fun t₁ ht₁ hne => hsep t₁ (Finset.mem_erase.mpr ⟨hne, ht₁⟩)

private lemma toothLoop_coord0_nonneg (k : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ (toothLoop k u).1 0 := by
  have hθ0 := (θLev_pos k).le; have hθp := (θLev_lt_pi k).le
  simp only [toothLoop]; split_ifs with h1 h2 h3
  · exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hu.1]) (by nlinarith)
  · exact mul_nonneg (rLev_pos k).le
      (cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩)
  · exact mul_nonneg (rLev_pos k).le
      (cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩)
  · exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hu.2]) (by nlinarith)

private lemma not_psc_meridS {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ¬ PuncturedLocSC (inlX (meridS θ)) := by
  have hsneg : (meridS θ).1 0 < 0 := by
    change -sin θ < 0; linarith [sin_pos_of_pos_of_lt_pi hθ.1 hθ.2]
  have hwp : meridS θ ≠ pMinus := fun h => by
    have := congr_arg (fun u : S3 => u.1 0) h; simp [pMinus, mkE4] at this; linarith
  let t₀ : ℝ := 1 - θ / (4 * π)
  have ht₀I : t₀ ∈ Ioo (3 / 4 : ℝ) 1 := by
    have := pi_pos
    refine ⟨?_, ?_⟩ <;> unfold t₀
    · rw [lt_sub_iff_add_lt, show (3 / 4 : ℝ) + θ / (4 * π) < 1 ↔ θ / (4 * π) < 1 / 4 by constructor <;> intro h <;> linarith]
      rw [div_lt_iff₀ (by positivity)]; linarith [hθ.2]
    · linarith [div_pos hθ.1 (show (0 : ℝ) < 4 * π by positivity)]
  have hγt₀ : γ0 t₀ = meridS θ := by
    have h1 : ¬ t₀ ≤ 0 := by linarith [ht₀I.1]
    have h2 : ¬ t₀ < 1 / 2 := by linarith [ht₀I.1]
    have h3 : ¬ t₀ ≤ 3 / 4 := by linarith [ht₀I.1]
    have h4 : t₀ ≤ 1 := ht₀I.2.le
    simp only [γ0, h1, h2, ↓reduceDIte, h3, h4, ↓reduceIte]
    congr 1; unfold t₀; field_simp; ring
  refine finite_fiber_exists hwp {t₀} t₀ (Finset.mem_singleton_self _) hγt₀
    ⟨by linarith [ht₀I.1], ht₀I.2⟩ fun t ht heq => ?_
  rw [Finset.mem_singleton]
  have hlt0 : (γ0 t).1 0 < 0 := heq ▸ hsneg
  by_cases h0 : t ≤ 0
  · simp [γ0, h0, pMinus, mkE4] at hlt0
  · by_cases h2 : t < 1 / 2
    · have hex := exists_tEnd_le (lt_of_not_ge h0)
      let k := Nat.find hex
      have hk1 := Nat.find_spec hex
      have hk2 : t ≤ tEnd k := by
        rcases Nat.eq_zero_or_pos k with hkz | hkp
        · rw [hkz]; unfold tEnd; linarith
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
          rw [hj]; exact le_of_not_ge (Nat.find_min hex (show j < k by omega))
      have hpos : 0 < tEnd (k + 1) := by unfold tEnd; positivity
      rw [γ0_on_seg k ⟨hk1, hk2⟩] at hlt0
      linarith [toothLoop_coord0_nonneg k ⟨div_nonneg (sub_nonneg.mpr hk1) hpos.le,
        (div_le_one hpos).mpr (by have : tEnd k = 2 * tEnd (k + 1) := by unfold tEnd; ring
                                  linarith)⟩]
    · by_cases h3 : t ≤ 3 / 4
      · simp only [γ0, h0, h2, ↓reduceDIte, h3, ↓reduceIte] at hlt0
        have : 0 ≤ sin (4 * π * (t - 1 / 2)) :=
          sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
        change sin (4 * π * (t - 1 / 2)) < 0 at hlt0; linarith
      · simp only [γ0, h0, h2, ↓reduceDIte, h3, ht.2, ↓reduceIte] at heq
        have hcos : cos (4 * π * (1 - t)) = cos θ := by
          have := congr_arg (fun u : S3 => u.1 3) heq; simp [meridS, mkE4] at this; linarith
        have heqa := strictAntiOn_cos.injOn
          ⟨by nlinarith [pi_pos, ht.2], by nlinarith [pi_pos]⟩ ⟨hθ.1.le, hθ.2.le⟩ hcos
        have hpi : π ≠ 0 := pi_ne_zero
        unfold t₀; field_simp at heqa ⊢; linarith

private lemma not_psc_tooth (k : ℕ) {φ : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) :
    ¬ PuncturedLocSC (inlX (tooth k φ)) := by
  have h1pos : 0 < (tooth k φ).1 1 :=
    mul_pos (rLev_pos k) (sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [pi_pos, hφ.2]))
  have hwp : tooth k φ ≠ pMinus := fun h => by
    have := congr_arg (fun u : S3 => u.1 1) h; simp [pMinus, mkE4] at this; linarith
  let a := tEnd (k + 1)
  have hapos : 0 < a := by unfold a tEnd; positivity
  have hale : a ≤ 1 / 4 := by
    unfold a tEnd
    calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  let u₁ : ℝ := 1 / 4 + φ / (2 * π)
  let u₂ : ℝ := 3 / 4 - φ / (2 * π)
  have hφd : 0 < φ / (2 * π) ∧ φ / (2 * π) < 1 / 4 :=
    ⟨div_pos hφ.1 (by positivity), (div_lt_iff₀ (by positivity)).mpr (by linarith [hφ.2])⟩
  have hu1_b : 1 / 4 < u₁ ∧ u₁ < 1 / 2 := ⟨by unfold u₁; linarith [hφd.1], by unfold u₁; linarith [hφd.2]⟩
  let t₁ : ℝ := a * (1 + u₁)
  let t₂ : ℝ := a * (1 + u₂)
  have ht1_seg : t₁ ∈ Icc (tEnd (k + 1)) (tEnd k) := by
    have : tEnd k = 2 * a := by unfold a tEnd; ring
    rw [this]; change a * (1 + u₁) ∈ Icc a (2 * a); constructor <;> nlinarith [hu1_b.1, hu1_b.2]
  have hγt1 : γ0 t₁ = tooth k φ := by
    rw [γ0_on_seg k ht1_seg]
    have hu : (t₁ - a) / a = u₁ := by unfold t₁; field_simp; ring
    change toothLoop k ((t₁ - a) / a) = _; rw [hu]
    have hc1 : ¬ u₁ ≤ 1 / 4 := not_le.mpr hu1_b.1
    have hc2 : u₁ ≤ 1 / 2 := hu1_b.2.le
    simp only [toothLoop, hc1, hc2, ↓reduceIte]
    congr 1; unfold u₁; have := pi_ne_zero; field_simp; ring
  have ht1_I : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith [ht1_seg.1], by
    have : t₁ < 2 * a := by change a * (1 + u₁) < 2 * a; nlinarith [hu1_b.2]
    linarith⟩
  classical
  refine finite_fiber_exists hwp {t₁, t₂} t₁ (by simp) hγt1 ht1_I fun t ht heq => ?_
  have h1t : 0 < (γ0 t).1 1 := heq ▸ h1pos
  have h3t : (γ0 t).1 3 = hLev k := by rw [heq]; rfl
  by_cases h0 : t ≤ 0
  · simp [γ0, h0, pMinus, mkE4] at h1t
  · by_cases h2 : t < 1 / 2
    · have hex := exists_tEnd_le (lt_of_not_ge h0)
      let m := Nat.find hex
      have hm1 := Nat.find_spec hex
      have hm2 : t ≤ tEnd m := by
        rcases Nat.eq_zero_or_pos m with hmz | hmp
        · rw [hmz]; unfold tEnd; linarith
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hmp.ne'
          rw [hj]; exact le_of_not_ge (Nat.find_min hex (show j < m by omega))
      rw [γ0_on_seg m ⟨hm1, hm2⟩] at heq h1t h3t
      set u := (t - tEnd (m + 1)) / tEnd (m + 1)
      have hmk : m = k ∧ (u = u₁ ∨ u = u₂) := by
        simp only [toothLoop] at h1t h3t heq
        split_ifs at h1t h3t heq with c1 c2 c3
        · simp [meridN, mkE4] at h1t
        · have hmk : m = k := hLev_strictAnti.injective h3t
          subst hmk
          have hsin : sin (2 * π * (u - 1 / 4)) = sin φ :=
            mul_left_cancel₀ (rLev_pos m).ne' (congr_arg (fun z : S3 => z.1 1) heq)
          have heqa := strictMonoOn_sin.injOn
            ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
            ⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩ hsin
          refine ⟨rfl, Or.inl ?_⟩
          unfold u₁; have := pi_ne_zero; field_simp at heqa ⊢; linarith
        · have hmk : m = k := hLev_strictAnti.injective h3t
          subst hmk
          have hsin : sin (2 * π * (3 / 4 - u)) = sin φ :=
            mul_left_cancel₀ (rLev_pos m).ne' (congr_arg (fun z : S3 => z.1 1) heq)
          have heqa := strictMonoOn_sin.injOn
            ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
            ⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩ hsin
          refine ⟨rfl, Or.inr ?_⟩
          unfold u₂; have := pi_ne_zero; field_simp at heqa ⊢; linarith
        · simp [meridN, mkE4] at h1t
      rcases hmk with ⟨hmk, hu1 | hu2⟩
      · have ht_eq : t = t₁ := by
          have : (t - a) / a = u₁ := by rw [← hu1]; simp [u, a, hmk]
          unfold t₁; field_simp at this; linarith
        simp [ht_eq]
      · have ht_eq : t = t₂ := by
          have : (t - a) / a = u₂ := by rw [← hu2]; simp [u, a, hmk]
          unfold t₂; field_simp at this; linarith
        simp [ht_eq]
    · simp only [γ0, h0, h2, ↓reduceDIte] at h1t
      split_ifs at h1t <;> simp [meridN, meridS, pMinus, mkE4] at h1t

private lemma not_psc_meridN {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hnb : ∀ k, θ ≠ θLev k) :
    ¬ PuncturedLocSC (inlX (meridN θ)) := by
  classical
  have h0pos : 0 < (meridN θ).1 0 := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hwp : meridN θ ≠ pMinus := fun h => by
    have := congr_arg (fun u : S3 => u.1 0) h; simp [pMinus, mkE4] at this; linarith
  have hc3 : -1 < -cos θ := by
    have hltc := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
    rw [cos_zero] at hltc; linarith
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - cos θ by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  let t₀ : ℝ := 1 / 2 + θ / (4 * π)
  have hθd : 0 < θ / (4 * π) ∧ θ / (4 * π) < 1 / 4 :=
    ⟨div_pos hθ.1 (by positivity), (div_lt_iff₀ (by positivity)).mpr (by linarith [hθ.2])⟩
  have ht0b : 1 / 2 < t₀ ∧ t₀ < 3 / 4 :=
    ⟨by unfold t₀; linarith [hθd.1], by unfold t₀; linarith [hθd.2]⟩
  have hγt₀ : γ0 t₀ = meridN θ := by
    have c1 : ¬ t₀ ≤ 0 := by linarith [ht0b.1]
    have c2 : ¬ t₀ < 1 / 2 := by linarith [ht0b.1]
    have c3 : t₀ ≤ 3 / 4 := ht0b.2.le
    simp only [γ0, c1, c2, ↓reduceDIte, c3, ↓reduceIte]
    congr 1; unfold t₀; have := pi_ne_zero; field_simp; ring
  let f1 : ℕ → ℝ := fun k => tEnd (k + 1) * (1 + θ / (4 * θLev k))
  let f2 : ℕ → ℝ := fun k => tEnd (k + 1) * (2 - θ / (4 * θLev k))
  let F : Finset ℝ := insert t₀ ((Finset.range K).image f1 ∪ (Finset.range K).image f2)
  refine finite_fiber_exists hwp F t₀ (Finset.mem_insert_self _ _) hγt₀
    ⟨by linarith [ht0b.1], by linarith [ht0b.2]⟩ fun t ht heq => ?_
  have h0t : 0 < (γ0 t).1 0 := heq ▸ h0pos
  have h1t : (γ0 t).1 1 = 0 := by rw [heq]; rfl
  have h3t : (γ0 t).1 3 = -cos θ := by rw [heq]; rfl
  by_cases h0 : t ≤ 0
  · simp [γ0, h0, pMinus, mkE4] at h0t
  · by_cases h2 : t < 1 / 2
    · have hex := exists_tEnd_le (lt_of_not_ge h0)
      let k := Nat.find hex
      have hk1 := Nat.find_spec hex
      have hk2 : t ≤ tEnd k := by
        rcases Nat.eq_zero_or_pos k with hkz | hkp
        · rw [hkz]; unfold tEnd; linarith
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
          rw [hj]; exact le_of_not_ge (Nat.find_min hex (show j < k by omega))
      have hpos : 0 < tEnd (k + 1) := by unfold tEnd; positivity
      have huI : (t - tEnd (k + 1)) / tEnd (k + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hk1) hpos.le,
         (div_le_one hpos).mpr (by have : tEnd k = 2 * tEnd (k + 1) := by unfold tEnd; ring
                                   linarith)⟩
      rw [γ0_on_seg k ⟨hk1, hk2⟩] at h0t h1t h3t
      have hklt : k < K := by
        have hle := toothLoop_coord3_le k huI
        rw [h3t] at hle
        by_contra hge
        have : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ K :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        unfold hLev at hle; linarith
      set u := (t - tEnd (k + 1)) / tEnd (k + 1)
      have hθpos := θLev_pos k; have hθlt := θLev_lt_pi k
      simp only [toothLoop] at h1t h3t
      split_ifs at h1t h3t with c1 c2 c3
      · have hca : 4 * u * θLev k = θ := strictAntiOn_cos.injOn
          ⟨by nlinarith [huI.1], by nlinarith⟩ ⟨hθ.1.le, hθ.2.le⟩ (by
            change -cos (4 * u * θLev k) = -cos θ at h3t; linarith)
        have hteq : t = f1 k := by
          have hu' : u = θ / (4 * θLev k) := by field_simp; linarith
          have : t = tEnd (k + 1) * (1 + u) := by
            simp only [u]; field_simp; ring
          rw [this, hu']
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hklt, hteq.symm⟩))
      · change hLev k = -cos θ at h3t
        rw [← cos_θLev k] at h3t
        exact (hnb k (strictAntiOn_cos.injOn ⟨hθpos.le, hθlt.le⟩ ⟨hθ.1.le, hθ.2.le⟩
          (by linarith)).symm).elim
      · change hLev k = -cos θ at h3t
        rw [← cos_θLev k] at h3t
        exact (hnb k (strictAntiOn_cos.injOn ⟨hθpos.le, hθlt.le⟩ ⟨hθ.1.le, hθ.2.le⟩
          (by linarith)).symm).elim
      · have hca : 4 * (1 - u) * θLev k = θ := strictAntiOn_cos.injOn
          ⟨by nlinarith [huI.2], by nlinarith⟩ ⟨hθ.1.le, hθ.2.le⟩ (by
            change -cos (4 * (1 - u) * θLev k) = -cos θ at h3t; linarith)
        have hteq : t = f2 k := by
          have hu' : 1 - u = θ / (4 * θLev k) := by field_simp; linarith
          have : t = tEnd (k + 1) * (2 - (1 - u)) := by simp only [u]; field_simp; ring
          rw [this, hu']
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hklt, hteq.symm⟩))
    · by_cases h3 : t ≤ 3 / 4
      · simp only [γ0, h0, h2, ↓reduceDIte, h3, ↓reduceIte] at h3t
        have hca : 4 * π * (t - 1 / 2) = θ := strictAntiOn_cos.injOn
          ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ ⟨hθ.1.le, hθ.2.le⟩
          (by change -cos _ = -cos θ at h3t; linarith)
        have hteq : t = t₀ := by unfold t₀; have := pi_ne_zero; field_simp; linarith
        exact hteq ▸ Finset.mem_insert_self _ _
      · simp only [γ0, h0, h2, ↓reduceDIte, h3, ht.2, ↓reduceIte] at h0t
        have h3lt : 3 / 4 < t := not_le.mp h3
        have hsn := sin_nonneg_of_nonneg_of_le_pi (x := 4 * π * (1 - t)) (by nlinarith [pi_pos, ht.2]) (by nlinarith [pi_pos, h3lt])
        change -sin (4 * π * (1 - t)) > 0 at h0t; linarith

private lemma Cset_eq : Cset = meridN '' Icc 0 π ∪ meridS '' Icc 0 π := by
  ext w; constructor
  · rintro ⟨h1, h2⟩
    have hsq : w.1 0 ^ 2 + w.1 3 ^ 2 = 1 := by
      have hn : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      have hs : ‖w.1‖ ^ 2 = ∑ i : Fin 4, w.1 i ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]; simp
      rw [hn, one_pow, Fin.sum_univ_four, h1, h2] at hs; linarith
    let θ := arccos (-w.1 3)
    have h3b : -1 ≤ -w.1 3 ∧ -w.1 3 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hθ : θ ∈ Icc 0 π := ⟨arccos_nonneg _, arccos_le_pi _⟩
    have hcos : -cos θ = w.1 3 := by simp [θ, cos_arccos h3b.1 h3b.2]
    have hsin : sin θ = |w.1 0| := by
      rw [sin_arccos, show 1 - (-w.1 3) ^ 2 = w.1 0 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (w.1 0) with hnn | hneg
    · refine Or.inl ⟨θ, hθ, ?_⟩
      ext i; fin_cases i <;> simp [meridN, mkE4, hsin, abs_of_nonneg hnn, h1, h2, hcos]
    · refine Or.inr ⟨θ, hθ, ?_⟩
      ext i; fin_cases i <;> simp [meridS, mkE4, hsin, abs_of_neg hneg, h1, h2, hcos]
  · rintro (⟨θ, _, rfl⟩ | ⟨θ, _, rfl⟩) <;> exact ⟨rfl, rfl⟩

private lemma closure_not_psc_eq :
    closure {q : X0 | ¬ PuncturedLocSC q} = inlX '' SigSet := by
  have hcl : IsClosed (inlX '' SigSet) := inlX_isClosedEmbedding.isClosedMap _ isClosed_SigSet
  refine Subset.antisymm (closure_minimal (fun q hq => by
    by_contra hn; exact hq (puncturedLocSC_of_not_SigSet hn)) hcl) ?_
  have hsub : ∀ w ∈ SigSet, inlX w ∈ closure {q : X0 | ¬ PuncturedLocSC q} := by
    have hcmS : Continuous meridS := Continuous.subtype_mk
      (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _
    have hcmN : Continuous meridN := Continuous.subtype_mk
      (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _
    have hct : ∀ k, Continuous (tooth k) := fun k => Continuous.subtype_mk
      (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _
    have hmS_cl : ∀ θ ∈ Icc 0 π, inlX (meridS θ) ∈ closure {q : X0 | ¬ PuncturedLocSC q} := by
      intro θ hθ
      have : θ ∈ closure (Ioo 0 π) := by
        rw [closure_Ioo (show (0 : ℝ) ≠ π from pi_pos.ne)]; exact hθ
      exact image_closure_subset_closure_image (continuous_inlX.comp hcmS) ⟨θ, this, rfl⟩ |>
        closure_mono (by rintro _ ⟨α, hα, rfl⟩; exact not_psc_meridS hα)
    have ht_cl : ∀ k, ∀ φ ∈ Icc 0 (π / 2),
        inlX (tooth k φ) ∈ closure {q : X0 | ¬ PuncturedLocSC q} := by
      intro k φ hφ
      have : φ ∈ closure (Ioo 0 (π / 2)) := by
        rw [closure_Ioo (show (0 : ℝ) ≠ π / 2 from (half_pos pi_pos).ne)]; exact hφ
      exact image_closure_subset_closure_image (continuous_inlX.comp (hct k)) ⟨φ, this, rfl⟩ |>
        closure_mono (by rintro _ ⟨α, hα, rfl⟩; exact not_psc_tooth k hα)
    rintro w (hwC | hwT)
    · rw [Cset_eq] at hwC
      rcases hwC with ⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩
      · rcases eq_or_lt_of_le hθ.1 with rfl | hgt
        · have : meridN 0 = meridS 0 := by ext i; fin_cases i <;> simp [meridN, meridS, mkE4]
          rw [this]; exact hmS_cl 0 ⟨le_rfl, pi_pos.le⟩
        · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
          · have : meridN π = meridS π := by ext i; fin_cases i <;> simp [meridN, meridS, mkE4]
            rw [this]; exact hmS_cl π ⟨pi_pos.le, le_rfl⟩
          · by_cases hb : ∃ k, θ = θLev k
            · rcases hb with ⟨k, rfl⟩
              rw [meridN_θLev]; exact ht_cl k 0 ⟨le_rfl, (half_pos pi_pos).le⟩
            · push Not at hb; exact subset_closure (not_psc_meridN ⟨hgt, hlt⟩ hb)
      · exact hmS_cl θ hθ
    · simp only [mem_iUnion, toothSet, mem_image] at hwT
      rcases hwT with ⟨k, φ, hφ, rfl⟩
      exact ht_cl k φ hφ
  rintro _ ⟨w, hw, rfl⟩; exact hsub w hw

private lemma homeo_maps_SigSet (h : X0 ≃ₜ X0) : h '' (inlX '' SigSet) = inlX '' SigSet := by
  have hset : h '' {q : X0 | ¬ PuncturedLocSC q} = {q : X0 | ¬ PuncturedLocSC q} := by
    ext q; constructor
    · rintro ⟨p, hp, rfl⟩; exact fun hc => hp (by simpa using hc.map h.symm)
    · intro hq; exact ⟨h.symm q, fun hc => hq (by simpa using hc.map h), h.apply_symm_apply q⟩
  have hcl : h '' closure {q : X0 | ¬ PuncturedLocSC q} =
      closure {q : X0 | ¬ PuncturedLocSC q} := by
    refine subset_antisymm ?_ ?_
    · exact (image_closure_subset_closure_image h.continuous).trans (by rw [hset])
    · intro q hq
      have hsym : h.symm q ∈ h.symm '' closure {p : X0 | ¬ PuncturedLocSC p} := ⟨q, hq, rfl⟩
      have hsub := image_closure_subset_closure_image h.symm.continuous hsym
      have hset' : h.symm '' {p : X0 | ¬ PuncturedLocSC p} = {p : X0 | ¬ PuncturedLocSC p} := by
        ext p; constructor
        · rintro ⟨r, hr, rfl⟩; exact fun hc => hr (by simpa using hc.map h)
        · intro hp; exact ⟨h p, fun hc => hp (by simpa using hc.map h.symm), h.symm_apply_apply p⟩
      rw [hset'] at hsub
      exact ⟨h.symm q, hsub, h.apply_symm_apply q⟩
  rwa [closure_not_psc_eq] at hcl

private noncomputable def homeoSig (h : X0 ≃ₜ X0) : SigSet ≃ₜ SigSet := by
  have hemb : IsEmbedding (fun u : SigSet => inlX u.1) :=
    inlX_isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hrng : range (fun u : SigSet => inlX u.1) = inlX '' SigSet := by ext; simp
  let e : SigSet ≃ₜ ↑(inlX '' SigSet) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hrng)
  have hm : ∀ q : ↑(inlX '' SigSet), h q.1 ∈ inlX '' SigSet := fun q => by
    have hq : h q.1 ∈ h '' (inlX '' SigSet) := ⟨q.1, q.2, rfl⟩
    rwa [homeo_maps_SigSet h] at hq
  have hms : ∀ q : ↑(inlX '' SigSet), h.symm q.1 ∈ inlX '' SigSet := fun q => by
    have hq : h.symm q.1 ∈ h.symm '' (inlX '' SigSet) := ⟨q.1, q.2, rfl⟩
    rwa [homeo_maps_SigSet h.symm] at hq
  let hR : ↑(inlX '' SigSet) ≃ₜ ↑(inlX '' SigSet) := {
    toFun := fun q => ⟨h q.1, hm q⟩
    invFun := fun q => ⟨h.symm q.1, hms q⟩
    left_inv := fun q => Subtype.ext (h.symm_apply_apply q.1)
    right_inv := fun q => Subtype.ext (h.apply_symm_apply q.1)
    continuous_toFun := Continuous.subtype_mk (h.continuous.comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk (h.symm.continuous.comp continuous_subtype_val) _
  }
  exact e.trans (hR.trans e.symm)

private lemma inlX_homeoSig (h : X0 ≃ₜ X0) (u : SigSet) :
    inlX (homeoSig h u).1 = h (inlX u.1) := by
  have hemb : IsEmbedding (fun v : SigSet => inlX v.1) :=
    inlX_isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  have hrng : range (fun v : SigSet => inlX v.1) = inlX '' SigSet := by ext; simp
  let e : SigSet ≃ₜ ↑(inlX '' SigSet) := hemb.toHomeomorph.trans (Homeomorph.setCongr hrng)
  have he : ∀ v : SigSet, (e v).1 = inlX v.1 := fun _ => rfl
  have := he (homeoSig h u)
  change (e (e.symm ⟨h (inlX u.1), _⟩)).1 = inlX (homeoSig h u).1 at this
  rw [e.apply_symm_apply] at this
  exact this.symm

private def prevLev : ℕ → ℝ
  | 0 => 0
  | j + 1 => hLev j

private lemma hLev_mem_band (k : ℕ) : hLev k ∈ Ioo (hLev (k + 1)) (prevLev k) := by
  refine ⟨hLev_strictAnti (Nat.lt_succ_self k), ?_⟩
  cases k with
  | zero => simp [prevLev]; linarith [(hLev_bounds 0).2]
  | succ j => exact hLev_strictAnti (Nat.lt_succ_self j)

private lemma band_tooth_eq {k m : ℕ} (h : hLev m ∈ Ioo (hLev (k + 1)) (prevLev k)) : m = k := by
  rcases lt_trichotomy m k with hlt | rfl | hgt
  · cases k with
    | zero => omega
    | succ j =>
      have : prevLev (j + 1) ≤ hLev m := by
        simp only [prevLev]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | h'
        · rw [heq]
        · exact (hLev_strictAnti h').le
      linarith [h.2]
  · rfl
  · have : hLev m ≤ hLev (k + 1) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | h'
      · rw [← heq]
      · exact (hLev_strictAnti h').le
    linarith [h.1]

private def IsCut (w : SigSet) : Prop := ¬ IsPreconnected ({u : SigSet | u ≠ w})

private def IsTip (w : SigSet) : Prop :=
  ¬ IsCut w ∧ ∃ W : Set SigSet, IsOpen W ∧ w ∈ W ∧ ∀ u ∈ W, u ≠ w → IsCut u

private def IsToothPos (w : SigSet) : Prop :=
  ∃ W : Set SigSet, IsOpen W ∧ w ∈ W ∧ ∀ u ∈ W, IsCut u ∨ IsTip u

private lemma tooth_mem_SigSet (k : ℕ) {φ : ℝ} (hφ : φ ∈ Icc 0 (π / 2)) :
    tooth k φ ∈ SigSet := Or.inr (mem_iUnion.mpr ⟨k, φ, hφ, rfl⟩)

private lemma ePt_mem_SigSet (k : ℕ) : ePt k ∈ SigSet :=
  tooth_mem_SigSet k ⟨(half_pos pi_pos).le, le_rfl⟩

private lemma bPt_mem_SigSet (k : ℕ) : bPt k ∈ SigSet :=
  tooth_mem_SigSet k ⟨le_rfl, (half_pos pi_pos).le⟩

private lemma pMinus_mem_SigSet : pMinus ∈ SigSet := Or.inl ⟨rfl, rfl⟩

private lemma isCut_tooth_Ioo (k : ℕ) {φ : ℝ} (hφ : φ ∈ Ioo 0 (π / 2)) :
    IsCut ⟨tooth k φ, tooth_mem_SigSet k ⟨hφ.1.le, hφ.2.le⟩⟩ := by
  intro hpc
  let c := rLev k * sin φ
  have hc : 0 < c := mul_pos (rLev_pos k) (sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [pi_pos, hφ.2]))
  let A : Set SigSet := {u | u.1.1 3 ∈ Ioo (hLev (k + 1)) (prevLev k) ∧ c < u.1.1 1}
  let B : Set SigSet := {u | u.1.1 3 ≠ hLev k ∨ u.1.1 1 < c}
  have hA : IsOpen A :=
    (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 3).comp (continuous_subtype_val.comp continuous_subtype_val))).inter (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hB : IsOpen B :=
    (isOpen_ne.preimage ((PiLp.continuous_apply 2 _ 3).comp (continuous_subtype_val.comp continuous_subtype_val))).union (isOpen_lt ((PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const)
  have hsub : {u : SigSet | u ≠ ⟨tooth k φ, tooth_mem_SigSet k ⟨hφ.1.le, hφ.2.le⟩⟩} ⊆ A ∪ B := by
    intro u hne
    by_cases h3 : u.1.1 3 = hLev k
    · rcases u.2 with hC | hT
      · exact Or.inr (Or.inr (by rw [hC.1]; exact hc))
      · simp only [mem_iUnion, toothSet, mem_image] at hT
        rcases hT with ⟨m, α, hα, heq⟩
        have hmk : m = k := hLev_strictAnti.injective (by rw [← h3, ← heq]; rfl)
        subst hmk
        have hneα : α ≠ φ := fun h => hne (Subtype.ext (by rw [← heq, h]))
        have h1 : u.1.1 1 = rLev m * sin α := by rw [← heq]; rfl
        rcases lt_or_gt_of_ne hneα with hlt | hgt
        · refine Or.inr (Or.inr ?_)
          rw [h1]; exact mul_lt_mul_of_pos_left
            (strictMonoOn_sin ⟨by linarith [hα.1, pi_pos], hα.2⟩ ⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩ hlt)
            (rLev_pos m)
        · refine Or.inl ⟨by rw [h3]; exact hLev_mem_band m, ?_⟩
          rw [h1]; exact mul_lt_mul_of_pos_left
            (strictMonoOn_sin ⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩ ⟨by linarith [hα.1, pi_pos], hα.2⟩ hgt)
            (rLev_pos m)
    · exact Or.inr (Or.inl h3)
  have hAn : ({u : SigSet | u ≠ ⟨tooth k φ, tooth_mem_SigSet k ⟨hφ.1.le, hφ.2.le⟩⟩} ∩ A).Nonempty := by
    refine ⟨⟨ePt k, ePt_mem_SigSet k⟩, ?_, ?_⟩
    · intro h
      have h1 := congr_arg (fun u : SigSet => u.1.1 1) h
      simp [ePt, tooth, mkE4] at h1
      have : sin φ < 1 := by
        rw [← sin_pi_div_two]
        exact strictMonoOn_sin ⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩
          ⟨by linarith [pi_pos], le_rfl⟩ hφ.2
      nlinarith [rLev_pos k]
    · refine ⟨hLev_mem_band k, ?_⟩
      show c < rLev k * sin (π / 2); rw [sin_pi_div_two, mul_one]
      have : sin φ < 1 := by
        rw [← sin_pi_div_two]
        exact strictMonoOn_sin ⟨by linarith [hφ.1, pi_pos], hφ.2.le⟩
          ⟨by linarith [pi_pos], le_rfl⟩ hφ.2
      nlinarith [rLev_pos k]
  have hBn : ({u : SigSet | u ≠ ⟨tooth k φ, tooth_mem_SigSet k ⟨hφ.1.le, hφ.2.le⟩⟩} ∩ B).Nonempty :=
    ⟨⟨pMinus, pMinus_mem_SigSet⟩,
     fun h => by
       have := congr_arg (fun u : SigSet => u.1.1 1) h
       change (0 : ℝ) = c at this; linarith,
     Or.inr (show (0 : ℝ) < c from hc)⟩
  obtain ⟨u, _, huA, huB⟩ := hpc A B hA hB hsub hAn hBn
  rcases huB with h3ne | hlt
  · rcases u.2 with hC | hT
    · linarith [huA.2, show u.1.1 1 = 0 from hC.1]
    · simp only [mem_iUnion, toothSet, mem_image] at hT
      rcases hT with ⟨m, α, _, heq⟩
      have hu3 : u.1.1 3 = hLev m := by rw [← heq]; rfl
      have hmk := band_tooth_eq (k := k) (m := m) (hu3 ▸ huA.1)
      exact h3ne (hu3.trans (hmk ▸ rfl))
  · exact lt_asymm huA.2 hlt

private lemma isCut_bPt (k : ℕ) : IsCut ⟨bPt k, bPt_mem_SigSet k⟩ := by
  intro hpc
  let A : Set SigSet := {u | u.1.1 3 ∈ Ioo (hLev (k + 1)) (prevLev k) ∧ 0 < u.1.1 1}
  let B : Set SigSet := {u | u.1.1 3 ≠ hLev k ∨ u.1.1 0 < 0}
  have hA : IsOpen A :=
    (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 3).comp (continuous_subtype_val.comp continuous_subtype_val))).inter (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hB : IsOpen B :=
    (isOpen_ne.preimage ((PiLp.continuous_apply 2 _ 3).comp (continuous_subtype_val.comp continuous_subtype_val))).union (isOpen_lt ((PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const)
  have hsub : {u : SigSet | u ≠ ⟨bPt k, bPt_mem_SigSet k⟩} ⊆ A ∪ B := by
    intro u hne
    by_cases h3 : u.1.1 3 = hLev k
    · rcases u.2 with hC | hT
      · refine Or.inr (Or.inr ?_)
        have hsq : u.1.1 0 ^ 2 = rLev k ^ 2 := by
          have hn : ‖u.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.1.2
          have hs : ‖u.1.1‖ ^ 2 = ∑ i : Fin 4, u.1.1 i ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
            simp
          rw [hn, one_pow, Fin.sum_univ_four, hC.1, hC.2, h3] at hs
          linarith [rLev_sq k]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
        · exfalso; apply hne; ext i; fin_cases i <;>
            simp [bPt, tooth, mkE4, hpos, hC.1, hC.2, h3]
        · linarith [rLev_pos k]
      · simp only [mem_iUnion, toothSet, mem_image] at hT
        rcases hT with ⟨m, α, hα, heq⟩
        have hmk : m = k := hLev_strictAnti.injective (by rw [← h3, ← heq]; rfl)
        subst hmk
        rcases eq_or_lt_of_le hα.1 with rfl | hpos
        · exact (hne (Subtype.ext heq.symm)).elim
        · refine Or.inl ⟨by rw [h3]; exact hLev_mem_band m, ?_⟩
          rw [← heq]; exact mul_pos (rLev_pos m)
            (sin_pos_of_pos_of_lt_pi hpos (by linarith [pi_pos, hα.2]))
    · exact Or.inr (Or.inl h3)
  have hAn : ({u : SigSet | u ≠ ⟨bPt k, bPt_mem_SigSet k⟩} ∩ A).Nonempty :=
    ⟨⟨ePt k, ePt_mem_SigSet k⟩,
     fun h => by
       have h1 : (ePt k).1 1 = (bPt k).1 1 := congr_arg (fun u : SigSet => u.1.1 1) h
       change rLev k * sin (π / 2) = rLev k * sin 0 at h1
       rw [sin_pi_div_two, mul_one, sin_zero, mul_zero] at h1
       exact (rLev_pos k).ne' h1,
     hLev_mem_band k, by show 0 < rLev k * sin (π / 2); simp [rLev_pos k]⟩
  have hBn : ({u : SigSet | u ≠ ⟨bPt k, bPt_mem_SigSet k⟩} ∩ B).Nonempty :=
    ⟨⟨pMinus, pMinus_mem_SigSet⟩,
     fun h => by
       have := congr_arg (fun u : SigSet => u.1.1 3) h
       change (-1 : ℝ) = hLev k at this; linarith [(hLev_bounds k).1],
     Or.inl (by show (-1 : ℝ) ≠ hLev k; linarith [(hLev_bounds k).1])⟩
  obtain ⟨u, _, huA, huB⟩ := hpc A B hA hB hsub hAn hBn
  rcases u.2 with hC | hT
  · linarith [huA.2, show u.1.1 1 = 0 from hC.1]
  · simp only [mem_iUnion, toothSet, mem_image] at hT
    rcases hT with ⟨m, α, hα, heq⟩
    have hu3 : u.1.1 3 = hLev m := by rw [← heq]; rfl
    have hmk := band_tooth_eq (k := k) (m := m) (hu3 ▸ huA.1)
    subst hmk
    rcases huB with h3ne | h0lt
    · exact h3ne hu3
    · have hu0 : 0 ≤ u.1.1 0 := by
        rw [← heq]; exact mul_nonneg (rLev_pos m).le
          (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hα.1], hα.2⟩)
      linarith

private def cLoop (θ : ℝ) : SigSet :=
  ⟨⟨mkE4 (sin θ) 0 0 (-cos θ), mkS3_mem (by linear_combination sin_sq_add_cos_sq θ)⟩,
   Or.inl ⟨rfl, rfl⟩⟩

private lemma continuous_cLoop : Continuous cLoop :=
  Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _) _

private lemma Cset_mem_cLoop {w : S3} (hw : w ∈ Cset) : ∃ θ ∈ Ico 0 (2 * π), (cLoop θ).1 = w := by
  rw [Cset_eq] at hw
  rcases hw with ⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩
  · exact ⟨θ, ⟨hθ.1, by linarith [pi_pos, hθ.2]⟩, rfl⟩
  · rcases eq_or_lt_of_le hθ.1 with rfl | hpos
    · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
      ext i; fin_cases i <;> simp [cLoop, meridS, mkE4]
    · refine ⟨2 * π - θ, ⟨by linarith [hθ.2], by linarith⟩, ?_⟩
      ext i; fin_cases i <;> simp [cLoop, meridS, mkE4, sin_two_pi_sub, cos_two_pi_sub]

private lemma cLoop_join {a b : ℝ} {S : Set SigSet}
    (hS : ∀ θ ∈ Icc (min a b) (max a b), cLoop θ ∈ S) :
    JoinedIn S (cLoop a) (cLoop b) :=
  ⟨{ toFun := fun t => cLoop ((1 - (t : ℝ)) * a + (t : ℝ) * b)
     continuous_toFun := continuous_cLoop.comp (by fun_prop)
     source' := by simp
     target' := by simp },
   fun t => hS _ ⟨by rcases le_total a b with h | h
                     · rw [min_eq_left h]; nlinarith [t.2.1, t.2.2]
                     · rw [min_eq_right h]; nlinarith [t.2.1, t.2.2],
                  by rcases le_total a b with h | h
                     · rw [max_eq_right h]; nlinarith [t.2.1, t.2.2]
                     · rw [max_eq_left h]; nlinarith [t.2.1, t.2.2]⟩⟩

private lemma not_isCut_ePt (k : ℕ) : ¬ IsCut ⟨ePt k, ePt_mem_SigSet k⟩ := by
  unfold IsCut; rw [not_not]
  let S : Set SigSet := {u | u ≠ ⟨ePt k, ePt_mem_SigSet k⟩}
  have he1 : 0 < (ePt k).1 1 := by show 0 < rLev k * sin (π / 2); simp [rLev_pos k]
  have hCS : ∀ u : SigSet, u.1 ∈ Cset → u ∈ S := fun u hu h => by
    have := congr_arg (fun v : SigSet => v.1.1 1) h; change u.1.1 1 = (ePt k).1 1 at this
    rw [hu.1] at this; linarith
  have hp0 : cLoop 0 ∈ S := hCS _ ⟨rfl, rfl⟩
  refine (IsPathConnected.isConnected ⟨cLoop 0, hp0, fun u hu => ?_⟩).isPreconnected
  have hjC : ∀ v : SigSet, v.1 ∈ Cset → JoinedIn S (cLoop 0) v := fun v hv => by
    obtain ⟨θ, hθ, heq⟩ := Cset_mem_cLoop hv
    have hv' : cLoop θ = v := Subtype.ext heq
    exact hv' ▸ cLoop_join fun α _ => hCS _ ⟨rfl, rfl⟩
  rcases u.2 with hC | hT
  · exact hjC u hC
  · simp only [mem_iUnion, toothSet, mem_image] at hT
    rcases hT with ⟨m, φ, hφ, heq⟩
    have hu' : u = ⟨tooth m φ, tooth_mem_SigSet m hφ⟩ := Subtype.ext heq.symm
    rw [hu']
    refine (hjC ⟨bPt m, bPt_mem_SigSet m⟩ ⟨by simp [bPt, tooth, mkE4], rfl⟩).trans ?_
    refine ⟨{ toFun := fun t => ⟨tooth m ((t : ℝ) * φ),
                tooth_mem_SigSet m ⟨mul_nonneg t.2.1 hφ.1, (mul_le_of_le_one_left hφ.1 t.2.2).trans hφ.2⟩⟩
              continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
                (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _) _
              source' := by ext i; simp [bPt]
              target' := by ext i; simp }, fun t ht => ?_⟩
    have h3 := congr_arg (fun v : SigSet => v.1.1 3) ht
    have hmk : m = k := hLev_strictAnti.injective h3
    subst hmk
    have h1 := congr_arg (fun v : SigSet => v.1.1 1) ht
    change rLev m * sin ((t : ℝ) * φ) = rLev m * sin (π / 2) at h1
    rw [sin_pi_div_two] at h1
    have hsin1 : sin ((t : ℝ) * φ) = 1 := mul_left_cancel₀ (rLev_pos m).ne' h1
    have hlt : φ < π / 2 := lt_of_le_of_ne hφ.2 fun h => hu (by rw [hu']; subst h; rfl)
    have : sin ((t : ℝ) * φ) < sin (π / 2) :=
      strictMonoOn_sin ⟨by linarith [mul_nonneg t.2.1 hφ.1, pi_pos], by nlinarith [t.2.2, hφ.1]⟩
        ⟨by linarith [pi_pos], le_rfl⟩ (by nlinarith [t.2.2, hφ.1])
    rw [sin_pi_div_two] at this; linarith

private lemma not_isCut_Cset {w : S3} (hw : w ∈ Cset) (hnb : ∀ k, w ≠ bPt k) :
    ¬ IsCut ⟨w, Or.inl hw⟩ := by
  unfold IsCut; rw [not_not]
  let S : Set SigSet := {u | u ≠ ⟨w, Or.inl hw⟩}
  obtain ⟨θ₀, hθ₀, hwθ⟩ := Cset_mem_cLoop hw
  have hcL_inj : ∀ θ ∈ Ioo θ₀ (θ₀ + 2 * π), cLoop θ ∈ S := by
    intro θ hθ heq
    have h1 : (cLoop θ).1.1 0 = (cLoop θ₀).1.1 0 := by
      have := congr_arg (fun v : SigSet => v.1.1 0) heq; simpa [hwθ] using this
    have h2 : (cLoop θ).1.1 3 = (cLoop θ₀).1.1 3 := by
      have := congr_arg (fun v : SigSet => v.1.1 3) heq; simpa [hwθ] using this
    have hsin : sin θ = sin θ₀ := h1
    have hcos : cos θ = cos θ₀ := by change -cos θ = -cos θ₀ at h2; linarith
    have hexp : Circle.exp θ = Circle.exp θ₀ := by
      apply Circle.ext; simp only [Circle.coe_exp, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        hcos, hsin]
    obtain ⟨n, hn⟩ := (circle_exp_eq_iff θ θ₀).mp hexp
    have hpi := pi_pos
    have hnb1 : (0 : ℝ) < (n : ℝ) * (2 * π) := by linarith [hθ.1]
    have hnb2 : (n : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hθ.2]
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (mul_pos_iff_of_pos_right (by positivity)).mp hnb1
    have hn1 : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hnb2 (by positivity)
    omega
  let base := cLoop (θ₀ + π)
  have hbase : base ∈ S := hcL_inj _ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hjC : ∀ v : SigSet, v.1 ∈ Cset → v ∈ S → JoinedIn S base v := by
    intro v hv hvS
    obtain ⟨α, hα, hvα⟩ := Cset_mem_cLoop hv
    have hne : α ≠ θ₀ := fun h => hvS (Subtype.ext (by rw [← hvα, h, hwθ]))
    let α' := if θ₀ < α then α else α + 2 * π
    have hα' : α' ∈ Ioo θ₀ (θ₀ + 2 * π) := by
      simp only [α']; split_ifs with h
      · exact ⟨h, by linarith [hα.2, hθ₀.1]⟩
      · exact ⟨by linarith [hα.1, hθ₀.2], by linarith [lt_of_le_of_ne (not_lt.mp h) hne]⟩
    have hcα' : cLoop α' = v := by
      apply Subtype.ext; rw [← hvα]; simp only [α']; split_ifs
      · rfl
      · ext i; fin_cases i <;> simp [cLoop, mkE4, sin_add_two_pi, cos_add_two_pi]
    rw [← hcα']
    exact cLoop_join fun β hβ => hcL_inj β
      ⟨lt_of_lt_of_le (lt_min (by linarith [pi_pos]) hα'.1) hβ.1,
       lt_of_le_of_lt hβ.2 (max_lt (by linarith [pi_pos]) hα'.2)⟩
  refine (IsPathConnected.isConnected ⟨base, hbase, fun u hu => ?_⟩).isPreconnected
  rcases u.2 with hC | hT
  · exact hjC u hC hu
  · simp only [mem_iUnion, toothSet, mem_image] at hT
    rcases hT with ⟨k, φ, hφ, heq⟩
    have hu' : u = ⟨tooth k φ, tooth_mem_SigSet k hφ⟩ := Subtype.ext heq.symm
    rw [hu']
    have hbS : (⟨bPt k, bPt_mem_SigSet k⟩ : SigSet) ∈ S := fun h =>
      hnb k (congr_arg Subtype.val h).symm
    refine (hjC _ ⟨by simp [bPt, tooth, mkE4], rfl⟩ hbS).trans ?_
    refine ⟨{ toFun := fun t => ⟨tooth k ((t : ℝ) * φ),
                tooth_mem_SigSet k ⟨mul_nonneg t.2.1 hφ.1, (mul_le_of_le_one_left hφ.1 t.2.2).trans hφ.2⟩⟩
              continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
                (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _) _
              source' := by ext i; simp [bPt]
              target' := by ext i; simp }, fun t ht => ?_⟩
    rcases eq_or_lt_of_le (mul_nonneg t.2.1 hφ.1) with h0 | hpos
    · apply hbS; rw [← ht]; apply Subtype.ext; show bPt k = tooth k ((t : ℝ) * φ); rw [← h0]; rfl
    · have h1 := congr_arg (fun v : SigSet => v.1.1 1) ht
      change rLev k * sin ((t : ℝ) * φ) = w.1 1 at h1
      rw [hw.1] at h1
      have hltp : (t : ℝ) * φ < π := lt_of_le_of_lt ((mul_le_of_le_one_left hφ.1 t.2.2).trans hφ.2) (by linarith [pi_pos])
      linarith [mul_pos (rLev_pos k) (sin_pos_of_pos_of_lt_pi hpos hltp)]

private lemma Cset_nonbase_dense (u : SigSet) (hu : u.1 ∈ Cset)
    {W : Set SigSet} (hW : IsOpen W) (huW : u ∈ W) :
    ∃ v ∈ W, v.1 ∈ Cset ∧ ∀ k, v.1 ≠ bPt k := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW u huW
  obtain ⟨θ, hθ, huθ⟩ := Cset_mem_cLoop hu
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage continuous_cLoop) θ
    (by show dist (cLoop θ) u < ε; rw [show cLoop θ = u from Subtype.ext huθ]; simp [hε])
  have hunc : ¬ (Ioo θ (θ + δ)).Countable := fun hc =>
    (lt_of_le_of_lt (Cardinal.le_aleph0_iff_set_countable.mpr hc) Cardinal.aleph0_lt_continuum).ne
      (Cardinal.mk_Ioo_real (by linarith))
  have hcnt : {α : ℝ | ∃ k : ℕ, (cLoop α).1 = bPt k}.Countable := by
    let S : Set ℝ := ⋃ k : ℕ, ⋃ n : ℤ, {θLev k + n * (2 * π)}
    have hSc : S.Countable := countable_iUnion fun _ => countable_iUnion fun _ => countable_singleton _
    refine hSc.mono fun α ⟨k, hk⟩ => ?_
    have h0 : sin α = sin (θLev k) := by
      have := congr_arg (fun w : S3 => w.1 0) hk; simpa [cLoop, bPt, tooth, mkE4, sin_θLev] using this
    have h3 : cos α = cos (θLev k) := by
      have := congr_arg (fun w : S3 => w.1 3) hk
      change -cos α = hLev k at this; rw [← cos_θLev k] at this; linarith
    have hexp : Circle.exp α = Circle.exp (θLev k) := by
      apply Circle.ext; simp only [Circle.coe_exp, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        h3, h0]
    obtain ⟨n, hn⟩ := (circle_exp_eq_iff α (θLev k)).mp hexp
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨n, mem_singleton_iff.mpr (by linarith)⟩⟩
  have hne : (Ioo θ (θ + δ) \ {α | ∃ k, (cLoop α).1 = bPt k}).Nonempty := by
    by_contra hemp
    exact hunc (hcnt.mono (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hemp)))
  obtain ⟨α, ⟨hα1, hα2⟩, hαnb⟩ := hne
  refine ⟨cLoop α, hεW (hδW (by show |α - θ| < δ; rw [abs_of_pos (by linarith)]; linarith)),
    ⟨rfl, rfl⟩, fun k hk => hαnb ⟨k, hk⟩⟩

private def toothOpen (k : ℕ) : Set SigSet :=
  {u | u.1.1 3 ∈ Ioo (hLev (k + 1)) (prevLev k) ∧ 0 < u.1.1 1}

private lemma isOpen_toothOpen (k : ℕ) : IsOpen (toothOpen k) :=
  (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 3).comp (continuous_subtype_val.comp continuous_subtype_val))).inter (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_subtype_val)))

private lemma mem_toothOpen_iff (k : ℕ) (u : SigSet) :
    u ∈ toothOpen k ↔ ∃ φ ∈ Ioc 0 (π / 2), u.1 = tooth k φ := by
  constructor
  · rintro ⟨h3, h1⟩
    rcases u.2 with hC | hT
    · linarith [show u.1.1 1 = 0 from hC.1]
    · simp only [mem_iUnion, toothSet, mem_image] at hT
      rcases hT with ⟨m, φ, hφ, heq⟩
      have hmk : m = k := band_tooth_eq (by rw [← heq] at h3; exact h3)
      subst hmk
      rcases eq_or_lt_of_le hφ.1 with rfl | hpos
      · rw [← heq] at h1; simp [tooth, mkE4] at h1
      · exact ⟨φ, ⟨hpos, hφ.2⟩, heq.symm⟩
  · rintro ⟨φ, hφ, heq⟩
    refine ⟨by rw [heq]; exact hLev_mem_band k, ?_⟩
    rw [heq]; exact mul_pos (rLev_pos k) (sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [pi_pos, hφ.2]))

private lemma isTip_iff (w : SigSet) : IsTip w ↔ ∃ k : ℕ, w.1 = ePt k := by
  constructor
  · rintro ⟨hnc, W, hW, hwW, hcut⟩
    rcases w.2 with hC | hT
    · obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW w hwW
      obtain ⟨θ, hθ, hwθ⟩ := Cset_mem_cLoop hC
      obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage continuous_cLoop) θ
        (by show dist (cLoop θ) w < ε; rw [show cLoop θ = w from Subtype.ext hwθ]; simp [hε])
      let d := min δ π
      have hd : 0 < d := lt_min hδ pi_pos
      obtain ⟨v, hvW, hvC, hvnb⟩ := Cset_nonbase_dense (cLoop (θ + d / 2)) ⟨rfl, rfl⟩
        (hW.sdiff isClosed_singleton)
        ⟨hεW (hδW (by show |θ + d / 2 - θ| < δ; rw [add_sub_cancel_left, abs_of_pos (half_pos hd)]
                      linarith [min_le_left δ π])),
         fun heq => by
           have h0 : sin (θ + d / 2) = sin θ := by
             have h0' : (cLoop (θ + d / 2)).1.1 0 = w.1.1 0 := congr_arg (fun z : SigSet => z.1.1 0) heq
             rw [← hwθ] at h0'; exact h0'
           have h3 : cos (θ + d / 2) = cos θ := by
             have := congr_arg (fun z : SigSet => z.1.1 3) heq
             change -cos (θ + d / 2) = w.1.1 3 at this; rw [← hwθ] at this
             change -cos (θ + d / 2) = -cos θ at this; linarith
           have hexp : Circle.exp (θ + d / 2) = Circle.exp θ := by
             apply Circle.ext; simp only [Circle.coe_exp, Complex.exp_mul_I]
             rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
               h3, h0]
           obtain ⟨n, hn⟩ := (circle_exp_eq_iff _ _).mp hexp
           have hle : d ≤ π := min_le_right δ π
           have h1 : (0 : ℝ) < (n : ℝ) * (2 * π) := by linarith
           have h2 : (n : ℝ) * (2 * π) < 1 * (2 * π) := by linarith
           have hn0 : (0 : ℤ) < n := by exact_mod_cast (mul_pos_iff_of_pos_right (by positivity)).mp h1
           have hn1 : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 (by positivity)
           omega⟩
      exact (not_isCut_Cset hvC hvnb (hcut v hvW.1 hvW.2)).elim
    · simp only [mem_iUnion, toothSet, mem_image] at hT
      rcases hT with ⟨k, φ, hφ, heq⟩
      rcases eq_or_lt_of_le hφ.1 with rfl | hpos
      · have hw' : w = ⟨bPt k, bPt_mem_SigSet k⟩ := Subtype.ext heq.symm
        exact (hnc (hw' ▸ isCut_bPt k)).elim
      · rcases eq_or_lt_of_le hφ.2 with rfl | hlt
        · exact ⟨k, heq.symm⟩
        · have hw' : w = ⟨tooth k φ, tooth_mem_SigSet k hφ⟩ := Subtype.ext heq.symm
          exact (hnc (hw' ▸ isCut_tooth_Ioo k ⟨hpos, hlt⟩)).elim
  · rintro ⟨k, heq⟩
    have hw' : w = ⟨ePt k, ePt_mem_SigSet k⟩ := Subtype.ext heq
    subst hw'
    refine ⟨not_isCut_ePt k, toothOpen k, isOpen_toothOpen k,
      (mem_toothOpen_iff k _).mpr ⟨π / 2, ⟨half_pos pi_pos, le_rfl⟩, rfl⟩, fun u hu hne => ?_⟩
    obtain ⟨φ, hφ, huφ⟩ := (mem_toothOpen_iff k u).mp hu
    have hlt : φ < π / 2 := lt_of_le_of_ne hφ.2 fun h => hne (Subtype.ext (by rw [huφ, h]; rfl))
    have hu' : u = ⟨tooth k φ, tooth_mem_SigSet k ⟨hφ.1.le, hφ.2⟩⟩ := Subtype.ext huφ
    exact hu' ▸ isCut_tooth_Ioo k ⟨hφ.1, hlt⟩

private lemma isToothPos_iff (w : SigSet) : IsToothPos w ↔ w.1 ∉ Cset := by
  constructor
  · rintro ⟨W, hW, hwW, hall⟩ hwC
    obtain ⟨v, hvW, hvC, hvnb⟩ := Cset_nonbase_dense w hwC hW hwW
    rcases hall v hvW with hcut | htip
    · exact not_isCut_Cset hvC hvnb hcut
    · obtain ⟨k, hvk⟩ := (isTip_iff v).mp htip
      have := hvC.1; rw [hvk] at this
      change rLev k * sin (π / 2) = 0 at this; rw [sin_pi_div_two, mul_one] at this
      exact (rLev_pos k).ne' this
  · intro hnC
    rcases w.2 with hC | hT
    · exact (hnC hC).elim
    · simp only [mem_iUnion, toothSet, mem_image] at hT
      rcases hT with ⟨k, φ, hφ, heq⟩
      have hpos : 0 < φ := lt_of_le_of_ne hφ.1 fun h0 =>
        hnC (by rw [← heq, ← h0]; exact ⟨by simp [tooth, mkE4], rfl⟩)
      refine ⟨toothOpen k, isOpen_toothOpen k, (mem_toothOpen_iff k w).mpr ⟨φ, ⟨hpos, hφ.2⟩, heq.symm⟩,
        fun u hu => ?_⟩
      obtain ⟨α, hα, huα⟩ := (mem_toothOpen_iff k u).mp hu
      rcases eq_or_lt_of_le hα.2 with rfl | hlt
      · exact Or.inr ((isTip_iff u).mpr ⟨k, huα⟩)
      · have hu' : u = ⟨tooth k α, tooth_mem_SigSet k ⟨hα.1.le, hα.2⟩⟩ := Subtype.ext huα
        exact Or.inl (hu' ▸ isCut_tooth_Ioo k ⟨hα.1, hlt⟩)

private lemma homeoSig_isCut (g : SigSet ≃ₜ SigSet) (w : SigSet) : IsCut (g w) ↔ IsCut w := by
  suffices ∀ (f : SigSet ≃ₜ SigSet) (u : SigSet), IsCut (f u) → IsCut u from
    ⟨fun h => this g w h, fun h => this g.symm (g w) (by simpa using h)⟩
  intro f u hcut hpc
  apply hcut
  have : {v : SigSet | v ≠ f u} = f '' {v : SigSet | v ≠ u} := by
    ext v; constructor
    · intro hne; exact ⟨f.symm v, fun h => hne (by rw [← h, f.apply_symm_apply]),
        f.apply_symm_apply v⟩
    · rintro ⟨z, hz, rfl⟩ h; exact hz (f.injective h)
  rw [this]; exact hpc.image f f.continuous.continuousOn

private lemma homeoSig_isTip (g : SigSet ≃ₜ SigSet) (w : SigSet) : IsTip (g w) ↔ IsTip w := by
  suffices ∀ (f : SigSet ≃ₜ SigSet) (u : SigSet), IsTip u → IsTip (f u) from
    ⟨fun h => by simpa using this g.symm (g w) h, this g w⟩
  rintro f u ⟨hnc, W, hW, huW, hcut⟩
  refine ⟨fun h => hnc ((homeoSig_isCut f u).mp h), f.symm ⁻¹' W, hW.preimage f.symm.continuous,
    by simpa using huW, fun v hv hne => ?_⟩
  have := hcut (f.symm v) hv (fun h => hne (by simpa using congr_arg f h))
  simpa using (homeoSig_isCut f (f.symm v)).mpr this

private lemma homeo_maps_Sig_diff_C (h : X0 ≃ₜ X0) {w : S3} (hw : w ∈ SigSet \ Cset) :
    h (inlX w) ∈ inlX '' (SigSet \ Cset) := by
  let u : SigSet := ⟨w, hw.1⟩
  have htp : IsToothPos u := (isToothPos_iff u).mpr hw.2
  have htp' : IsToothPos (homeoSig h u) := by
    rcases htp with ⟨W, hW, huW, hall⟩
    refine ⟨(homeoSig h).symm ⁻¹' W, hW.preimage (homeoSig h).symm.continuous,
      by simpa using huW, fun v hv => ?_⟩
    rcases hall _ hv with hc | ht
    · exact Or.inl (by simpa using (homeoSig_isCut (homeoSig h) _).mpr hc)
    · exact Or.inr (by simpa using (homeoSig_isTip (homeoSig h) _).mpr ht)
  refine ⟨(homeoSig h u).1, ⟨(homeoSig h u).2, (isToothPos_iff _).mp htp'⟩, ?_⟩
  exact inlX_homeoSig h u

private lemma s3_compl_SigSet_pathConnected : IsPathConnected (univ \ SigSet : Set S3) := by
  let wStar : S3 := ⟨mkE4 0 0 1 0, mkS3_mem (by norm_num)⟩
  have hwStar : wStar ∈ (univ \ SigSet : Set S3) :=
    ⟨trivial, fun h => by have := SigSet_subset_S2eq h; change (1 : ℝ) = 0 at this; norm_num at this⟩
  have hup : IsPathConnected (s3OpenSet 3 (by decide) true) := by
    have himg : s3Hemi 3 (by decide) true '' ball 0 1 = s3OpenSet 3 (by decide) true := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩; exact s3Hemi_mem_open 3 _ true hx
      · intro hu; obtain ⟨hb, heq⟩ := s3Proj_mem_ball 3 _ true hu; exact ⟨_, hb, heq⟩
    rw [← himg]
    exact ((convex_ball (0 : Fin 3 → ℝ) 1).isPathConnected
      (Metric.nonempty_ball.mpr zero_lt_one)).image'
      ((s3Hemi_continuousOn 3 _ true).mono ball_subset_closedBall)
  have hup_sub : s3OpenSet 3 (by decide) true ⊆ univ \ SigSet := fun u hu =>
    ⟨trivial, fun h => by
      have h0 : u.1 2 = 0 := SigSet_subset_S2eq h
      have hp : 0 < u.1 2 := hu.1; linarith⟩
  have hwup : wStar ∈ s3OpenSet 3 (by decide) true := ⟨by show (0 : ℝ) < 1; norm_num, fun k hk => by omega⟩
  refine ⟨wStar, hwStar, fun u hu => ?_⟩
  let rot : ℝ → S3 := fun θ =>
    ⟨mkE4 (u.1 0) (u.1 1 * cos θ - u.1 2 * sin θ) (u.1 1 * sin θ + u.1 2 * cos θ) (u.1 3),
     mkS3_mem (by
       have hn : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
       have hs : ‖u.1‖ ^ 2 = ∑ i : Fin 4, u.1 i ^ 2 := by
         rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]; simp
       rw [hn, one_pow, Fin.sum_univ_four] at hs
       have hsc := sin_sq_add_cos_sq θ
       calc u.1 0 ^ 2 + (u.1 1 * cos θ - u.1 2 * sin θ) ^ 2 +
              (u.1 1 * sin θ + u.1 2 * cos θ) ^ 2 + u.1 3 ^ 2
           = u.1 0 ^ 2 + (u.1 1 ^ 2 + u.1 2 ^ 2) * (sin θ ^ 2 + cos θ ^ 2) + u.1 3 ^ 2 := by ring
         _ = 1 := by rw [hsc]; linarith)⟩
  have hrot_c : Continuous rot := Continuous.subtype_mk
    (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _
  have hrot0 : rot 0 = u := by ext i; fin_cases i <;> simp [rot, mkE4]
  have hjoin : ∀ α : ℝ, 0 < (rot α).1 2 →
      (∀ t : I, t ≠ 0 → (rot ((t : ℝ) * α)).1 2 ≠ 0) →
      JoinedIn (univ \ SigSet) wStar u := by
    intro α hα hnz
    have hj1 := (hup.joinedIn _ hwup _ ⟨hα, fun k hk => by omega⟩).mono hup_sub
    have hj2 : JoinedIn (univ \ SigSet) u (rot α) :=
      ⟨{ toFun := fun t => rot ((t : ℝ) * α)
         continuous_toFun := hrot_c.comp (by fun_prop)
         source' := by simpa using hrot0
         target' := by simp }, fun t => by
        by_cases ht0 : t = 0
        · subst ht0; simpa [hrot0] using hu
        · exact ⟨trivial, fun h => hnz t ht0 (SigSet_subset_S2eq h)⟩⟩
    exact hj1.trans hj2.symm
  have hsig1_nn : ∀ v : S3, v ∈ SigSet → 0 ≤ v.1 1 := by
    rintro v (hC | hT)
    · rw [hC.1]
    · simp only [mem_iUnion, toothSet, mem_image] at hT
      rcases hT with ⟨k, φ, hφ, rfl⟩
      exact mul_nonneg (rLev_pos k).le
        (sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [pi_pos, hφ.2]))
  have hdn : IsPathConnected (s3OpenSet 3 (by decide) false) := by
    have himg : s3Hemi 3 (by decide) false '' ball 0 1 = s3OpenSet 3 (by decide) false := by
      ext v; constructor
      · rintro ⟨x, hx, rfl⟩; exact s3Hemi_mem_open 3 _ false hx
      · intro hv; obtain ⟨hb, heq⟩ := s3Proj_mem_ball 3 _ false hv; exact ⟨_, hb, heq⟩
    rw [← himg]
    exact ((convex_ball (0 : Fin 3 → ℝ) 1).isPathConnected
      (Metric.nonempty_ball.mpr zero_lt_one)).image'
      ((s3Hemi_continuousOn 3 _ false).mono ball_subset_closedBall)
  have hdn_sub : s3OpenSet 3 (by decide) false ⊆ univ \ SigSet := fun v hv =>
    ⟨trivial, fun h => by
      have h0 : v.1 2 = 0 := SigSet_subset_S2eq h
      have hn : v.1 2 < 0 := hv.1; linarith⟩
  let wDn : S3 := ⟨mkE4 0 0 (-1) 0, mkS3_mem (by norm_num)⟩
  have hbridge : JoinedIn (univ \ SigSet) wStar wDn :=
    ⟨{ toFun := fun t => ⟨mkE4 0 (-sin (π * (t : ℝ))) (cos (π * (t : ℝ))) 0,
         mkS3_mem (by linear_combination sin_sq_add_cos_sq (π * (t : ℝ)))⟩
       continuous_toFun := Continuous.subtype_mk
         (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _
       source' := by ext i; fin_cases i <;> simp [wStar, mkE4]
       target' := by ext i; fin_cases i <;> simp [wDn, mkE4] },
     fun t => ⟨trivial, fun hs => by
       have h2 : cos (π * (t : ℝ)) = 0 := SigSet_subset_S2eq hs
       have h1 : 0 ≤ -sin (π * (t : ℝ)) := hsig1_nn _ hs
       have hsq := sin_sq_add_cos_sq (π * (t : ℝ))
       rw [h2, zero_pow (by norm_num), add_zero] at hsq
       have hsn := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le t.2.1)
         (by nlinarith [pi_pos, t.2.2])
       nlinarith⟩⟩
  rcases lt_trichotomy (u.1 2) 0 with hneg | hz2 | hpos
  · exact hbridge.trans ((hdn.joinedIn _ ⟨by show (-1 : ℝ) < 0; norm_num, fun k hk => by omega⟩
      _ ⟨hneg, fun k hk => by omega⟩).mono hdn_sub)
  · rcases lt_or_gt_of_ne (show u.1 1 ≠ 0 from fun h1 => hu.2 (Or.inl ⟨h1, hz2⟩)) with h1neg | h1pos
    · refine hjoin (-(π / 2)) (by show 0 < u.1 1 * sin (-(π / 2)) + u.1 2 * cos (-(π / 2)); simp [hz2]; linarith)
        fun t ht0 => ?_
      have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
      show u.1 1 * sin ((t : ℝ) * -(π / 2)) + u.1 2 * cos ((t : ℝ) * -(π / 2)) ≠ 0
      rw [hz2, zero_mul, add_zero, show (t : ℝ) * -(π / 2) = -((t : ℝ) * (π / 2)) by ring, sin_neg]
      have hsp := sin_pos_of_pos_of_lt_pi (x := (t : ℝ) * (π / 2))
        (mul_pos htpos (half_pos pi_pos)) (by nlinarith [pi_pos, t.2.2])
      nlinarith
    · refine hjoin (π / 2) (by show 0 < u.1 1 * sin (π / 2) + u.1 2 * cos (π / 2); simp [hz2]; linarith)
        fun t ht0 => ?_
      have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h => ht0 (Subtype.ext h.symm))
      show u.1 1 * sin ((t : ℝ) * (π / 2)) + u.1 2 * cos ((t : ℝ) * (π / 2)) ≠ 0
      rw [hz2, zero_mul, add_zero]
      have hsp := sin_pos_of_pos_of_lt_pi (x := (t : ℝ) * (π / 2))
        (mul_pos htpos (half_pos pi_pos)) (by nlinarith [pi_pos, t.2.2])
      nlinarith
  · exact (hup.joinedIn _ hwup _ ⟨hpos, fun k hk => by omega⟩).mono hup_sub

private def wStar : S3 := ⟨mkE4 0 0 1 0, mkS3_mem (by norm_num)⟩

private lemma wStar_not_SigSet : wStar ∉ SigSet := fun h => by
  have : (1 : ℝ) = 0 := SigSet_subset_S2eq h; norm_num at this

private lemma homeo_maps_S3_diff_C (h : X0 ≃ₜ X0)
    (hstar : h (inlX wStar) ∈ inlX '' (univ \ SigSet))
    {w : S3} (hw : w ∉ Cset) : ∃ w' : S3, w' ∉ Cset ∧ h (inlX w) = inlX w' := by
  by_cases hwS : w ∈ SigSet
  · obtain ⟨w', ⟨_, hnC⟩, heq⟩ := homeo_maps_Sig_diff_C h ⟨hwS, hw⟩
    exact ⟨w', hnC, heq.symm⟩
  · obtain ⟨U1, hU1, h1S, h1D⟩ := isOpen_of_compat (univ \ SigSet) ∅
      (isOpen_univ.sdiff isClosed_SigSet) isOpen_empty (fun z _ => by simp [ψ_mem_SigSet z])
    obtain ⟨U2, hU2, h2S, h2D⟩ := isOpen_of_compat ∅ {z : Cube3 | ‖z.1‖ < 1}
      isOpen_empty (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
      (fun z hz => by simp [hz])
    have hcov : (inlX '' SigSet)ᶜ ⊆ U1 ∪ U2 := fun q hq => by
      rcases Quotient.exists_rep q with ⟨u | z, rfl⟩
      · exact Or.inl (show u ∈ inlX ⁻¹' U1 by rw [h1S]; exact ⟨trivial, fun hs => hq ⟨u, hs, rfl⟩⟩)
      · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp z.2) with heq | hlt
        · exact False.elim (hq ⟨ψ z, ψ_mem_SigSet z, (inrX_eq_inlX heq).symm⟩)
        · exact Or.inr (show z ∈ inrX ⁻¹' U2 by rw [h2D]; exact hlt)
    have hdisj : Disjoint U1 U2 := Set.disjoint_left.mpr fun q hq1 hq2 => by
      rcases Quotient.exists_rep q with ⟨u | z, rfl⟩
      · have : u ∈ inlX ⁻¹' U2 := hq2; rw [h2S] at this; exact this
      · have : z ∈ inrX ⁻¹' U1 := hq1; rw [h1D] at this; exact this
    obtain ⟨α, hα⟩ := s3_compl_SigSet_pathConnected.joinedIn _ ⟨trivial, wStar_not_SigSet⟩ _
      ⟨trivial, hwS⟩
    let β : I → X0 := fun t => h (inlX (α t))
    have hβc : Continuous β := h.continuous.comp (continuous_inlX.comp α.continuous)
    have hβ_in : ∀ t : I, β t ∈ U1 ∪ U2 := fun t => hcov fun hs => by
      rw [← homeo_maps_SigSet h] at hs
      rcases hs with ⟨p, hp, heq⟩
      obtain rfl := h.injective heq
      rcases hp with ⟨v, hv, hveq⟩
      exact (hα t).2 (inlX_injective hveq ▸ hv)
    have hβ0 : β 0 ∈ U1 := by
      simp only [β, α.source]
      rcases hstar with ⟨v, hv, heq⟩
      rw [← heq]; change v ∈ inlX ⁻¹' U1; rwa [h1S]
    have hβ1 : β 1 ∈ U1 := by
      by_contra hn1
      have hβ12 : β 1 ∈ U2 := (hβ_in 1).resolve_left hn1
      obtain ⟨t, _, ht1, ht2⟩ := isPreconnected_univ
        (β ⁻¹' U1) (β ⁻¹' U2) (hU1.preimage hβc) (hU2.preimage hβc)
        (fun s _ => hβ_in s) ⟨0, trivial, hβ0⟩ ⟨1, trivial, hβ12⟩
      exact Set.disjoint_left.mp hdisj ht1 ht2
    simp only [β, α.target] at hβ1
    rcases Quotient.exists_rep (h (inlX w)) with ⟨w' | z, heq⟩
    · rw [← heq] at hβ1
      have hw' : w' ∈ univ \ SigSet := by change w' ∈ inlX ⁻¹' U1 at hβ1; rwa [h1S] at hβ1
      exact ⟨w', fun hC => hw'.2 (Or.inl hC), heq.symm⟩
    · rw [← heq] at hβ1
      have : z ∈ inrX ⁻¹' U1 := hβ1; rw [h1D] at this; exact this.elim

end Rigidity

section TwistsAndDisproof

private def θTwist (k : ℕ) (z3 : ℝ) : ℝ :=
  2 * π * max 0 (min 1 ((z3 - hLev (k + 1)) / (hLev k - hLev (k + 1))))

private lemma continuous_θTwist (k : ℕ) : Continuous (θTwist k) := by
  unfold θTwist; fun_prop

private lemma θTwist_of_le (k : ℕ) {z3 : ℝ} (h : z3 ≤ hLev (k + 1)) : θTwist k z3 = 0 := by
  have hpos : 0 < hLev k - hLev (k + 1) := sub_pos.mpr (hLev_strictAnti (Nat.lt_succ_self k))
  have hnp : (z3 - hLev (k + 1)) / (hLev k - hLev (k + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le
  unfold θTwist; rw [min_eq_right (hnp.trans zero_le_one), max_eq_left hnp, mul_zero]

private lemma θTwist_of_ge (k : ℕ) {z3 : ℝ} (h : hLev k ≤ z3) : θTwist k z3 = 2 * π := by
  have hpos : 0 < hLev k - hLev (k + 1) := sub_pos.mpr (hLev_strictAnti (Nat.lt_succ_self k))
  have hge1 : 1 ≤ (z3 - hLev (k + 1)) / (hLev k - hLev (k + 1)) :=
    (one_le_div hpos).mpr (by linarith)
  unfold θTwist; rw [min_eq_left hge1, max_eq_right zero_le_one, mul_one]

private def rotS3 (θ : ℝ) (w : S3) : S3 :=
  ⟨mkE4 (w.1 0) (w.1 1 * cos θ - w.1 2 * sin θ) (w.1 1 * sin θ + w.1 2 * cos θ) (w.1 3),
   mkS3_mem (by
     have hn : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
     have hs : ‖w.1‖ ^ 2 = ∑ i : Fin 4, w.1 i ^ 2 := by
       rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]; simp
     rw [hn, one_pow, Fin.sum_univ_four] at hs
     calc w.1 0 ^ 2 + (w.1 1 * cos θ - w.1 2 * sin θ) ^ 2 +
            (w.1 1 * sin θ + w.1 2 * cos θ) ^ 2 + w.1 3 ^ 2
         = w.1 0 ^ 2 + (w.1 1 ^ 2 + w.1 2 ^ 2) * (sin θ ^ 2 + cos θ ^ 2) + w.1 3 ^ 2 := by ring
       _ = 1 := by rw [sin_sq_add_cos_sq]; linarith)⟩

private lemma rotS3_add (α β : ℝ) (w : S3) : rotS3 α (rotS3 β w) = rotS3 (α + β) w := by
  ext i; fin_cases i <;> simp [rotS3, mkE4, cos_add, sin_add] <;> ring

private lemma rotS3_zero (w : S3) : rotS3 0 w = w := by
  ext i; fin_cases i <;> simp [rotS3, mkE4]

private lemma rotS3_two_pi (w : S3) : rotS3 (2 * π) w = w := by
  ext i; fin_cases i <;> simp [rotS3, mkE4]

private lemma rotS3_neg_two_pi (w : S3) : rotS3 (-(2 * π)) w = w := by
  ext i; fin_cases i <;> simp [rotS3, mkE4]

private lemma rotS3_fix_SigSet (k : ℕ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    {w : S3} (hw : w ∈ SigSet) : rotS3 (sgn * θTwist k (w.1 3)) w = w := by
  rcases hw with hC | hT
  · ext i; fin_cases i <;> simp [rotS3, mkE4, hC.1, hC.2]
  · simp only [mem_iUnion, toothSet, mem_image] at hT
    rcases hT with ⟨j, φ, _, rfl⟩
    have hj3 : (tooth j φ).1 3 = hLev j := rfl
    rw [hj3]
    rcases le_or_gt j k with hle | hgt
    · have hge : hLev k ≤ hLev j := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact (hLev_strictAnti hlt).le
      rw [θTwist_of_ge k hge]
      rcases hsgn with rfl | rfl
      · simpa using rotS3_two_pi _
      · simpa using rotS3_neg_two_pi _
    · have hle' : hLev j ≤ hLev (k + 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt
        · rw [← heq]
        · exact (hLev_strictAnti hlt).le
      rw [θTwist_of_le k hle', mul_zero, rotS3_zero]

private def twistMap (k : ℕ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) : X0 → X0 :=
  Quotient.lift
    (fun s => match s with
      | .inl w => inlX (rotS3 (sgn * θTwist k (w.1 3)) w)
      | .inr z => inrX z)
    (fun a b hab => by
      cases a <;> cases b <;> change attachRel _ _ at hab <;> dsimp only [attachRel] at hab
      · subst hab; rfl
      · rename_i b; rcases hab with ⟨hz, rfl⟩
        change inlX (rotS3 (sgn * θTwist k ((ψ b).1 3)) (ψ b)) = inrX b
        rw [rotS3_fix_SigSet k sgn hsgn (ψ_mem_SigSet b), ← inrX_eq_inlX hz]
      · rename_i a _; rcases hab with ⟨hz, rfl⟩
        change inrX a = inlX (rotS3 (sgn * θTwist k ((ψ a).1 3)) (ψ a))
        rw [rotS3_fix_SigSet k sgn hsgn (ψ_mem_SigSet a), inrX_eq_inlX hz]
      · exact Quotient.sound hab)

private lemma continuous_twistMap (k : ℕ) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    Continuous (twistMap k sgn hsgn) := by
  refine isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sum_dom.mpr ⟨?_, continuous_inrX⟩)
  have hθ : Continuous (fun w : S3 => sgn * θTwist k (w.1 3)) :=
    continuous_const.mul ((continuous_θTwist k).comp (by fun_prop))
  exact continuous_inlX.comp (Continuous.subtype_mk
    (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _)

private noncomputable def twist (k : ℕ) : X0 ≃ₜ X0 where
  toFun := twistMap k 1 (Or.inl rfl)
  invFun := twistMap k (-1) (Or.inr rfl)
  left_inv := fun q => by
    rcases Quotient.exists_rep q with ⟨w | z, rfl⟩
    · show inlX (rotS3 _ (rotS3 _ w)) = inlX w
      have h3 : (rotS3 (1 * θTwist k (w.1 3)) w).1 3 = w.1 3 := rfl
      rw [h3, rotS3_add, show (-1 : ℝ) * θTwist k (w.1 3) + 1 * θTwist k (w.1 3) = 0 by ring,
        rotS3_zero]
    · rfl
  right_inv := fun q => by
    rcases Quotient.exists_rep q with ⟨w | z, rfl⟩
    · show inlX (rotS3 _ (rotS3 _ w)) = inlX w
      have h3 : (rotS3 ((-1) * θTwist k (w.1 3)) w).1 3 = w.1 3 := rfl
      rw [h3, rotS3_add, show (1 : ℝ) * θTwist k (w.1 3) + (-1) * θTwist k (w.1 3) = 0 by ring,
        rotS3_zero]
    · rfl
  continuous_toFun := continuous_twistMap k 1 (Or.inl rfl)
  continuous_invFun := continuous_twistMap k (-1) (Or.inr rfl)

private lemma twist_fix_outside (k : ℕ) (q : X0)
    (hq : ¬ ∃ w : S3, w.1 3 ≤ hLev k ∧ q = inlX w) : twist k q = q := by
  rcases Quotient.exists_rep q with ⟨w | z, rfl⟩
  · have hgt : hLev k < w.1 3 := not_le.mp fun hle => hq ⟨w, hle, rfl⟩
    show inlX (rotS3 (1 * θTwist k (w.1 3)) w) = inlX w
    rw [θTwist_of_ge k hgt.le, one_mul, rotS3_two_pi]
  · rfl

private lemma cap_eventually_subset {W : Set X0} (hW : IsOpen W) (hp : inlX pMinus ∈ W) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ w : S3, w.1 3 ≤ hLev k → inlX w ∈ W := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp (hW.preimage continuous_inlX) pMinus hp
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (sq_pos_of_pos hε) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨K, fun k hk w hw => hεW ?_⟩
  have hle : hLev k ≤ hLev K := by
    rcases eq_or_lt_of_le hk with heq | hlt
    · rw [heq]
    · exact (hLev_strictAnti hlt).le
  have hd2 : dist w pMinus ^ 2 < ε ^ 2 := by
    rw [s3_dist_pMinus_sq]
    have : 2 * (1 + hLev K) = (1 / 2 : ℝ) ^ K := by unfold hLev; ring
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd2

private lemma twist_tendsto_id :
    Tendsto (fun k : ℕ => (twist k : C(X0, X0))) atTop (𝓝 (ContinuousMap.id X0)) := by
  have hgen : ∀ (K : Set X0), IsCompact K → ∀ (U : Set X0), IsOpen U → K ⊆ U →
      ∀ᶠ k : ℕ in atTop, ∀ q ∈ K, twist k q ∈ U := by
    intro K hK U hU hKU
    by_cases hp : inlX pMinus ∈ U
    · obtain ⟨N, hN⟩ := cap_eventually_subset hU hp
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk q hq => ?_⟩
      by_cases hc : ∃ w : S3, w.1 3 ≤ hLev k ∧ q = inlX w
      · rcases hc with ⟨w, hw, rfl⟩
        show inlX (rotS3 (1 * θTwist k (w.1 3)) w) ∈ U
        exact hN k hk _ hw
      · rw [twist_fix_outside k q hc]; exact hKU hq
    · have hpK : inlX pMinus ∈ Kᶜ := fun h => hp (hKU h)
      obtain ⟨N, hN⟩ := cap_eventually_subset hK.isClosed.isOpen_compl hpK
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk q hq => ?_⟩
      have hnc : ¬ ∃ w : S3, w.1 3 ≤ hLev k ∧ q = inlX w := by
        rintro ⟨w, hw, rfl⟩; exact hN k hk w hw hq
      rw [twist_fix_outside k q hnc]; exact hKU hq
  exact ContinuousMap.tendsto_nhds_compactOpen.mpr fun K hK U hU hKU =>
    hgen K hK U hU fun q hq => hKU hq

private def azim (w : S3) : Circle :=
  if h : (w.1 1 : ℂ) + (w.1 2 : ℂ) * Complex.I = 0 then 1
  else
    let z : ℂ := (w.1 1 : ℂ) + (w.1 2 : ℂ) * Complex.I
    ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)])⟩

private lemma azim_nz_of_not_Cset {w : S3} (hw : w ∉ Cset) :
    (w.1 1 : ℂ) + (w.1 2 : ℂ) * Complex.I ≠ 0 := fun h => hw
  ⟨by simpa using congr_arg Complex.re h, by simpa using congr_arg Complex.im h⟩

private lemma continuousOn_azim : ContinuousOn azim Csetᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hz : Continuous (fun w : ↑(Csetᶜ : Set S3) =>
      (w.1.1 1 : ℂ) + (w.1.1 2 : ℂ) * Complex.I) := by fun_prop
  have hval : Continuous (fun w : ↑(Csetᶜ : Set S3) =>
      ((w.1.1 1 : ℂ) + (w.1.1 2 : ℂ) * Complex.I) /
        (‖(w.1.1 1 : ℂ) + (w.1.1 2 : ℂ) * Complex.I‖ : ℂ)) :=
    hz.div (Complex.continuous_ofReal.comp (continuous_norm.comp hz)) fun w =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (azim_nz_of_not_Cset w.2))
  have hmk : Continuous (fun w : ↑(Csetᶜ : Set S3) =>
      (⟨((w.1.1 1 : ℂ) + (w.1.1 2 : ℂ) * Complex.I) /
          (‖(w.1.1 1 : ℂ) + (w.1.1 2 : ℂ) * Complex.I‖ : ℂ),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.mpr (azim_nz_of_not_Cset w.2))])⟩ : Circle)) :=
    Continuous.subtype_mk hval _
  refine hmk.congr fun w => ?_
  have hd : azim w.1 = _ := dif_neg (azim_nz_of_not_Cset w.2)
  exact hd.symm

private lemma azim_pos_one {w : S3} (h1 : 0 < w.1 1) (h2 : w.1 2 = 0) : azim w = 1 := by
  have hnz : (w.1 1 : ℂ) + (w.1 2 : ℂ) * Complex.I ≠ 0 := by simp [h2, h1.ne']
  have hd : azim w = ⟨((w.1 1 : ℂ) + (w.1 2 : ℂ) * Complex.I) /
      (‖(w.1 1 : ℂ) + (w.1 2 : ℂ) * Complex.I‖ : ℂ),
      mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.mpr hnz)])⟩ := dif_neg hnz
  rw [hd]; apply Circle.ext
  show ((w.1 1 : ℂ) + (w.1 2 : ℂ) * Complex.I) /
    (‖(w.1 1 : ℂ) + (w.1 2 : ℂ) * Complex.I‖ : ℂ) = 1
  simp only [h2, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h1]
  exact div_self (Complex.ofReal_ne_zero.mpr h1.ne')

private lemma azim_rot_pos {r : ℝ} (hr : 0 < r) (θ z3 : ℝ)
    (hm : mkE4 0 (r * cos θ) (r * sin θ) z3 ∈ sphere (0 : E4) 1) :
    azim ⟨mkE4 0 (r * cos θ) (r * sin θ) z3, hm⟩ = Circle.exp θ := by
  have h1 : (mkE4 0 (r * cos θ) (r * sin θ) z3) 1 = r * cos θ := rfl
  have h2 : (mkE4 0 (r * cos θ) (r * sin θ) z3) 2 = r * sin θ := rfl
  have heq : ((r * cos θ : ℝ) : ℂ) + ((r * sin θ : ℝ) : ℂ) * Complex.I =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]; push_cast; ring
  have hnorm : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnz : ((r * cos θ : ℝ) : ℂ) + ((r * sin θ : ℝ) : ℂ) * Complex.I ≠ 0 := by
    rw [heq]; intro h; have := congr_arg norm h; rw [hnorm, norm_zero] at this; linarith
  have hnz' : ((mkE4 0 (r * cos θ) (r * sin θ) z3) 1 : ℂ) +
      ((mkE4 0 (r * cos θ) (r * sin θ) z3) 2 : ℂ) * Complex.I ≠ 0 := by
    rw [h1, h2]; exact hnz
  have hd : azim ⟨mkE4 0 (r * cos θ) (r * sin θ) z3, hm⟩ =
      ⟨(((mkE4 0 (r * cos θ) (r * sin θ) z3) 1 : ℂ) +
          ((mkE4 0 (r * cos θ) (r * sin θ) z3) 2 : ℂ) * Complex.I) /
        (‖((mkE4 0 (r * cos θ) (r * sin θ) z3) 1 : ℂ) +
          ((mkE4 0 (r * cos θ) (r * sin θ) z3) 2 : ℂ) * Complex.I‖ : ℂ),
        mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, norm_norm,
            div_self (norm_ne_zero_iff.mpr hnz')])⟩ := dif_neg hnz'
  rw [hd]; apply Circle.ext; rw [Circle.coe_exp]
  show (((mkE4 0 (r * cos θ) (r * sin θ) z3) 1 : ℂ) +
      ((mkE4 0 (r * cos θ) (r * sin θ) z3) 2 : ℂ) * Complex.I) /
    (‖((mkE4 0 (r * cos θ) (r * sin θ) z3) 1 : ℂ) +
      ((mkE4 0 (r * cos θ) (r * sin θ) z3) 2 : ℂ) * Complex.I‖ : ℂ) =
    Complex.exp ((θ : ℂ) * Complex.I)
  rw [h1, h2, heq, hnorm]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')

private def βArc (k : ℕ) (s : I) : S3 :=
  let z3 := (1 - (s : ℝ)) * hLev (k + 1) + (s : ℝ) * hLev k
  have hz : -1 < z3 ∧ z3 < 0 := by
    obtain ⟨a1, a2⟩ := hLev_bounds (k + 1); obtain ⟨b1, b2⟩ := hLev_bounds k
    have h1s : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
    have hgt : 0 < (1 - (s : ℝ)) * (hLev (k + 1) + 1) + (s : ℝ) * (hLev k + 1) := by
      rcases eq_or_lt_of_le s.2.1 with h0 | hp
      · have hs0 : (s : ℝ) = 0 := h0.symm; rw [hs0]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1s (by linarith)) (mul_pos hp (by linarith))
    exact ⟨by dsimp only [z3]; linarith, by dsimp only [z3]; nlinarith [s.2.1]⟩
  ⟨mkE4 0 (√(1 - z3 ^ 2)) 0 z3, mkS3_mem (by
    rw [Real.sq_sqrt (by nlinarith [hz.1, hz.2])]; ring)⟩

private lemma continuous_βArc (k : ℕ) : Continuous (βArc k) :=
  Continuous.subtype_mk
    (continuous_mkE4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)) _

private lemma βArc_not_Cset (k : ℕ) (s : I) : βArc k s ∉ Cset := by
  intro hC
  have h1 : (βArc k s).1 1 = 0 := hC.1
  obtain ⟨a1, a2⟩ := hLev_bounds (k + 1); obtain ⟨b1, b2⟩ := hLev_bounds k
  set z3 := (1 - (s : ℝ)) * hLev (k + 1) + (s : ℝ) * hLev k
  have hz : -1 < z3 ∧ z3 < 0 := by
    have h1s : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
    have hgt : 0 < (1 - (s : ℝ)) * (hLev (k + 1) + 1) + (s : ℝ) * (hLev k + 1) := by
      rcases eq_or_lt_of_le s.2.1 with h0 | hp
      · have hs0 : (s : ℝ) = 0 := h0.symm; rw [hs0]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1s (by linarith)) (mul_pos hp (by linarith))
    exact ⟨by dsimp only [z3]; linarith, by dsimp only [z3]; nlinarith [s.2.1]⟩
  have hpos : 0 < √(1 - z3 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  change √(1 - z3 ^ 2) = 0 at h1; linarith

private lemma βArc_zero (k : ℕ) : βArc k 0 = ePt (k + 1) := by
  ext i; fin_cases i <;> simp [βArc, ePt, tooth, rLev, mkE4]

private lemma βArc_one (k : ℕ) : βArc k 1 = ePt k := by
  ext i; fin_cases i <;> simp [βArc, ePt, tooth, rLev, mkE4]

private lemma twist_not_joined (k m : ℕ) (hkm : k ≠ m) :
    ¬ @Joined (X0 ≃ₜ X0)
        (TopologicalSpace.induced (fun h : X0 ≃ₜ X0 => (h : C(X0, X0))) inferInstance)
        (twist k) (twist m) := by
  let : TopologicalSpace (X0 ≃ₜ X0) :=
    TopologicalSpace.induced (fun h : X0 ≃ₜ X0 => (h : C(X0, X0))) inferInstance
  rintro ⟨γ⟩
  have hγC : Continuous (fun t : I => (γ t : C(X0, X0))) :=
    continuous_induced_dom.comp γ.continuous
  have heval : ∀ q : X0, Continuous (fun t : I => γ t q) := fun q =>
    continuous_eval.comp (hγC.prodMk continuous_const)
  have hfix_tip : ∀ (j : ℕ) (t : I), γ t (inlX (ePt j)) = inlX (ePt j) := by
    intro j
    have h0 : γ 0 (inlX (ePt j)) = inlX (ePt j) := by
      rw [γ.source]; show inlX (rotS3 _ _) = _
      rw [rotS3_fix_SigSet k 1 (Or.inl rfl) (ePt_mem_SigSet j)]
    have hemb : IsInducing (fun u : SigSet => inlX u.1) :=
      inlX_isClosedEmbedding.isEmbedding.isInducing.comp IsInducing.subtypeVal
    let g : I → SigSet := fun t => homeoSig (γ t) ⟨ePt j, ePt_mem_SigSet j⟩
    have hgc : Continuous g := hemb.continuous_iff.mpr
      ((heval (inlX (ePt j))).congr fun t => (inlX_homeoSig (γ t) ⟨ePt j, ePt_mem_SigSet j⟩).symm)
    have hg0 : g 0 = ⟨ePt j, ePt_mem_SigSet j⟩ :=
      Subtype.ext (inlX_injective (by rw [inlX_homeoSig, h0]))
    have hgtip : ∀ t : I, ∃ n : ℕ, (g t).1 = ePt n := fun t =>
      (isTip_iff (g t)).mp ((homeoSig_isTip (homeoSig (γ t)) _).mpr
        ((isTip_iff _).mpr ⟨j, rfl⟩))
    have hclopen : IsOpen (g ⁻¹' {⟨ePt j, ePt_mem_SigSet j⟩}) ∧
        IsClosed (g ⁻¹' {⟨ePt j, ePt_mem_SigSet j⟩}) := by
      refine ⟨?_, isClosed_singleton.preimage hgc⟩
      have hseteq : g ⁻¹' {⟨ePt j, ePt_mem_SigSet j⟩} = g ⁻¹' toothOpen j := by
        ext t; constructor
        · intro ht
          have hteq : g t = ⟨ePt j, ePt_mem_SigSet j⟩ := ht
          show g t ∈ toothOpen j; rw [hteq]
          exact (mem_toothOpen_iff j ⟨ePt j, ePt_mem_SigSet j⟩).mpr
            ⟨π / 2, ⟨half_pos pi_pos, le_rfl⟩, rfl⟩
        · intro ht
          have hto : g t ∈ toothOpen j := ht
          obtain ⟨n, hn⟩ := hgtip t
          have h3 : hLev n ∈ Ioo (hLev (j + 1)) (prevLev j) := by
            have := hto.1; rwa [hn] at this
          have hnj := band_tooth_eq h3
          exact Subtype.ext (hn.trans (hnj ▸ rfl))
      rw [hseteq]; exact (isOpen_toothOpen j).preimage hgc
    intro t
    have hclop : IsClopen (g ⁻¹' {⟨ePt j, ePt_mem_SigSet j⟩}) := ⟨hclopen.2, hclopen.1⟩
    have huniv : g ⁻¹' {⟨ePt j, ePt_mem_SigSet j⟩} = univ :=
      (isClopen_iff.mp hclop).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨0, hg0⟩)
    have : t ∈ g ⁻¹' {⟨ePt j, ePt_mem_SigSet j⟩} := by rw [huniv]; trivial
    rw [← inlX_homeoSig (γ t) ⟨ePt j, ePt_mem_SigSet j⟩]
    change inlX (g t).1 = _; rw [mem_preimage.mp this]
  have hstar_all : ∀ t : I, γ t (inlX wStar) ∈ inlX '' (univ \ SigSet) := by
    obtain ⟨U1, hU1, h1S, h1D⟩ := isOpen_of_compat (univ \ SigSet) ∅
      (isOpen_univ.sdiff isClosed_SigSet) isOpen_empty (fun z _ => by simp [ψ_mem_SigSet z])
    obtain ⟨U2, hU2, h2S, h2D⟩ := isOpen_of_compat ∅ {z : Cube3 | ‖z.1‖ < 1}
      isOpen_empty (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
      (fun z hz => by simp [hz])
    have hf_in : ∀ t : I, γ t (inlX wStar) ∈ U1 ∪ U2 := fun t => by
      have hns : γ t (inlX wStar) ∉ inlX '' SigSet := fun hs => by
        rw [← homeo_maps_SigSet (γ t)] at hs
        rcases hs with ⟨p, ⟨v, hv, rfl⟩, heq⟩
        exact wStar_not_SigSet (inlX_injective ((γ t).injective heq) ▸ hv)
      rcases Quotient.exists_rep (γ t (inlX wStar)) with ⟨u | z, heq⟩
      · rw [← heq]; exact Or.inl (show u ∈ inlX ⁻¹' U1 by
          rw [h1S]; exact ⟨trivial, fun h => hns (heq ▸ ⟨u, h, rfl⟩)⟩)
      · rw [← heq]
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp z.2) with hn1 | hlt
        · exact False.elim (hns (heq ▸ ⟨ψ z, ψ_mem_SigSet z, (inrX_eq_inlX hn1).symm⟩))
        · exact Or.inr (show z ∈ inrX ⁻¹' U2 by rw [h2D]; exact hlt)
    have hf0 : γ 0 (inlX wStar) ∈ U1 := by
      have h0eq : γ 0 (inlX wStar) = inlX wStar := by
        rw [γ.source]; show inlX (rotS3 (1 * θTwist k 0) wStar) = inlX wStar
        rw [θTwist_of_ge k (by linarith [(hLev_bounds k).2]), one_mul, rotS3_two_pi]
      rw [h0eq]; change wStar ∈ inlX ⁻¹' U1; rw [h1S]; exact ⟨trivial, wStar_not_SigSet⟩
    intro t
    have hft : γ t (inlX wStar) ∈ U1 := by
      by_contra hn1
      obtain ⟨s, _, hs1, hs2⟩ := isPreconnected_univ
        ((fun s => γ s (inlX wStar)) ⁻¹' U1) ((fun s => γ s (inlX wStar)) ⁻¹' U2)
        (hU1.preimage (heval _)) (hU2.preimage (heval _))
        (fun s _ => hf_in s) ⟨0, trivial, hf0⟩ ⟨t, trivial, (hf_in t).resolve_left hn1⟩
      rcases Quotient.exists_rep (γ s (inlX wStar)) with ⟨u | z, heq⟩
      · have h2' : γ s (inlX wStar) ∈ U2 := hs2
        rw [← heq] at h2'; have : u ∈ inlX ⁻¹' U2 := h2'; rw [h2S] at this; exact this
      · have h1' : γ s (inlX wStar) ∈ U1 := hs1
        rw [← heq] at h1'; have : z ∈ inrX ⁻¹' U1 := h1'; rw [h1D] at this; exact this
    rcases Quotient.exists_rep (γ t (inlX wStar)) with ⟨u | z, heq⟩
    · rw [← heq] at hft ⊢; exact ⟨u, by change u ∈ inlX ⁻¹' U1 at hft; rwa [h1S] at hft, rfl⟩
    · rw [← heq] at hft; have : z ∈ inrX ⁻¹' U1 := hft; rw [h1D] at this; exact this.elim
  have hmap : ∀ p : I × I, ∃ w : S3, w ∉ Cset ∧ γ p.1 (inlX (βArc k p.2)) = inlX w :=
    fun p => homeo_maps_S3_diff_C (γ p.1) (hstar_all p.1) (βArc_not_Cset k p.2)
  choose wFun hwC hwEq using hmap
  have hwFun_c : Continuous wFun := inlX_isClosedEmbedding.isEmbedding.isInducing.continuous_iff.mpr
    ((continuous_eval.comp ((hγC.comp continuous_fst).prodMk
      (continuous_inlX.comp ((continuous_βArc k).comp continuous_snd)))).congr
      fun p => (hwEq p))
  let H : C(I × I, Circle) := ⟨fun p => azim (wFun p),
    continuousOn_azim.comp_continuous hwFun_c hwC⟩
  have hePt_azim : ∀ j : ℕ, azim (ePt j) = 1 := fun j =>
    azim_pos_one (by show 0 < rLev j * sin (π / 2); simp [rLev_pos j]) rfl
  have hloop : ∀ t : I, H (t, 0) = H (t, 1) := fun t => by
    have h0 : wFun (t, 0) = ePt (k + 1) := inlX_injective
      (by rw [← hwEq (t, 0), βArc_zero, hfix_tip])
    have h1 : wFun (t, 1) = ePt k := inlX_injective
      (by rw [← hwEq (t, 1), βArc_one, hfix_tip])
    simp [H, h0, h1, hePt_azim]
  have hH_twist : ∀ (n : ℕ) (s : I),
      azim (rotS3 (1 * θTwist n ((βArc k s).1 3)) (βArc k s)) =
        Circle.exp (θTwist n ((1 - (s : ℝ)) * hLev (k + 1) + (s : ℝ) * hLev k)) := by
    intro n s
    set z3 := (1 - (s : ℝ)) * hLev (k + 1) + (s : ℝ) * hLev k
    obtain ⟨a1, a2⟩ := hLev_bounds (k + 1); obtain ⟨b1, b2⟩ := hLev_bounds k
    have hz : -1 < z3 ∧ z3 < 0 := by
      have h1s : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
      have hgt : 0 < (1 - (s : ℝ)) * (hLev (k + 1) + 1) + (s : ℝ) * (hLev k + 1) := by
        rcases eq_or_lt_of_le s.2.1 with h0 | hp
        · have hs0 : (s : ℝ) = 0 := h0.symm; rw [hs0]; linarith
        · exact add_pos_of_nonneg_of_pos (mul_nonneg h1s (by linarith)) (mul_pos hp (by linarith))
      exact ⟨by dsimp only [z3]; linarith, by dsimp only [z3]; nlinarith [s.2.1]⟩
    have h1z : 0 < 1 - z3 ^ 2 := by nlinarith [hz.1, hz.2]
    have hr : 0 < √(1 - z3 ^ 2) := Real.sqrt_pos.mpr h1z
    have hm : mkE4 0 (√(1 - z3 ^ 2) * cos (θTwist n z3))
        (√(1 - z3 ^ 2) * sin (θTwist n z3)) z3 ∈ sphere (0 : E4) 1 := mkS3_mem (by
      have hcs := sin_sq_add_cos_sq (θTwist n z3)
      have hsq : √(1 - z3 ^ 2) ^ 2 = 1 - z3 ^ 2 := Real.sq_sqrt h1z.le
      calc (0 : ℝ) ^ 2 + (√(1 - z3 ^ 2) * cos (θTwist n z3)) ^ 2 +
            (√(1 - z3 ^ 2) * sin (θTwist n z3)) ^ 2 + z3 ^ 2
          = √(1 - z3 ^ 2) ^ 2 * (sin (θTwist n z3) ^ 2 + cos (θTwist n z3) ^ 2) + z3 ^ 2 := by ring
        _ = 1 := by rw [hcs, hsq]; ring)
    have hβ0 : (βArc k s).1 0 = 0 := rfl
    have hβ1 : (βArc k s).1 1 = √(1 - z3 ^ 2) := rfl
    have hβ2 : (βArc k s).1 2 = 0 := rfl
    have hβ3 : (βArc k s).1 3 = z3 := rfl
    have hreq : rotS3 (1 * θTwist n ((βArc k s).1 3)) (βArc k s) =
        ⟨mkE4 0 (√(1 - z3 ^ 2) * cos (θTwist n z3))
          (√(1 - z3 ^ 2) * sin (θTwist n z3)) z3, hm⟩ := by
      apply Subtype.ext; ext i; fin_cases i
      · change (βArc k s).1 0 = 0; exact hβ0
      · change (βArc k s).1 1 * cos (1 * θTwist n ((βArc k s).1 3)) -
          (βArc k s).1 2 * sin (1 * θTwist n ((βArc k s).1 3)) =
          √(1 - z3 ^ 2) * cos (θTwist n z3)
        rw [hβ1, hβ2, hβ3, one_mul, zero_mul, sub_zero]
      · change (βArc k s).1 1 * sin (1 * θTwist n ((βArc k s).1 3)) +
          (βArc k s).1 2 * cos (1 * θTwist n ((βArc k s).1 3)) =
          √(1 - z3 ^ 2) * sin (θTwist n z3)
        rw [hβ1, hβ2, hβ3, one_mul, zero_mul, add_zero]
      · change (βArc k s).1 3 = z3; exact hβ3
    rw [hreq]; exact azim_rot_pos hr (θTwist n z3) z3 hm
  have hH0 : ∀ s : I, H (0, s) = Circle.exp (2 * π * (s : ℝ)) := fun s => by
    have hw0 : wFun (0, s) = rotS3 (1 * θTwist k ((βArc k s).1 3)) (βArc k s) :=
      inlX_injective (by rw [← hwEq (0, s), γ.source]; rfl)
    show azim (wFun (0, s)) = _; rw [hw0, hH_twist k s]
    congr 1
    have hpos : 0 < hLev k - hLev (k + 1) := sub_pos.mpr (hLev_strictAnti (Nat.lt_succ_self k))
    have hfrac : ((1 - (s : ℝ)) * hLev (k + 1) + (s : ℝ) * hLev k - hLev (k + 1)) /
        (hLev k - hLev (k + 1)) = (s : ℝ) := by
      have : (1 - (s : ℝ)) * hLev (k + 1) + (s : ℝ) * hLev k - hLev (k + 1) =
          (s : ℝ) * (hLev k - hLev (k + 1)) := by ring
      rw [this, mul_div_cancel_right₀ _ hpos.ne']
    unfold θTwist; rw [hfrac, min_eq_right s.2.2, max_eq_right s.2.1]
  have hH1 : ∀ s : I, H (1, s) = 1 := fun s => by
    have hw1 : wFun (1, s) = rotS3 (1 * θTwist m ((βArc k s).1 3)) (βArc k s) :=
      inlX_injective (by rw [← hwEq (1, s), γ.target]; rfl)
    show azim (wFun (1, s)) = 1; rw [hw1, hH_twist m s]
    set z3 := (1 - (s : ℝ)) * hLev (k + 1) + (s : ℝ) * hLev k
    have hz_b : hLev (k + 1) ≤ z3 ∧ z3 ≤ hLev k := by
      have hlt := (hLev_strictAnti (Nat.lt_succ_self k)).le
      exact ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · have hle : hLev m ≤ hLev (k + 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | h'
        · rw [← heq]
        · exact (hLev_strictAnti h').le
      rw [θTwist_of_ge m (hle.trans hz_b.1)]; apply Circle.ext
      rw [Circle.coe_exp]; simp
    · have hle : hLev k ≤ hLev (m + 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | h'
        · rw [← heq]
        · exact (hLev_strictAnti h').le
      rw [θTwist_of_le m (hz_b.2.trans hle)]; simp
  let lift0 : C(I, ℝ) := ⟨fun s => 2 * π * (s : ℝ), by fun_prop⟩
  exact not_loop_homotopic_const_of_lift lift0
    (by show 2 * π * (1 : ℝ) ≠ 2 * π * (0 : ℝ); simp [pi_ne_zero]) 1 H hloop hH0 hH1

universe u

private def uCell (n : ℕ) : Type u := ULift.{u} (x0Cell n)

private noncomputable def uMap (n : ℕ) (i : uCell n) :
    PartialEquiv (Fin n → ℝ) (ULift.{u} X0) :=
  (x0Map n i.down).trans Homeomorph.ulift.symm.toPartialEquiv

private lemma ulift_cw :
    ∃ (_ : Topology.CWComplex (univ : Set (ULift.{u} X0))),
      Topology.CWComplex.Finite (univ : Set (ULift.{u} X0)) := by
  have hev : ∀ᶠ n in atTop, IsEmpty (uCell.{u} n) :=
    x0_eventually_empty.mono fun n hn =>
      ⟨fun i => @IsEmpty.false _ hn i.down⟩
  have hfin : ∀ n, _root_.Finite (uCell.{u} n) := fun n =>
    haveI := x0_finite_cell n; inferInstanceAs (_root_.Finite (ULift (x0Cell n)))
  have hsrc : ∀ n (i : uCell.{u} n), (uMap n i).source = ball 0 1 := fun n i => by
    simp [uMap, x0_source_eq]
  have hco : ∀ n (i : uCell.{u} n), ContinuousOn (uMap n i) (closedBall 0 1) := fun n i =>
    Homeomorph.ulift.symm.continuous.comp_continuousOn (x0_contOn n i.down)
  have hcs : ∀ n (i : uCell.{u} n), ContinuousOn (uMap n i).symm (uMap n i).target := fun n i => by
    have ht : (uMap n i).target = ULift.up '' (x0Map n i.down).target := by
      ext ⟨q⟩; simp [uMap, Homeomorph.ulift]
    refine ((x0_contOn_symm n i.down).comp Homeomorph.ulift.continuous.continuousOn ?_)
    intro ⟨q⟩ hq; rw [ht] at hq; rcases hq with ⟨_, h, heq⟩
    cases heq; exact h
  have hpd : (univ : Set (Σ n, uCell.{u} n)).PairwiseDisjoint
      (fun ni => uMap ni.1 ni.2 '' ball 0 1) := by
    rintro ⟨n₁, ⟨i₁⟩⟩ _ ⟨n₂, ⟨i₂⟩⟩ _ hne
    have hne0 : (⟨n₁, i₁⟩ : Σ n, x0Cell n) ≠ ⟨n₂, i₂⟩ := fun h => hne (by cases h; rfl)
    have hd := x0_pairwiseDisjoint (mem_univ ⟨n₁, i₁⟩) (mem_univ ⟨n₂, i₂⟩) hne0
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have heq0 : x0Map n₁ i₁ x₁ = x0Map n₂ i₂ x₂ := ULift.up.inj heq.symm
    exact Set.disjoint_left.mp hd ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq0.symm⟩
  have hmt : ∀ n (i : uCell.{u} n), MapsTo (uMap n i) (sphere 0 1)
      (⋃ (m < n) (j : uCell.{u} m), uMap m j '' closedBall 0 1) := fun n i x hx => by
    have := x0_mapsTo n i.down hx
    simp only [mem_iUnion] at this ⊢
    rcases this with ⟨m, hm, j, y, hy, heq⟩
    exact ⟨m, hm, ⟨j⟩, y, hy, congr_arg ULift.up heq⟩
  have hun : ⋃ (n : ℕ) (j : uCell.{u} n), uMap n j '' closedBall 0 1 = univ := by
    refine eq_univ_of_forall fun ⟨q⟩ => ?_
    have : q ∈ ⋃ (n : ℕ) (j : x0Cell n), x0Map n j '' closedBall 0 1 := by
      rw [x0_union]; trivial
    simp only [mem_iUnion] at this ⊢
    rcases this with ⟨n, j, x, hx, heq⟩
    exact ⟨n, ⟨j⟩, x, hx, congr_arg ULift.up heq⟩
  exact ⟨Topology.CWComplex.mkFinite univ uCell uMap hev hfin hsrc hco hcs hpd hmt hun,
    Topology.CWComplex.finite_mkFinite univ uCell uMap hev hfin hsrc hco hcs hpd hmt hun⟩

theorem disproof_univ :
    ¬ (∀ (X : Type u) [TopologicalSpace X] [T2Space X]
        [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex.Finite (Set.univ : Set X)],
        letI : TopologicalSpace (X ≃ₜ X) :=
          TopologicalSpace.induced (fun h : X ≃ₜ X ↦ (h : C(X, X))) inferInstance
        ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y)
          (_ : Topology.CWComplex (Set.univ : Set Y)),
          Nonempty (ContinuousMap.HomotopyEquiv (X ≃ₜ X) Y)) := by
  intro hmain
  obtain ⟨cwU, finU⟩ := ulift_cw.{u}
  obtain ⟨Y, tY, h2Y, cwY, ⟨e⟩⟩ := @hmain (ULift.{u} X0) inferInstance inferInstance cwU finU
  let : TopologicalSpace Y := tY
  let tH0 : TopologicalSpace (X0 ≃ₜ X0) :=
    TopologicalSpace.induced (fun h : X0 ≃ₜ X0 => (h : C(X0, X0))) inferInstance
  let tHU : TopologicalSpace (ULift.{u} X0 ≃ₜ ULift.{u} X0) :=
    TopologicalSpace.induced
      (fun h : ULift.{u} X0 ≃ₜ ULift.{u} X0 => (h : C(ULift.{u} X0, ULift.{u} X0))) inferInstance
  let : TopologicalSpace (X0 ≃ₜ X0) := tH0
  let : TopologicalSpace (ULift.{u} X0 ≃ₜ ULift.{u} X0) := tHU
  let eu : ULift.{u} X0 ≃ₜ X0 := Homeomorph.ulift
  let conj : (X0 ≃ₜ X0) → (ULift.{u} X0 ≃ₜ ULift.{u} X0) :=
    fun h => eu.trans (h.trans eu.symm)
  let uncj : (ULift.{u} X0 ≃ₜ ULift.{u} X0) → (X0 ≃ₜ X0) :=
    fun h => eu.symm.trans (h.trans eu)
  have hconj_c : Continuous conj := by
    rw [continuous_induced_rng]
    have h1 : Continuous (fun f : C(X0, X0) =>
        ((eu.symm : C(X0, ULift.{u} X0)).comp f).comp (eu : C(ULift.{u} X0, X0))) :=
      (ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_postcomp _)
    have h2 : Continuous (fun h : X0 ≃ₜ X0 => (h : C(X0, X0))) := continuous_induced_dom
    exact (h1.comp h2).congr fun h => by ext q; rfl
  have huncj_c : Continuous uncj := by
    rw [continuous_induced_rng]
    have h1 : Continuous (fun f : C(ULift.{u} X0, ULift.{u} X0) =>
        ((eu : C(ULift.{u} X0, X0)).comp f).comp (eu.symm : C(X0, ULift.{u} X0))) :=
      (ContinuousMap.continuous_precomp _).comp (ContinuousMap.continuous_postcomp _)
    have h2 : Continuous (fun h : ULift.{u} X0 ≃ₜ ULift.{u} X0 =>
        (h : C(ULift.{u} X0, ULift.{u} X0))) := continuous_induced_dom
    exact (h1.comp h2).congr fun h => by ext q; rfl
  have hTu : Tendsto (fun k => conj (twist k)) atTop (𝓝 (conj (Homeomorph.refl X0))) := by
    refine (hconj_c.tendsto _).comp ?_
    rw [nhds_induced, Filter.tendsto_comap_iff]; exact twist_tendsto_id
  have hsep : ∀ k m : ℕ, k ≠ m → ¬ Joined (conj (twist k)) (conj (twist m)) := by
    intro k m hkm hj
    have hlinv : ∀ h : X0 ≃ₜ X0, uncj (conj h) = h := fun h => by ext q; simp [conj, uncj]
    have := hj.map huncj_c
    rw [hlinv, hlinv] at this
    exact twist_not_joined k m hkm this
  exact @not_cw_homotopyEquiv_of_seq _ tHU (conj (Homeomorph.refl X0)) (fun k => conj (twist k))
    hTu hsep Y tY h2Y cwY e

end TwistsAndDisproof

end MO355121

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355121.main) :=
  MO355121.disproof_univ
