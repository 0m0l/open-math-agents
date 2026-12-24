import OMAStatements.S_mo_253323
import Mathlib

/-!
Proof of `OMA.S_mo_253323.main` (contraction map `Λ² V → V∨` across the four `GL(6)`-orbits of
`Λ³ V∨`, from Sasha's comment [0] on https://mathoverflow.net/q/253323).
-/

namespace MO253323Aux

private def IsAlt3 {k : Type} [Field k] (ω : Fin 6 → Fin 6 → Fin 6 → k) : Prop :=
  (∀ i j l, ω i j l = -ω j i l) ∧
  (∀ i j l, ω i j l = -ω i l j) ∧
  (∀ i l, ω i i l = 0)

private def e3 {k : Type} [Field k] (a b c : Fin 6) : Fin 6 → Fin 6 → Fin 6 → k := fun i j l =>
  (if i = a ∧ j = b ∧ l = c then 1 else 0) +
  (if i = b ∧ j = c ∧ l = a then 1 else 0) +
  (if i = c ∧ j = a ∧ l = b then 1 else 0) -
  (if i = a ∧ j = c ∧ l = b then 1 else 0) -
  (if i = c ∧ j = b ∧ l = a then 1 else 0) -
  (if i = b ∧ j = a ∧ l = c then 1 else 0)

private def contr {k : Type} [Field k] (ω : Fin 6 → Fin 6 → Fin 6 → k) :
    ({p : Fin 6 × Fin 6 // p.1 < p.2} → k) →ₗ[k] (Fin 6 → k) where
  toFun c l := ∑ p : {p : Fin 6 × Fin 6 // p.1 < p.2}, c p * ω p.1.1 p.1.2 l
  map_add' c d := by ext l; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

private def act {k : Type} [Field k] (g : Matrix.GeneralLinearGroup (Fin 6) k)
    (ω : Fin 6 → Fin 6 → Fin 6 → k) : Fin 6 → Fin 6 → Fin 6 → k := fun i j l =>
  ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, g.1 i a * g.1 j b * g.1 l c * ω a b c

private lemma isAlt3_e3 {k : Type} [Field k] (a b c : Fin 6) : IsAlt3 (e3 (k := k) a b c) := by
  let M : Fin 6 → Fin 6 → Fin 6 → Matrix (Fin 3) (Fin 3) k := fun i j l =>
    Matrix.of fun r s =>
      let idx := ![i, j, l] r
      let tgt := ![a, b, c] s
      if idx = tgt then 1 else 0
  have heq : ∀ i j l, e3 (k := k) a b c i j l = (M i j l).det := by
    intro i j l
    rw [Matrix.det_fin_three]
    simp only [e3, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [ite_and]
    split_ifs <;> simp_all <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j l
    rw [heq, heq]
    have hsub : M j i l = (M i j l).submatrix (Equiv.swap 0 1) id := by
      ext r s; fin_cases r
      · by_cases h : j = ![a, b, c] s <;> simp [M, h, Equiv.swap_apply_def]
      · by_cases h : i = ![a, b, c] s <;> simp [M, h, Equiv.swap_apply_def]
      · by_cases h : l = ![a, b, c] s <;> simp [M, h, Equiv.swap_apply_def]
    rw [hsub, Matrix.det_permute]; simp
  · intro i j l
    rw [heq, heq]
    have hsub : M i l j = (M i j l).submatrix (Equiv.swap 1 2) id := by
      ext r s; fin_cases r
      · by_cases h : i = ![a, b, c] s <;> simp [M, h, Equiv.swap_apply_def]
      · by_cases h : l = ![a, b, c] s <;> simp [M, h, Equiv.swap_apply_def]
      · by_cases h : j = ![a, b, c] s <;> simp [M, h, Equiv.swap_apply_def]
    rw [hsub, Matrix.det_permute]; simp
  · intro i l
    rw [heq]
    exact Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 1) (by ext s; dsimp [M]; rfl)

private lemma isAlt3_add {k : Type} [Field k] {ω₁ ω₂ : Fin 6 → Fin 6 → Fin 6 → k}
    (h1 : IsAlt3 ω₁) (h2 : IsAlt3 ω₂) : IsAlt3 (fun i j l => ω₁ i j l + ω₂ i j l) :=
  ⟨fun i j l => by dsimp only; rw [h1.1 i j l, h2.1 i j l]; ring,
   fun i j l => by dsimp only; rw [h1.2.1 i j l, h2.2.1 i j l]; ring,
   fun i l => by dsimp only; rw [h1.2.2 i l, h2.2.2 i l, add_zero]⟩

private lemma isAlt3_sub {k : Type} [Field k] {ω₁ ω₂ : Fin 6 → Fin 6 → Fin 6 → k}
    (h1 : IsAlt3 ω₁) (h2 : IsAlt3 ω₂) : IsAlt3 (fun i j l => ω₁ i j l - ω₂ i j l) :=
  ⟨fun i j l => by dsimp only; rw [h1.1 i j l, h2.1 i j l]; ring,
   fun i j l => by dsimp only; rw [h1.2.1 i j l, h2.2.1 i j l]; ring,
   fun i l => by dsimp only; rw [h1.2.2 i l, h2.2.2 i l, sub_zero]⟩

/-- For alternating `ω`, `range (contr ω)` equals the span of `{ω i j · | i, j : Fin 6}`. -/
private lemma range_contr_eq_span {k : Type} [Field k] {ω : Fin 6 → Fin 6 → Fin 6 → k}
    (hω : IsAlt3 ω) :
    LinearMap.range (contr ω) = Submodule.span k (Set.range fun q : Fin 6 × Fin 6 => ω q.1 q.2) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    change ∑ p : {p : Fin 6 × Fin 6 // p.1 < p.2}, c p • ω p.1.1 p.1.2 ∈ _
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨p.1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · refine ⟨Pi.single ⟨(i, j), hlt⟩ 1, ?_⟩
      ext l; simp [contr, Pi.single_apply]
    · subst heq
      refine ⟨0, ?_⟩
      ext l; simp [contr, hω.2.2 i l]
    · refine ⟨Pi.single ⟨(j, i), hgt⟩ (-1), ?_⟩
      ext l; simp [contr, Pi.single_apply, hω.1 j i l]

/-- `range (contr (act g ω)) = (range (contr ω)).map (g.mulVecLin)`. -/
private lemma range_contr_act {k : Type} [Field k] (g : Matrix.GeneralLinearGroup (Fin 6) k)
    {ω : Fin 6 → Fin 6 → Fin 6 → k} (hω : IsAlt3 ω) :
    LinearMap.range (contr (act g ω)) =
      (LinearMap.range (contr ω)).map (Matrix.mulVecLin g.1) := by
  have hact_alt : IsAlt3 (act g ω) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j l
      simp only [act]
      conv_rhs => arg 1; rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hω.1 a b c]; ring
    · intro i j l
      simp only [act]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => arg 1; rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hω.2.1 a b c]; ring
    · intro i l
      simp only [act]
      have hswap : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
            g.1 i a * g.1 i b * g.1 l c * ω a b c =
          -(∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
            g.1 i a * g.1 i b * g.1 l c * ω a b c) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hω.1 b a c]; ring
      -- Works in char 2 too by pairing a < b and using ω a a c = 0!
      clear hswap
      have hpair : ∀ (f : Fin 6 → Fin 6 → k),
          (∀ a b, f b a = -f a b) → (∀ a, f a a = 0) →
          ∑ a : Fin 6, ∑ b : Fin 6, f a b = 0 := by
        intro f hf hdiag
        have hsum : ∀ s : Finset (Fin 6),
            ∑ a ∈ s, ∑ b ∈ s, f a b = 0 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons x s hx ih =>
            simp only [Finset.sum_cons]
            have h1 : ∑ b ∈ s, f x b + ∑ a ∈ s, f a x = 0 := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_eq_zero fun b _ => by rw [hf b x]; ring
            have h2 : ∑ a ∈ s, (f a x + ∑ b ∈ s, f a b) = ∑ a ∈ s, f a x + ∑ a ∈ s, ∑ b ∈ s, f a b :=
              Finset.sum_add_distrib
            rw [h2, ih, add_zero, hdiag x, zero_add, h1]
        exact hsum Finset.univ
      have htot : ∑ a : Fin 6, ∑ b : Fin 6,
          (∑ c : Fin 6, g.1 i a * g.1 i b * g.1 l c * ω a b c) = 0 :=
        hpair _
          (fun a b => by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hω.1 b a c]; ring)
          (fun a => Finset.sum_eq_zero fun c _ => by simp [hω.2.2 a c])
      exact htot
  rw [range_contr_eq_span hact_alt, range_contr_eq_span hω, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have heq : act g ω i j =
        ∑ a : Fin 6, ∑ b : Fin 6, (g.1 i a * g.1 j b) • (Matrix.mulVecLin g.1 (ω a b)) := by
      ext l
      simp only [act, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    change act g ω i j ∈ _
    rw [heq]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨ω a b, ⟨(a, b), rfl⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
    have heq : Matrix.mulVecLin g.1 (ω a b) =
        ∑ i : Fin 6, ∑ j : Fin 6, ((g⁻¹).1 a i * (g⁻¹).1 b j) • act g ω i j := by
      ext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, act, Finset.mul_sum]
      -- Swap sums: sum over a', b', c of (∑ i, g⁻¹ a i * g i a') * (∑ j, g⁻¹ b j * g j b') * g l c * ω a' b' c
      have hinv : ∀ r s : Fin 6, ∑ i : Fin 6, (g⁻¹).1 r i * g.1 i s = if r = s then 1 else 0 := by
        intro r s
        have hm : (g⁻¹).1 * g.1 = 1 := by
          have : (g⁻¹ * g : Matrix.GeneralLinearGroup (Fin 6) k).1 = 1 := by simp
          exact this
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hm r) s
      have hre : ∑ i : Fin 6, ∑ j : Fin 6, ∑ a' : Fin 6, ∑ b' : Fin 6, ∑ c : Fin 6,
            (g⁻¹).1 a i * (g⁻¹).1 b j * (g.1 i a' * g.1 j b' * g.1 l c * ω a' b' c) =
          ∑ c : Fin 6, g.1 l c * ω a b c := by
        have hstep1 : ∀ i j : Fin 6,
            ∑ a' : Fin 6, ∑ b' : Fin 6, ∑ c : Fin 6,
              (g⁻¹).1 a i * (g⁻¹).1 b j * (g.1 i a' * g.1 j b' * g.1 l c * ω a' b' c) =
            ∑ a' : Fin 6, ∑ b' : Fin 6,
              ((g⁻¹).1 a i * g.1 i a') * ((g⁻¹).1 b j * g.1 j b') *
                (∑ c : Fin 6, g.1 l c * ω a' b' c) := fun i j =>
          Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        simp_rw [hstep1]
        rw [show (∑ i : Fin 6, ∑ j : Fin 6, ∑ a' : Fin 6, ∑ b' : Fin 6,
              ((g⁻¹).1 a i * g.1 i a') * ((g⁻¹).1 b j * g.1 j b') *
                (∑ c : Fin 6, g.1 l c * ω a' b' c)) =
            ∑ a' : Fin 6, ∑ b' : Fin 6,
              (∑ i : Fin 6, (g⁻¹).1 a i * g.1 i a') *
              (∑ j : Fin 6, (g⁻¹).1 b j * g.1 j b') *
              (∑ c : Fin 6, g.1 l c * ω a' b' c) by
          calc _ = ∑ i : Fin 6, ∑ a' : Fin 6, ∑ j : Fin 6, ∑ b' : Fin 6,
                    ((g⁻¹).1 a i * g.1 i a') * ((g⁻¹).1 b j * g.1 j b') *
                      (∑ c : Fin 6, g.1 l c * ω a' b' c) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a' : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, ∑ b' : Fin 6,
                    ((g⁻¹).1 a i * g.1 i a') * ((g⁻¹).1 b j * g.1 j b') *
                      (∑ c : Fin 6, g.1 l c * ω a' b' c) := Finset.sum_comm
            _ = ∑ a' : Fin 6, ∑ i : Fin 6, ∑ b' : Fin 6, ∑ j : Fin 6,
                    ((g⁻¹).1 a i * g.1 i a') * ((g⁻¹).1 b j * g.1 j b') *
                      (∑ c : Fin 6, g.1 l c * ω a' b' c) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a' : Fin 6, ∑ b' : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6,
                    ((g⁻¹).1 a i * g.1 i a') * ((g⁻¹).1 b j * g.1 j b') *
                      (∑ c : Fin 6, g.1 l c * ω a' b' c) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                  have hfact : ∀ (f1 f2 : Fin 6 → k) (K : k),
                      ∑ i : Fin 6, ∑ j : Fin 6, f1 i * f2 j * K =
                        (∑ i : Fin 6, f1 i) * (∑ j : Fin 6, f2 j) * K := by
                    intro f1 f2 K
                    calc ∑ i : Fin 6, ∑ j : Fin 6, f1 i * f2 j * K
                        = ∑ i : Fin 6, (f1 i * (∑ j : Fin 6, f2 j)) * K :=
                          Finset.sum_congr rfl fun i _ => by
                            rw [← Finset.sum_mul, ← Finset.mul_sum]
                      _ = (∑ i : Fin 6, f1 i * (∑ j : Fin 6, f2 j)) * K :=
                          (Finset.sum_mul ..).symm
                      _ = (∑ i : Fin 6, f1 i) * (∑ j : Fin 6, f2 j) * K := by
                          rw [← Finset.sum_mul]
                  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
                    hfact (fun i => (g⁻¹).1 a i * g.1 i a') (fun j => (g⁻¹).1 b j * g.1 j b')
                      (∑ c : Fin 6, g.1 l c * ω a' b' c)]
        simp_rw [hinv]
        simp
      rw [hre]
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨(i, j), rfl⟩

private lemma finrank_quot_eq {k : Type} [Field k] (S : Submodule k (Fin 6 → k)) :
    Module.finrank k ((Fin 6 → k) ⧸ S) + Module.finrank k S = 6 := by
  have h := Submodule.finrank_quotient_add_finrank S
  rw [Module.finrank_pi k] at h
  simpa using h

set_option maxHeartbeats 800000 in
private lemma main_proof : type_of% @OMA.S_mo_253323.main := by
  intro k _
  dsimp only
  let ω₁ : Fin 6 → Fin 6 → Fin 6 → k := fun i j l => e3 0 1 2 i j l + e3 3 4 5 i j l
  let ω₂ : Fin 6 → Fin 6 → Fin 6 → k := fun i j l =>
    e3 0 1 3 i j l - e3 0 2 4 i j l + e3 1 2 5 i j l
  let ω₃ : Fin 6 → Fin 6 → Fin 6 → k := fun i j l => e3 0 1 2 i j l + e3 0 3 4 i j l
  let ω₄ : Fin 6 → Fin 6 → Fin 6 → k := e3 0 1 2
  have halt1 : IsAlt3 ω₁ := isAlt3_add (isAlt3_e3 0 1 2) (isAlt3_e3 3 4 5)
  have halt2 : IsAlt3 ω₂ := isAlt3_add (isAlt3_sub (isAlt3_e3 0 1 3) (isAlt3_e3 0 2 4)) (isAlt3_e3 1 2 5)
  have halt3 : IsAlt3 ω₃ := isAlt3_add (isAlt3_e3 0 1 2) (isAlt3_e3 0 3 4)
  have halt4 : IsAlt3 ω₄ := isAlt3_e3 0 1 2
  have hgl : ∀ (g : Matrix.GeneralLinearGroup (Fin 6) k) (ω : Fin 6 → Fin 6 → Fin 6 → k),
      IsAlt3 ω →
        Module.finrank k (LinearMap.range (contr (act g ω))) =
          Module.finrank k (LinearMap.range (contr ω)) ∧
        Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr (act g ω))) =
          Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω)) := by
    intro g ω hω
    let e : (Fin 6 → k) ≃ₗ[k] (Fin 6 → k) :=
      LinearEquiv.ofLinearMap (Matrix.mulVecLin g.1) (Matrix.mulVecLin (g⁻¹).1)
        (LinearMap.ext fun v => by
          have hm : g.1 * (g⁻¹).1 = 1 := by
            have : (g * g⁻¹ : Matrix.GeneralLinearGroup (Fin 6) k).1 = 1 := by simp
            exact this
          change g.1.mulVec ((g⁻¹).1.mulVec v) = v
          rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec])
        (LinearMap.ext fun v => by
          have hm : (g⁻¹).1 * g.1 = 1 := by
            have : (g⁻¹ * g : Matrix.GeneralLinearGroup (Fin 6) k).1 = 1 := by simp
            exact this
          change (g⁻¹).1.mulVec (g.1.mulVec v) = v
          rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec])
    have hr_eq : LinearMap.range (contr (act g ω)) = (LinearMap.range (contr ω)).map e.toLinearMap :=
      range_contr_act g hω
    have hfin : Module.finrank k (LinearMap.range (contr (act g ω))) =
        Module.finrank k (LinearMap.range (contr ω)) := by
      rw [hr_eq]; exact (e.submoduleMap (LinearMap.range (contr ω))).symm.finrank_eq
    have hq1 := finrank_quot_eq (LinearMap.range (contr (act g ω)))
    have hq2 := finrank_quot_eq (LinearMap.range (contr ω))
    exact ⟨hfin, by omega⟩
  -- Helper: prove Pi.single m 1 ∈ range (contr ω) from a witness pair (i, j) with i < j
  have hsingle_mem : ∀ (ω : Fin 6 → Fin 6 → Fin 6 → k) (i j : Fin 6) (hij : i < j)
      (m : Fin 6) (s : k), s ≠ 0 → (∀ l : Fin 6, ω i j l = if l = m then s else 0) →
      Pi.single m (1 : k) ∈ LinearMap.range (contr ω) := by
    intro ω i j hij m s hs hval
    refine ⟨Pi.single ⟨(i, j), hij⟩ s⁻¹, ?_⟩
    ext l
    simp only [contr, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hval l]
    split_ifs <;> simp [hs]
  have hsurj_of_singles : ∀ (ω : Fin 6 → Fin 6 → Fin 6 → k),
      (∀ m : Fin 6, Pi.single m (1 : k) ∈ LinearMap.range (contr ω)) →
      Function.Surjective (contr ω) ∧
        Module.finrank k (LinearMap.range (contr ω)) = 6 ∧
        Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω)) = 0 := by
    intro ω hm
    have htop : LinearMap.range (contr ω) = ⊤ := by
      rw [eq_top_iff]; intro v _
      have hv : v = ∑ m : Fin 6, v m • Pi.single m (1 : k) := by
        ext l; simp [Pi.single_apply]
      rw [hv]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hm m)
    have hsurj : Function.Surjective (contr ω) := LinearMap.range_eq_top.mp htop
    have hf : Module.finrank k (LinearMap.range (contr ω)) = 6 := by
      rw [htop, finrank_top, Module.finrank_pi k]; simp
    have hq := finrank_quot_eq (LinearMap.range (contr ω))
    exact ⟨hsurj, hf, by omega⟩
  have horb1 := hsurj_of_singles ω₁ fun m => by
    fin_cases m
    · exact hsingle_mem ω₁ 1 2 (by decide) 0 1 one_ne_zero fun l => by fin_cases l <;> simp [ω₁, e3]
    · exact hsingle_mem ω₁ 0 2 (by decide) 1 (-1) (by simp) fun l => by fin_cases l <;> simp [ω₁, e3]
    · exact hsingle_mem ω₁ 0 1 (by decide) 2 1 one_ne_zero fun l => by fin_cases l <;> simp [ω₁, e3]
    · exact hsingle_mem ω₁ 4 5 (by decide) 3 1 one_ne_zero fun l => by fin_cases l <;> simp [ω₁, e3]
    · exact hsingle_mem ω₁ 3 5 (by decide) 4 (-1) (by simp) fun l => by fin_cases l <;> simp [ω₁, e3]
    · exact hsingle_mem ω₁ 3 4 (by decide) 5 1 one_ne_zero fun l => by fin_cases l <;> simp [ω₁, e3]
  have horb2_s := hsurj_of_singles ω₂ fun m => by
    fin_cases m
    · exact hsingle_mem ω₂ 1 3 (by decide) 0 1 one_ne_zero fun l => by fin_cases l <;> simp [ω₂, e3]
    · exact hsingle_mem ω₂ 0 3 (by decide) 1 (-1) (by simp) fun l => by fin_cases l <;> simp [ω₂, e3]
    · exact hsingle_mem ω₂ 0 4 (by decide) 2 1 one_ne_zero fun l => by fin_cases l <;> simp [ω₂, e3]
    · exact hsingle_mem ω₂ 0 1 (by decide) 3 1 one_ne_zero fun l => by fin_cases l <;> simp [ω₂, e3]
    · exact hsingle_mem ω₂ 0 2 (by decide) 4 (-1) (by simp) fun l => by fin_cases l <;> simp [ω₂, e3]
    · exact hsingle_mem ω₂ 1 2 (by decide) 5 1 one_ne_zero fun l => by fin_cases l <;> simp [ω₂, e3]
  have horb2_tan : ∀ a b c : Fin 6, 3 ≤ a.1 → 3 ≤ b.1 → ω₂ a b c = 0 := by
    intro a b c ha hb
    by_cases hab : a = b
    · subst hab; exact halt2.2.2 a c
    · have he3_zero : ∀ p q r : Fin 6, p.1 < 3 → q.1 < 3 →
          e3 (k := k) p q r a b c = 0 := by
        intro p q r hp hq
        have hap : a ≠ p := fun h => by subst h; omega
        have haq : a ≠ q := fun h => by subst h; omega
        have hbp : b ≠ p := fun h => by subst h; omega
        have hbq : b ≠ q := fun h => by subst h; omega
        have hne : ¬(a = r ∧ b = r) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
        unfold e3
        simp [hap, haq, hbp, hbq, show a ≠ r ∨ b ≠ r by tauto]
      change e3 0 1 3 a b c - e3 0 2 4 a b c + e3 1 2 5 a b c = 0
      rw [he3_zero 0 1 3 (by decide) (by decide),
          he3_zero 0 2 4 (by decide) (by decide),
          he3_zero 1 2 5 (by decide) (by decide)]
      ring
  -- Orbit 3: range (contr ω₃) = {v | v 5 = 0}
  let S₃ : Submodule k (Fin 6 → k) :=
    { carrier := {v : Fin 6 → k | v 5 = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb => by simp at ha hb ⊢; rw [ha, hb, add_zero]
      smul_mem' := fun r _ ha => by simp; exact Or.inr ha }
  have hR3 : LinearMap.range (contr ω₃) = S₃ := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      change ∑ p : {p : Fin 6 × Fin 6 // p.1 < p.2}, c p * ω₃ p.1.1 p.1.2 5 = 0
      refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, _⟩ _ => ?_
      have h0 : ω₃ a b 5 = 0 := by
        have hz : ∀ p q r : Fin 6, (5 : Fin 6) ≠ p → (5 : Fin 6) ≠ q → (5 : Fin 6) ≠ r →
            e3 (k := k) p q r a b 5 = 0 := fun p q r h1 h2 h3 => by unfold e3; simp [h1, h2, h3]
        change e3 0 1 2 a b 5 + e3 0 3 4 a b 5 = 0
        rw [hz 0 1 2 (by decide) (by decide) (by decide),
            hz 0 3 4 (by decide) (by decide) (by decide), add_zero]
      rw [h0, mul_zero]
    · intro v hv
      have hvs : v = ∑ m : Fin 5, v m.castSucc • Pi.single m.castSucc (1 : k) := by
        ext l; fin_cases l <;> simp [Fin.sum_univ_five, Pi.single_apply, show v 5 = 0 from hv]
      rw [hvs]
      refine Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
      fin_cases m
      · exact hsingle_mem ω₃ 1 2 (by decide) 0 1 one_ne_zero fun l => by
          fin_cases l <;> (change e3 0 1 2 _ _ _ + e3 0 3 4 _ _ _ = _; unfold e3; simp [Fin.ext_iff])
      · exact hsingle_mem ω₃ 0 2 (by decide) 1 (-1) (by simp) fun l => by
          fin_cases l <;> (change e3 0 1 2 _ _ _ + e3 0 3 4 _ _ _ = _; unfold e3; simp [Fin.ext_iff])
      · exact hsingle_mem ω₃ 0 1 (by decide) 2 1 one_ne_zero fun l => by
          fin_cases l <;> (change e3 0 1 2 _ _ _ + e3 0 3 4 _ _ _ = _; unfold e3; simp [Fin.ext_iff])
      · exact hsingle_mem ω₃ 0 4 (by decide) 3 (-1) (by simp) fun l => by
          fin_cases l <;> (change e3 0 1 2 _ _ _ + e3 0 3 4 _ _ _ = _; unfold e3; simp [Fin.ext_iff])
      · exact hsingle_mem ω₃ 0 3 (by decide) 4 1 one_ne_zero fun l => by
          fin_cases l <;> (change e3 0 1 2 _ _ _ + e3 0 3 4 _ _ _ = _; unfold e3; simp [Fin.ext_iff])
  have hf3 : Module.finrank k S₃ = 5 := by
    let e : (Fin 5 → k) ≃ₗ[k] S₃ :=
      { toFun := fun u => ⟨![u 0, u 1, u 2, u 3, u 4, 0], rfl⟩
        invFun := fun x i => x.1 i.castSucc
        left_inv := fun u => by ext i; fin_cases i <;> simp
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; ext i; fin_cases i <;> simp [show x 5 = 0 from hx]
        map_add' := fun u v => by apply Subtype.ext; ext i; fin_cases i <;> simp
        map_smul' := fun r u => by apply Subtype.ext; ext i; fin_cases i <;> simp }
    rw [← e.finrank_eq, Module.finrank_pi k]; simp
  have hq3 := finrank_quot_eq (LinearMap.range (contr ω₃))
  -- Orbit 4: range (contr ω₄) = {v | v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0}
  let S₄ : Submodule k (Fin 6 → k) :=
    { carrier := {v : Fin 6 → k | v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb => by
        simp [Set.mem_ofPred_eq] at ha hb ⊢
        exact ⟨by rw [ha.1, hb.1, add_zero], by rw [ha.2.1, hb.2.1, add_zero],
          by rw [ha.2.2, hb.2.2, add_zero]⟩
      smul_mem' := fun r _ ha => by
        simp at ha ⊢
        exact ⟨Or.inr ha.1, Or.inr ha.2.1, Or.inr ha.2.2⟩ }
  have hR4 : LinearMap.range (contr ω₄) = S₄ := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hz : ∀ (l : Fin 6), l ≠ 0 → l ≠ 1 → l ≠ 2 →
          ∑ p : {p : Fin 6 × Fin 6 // p.1 < p.2}, c p * ω₄ p.1.1 p.1.2 l = 0 := fun l h1 h2 h3 =>
        Finset.sum_eq_zero fun ⟨⟨a, b⟩, _⟩ _ => by
          have : ω₄ a b l = 0 := by unfold ω₄ e3; simp [h1, h2, h3]
          rw [this, mul_zero]
      exact ⟨hz 3 (by decide) (by decide) (by decide),
             hz 4 (by decide) (by decide) (by decide),
             hz 5 (by decide) (by decide) (by decide)⟩
    · intro v ⟨h3, h4, h5⟩
      have hvs : v = v 0 • Pi.single 0 (1 : k) + v 1 • Pi.single 1 (1 : k) +
          v 2 • Pi.single 2 (1 : k) := by
        ext l; fin_cases l <;> simp [Pi.single_apply, h3, h4, h5]
      rw [hvs]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (hsingle_mem ω₄ 1 2 (by decide) 0 1 one_ne_zero fun l => by
          fin_cases l <;> simp [ω₄, e3])
      · exact Submodule.smul_mem _ _ (hsingle_mem ω₄ 0 2 (by decide) 1 (-1) (by simp) fun l => by
          fin_cases l <;> simp [ω₄, e3])
      · exact Submodule.smul_mem _ _ (hsingle_mem ω₄ 0 1 (by decide) 2 1 one_ne_zero fun l => by
          fin_cases l <;> simp [ω₄, e3])
  have hf4 : Module.finrank k S₄ = 3 := by
    let e : (Fin 3 → k) ≃ₗ[k] S₄ :=
      { toFun := fun u => ⟨![u 0, u 1, u 2, 0, 0, 0], ⟨rfl, rfl, rfl⟩⟩
        invFun := fun x i => x.1 ⟨i.1, by omega⟩
        left_inv := fun u => by ext i; fin_cases i <;> simp
        right_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext; ext i; fin_cases i <;> simp [hx.1, hx.2.1, hx.2.2]
        map_add' := fun u v => by apply Subtype.ext; ext i; fin_cases i <;> simp
        map_smul' := fun r u => by apply Subtype.ext; ext i; fin_cases i <;> simp }
    rw [← e.finrank_eq, Module.finrank_pi k]; simp
  have hq4 := finrank_quot_eq (LinearMap.range (contr ω₄))
  have hr3_eq : Module.finrank k (LinearMap.range (contr ω₃)) = 5 := by rw [hR3, hf3]
  have hq3_eq : Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω₃)) = 1 := by
    rw [hR3]; rw [hR3, hf3] at hq3; omega
  have hr4_eq : Module.finrank k (LinearMap.range (contr ω₄)) = 3 := by rw [hR4, hf4]
  have hq4_eq : Module.finrank k ((Fin 6 → k) ⧸ LinearMap.range (contr ω₄)) = 3 := by
    rw [hR4]; rw [hR4, hf4] at hq4; omega
  exact ⟨⟨halt1, halt2, halt3, halt4⟩, hgl, horb1,
    ⟨horb2_s.1, horb2_s.2.1, horb2_s.2.2, horb2_tan⟩,
    ⟨hR3, hr3_eq, hq3_eq⟩,
    ⟨hR4, hr4_eq, hq4_eq⟩⟩

end MO253323Aux

theorem OMA.solution : type_of% @OMA.S_mo_253323.main :=
  MO253323Aux.main_proof
