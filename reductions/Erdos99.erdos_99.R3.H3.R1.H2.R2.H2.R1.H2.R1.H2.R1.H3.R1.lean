import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1` of the pinned-rigid truss case

Credit: `@Stratkoss`

Pinned rigidity gives full column rank on unpinned vertices incident to a unit
edge. In the isostatic case a pinned velocity strictly opens all truss contacts,
preserving the diameter and equilibrium stress and reducing to the rim case.
The remaining hypothesis concerns trusses with at least one excess bar.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * n) →
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
    (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
    (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
  (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  let s3 := Real.sqrt 3; let D0 := Real.sqrt (2 * s3 / Real.pi * n)
  let K := (Real.pi/s3*D0+Real.pi/3)/(Real.pi/18-s3/12)
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q = 1)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → D0 - 2 / s3 ≤ D → D < D0 →
  (n - K ≤ ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / s3)).card)).card : ℝ)) →
  ((V.card : ℝ) ≤ K) →
  (∀ w : ℝ² → ℝ², (∀ p ∈ V, w p = 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
    ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
    (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
    (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
  (∃ C : Finset ℝ², C ⊆ A ∧ let B := C.filter (fun p => p ∈ V)
    4 * (C \ B).card ≤ ((C ×ˢ C).filter (fun z => dist z.1 z.2 = 1)).card ∧
    ((Real.sqrt 2 - 1) / 2 * D + 1 ≤ (B.card : ℝ)) ∧
    ∃ (m : ℕ) (k : Fin (m+1)) (w : Fin (m+1) → ℝ²),
      w 0 ∈ B ∧ w k ∈ B ∧ w (Fin.last m) ∈ B ∧ m ≤ 8 ∧ 0 < k.val ∧ k.val < m ∧
      (∀ i, w i ∈ C) ∧ (∀ i : Fin m, dist (w i.castSucc) (w i.succ) = 1) ∧
      let u := w k - w 0; let v := w (Fin.last m) - w k
      0 < |u 0 * v 1 - u 1 * v 0| ∧ 0 < ⟪u, v⟫_ℝ ∧
      |u 0 * v 1 - u 1 * v 0| ≤ (14 * Real.pi / (B.card + 8)) * ‖u‖ * ‖v‖) →
  (4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1 ∉ V ∨ z.2 ∉ V)).card) →
  (∃ p ∈ A, p ∉ V ∧ ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist p r = 1 ∧
    (p - q) 0 * (p - r) 1 - (p - q) 1 * (p - r) 0 ≠ 0) →
  (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

lemma isostatic_velocity (A : Finset ℝ²)
    (hrigid : ∀ w : ℝ² → ℝ²,
      (∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) → w p = 0) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q) :
    let V := A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))
    let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q = 1)
    let EC := (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V))
    EC.card < 4 * I.card + 2 →
    ∃ w : ℝ² → ℝ², (∀ p ∈ V, w p = 0) ∧
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V →
        ⟪p - q, w p - w q⟫_ℝ = 1 := by
  classical
  intro V I EC hcount
  let lex : ℝ² × ℝ² → Prop := fun z => z.1 0 < z.2 0 ∨ (z.1 0 = z.2 0 ∧ z.1 1 < z.2 1)
  let Epos := EC.filter lex
  let Eneg := EC.filter (fun z => ¬ lex z)
  have hrev (p q : ℝ²) (hne : p ≠ q) (h : ¬ lex (p,q)) : lex (q,p) := by
    dsimp only [lex] at h ⊢
    rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
    · exact (h (Or.inl hlt)).elim
    · refine Or.inr ⟨heq.symm, ?_⟩
      rcases lt_trichotomy (p 1) (q 1) with hlt | heq1 | hgt
      · exact (h (Or.inr ⟨heq,hlt⟩)).elim
      · exfalso; apply hne; ext i; fin_cases i
        · exact heq
        · exact heq1
      · exact hgt
    · exact Or.inl hgt
  have hswap (p q : ℝ²) (h : (p,q) ∈ EC) : (q,p) ∈ EC := by
    obtain ⟨hpq, hdist, hV⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq,hp⟩, ⟨by simpa only [dist_comm q p] using hdist, hV.symm⟩⟩
  have hne (p q : ℝ²) (h : (p,q) ∈ EC) : p ≠ q := by
    intro heq
    have hu := (Finset.mem_filter.mp h).2.1
    rw [heq, dist_self] at hu
    norm_num at hu
  have hpart : EC.card = Epos.card + Eneg.card := by
    have hd : Disjoint Epos Eneg := Finset.disjoint_left.mpr
      fun _ h₁ h₂ => (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
    have hu : Epos ∪ Eneg = EC := by
      ext z
      by_cases hl : lex z <;> simp [Epos,Eneg,hl]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hsym : Epos.card = Eneg.card := by
    refine Finset.card_bij (fun z _ => (z.2,z.1)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨he,hl⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hswap _ _ he, ?_⟩
      dsimp only [lex] at hl ⊢
      intro hr
      rcases hl with h | ⟨h₁,h₂⟩ <;> rcases hr with h' | ⟨h₁',h₂'⟩ <;> linarith
    · intro x _ y _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro z hz
      obtain ⟨he,hl⟩ := Finset.mem_filter.mp hz
      exact ⟨(z.2,z.1), Finset.mem_filter.mpr ⟨hswap _ _ he, hrev _ _ (hne _ _ he) hl⟩, rfl⟩
  let extW : (I → ℝ²) → (ℝ² → ℝ²) := fun f x => if h : x ∈ I then f ⟨x, h⟩ else 0
  let R : (I → ℝ²) →ₗ[ℝ] (Epos → ℝ) :=
    { toFun := fun f e => ⟪e.1.1 - e.1.2, extW f e.1.1 - extW f e.1.2⟫_ℝ
      map_add' := fun f g => by
        ext e
        have h1 : ∀ x, extW (f + g) x = extW f x + extW g x := by
          intro x; dsimp only [extW]; split_ifs <;> simp
        simp only [Pi.add_apply, h1]
        rw [show extW f e.1.1 + extW g e.1.1 - (extW f e.1.2 + extW g e.1.2) =
          (extW f e.1.1 - extW f e.1.2) + (extW g e.1.1 - extW g e.1.2) by abel, inner_add_right]
      map_smul' := fun c f => by
        ext e
        have h1 : ∀ x, extW (c • f) x = c • extW f x := by
          intro x; dsimp only [extW]; split_ifs <;> simp
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, h1]
        rw [← smul_sub, inner_smul_right] }
  have hpin (f : I → ℝ²) (p : ℝ²) (hp : p ∈ V) : extW f p = 0 := by
    have hn : p ∉ I := fun hi => (Finset.mem_filter.mp hi).2.1 hp
    simp [extW,hn]
  have hrow (f : I → ℝ²) (b : ℝ) (hf : R f = fun _ => b) (p q : ℝ²)
      (he : (p,q) ∈ EC) : ⟪p-q, extW f p - extW f q⟫_ℝ = b := by
    by_cases hl : lex (p,q)
    · exact congrFun hf ⟨(p,q),Finset.mem_filter.mpr ⟨he,hl⟩⟩
    · have h := congrFun hf ⟨(q,p),Finset.mem_filter.mpr
          ⟨hswap _ _ he,hrev _ _ (hne _ _ he) hl⟩⟩
      change ⟪q-p, extW f q - extW f p⟫_ℝ = b at h
      rw [← neg_sub p q, ← neg_sub (extW f p) (extW f q), inner_neg_left, inner_neg_right, neg_neg] at h
      exact h
  have hinj : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hz (p : ℝ²) (hp : p ∈ A) (hv : ∃ q ∈ A, dist p q = diam (A : Set ℝ²)) :
        extW f p = 0 := hpin f p (Finset.mem_filter.mpr ⟨hp,hv⟩)
    have ho (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (hu : dist p q = 1) :
        ⟪p-q, extW f p - extW f q⟫_ℝ = 0 := by
      by_cases hh : p ∉ V ∨ q ∉ V
      · exact hrow f 0 hf p q (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hu,hh⟩)
      · push Not at hh
        simp [hpin f p hh.1,hpin f q hh.2]
    funext x
    obtain ⟨hp,_,q,hq,hu⟩ := Finset.mem_filter.mp x.property
    obtain ⟨d,hd,hpath,hdD⟩ :=
      OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1.non_isolated_reaches_diam A hrigid x.val hp q hq hu
    have propagate (a b : ℝ²) (hab : Relation.ReflTransGen
        (fun p q => p ∈ A ∧ q ∈ A ∧ dist p q = 1) a b) : extW f a = extW f b := by
      induction hab with
      | refl => rfl
      | tail _ he ih => exact ih.trans (hrigid _ hz ho _ he.1 _ he.2.1 he.2.2)
    simpa [extW,x.property] using (propagate _ _ hpath).trans (hz d hd hdD)
  have hdom : Module.finrank ℝ (I → ℝ²) = 2 * I.card := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, finrank_euclideanSpace_fin]
    ring
  have hcod : Module.finrank ℝ (Epos → ℝ) = Epos.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hdom,hcod] at hle
  have heq : Module.finrank ℝ (I → ℝ²) = Module.finrank ℝ (Epos → ℝ) := by
    rw [hdom,hcod]
    omega
  have hsurj : Function.Surjective R := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinj).trans heq))
  obtain ⟨f,hf⟩ := hsurj (fun _ => 1)
  exact ⟨extW f,hpin f,fun p hp q hq hu hv =>
    hrow f 1 hf p q (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hu,hv⟩)⟩

lemma stress_off_pins_zero (A V : Finset ℝ²) (w : ℝ² → ℝ²)
    (ω lam : ℝ² → ℝ² → ℝ)
    (hω : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hωs : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (hls : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → p ∈ V)
    (heq : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))
    (hpin : ∀ p ∈ V, w p = 0)
    (hw : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V →
        ⟪p - q, w p - w q⟫_ℝ = 1) :
    ∀ p ∈ A, ∀ q ∈ A, (p ∉ V ∨ q ∉ V) → ω p q = 0 := by
  classical
  have work (p : ℝ²) (hp : p ∈ A) :
      ∑ q ∈ A, ω p q * ⟪p-q, w p⟫_ℝ = 0 := by
    have h := congrArg (fun z : ℝ² => ⟪z,w p⟫_ℝ) (heq p hp)
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real] at h
    rw [h]
    apply Finset.sum_eq_zero
    intro q hq
    by_cases hz : lam p q = 0
    · simp [hz]
    · simp [hpin p (hls p hp q hq hz)]
  have total : ∑ p ∈ A, ∑ q ∈ A, ω p q * ⟪p-q,w p-w q⟫_ℝ = 0 := by
    simp only [inner_sub_right,mul_sub,Finset.sum_sub_distrib]
    have h₁ : ∑ p ∈ A, ∑ q ∈ A, ω p q * ⟪p-q,w p⟫_ℝ = 0 := Finset.sum_eq_zero work
    have h₂ : ∑ p ∈ A, ∑ q ∈ A, ω p q * ⟪p-q,w q⟫_ℝ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro q hq
      calc
        _ = -(∑ p ∈ A, ω q p * ⟪q-p,w q⟫_ℝ) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro p _
          rw [(hω p q).2, ← neg_sub q p, inner_neg_left, mul_neg]
        _ = 0 := by rw [work q hq,neg_zero]
    rw [h₁,h₂,sub_zero]
  have nn (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) :
      0 ≤ ω p q * ⟪p-q,w p-w q⟫_ℝ := by
    by_cases hz : ω p q = 0
    · simp [hz]
    by_cases hh : p ∉ V ∨ q ∉ V
    · rw [hw p hp q hq (hωs p hp q hq hz) hh,mul_one]
      exact (hω p q).1
    · push Not at hh
      simp [hpin p hh.1,hpin q hh.2]
  intro p hp q hq hv
  by_contra hn
  have h₁ := Finset.single_le_sum (fun b hb => nn p hp b hb) hq
  have h₂ := Finset.single_le_sum (fun a ha => Finset.sum_nonneg fun b hb => nn a ha b hb) hp
  rw [hw p hp q hq (hωs p hp q hq hn) hv,mul_one] at h₁
  rw [total] at h₂
  exact hn (le_antisymm (h₁.trans h₂) (hω p q).1)

lemma open_contacts (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hD : 1 < diam (A : Set ℝ²))
    (w : ℝ² → ℝ²) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
    (∀ p ∈ V, w p = 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V →
        ⟪p - q, w p - w q⟫_ℝ = 1) →
    ∃ B : Finset ℝ², B.card = A.card ∧ diam (B : Set ℝ²) = D ∧ V ⊆ B ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      (∀ p ∈ B, ∀ q ∈ B, dist p q = 1 → p ∈ V ∧ q ∈ V) ∧
      (∀ p ∈ V, ∃ q ∈ B, dist p q = D) ∧
      (¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) := by
  classical
  intro D V hpin hw
  let f (t : ℝ) (p : ℝ²) := p + t • w p
  have hcont (p q : ℝ²) : Continuous (fun t => dist (f t p) (f t q)) := by
    dsimp [f]; fun_prop
  have hev1 : ∀ z ∈ (A ×ˢ A).filter (fun z => 1 < dist z.1 z.2),
      ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < dist (f t z.1) (f t z.2) := by
    intro z hz
    exact nhdsWithin_le_nhds ((hcont z.1 z.2).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by simpa [f] using (Finset.mem_filter.mp hz).2)))
  have hevD : ∀ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 < D),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
    intro z hz
    exact nhdsWithin_le_nhds ((hcont z.1 z.2).continuousAt.eventually
      (isOpen_Iio.mem_nhds (by simpa [f] using (Finset.mem_filter.mp hz).2)))
  have ev {α : Type} (S : Finset α) (P : α → ℝ → Prop)
      (hp : ∀ z ∈ S, ∀ᶠ t in 𝓝[>] (0 : ℝ), P z t) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ S, P z t := by
    induction S using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (by simp)
    | insert a s _ ih =>
      filter_upwards [hp a (Finset.mem_insert_self a s),
        ih (fun z hz => hp z (Finset.mem_insert_of_mem hz))] with t ha hs
      simpa only [Finset.forall_mem_insert] using And.intro ha hs
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht1,htD⟩ := (ht.and ((ev _ _ hev1).and (ev _ _ hevD))).exists
  have hfix (p : ℝ²) (hp : p ∈ V) : f t p = p := by simp [f,hpin p hp]
  have hstrict (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (hu : dist p q = 1)
      (hv : p ∉ V ∨ q ∉ V) : 1 < dist (f t p) (f t q) := by
    have hs : dist (f t p) (f t q) ^ 2 = 1 + 2*t + t^2 * ‖w p-w q‖^2 := by
      have hh : f t p - f t q = (p-q) + t • (w p-w q) := by dsimp [f]; rw [smul_sub]; abel
      rw [dist_eq_norm,hh,norm_add_sq_real,inner_smul_right,hw p hp q hq hu hv,norm_smul,
        Real.norm_of_nonneg ht.le,← dist_eq_norm,hu]
      ring
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖w p-w q‖),dist_nonneg (x := f t p) (y := f t q)]
  have hsep' (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (hne : p ≠ q) :
      1 ≤ dist (f t p) (f t q) := by
    rcases (hsep p hp q hq hne).lt_or_eq with hu | hu
    · exact (ht1 (p,q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hu⟩)).le
    · by_cases hv : p ∉ V ∨ q ∉ V
      · exact (hstrict p hp q hq hu.symm hv).le
      · push Not at hv
        rw [hfix p hv.1,hfix q hv.2,hu]
  have hinj : Set.InjOn (f t) (A : Set ℝ²) := by
    intro p hp q hq he
    by_contra hn
    have h := hsep' p hp q hq hn
    rw [he,dist_self] at h
    norm_num at h
  let B := A.image (f t)
  have hcard : B.card = A.card := Finset.card_image_of_injOn hinj
  have hone (p : ℝ²) (hp : p ∈ B) (q : ℝ²) (hq : q ∈ B) (hu : dist p q = 1) :
      p ∈ V ∧ q ∈ V := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    have hne : x ≠ y := by
      intro he; rw [he,dist_self] at hu; norm_num at hu
    rcases (hsep x hx y hy hne).lt_or_eq with hxy | hxy
    · have h := ht1 (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩)
      linarith
    · by_cases hv : x ∉ V ∨ y ∉ V
      · have h := hstrict x hx y hy hxy.symm hv
        linarith
      · push Not at hv
        simpa [hfix x hv.1,hfix y hv.2] using hv
  have hsub : V ⊆ B := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,hfix p hp⟩
  have hVpair (p : ℝ²) (hp : p ∈ V) : ∃ q ∈ B, dist p q = D := by
    obtain ⟨hpA,q,hq,hpq⟩ := Finset.mem_filter.mp hp
    exact ⟨q,hsub (Finset.mem_filter.mpr ⟨hq,p,hpA,by rwa [dist_comm]⟩),hpq⟩
  have hex : ∃ p ∈ A, ∃ q ∈ A, dist p q = D := by
    by_contra! h
    have hne : A.Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [he] at hD
      linarith
    obtain ⟨⟨p,q⟩,hpq,hm⟩ :=
      Finset.exists_max_image (A ×ˢ A) (fun z => dist z.1 z.2) (hne.product hne)
    have h₁ : D ≤ dist p q := Metric.diam_le_of_forall_dist_le dist_nonneg
      fun x hx y hy => hm (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
    have h₂ := (Finset.mem_product.mp hpq)
    exact h p h₂.1 q h₂.2 (le_antisymm (dist_le_diam_of_mem A.finite_toSet.isBounded h₂.1 h₂.2) h₁)
  have hdiam : diam (B : Set ℝ²) = D := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by linarith : 0 ≤ D) ?_
      intro p hp q hq
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
      rcases (dist_le_diam_of_mem A.finite_toSet.isBounded hx hy).lt_or_eq with hlt | he
      · exact (htD (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt⟩)).le
      · rw [hfix x (Finset.mem_filter.mpr ⟨hx,y,hy,he⟩),
          hfix y (Finset.mem_filter.mpr ⟨hy,x,hx,by rwa [dist_comm]⟩), he]
    · obtain ⟨p,hp,q,hq,he⟩ := hex
      have hv : p ∈ V := Finset.mem_filter.mpr ⟨hp,q,hq,he⟩
      obtain ⟨z,hz,hpz⟩ := hVpair p hv
      rw [← hpz]
      exact dist_le_diam_of_mem B.finite_toSet.isBounded (hsub hv) hz
  refine ⟨B,hcard,hdiam,hsub,?_,hone,hVpair,?_⟩
  · intro p hp q hq hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    exact hsep' x hx y hy (fun he => hn (congrArg (f t) he))
  · rintro ⟨p,hp,q,hq,r,hr,hpq,hqr,hpr⟩
    exact htri ⟨p,(Finset.mem_filter.mp (hone p hp q hq hpq).1).1,
      q,(Finset.mem_filter.mp (hone p hp q hq hpq).2).1,
      r,(Finset.mem_filter.mp (hone q hq r hr hqr).2).1,hpq,hqr,hpr⟩

lemma transfer_stress (A B V : Finset ℝ²) (D : ℝ)
    (hVA : V ⊆ A) (hVB : V ⊆ B)
    (ω lam : ℝ² → ℝ² → ℝ)
    (hω : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hωs : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (hl : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p)
    (hls : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D)
    (hl1 : ∑ p ∈ A, ∑ q ∈ A, lam p q = 1)
    (heq : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))
    (hωV : ∀ p ∈ A, ∀ q ∈ A, (p ∉ V ∨ q ∉ V) → ω p q = 0)
    (hlV : ∀ p ∈ A, ∀ q ∈ A, (p ∉ V ∨ q ∉ V) → lam p q = 0) :
    ∃ ω' lam' : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω' p q ∧ ω' p q = ω' q p) ∧
      (∀ p ∈ B, ∀ q ∈ B, ω' p q ≠ 0 → dist p q = 1) ∧
      (∀ p q, 0 ≤ lam' p q ∧ lam' p q = lam' q p) ∧
      (∀ p ∈ B, ∀ q ∈ B, lam' p q ≠ 0 → dist p q = D) ∧
      (∑ p ∈ B, ∑ q ∈ B, lam' p q = 1) ∧
      (∀ p ∈ B, ∑ q ∈ B, ω' p q • (p - q) = ∑ q ∈ B, lam' p q • (p - q)) := by
  classical
  let cut (g : ℝ² → ℝ² → ℝ) (p q : ℝ²) := if p ∈ V ∧ q ∈ V then g p q else 0
  have hn (g : ℝ² → ℝ² → ℝ) (hg : ∀ p q, 0 ≤ g p q ∧ g p q = g q p) (p q : ℝ²) :
      0 ≤ cut g p q ∧ cut g p q = cut g q p := by
    by_cases hp : p ∈ V <;> by_cases hq : q ∈ V <;> simp [cut,hp,hq,(hg p q).2,(hg q p).1]
  have hs (g : ℝ² → ℝ² → ℝ) (p q : ℝ²) (h : cut g p q ≠ 0) :
      p ∈ V ∧ q ∈ V ∧ g p q ≠ 0 := by
    by_cases hV : p ∈ V ∧ q ∈ V
    · exact ⟨hV.1,hV.2,by simpa [cut,hV] using h⟩
    · simp [cut,hV] at h
  have hmass (S : Finset ℝ²) (hVS : V ⊆ S) :
      ∑ p ∈ S, ∑ q ∈ S, cut lam p q = ∑ p ∈ V, ∑ q ∈ V, lam p q := by
    rw [← Finset.sum_subset hVS (fun p _ hp => Finset.sum_eq_zero fun q _ => by simp [cut,hp])]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_subset hVS (fun q _ hq => by simp [cut,hq])]
    exact Finset.sum_congr rfl fun q hq => by simp [cut,hp,hq]
  have hforce (g : ℝ² → ℝ² → ℝ) (S : Finset ℝ²) (hVS : V ⊆ S) (p : ℝ²) (hp : p ∈ V) :
      ∑ q ∈ S, cut g p q • (p-q) = ∑ q ∈ V, g p q • (p-q) := by
    rw [← Finset.sum_subset hVS (fun q _ hq => by simp [cut,hq])]
    exact Finset.sum_congr rfl fun q hq => by simp [cut,hp,hq]
  have hold (g : ℝ² → ℝ² → ℝ)
      (hg : ∀ p ∈ A, ∀ q ∈ A, (p ∉ V ∨ q ∉ V) → g p q = 0)
      (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) : cut g p q = g p q := by
    by_cases hpV : p ∈ V <;> by_cases hqV : q ∈ V
    · simp [cut,hpV,hqV]
    · simp [cut,hqV,hg p hp q hq (Or.inr hqV)]
    · simp [cut,hpV,hg p hp q hq (Or.inl hpV)]
    · simp [cut,hpV,hg p hp q hq (Or.inl hpV)]
  refine ⟨cut ω,cut lam,hn ω hω,?_,hn lam hl,?_,?_,?_⟩
  · intro p _ q _ h
    obtain ⟨hp,hq,hn⟩ := hs ω p q h
    exact hωs p (hVA hp) q (hVA hq) hn
  · intro p _ q _ h
    obtain ⟨hp,hq,hn⟩ := hs lam p q h
    exact hls p (hVA hp) q (hVA hq) hn
  · rw [hmass B hVB,← hmass A hVA,← hl1]
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hold lam hlV p hp q hq
  · intro p _
    by_cases hp : p ∈ V
    · rw [hforce ω B hVB p hp,hforce lam B hVB p hp,
          ← hforce ω A hVA p hp,← hforce lam A hVA p hp]
      calc
        _ = ∑ q ∈ A, ω p q • (p-q) :=
          Finset.sum_congr rfl fun q hq => by rw [hold ω hωV p (hVA hp) q hq]
        _ = ∑ q ∈ A, lam p q • (p-q) := heq p (hVA hp)
        _ = _ := Finset.sum_congr rfl fun q hq => by rw [hold lam hlV p (hVA hp) q hq]
    · simp [cut,hp]

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2
  filter_upwards [h1,h2] with n h1n h2n
  intro s3 D0 K A hcard D V hsep hlb hub hnear hVK hrig hstress hC hcorner htri
  let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q = 1)
  let EC := (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V))
  by_cases hcount : 4 * I.card + 2 ≤ EC.card
  · refine h2n A hcard hsep hlb hub hnear hVK hrig hstress ?_ hcount hcorner htri
    obtain ⟨C,hCA,he,hB,a,b,c,m,k,w,ha,hb,hc,_,hm,hk₀,hkm,hwC,hwU,hwa,hwb,hwc,hangle⟩ := hC
    have hwa' : w 0 = a := hwa
    have hwc' : w (Fin.last m) = c := hwc
    exact ⟨C,hCA,he,hB,m,k,w,hwa' ▸ ha,hwb ▸ hb,hwc' ▸ hc,hm,hk₀,hkm,hwC,hwU,
      by simpa only [hwa',hwb,hwc'] using hangle⟩
  have hrig' (w : ℝ² → ℝ²)
      (hp : ∀ p ∈ A, (∃ q ∈ A, dist p q = D) → w p = 0)
      (ho : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p-q,w p-w q⟫_ℝ = 0) :
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q :=
    hrig w (fun p hv => hp p (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2) ho
  obtain ⟨w,hpin,hw⟩ := isostatic_velocity A hrig' (lt_of_not_ge hcount)
  have hD : 1 < D := by
    by_contra! hle
    obtain ⟨p,hp,_,q,hq,r,hr,hpq,hpr,hdet⟩ := hcorner
    have hne : q ≠ r := by
      intro he
      subst r
      apply hdet
      ring
    have hqr : dist q r = 1 := le_antisymm
      ((dist_le_diam_of_mem A.finite_toSet.isBounded hq hr).trans hle) (hsep q hq r hr hne)
    exact htri ⟨p,hp,q,hq,r,hr,hpq,hqr,hpr⟩
  obtain ⟨ω,lam,hω,hωs,hl,hls,hl1,heq⟩ := hstress
  have hlamPins (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (h : lam p q ≠ 0) :
      p ∈ V ∧ q ∈ V :=
    ⟨Finset.mem_filter.mpr ⟨hp,q,hq,hls p hp q hq h⟩,
      Finset.mem_filter.mpr ⟨hq,p,hp,by rw [dist_comm]; exact hls p hp q hq h⟩⟩
  have hlV (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A)
      (hv : p ∉ V ∨ q ∉ V) : lam p q = 0 := by
    by_contra hn
    obtain ⟨hpV,hqV⟩ := hlamPins p hp q hq hn
    exact hv.elim (fun h => h hpV) (fun h => h hqV)
  have hωV := stress_off_pins_zero A V w ω lam hω hωs
    (fun p hp q hq hn => (hlamPins p hp q hq hn).1) heq hpin hw
  obtain ⟨B,hBc,hBd,hVB,hBs,hunit,hVp,hBt⟩ := open_contacts A hsep htri hD w hpin hw
  have hstressB := transfer_stress A B V D (Finset.filter_subset _ _) hVB ω lam
    hω hωs hl hls hl1 heq hωV hlV
  change diam (B : Set ℝ²) = D at hBd
  rw [← hBd] at hstressB
  have hubB : diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * n) := hBd.trans_lt hub
  obtain ⟨P,hPc,hPs,hPd⟩ := h1n B (hBc.trans hcard) hBs hubB
    (fun p hp q hq hu => Finset.mem_filter.mpr
      ⟨hp,by simpa only [hBd] using hVp p (hunit p hp q hq hu).1⟩) hstressB hBt
  exact ⟨P,hPc,hPs,hPd.trans_le hBd.le⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
