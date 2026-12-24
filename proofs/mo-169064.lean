import OMAStatements.S_mo_169064
import Mathlib

open OMA.S_mo_169064

set_option maxHeartbeats 800000 in
private lemma hurwitz_units_card :
    (Finset.univ.filter (fun v : Fin 4 → Finset.Icc (-2 : ℤ) 2 ↦
      (v 0).1 ^ 2 + (v 1).1 ^ 2 + (v 2).1 ^ 2 + (v 3).1 ^ 2 = 4 ∧
      ((v 0).1 % 2 = (v 1).1 % 2 ∧ (v 1).1 % 2 = (v 2).1 % 2 ∧ (v 2).1 % 2 = (v 3).1 % 2))).card = 24 := by
  let P : (Fin 4 → Finset.Icc (-2 : ℤ) 2) → Prop := fun v ↦
    (v 0).1 ^ 2 + (v 1).1 ^ 2 + (v 2).1 ^ 2 + (v 3).1 ^ 2 = 4 ∧
    ((v 0).1 % 2 = (v 1).1 % 2 ∧ (v 1).1 % 2 = (v 2).1 % 2 ∧ (v 2).1 % 2 = (v 3).1 % 2)
  change (Finset.univ.filter P).card = 24
  have hsplit : ((Finset.univ.filter P).filter (fun v ↦ (v 0).1 % 2 = 0)).card +
      ((Finset.univ.filter P).filter (fun v ↦ ¬ (v 0).1 % 2 = 0)).card =
      (Finset.univ.filter P).card :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P) (fun v ↦ (v 0).1 % 2 = 0)
  have hmem2 : (2 : ℤ) ∈ Finset.Icc (-2 : ℤ) 2 := by simp
  have hmemn2 : (-2 : ℤ) ∈ Finset.Icc (-2 : ℤ) 2 := by simp
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-2 : ℤ) 2 := by simp
  have hmem1 : (1 : ℤ) ∈ Finset.Icc (-2 : ℤ) 2 := by simp
  have hmemn1 : (-1 : ℤ) ∈ Finset.Icc (-2 : ℤ) 2 := by simp
  have hcard_e : ((Finset.univ.filter P).filter (fun v ↦ (v 0).1 % 2 = 0)).card = 8 := by
    let mkE : Fin 4 × Bool → (Fin 4 → Finset.Icc (-2 : ℤ) 2) := fun ⟨i, b⟩ j ↦
      if j = i then (if b then ⟨2, hmem2⟩ else ⟨-2, hmemn2⟩) else ⟨0, hmem0⟩
    have hcard_dom : (Finset.univ : Finset (Fin 4 × Bool)).card = 8 := by simp [Finset.card_univ]
    rw [← hcard_dom]
    refine (Finset.card_bij (fun p _ ↦ mkE p) ?_ ?_ ?_).symm
    · rintro ⟨i, b⟩ _
      have hP : P (mkE (i, b)) := by
        constructor
        · fin_cases i <;> cases b <;> dsimp [mkE]
        · fin_cases i <;> cases b <;> (dsimp [mkE]; exact ⟨rfl, rfl, rfl⟩)
      have h0 : (mkE (i, b) 0).1 % 2 = 0 := by fin_cases i <;> cases b <;> dsimp [mkE]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, h0⟩
    · rintro ⟨i1, b1⟩ _ ⟨i2, b2⟩ _ heq
      have hiv : (mkE (i1, b1) i1).1 = (mkE (i2, b2) i1).1 := congrArg Subtype.val (congrFun heq i1)
      by_cases h12 : i1 = i2
      · subst h12
        cases b1 <;> cases b2
        · rfl
        · simp [mkE] at hiv
        · simp [mkE] at hiv
        · rfl
      · exfalso
        have hL : (mkE (i1, b1) i1).1 = 2 ∨ (mkE (i1, b1) i1).1 = -2 := by
          cases b1 <;> simp [mkE]
        have hR : (mkE (i2, b2) i1).1 = 0 := by simp [mkE, h12]
        rcases hL with hl | hl <;> omega
    · intro v hv
      obtain ⟨hvs, hp0⟩ := Finset.mem_filter.mp hv
      obtain ⟨hsq, h1, h2, h3⟩ := (Finset.mem_filter.mp hvs).2
      have hbd : ∀ i : Fin 4, -2 ≤ (v i).1 ∧ (v i).1 ≤ 2 := fun i ↦ Finset.mem_Icc.mp (v i).2
      have hp : ∀ i : Fin 4, (v i).1 = -2 ∨ (v i).1 = 0 ∨ (v i).1 = 2 := fun i ↦ by
        have hb0 := hbd 0; have hb1 := hbd 1; have hb2 := hbd 2; have hb3 := hbd 3
        fin_cases i
        · show (v 0).1 = -2 ∨ (v 0).1 = 0 ∨ (v 0).1 = 2; omega
        · show (v 1).1 = -2 ∨ (v 1).1 = 0 ∨ (v 1).1 = 2; omega
        · show (v 2).1 = -2 ∨ (v 2).1 = 0 ∨ (v 2).1 = 2; omega
        · show (v 3).1 = -2 ∨ (v 3).1 = 0 ∨ (v 3).1 = 2; omega
      have hmk : ∀ (i : Fin 4) (b : Bool),
          (∀ j : Fin 4, (v j).1 = (mkE (i, b) j).1) → mkE (i, b) = v := fun i b hj ↦
        funext fun j ↦ Subtype.ext (hj j).symm
      rcases hp 0 with hv0 | hv0 | hv0
      · refine ⟨(0, false), Finset.mem_univ _, hmk 0 false fun j ↦ ?_⟩
        have hz1 : (v 1).1 = 0 := by nlinarith [sq_nonneg (v 1).1, sq_nonneg (v 2).1, sq_nonneg (v 3).1]
        have hz2 : (v 2).1 = 0 := by nlinarith [sq_nonneg (v 1).1, sq_nonneg (v 2).1, sq_nonneg (v 3).1]
        have hz3 : (v 3).1 = 0 := by nlinarith [sq_nonneg (v 1).1, sq_nonneg (v 2).1, sq_nonneg (v 3).1]
        fin_cases j <;> assumption
      · rcases hp 1 with hv1 | hv1 | hv1
        · refine ⟨(1, false), Finset.mem_univ _, hmk 1 false fun j ↦ ?_⟩
          have hz2 : (v 2).1 = 0 := by nlinarith [sq_nonneg (v 2).1, sq_nonneg (v 3).1]
          have hz3 : (v 3).1 = 0 := by nlinarith [sq_nonneg (v 2).1, sq_nonneg (v 3).1]
          fin_cases j <;> assumption
        · rcases hp 2 with hv2 | hv2 | hv2
          · refine ⟨(2, false), Finset.mem_univ _, hmk 2 false fun j ↦ ?_⟩
            have hz3 : (v 3).1 = 0 := by nlinarith [sq_nonneg (v 3).1]
            fin_cases j <;> assumption
          · rcases hp 3 with hv3 | hv3 | hv3
            · refine ⟨(3, false), Finset.mem_univ _, hmk 3 false fun j ↦ ?_⟩
              fin_cases j <;> assumption
            · rw [hv0, hv1, hv2, hv3] at hsq; norm_num at hsq
            · refine ⟨(3, true), Finset.mem_univ _, hmk 3 true fun j ↦ ?_⟩
              fin_cases j <;> assumption
          · refine ⟨(2, true), Finset.mem_univ _, hmk 2 true fun j ↦ ?_⟩
            have hz3 : (v 3).1 = 0 := by nlinarith [sq_nonneg (v 3).1]
            fin_cases j <;> assumption
        · refine ⟨(1, true), Finset.mem_univ _, hmk 1 true fun j ↦ ?_⟩
          have hz2 : (v 2).1 = 0 := by nlinarith [sq_nonneg (v 2).1, sq_nonneg (v 3).1]
          have hz3 : (v 3).1 = 0 := by nlinarith [sq_nonneg (v 2).1, sq_nonneg (v 3).1]
          fin_cases j <;> assumption
      · refine ⟨(0, true), Finset.mem_univ _, hmk 0 true fun j ↦ ?_⟩
        have hz1 : (v 1).1 = 0 := by nlinarith [sq_nonneg (v 1).1, sq_nonneg (v 2).1, sq_nonneg (v 3).1]
        have hz2 : (v 2).1 = 0 := by nlinarith [sq_nonneg (v 1).1, sq_nonneg (v 2).1, sq_nonneg (v 3).1]
        have hz3 : (v 3).1 = 0 := by nlinarith [sq_nonneg (v 1).1, sq_nonneg (v 2).1, sq_nonneg (v 3).1]
        fin_cases j <;> assumption
  have hcard_o : ((Finset.univ.filter P).filter (fun v ↦ ¬ (v 0).1 % 2 = 0)).card = 16 := by
    let mkO : (Fin 4 → Bool) → (Fin 4 → Finset.Icc (-2 : ℤ) 2) := fun b j ↦
      if b j then ⟨1, hmem1⟩ else ⟨-1, hmemn1⟩
    have hcard_dom : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by simp [Finset.card_univ]
    rw [← hcard_dom]
    refine (Finset.card_bij (fun b _ ↦ mkO b) ?_ ?_ ?_).symm
    · intro b _
      have hs : ∀ j : Fin 4, (mkO b j).1 ^ 2 = 1 := fun j ↦ by
        dsimp [mkO]; cases b j <;> try norm_num
      have hpar : ∀ j : Fin 4, (mkO b j).1 % 2 = 1 := fun j ↦ by
        dsimp [mkO]; cases b j <;> try norm_num
      have hP : P (mkO b) := ⟨by rw [hs 0, hs 1, hs 2, hs 3]; norm_num,
        by rw [hpar 0, hpar 1, hpar 2, hpar 3]; exact ⟨rfl, rfl, rfl⟩⟩
      have h0 : ¬ (mkO b 0).1 % 2 = 0 := by rw [hpar 0]; norm_num
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, h0⟩
    · intro b1 _ b2 _ heq
      funext j
      have h := congrArg Subtype.val (congrFun heq j)
      dsimp [mkO] at h
      by_cases hb1 : b1 j = true <;> by_cases hb2 : b2 j = true <;> simp [hb1, hb2] at h ⊢
    · intro v hv
      obtain ⟨hvs, hp0⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, h1, h2, h3⟩ := (Finset.mem_filter.mp hvs).2
      have hbd : ∀ i : Fin 4, -2 ≤ (v i).1 ∧ (v i).1 ≤ 2 := fun i ↦ Finset.mem_Icc.mp (v i).2
      have hpm : ∀ i : Fin 4, (v i).1 = 1 ∨ (v i).1 = -1 := fun i ↦ by
        have hb0 := hbd 0; have hb1 := hbd 1; have hb2 := hbd 2; have hb3 := hbd 3
        fin_cases i
        · show (v 0).1 = 1 ∨ (v 0).1 = -1; omega
        · show (v 1).1 = 1 ∨ (v 1).1 = -1; omega
        · show (v 2).1 = 1 ∨ (v 2).1 = -1; omega
        · show (v 3).1 = 1 ∨ (v 3).1 = -1; omega
      refine ⟨fun j ↦ decide ((v j).1 = 1), Finset.mem_univ _, ?_⟩
      funext j; apply Subtype.ext; dsimp [mkO]
      rcases hpm j with hj | hj <;> simp [hj]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_169064.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- 1. ω^2 - ω + 1 = 0, ω^3 = -1, ω^6 = 1, hnr ω = 1
    intro ω
    have hsq : ω ^ 2 - ω + 1 = 0 := by
      rw [pow_two]; ext <;> simp [ω] <;> norm_num
    have hcube : ω ^ 3 = -1 := by
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_one, pow_two]
      ext <;> simp [ω] <;> norm_num
    have h6 : ω ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 + 3 by decide, pow_add, hcube]
      norm_num
    have hnrω : hnr ω = 1 := by simp [hnr, ω]; norm_num
    exact ⟨hsq, hcube, h6, hnrω⟩
  · -- 2a. Integer reduced norm on Hurwitz order
    rintro q (⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩)
    · refine ⟨a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_⟩
      simp [hnr]
    · refine ⟨a ^ 2 + a + b ^ 2 + b + c ^ 2 + c + d ^ 2 + d + 1, ?_⟩
      simp [hnr]; push_cast; ring
  · -- 2b. Hurwitz order is closed under multiplication
    rintro p q (⟨a1, b1, c1, d1, rfl⟩ | ⟨a1, b1, c1, d1, rfl⟩)
               (⟨a2, b2, c2, d2, rfl⟩ | ⟨a2, b2, c2, d2, rfl⟩)
    · left
      exact ⟨a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
             a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
             a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
             a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2,
             by ext <;> simp <;> push_cast <;> ring⟩
    · have hdiv : ∀ z : ℤ, z % 2 = 0 → (z : ℝ) / 2 = ((z / 2 : ℤ) : ℝ) := fun z hz ↦ by
        have h : (2 : ℝ) * ((z / 2 : ℤ) : ℝ) = (z : ℝ) := by
          exact_mod_cast (show 2 * (z / 2) = z by omega)
        linarith
      have hodd : ∀ z : ℤ, z % 2 = 1 → (z : ℝ) / 2 = (((z - 1) / 2 : ℤ) : ℝ) + 1 / 2 := fun z hz ↦ by
        have h : (2 : ℝ) * (((z - 1) / 2 : ℤ) : ℝ) + 1 = (z : ℝ) := by
          exact_mod_cast (show 2 * ((z - 1) / 2) + 1 = z by omega)
        linarith
      by_cases hp : (a1 + b1 + c1 + d1) % 2 = 0
      · left
        refine ⟨a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2 + (a1 - b1 - c1 - d1) / 2,
                a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2 + (a1 + b1 + c1 - d1) / 2,
                a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2 + (a1 - b1 + c1 + d1) / 2,
                a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2 + (a1 + b1 - c1 + d1) / 2, ?_⟩
        ext <;> simp <;> push_cast
        · have hh := hdiv (a1 - b1 - c1 - d1) (by omega); push_cast at hh; linarith
        · have hh := hdiv (a1 + b1 + c1 - d1) (by omega); push_cast at hh; linarith
        · have hh := hdiv (a1 - b1 + c1 + d1) (by omega); push_cast at hh; linarith
        · have hh := hdiv (a1 + b1 - c1 + d1) (by omega); push_cast at hh; linarith
      · right
        refine ⟨a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2 + (a1 - b1 - c1 - d1 - 1) / 2,
                a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2 + (a1 + b1 + c1 - d1 - 1) / 2,
                a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2 + (a1 - b1 + c1 + d1 - 1) / 2,
                a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2 + (a1 + b1 - c1 + d1 - 1) / 2, ?_⟩
        ext <;> simp <;> push_cast
        · have hh := hodd (a1 - b1 - c1 - d1) (by omega); push_cast at hh; linarith
        · have hh := hodd (a1 + b1 + c1 - d1) (by omega); push_cast at hh; linarith
        · have hh := hodd (a1 - b1 + c1 + d1) (by omega); push_cast at hh; linarith
        · have hh := hodd (a1 + b1 - c1 + d1) (by omega); push_cast at hh; linarith
    · have hdiv : ∀ z : ℤ, z % 2 = 0 → (z : ℝ) / 2 = ((z / 2 : ℤ) : ℝ) := fun z hz ↦ by
        have h : (2 : ℝ) * ((z / 2 : ℤ) : ℝ) = (z : ℝ) := by
          exact_mod_cast (show 2 * (z / 2) = z by omega)
        linarith
      have hodd : ∀ z : ℤ, z % 2 = 1 → (z : ℝ) / 2 = (((z - 1) / 2 : ℤ) : ℝ) + 1 / 2 := fun z hz ↦ by
        have h : (2 : ℝ) * (((z - 1) / 2 : ℤ) : ℝ) + 1 = (z : ℝ) := by
          exact_mod_cast (show 2 * ((z - 1) / 2) + 1 = z by omega)
        linarith
      by_cases hp : (a2 + b2 + c2 + d2) % 2 = 0
      · left
        refine ⟨a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2 + (a2 - b2 - c2 - d2) / 2,
                a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2 + (a2 + b2 - c2 + d2) / 2,
                a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2 + (a2 + b2 + c2 - d2) / 2,
                a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2 + (a2 - b2 + c2 + d2) / 2, ?_⟩
        ext <;> simp <;> push_cast
        · have hh := hdiv (a2 - b2 - c2 - d2) (by omega); push_cast at hh; linarith
        · have hh := hdiv (a2 + b2 - c2 + d2) (by omega); push_cast at hh; linarith
        · have hh := hdiv (a2 + b2 + c2 - d2) (by omega); push_cast at hh; linarith
        · have hh := hdiv (a2 - b2 + c2 + d2) (by omega); push_cast at hh; linarith
      · right
        refine ⟨a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2 + (a2 - b2 - c2 - d2 - 1) / 2,
                a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2 + (a2 + b2 - c2 + d2 - 1) / 2,
                a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2 + (a2 + b2 + c2 - d2 - 1) / 2,
                a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2 + (a2 - b2 + c2 + d2 - 1) / 2, ?_⟩
        ext <;> simp <;> push_cast
        · have hh := hodd (a2 - b2 - c2 - d2) (by omega); push_cast at hh; linarith
        · have hh := hodd (a2 + b2 - c2 + d2) (by omega); push_cast at hh; linarith
        · have hh := hodd (a2 + b2 + c2 - d2) (by omega); push_cast at hh; linarith
        · have hh := hodd (a2 - b2 + c2 + d2) (by omega); push_cast at hh; linarith
    · have hdiv : ∀ z : ℤ, z % 2 = 0 → (z : ℝ) / 2 = ((z / 2 : ℤ) : ℝ) := fun z hz ↦ by
        have h : (2 : ℝ) * ((z / 2 : ℤ) : ℝ) = (z : ℝ) := by
          exact_mod_cast (show 2 * (z / 2) = z by omega)
        linarith
      have hodd : ∀ z : ℤ, z % 2 = 1 → (z : ℝ) / 2 = (((z - 1) / 2 : ℤ) : ℝ) + 1 / 2 := fun z hz ↦ by
        have h : (2 : ℝ) * (((z - 1) / 2 : ℤ) : ℝ) + 1 = (z : ℝ) := by
          exact_mod_cast (show 2 * ((z - 1) / 2) + 1 = z by omega)
        linarith
      let S0 := a1 - b1 - c1 - d1 + a2 - b2 - c2 - d2 - 1
      let S1 := a1 + b1 + c1 - d1 + a2 + b2 - c2 + d2 + 1
      let S2 := a1 - b1 + c1 + d1 + a2 + b2 + c2 - d2 + 1
      let S3 := a1 + b1 - c1 + d1 + a2 - b2 + c2 + d2 + 1
      by_cases hp : (a1 + b1 + c1 + d1 + a2 + b2 + c2 + d2) % 2 = 1
      · left
        refine ⟨a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2 + S0 / 2,
                a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2 + S1 / 2,
                a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2 + S2 / 2,
                a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2 + S3 / 2, ?_⟩
        ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
          dsimp only [S0, S1, S2, S3] <;> push_cast
        · have hh := hdiv S0 (by omega); dsimp only [S0] at hh; push_cast at hh; linarith
        · have hh := hdiv S1 (by omega); dsimp only [S1] at hh; push_cast at hh; linarith
        · have hh := hdiv S2 (by omega); dsimp only [S2] at hh; push_cast at hh; linarith
        · have hh := hdiv S3 (by omega); dsimp only [S3] at hh; push_cast at hh; linarith
      · right
        refine ⟨a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2 + (S0 - 1) / 2,
                a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2 + (S1 - 1) / 2,
                a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2 + (S2 - 1) / 2,
                a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2 + (S3 - 1) / 2, ?_⟩
        ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
          dsimp only [S0, S1, S2, S3] <;> push_cast
        · have hh := hodd S0 (by omega); dsimp only [S0] at hh; push_cast at hh; linarith
        · have hh := hodd S1 (by omega); dsimp only [S1] at hh; push_cast at hh; linarith
        · have hh := hodd S2 (by omega); dsimp only [S2] at hh; push_cast at hh; linarith
        · have hh := hodd S3 (by omega); dsimp only [S3] at hh; push_cast at hh; linarith
  · exact hurwitz_units_card
  · -- 4. Non-commutativity of i, j, and ω
    intro i j ω
    constructor
    · intro h
      have hk := congrArg QuaternionAlgebra.imK h
      simp [i, j] at hk
      norm_num at hk
    · intro h
      have hj := congrArg QuaternionAlgebra.imJ h
      simp [i, ω] at hj
      norm_num at hj
