import OMAReductions.R_wp_orchard_planting_problem_R1

namespace CsimaSawyer
section
open Classical
noncomputable def ordinaryLines (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  ((S.powersetCard 2).filter fun T =>
    ∀ r ∈ S, Collinear ℝ (insert r (T : Set (EuclideanSpace ℝ (Fin 2)))) → r ∈ T).card

abbrev Pt2 := EuclideanSpace ℝ (Fin 2)
abbrev Vec3 := Fin 3 → ℝ

noncomputable def lift (p : Pt2) : Vec3 := ![p 0, p 1, 1]

@[simp] lemma lift_0 (p : Pt2) : lift p 0 = p 0 := rfl
@[simp] lemma lift_1 (p : Pt2) : lift p 1 = p 1 := rfl
@[simp] lemma lift_2 (p : Pt2) : lift p 2 = 1 := rfl

lemma lift_ne_zero (p : Pt2) : lift p ≠ 0 := by
  intro h
  have h2 := congr_fun h 2
  simp at h2

lemma lift_injective : Function.Injective lift := by
  intro p q h
  ext i
  fin_cases i
  · exact congr_fun h 0
  · exact congr_fun h 1

def dot (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def cross (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma dot_comm (u v : Vec3) : dot u v = dot v u := by
  simp [dot]; ring

@[simp] lemma dot_zero_left (v : Vec3) : dot 0 v = 0 := by
  simp [dot]

@[simp] lemma dot_zero_right (u : Vec3) : dot u 0 = 0 := by
  simp [dot]

@[simp] lemma dot_neg_left (u v : Vec3) : dot (-u) v = -dot u v := by
  simp [dot]; ring

@[simp] lemma dot_neg_right (u v : Vec3) : dot u (-v) = -dot u v := by
  simp [dot]; ring

@[simp] lemma dot_smul_left (c : ℝ) (u v : Vec3) : dot (c • u) v = c * dot u v := by
  simp [dot]; ring

@[simp] lemma dot_smul_right (c : ℝ) (u v : Vec3) : dot u (c • v) = c * dot u v := by
  simp [dot]; ring

@[simp] lemma dot_add_left (u v w : Vec3) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]; ring

@[simp] lemma dot_add_right (u v w : Vec3) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring

@[simp] lemma dot_sub_left (u v w : Vec3) : dot (u - v) w = dot u w - dot v w := by
  simp [dot]; ring

@[simp] lemma dot_sub_right (u v w : Vec3) : dot u (v - w) = dot u v - dot u w := by
  simp [dot]; ring

@[simp] lemma cross_self (u : Vec3) : cross u u = 0 := by
  ext i; fin_cases i <;> simp [cross] <;> ring

@[simp] lemma cross_zero_left (v : Vec3) : cross 0 v = 0 := by
  ext i; fin_cases i <;> simp [cross]

@[simp] lemma cross_zero_right (u : Vec3) : cross u 0 = 0 := by
  ext i; fin_cases i <;> simp [cross]

lemma cross_anticomm (u v : Vec3) : cross u v = -cross v u := by
  ext i; fin_cases i <;> simp [cross] <;> ring

@[simp] lemma cross_neg_left (u v : Vec3) : cross (-u) v = -cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

@[simp] lemma cross_neg_right (u v : Vec3) : cross u (-v) = -cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

@[simp] lemma cross_smul_left (c : ℝ) (u v : Vec3) : cross (c • u) v = c • cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

@[simp] lemma cross_smul_right (c : ℝ) (u v : Vec3) : cross u (c • v) = c • cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

@[simp] lemma dot_cross_left (u v : Vec3) : dot u (cross u v) = 0 := by
  simp [dot, cross]; ring

@[simp] lemma dot_cross_right (u v : Vec3) : dot v (cross u v) = 0 := by
  simp [dot, cross]; ring

@[simp] lemma dot_cross_self_left (u v : Vec3) : dot (cross u v) u = 0 := by
  simp [dot, cross]; ring

@[simp] lemma dot_cross_self_right (u v : Vec3) : dot (cross u v) v = 0 := by
  simp [dot, cross]; ring

lemma dot_cross_swap (u v w : Vec3) : dot (cross u v) w = dot u (cross v w) := by
  simp [dot, cross]; ring

lemma cross_bac_cab (u a b : Vec3) :
    cross u (cross a b) = dot u b • a - dot u a • b := by
  ext i; fin_cases i <;> simp [dot, cross] <;> ring

lemma cramer3 (α₁ α₂ α₃ w : Vec3) :
    dot (cross α₁ α₂) α₃ • w =
      dot α₁ w • cross α₂ α₃ + dot α₂ w • cross α₃ α₁ + dot α₃ w • cross α₁ α₂ := by
  ext i; fin_cases i <;> simp [dot, cross] <;> ring

lemma cramer3_dot (α₁ α₂ α₃ v w : Vec3) :
    dot (cross α₁ α₂) α₃ * dot v w =
      dot α₁ w * dot v (cross α₂ α₃) + dot α₂ w * dot v (cross α₃ α₁) +
        dot α₃ w * dot v (cross α₁ α₂) := by
  have h := congr_arg (dot v) (cramer3 α₁ α₂ α₃ w)
  simpa [dot_comm v] using h

lemma dot_self_nonneg (u : Vec3) : 0 ≤ dot u u := by
  dsimp [dot]; nlinarith

lemma dot_self_eq_zero {u : Vec3} : dot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    dsimp [dot] at h
    have h0 : u 0 = 0 := by nlinarith
    have h1 : u 1 = 0 := by nlinarith
    have h2 : u 2 = 0 := by nlinarith
    ext i; fin_cases i <;> assumption
  · rintro rfl; simp

lemma smul_vec3_ne_zero {c : ℝ} {u : Vec3} (hc : c ≠ 0) (hu : u ≠ 0) : c • u ≠ 0 := by
  intro h
  apply hu
  ext i
  have hi := congr_fun h i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hc

lemma cross_eq_zero_iff {u v : Vec3} (hu : u ≠ 0) :
    cross u v = 0 ↔ ∃ c : ℝ, v = c • u := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply] at h0 h1 h2
    by_cases hu0 : u 0 ≠ 0
    · refine ⟨v 0 / u 0, ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Pi.smul_apply, smul_eq_mul]
      · exact (div_mul_cancel₀ _ hu0).symm
      · rw [div_mul_eq_mul_div, eq_div_iff hu0]; linarith
      · rw [div_mul_eq_mul_div, eq_div_iff hu0]; linarith
    · by_cases hu1 : u 1 ≠ 0
      · refine ⟨v 1 / u 1, ?_⟩
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Pi.smul_apply, smul_eq_mul]
        · rw [div_mul_eq_mul_div, eq_div_iff hu1]; linarith
        · exact (div_mul_cancel₀ _ hu1).symm
        · rw [div_mul_eq_mul_div, eq_div_iff hu1]; linarith
      · have hu0' : u 0 = 0 := Classical.not_not.mp hu0
        have hu1' : u 1 = 0 := Classical.not_not.mp hu1
        have hu2 : u 2 ≠ 0 := by
          intro hu2
          apply hu
          ext i; fin_cases i <;> assumption
        refine ⟨v 2 / u 2, ?_⟩
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Pi.smul_apply, smul_eq_mul]
        · rw [div_mul_eq_mul_div, eq_div_iff hu2]; linarith
        · rw [div_mul_eq_mul_div, eq_div_iff hu2]; linarith
        · exact (div_mul_cancel₀ _ hu2).symm
  · rintro ⟨c, rfl⟩
    simp

lemma cross_lift_ne_zero {p q : Pt2} (hpq : p ≠ q) : cross (lift p) (lift q) ≠ 0 := by
  intro h
  rcases (cross_eq_zero_iff (lift_ne_zero p)).mp h with ⟨c, hc⟩
  have hc2 := congr_fun hc 2
  simp at hc2
  subst hc2
  simp at hc
  exact hpq (lift_injective hc.symm)

lemma dot_cross_eq_zero_iff_span {u v w : Vec3} (huv : cross u v ≠ 0) :
    dot w (cross u v) = 0 ↔ ∃ a b : ℝ, w = a • u + b • v := by
  constructor
  · intro hw
    set n := cross u v
    have hn : dot n n ≠ 0 := fun h0 => huv (dot_self_eq_zero.mp h0)
    have hcr := cramer3 u v n w
    rw [dot_comm w n] at hw
    have hnn : dot (cross u v) n = dot n n := rfl
    rw [hnn, hw, zero_smul, add_zero] at hcr
    have hv : cross v n = dot v v • u - dot u v • v := by
      ext i; fin_cases i <;> simp [n, dot, cross] <;> ring
    have hu : cross n u = dot u u • v - dot u v • u := by
      ext i; fin_cases i <;> simp [n, dot, cross] <;> ring
    rw [hv, hu] at hcr
    refine ⟨(dot u w * dot v v - dot v w * dot u v) / dot n n,
            (dot v w * dot u u - dot u w * dot u v) / dot n n, ?_⟩
    ext i
    have hi := congr_fun hcr i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    field_simp [hn]
    linarith
  · rintro ⟨a, b, rfl⟩
    simp

noncomputable def canon (u : Vec3) : Vec3 :=
  if u 2 ≠ 0 then (u 2)⁻¹ • u
  else if u 1 ≠ 0 then (u 1)⁻¹ • u
  else if u 0 ≠ 0 then (u 0)⁻¹ • u
  else 0

@[simp] lemma canon_zero : canon 0 = 0 := by
  simp [canon]

lemma canon_exists_smul {u : Vec3} (hu : u ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ canon u = c • u := by
  unfold canon
  split_ifs with h2 h1 h0
  · exact ⟨(u 2)⁻¹, inv_ne_zero h2, rfl⟩
  · exact ⟨(u 1)⁻¹, inv_ne_zero h1, rfl⟩
  · exact ⟨(u 0)⁻¹, inv_ne_zero h0, rfl⟩
  · exfalso; apply hu; ext i; fin_cases i <;> simp_all

lemma canon_ne_zero {u : Vec3} (hu : u ≠ 0) : canon u ≠ 0 := by
  rcases canon_exists_smul hu with ⟨c, hc, hcu⟩
  rw [hcu]
  exact smul_vec3_ne_zero hc hu

lemma canon_smul {c : ℝ} (hc : c ≠ 0) (u : Vec3) : canon (c • u) = canon u := by
  by_cases hu : u = 0
  · subst hu; simp
  · unfold canon
    have h2 : (c • u) 2 ≠ 0 ↔ u 2 ≠ 0 := by simp [hc]
    have h1 : (c • u) 1 ≠ 0 ↔ u 1 ≠ 0 := by simp [hc]
    have h0 : (c • u) 0 ≠ 0 ↔ u 0 ≠ 0 := by simp [hc]
    by_cases u2 : u 2 ≠ 0
    · rw [if_pos (h2.mpr u2), if_pos u2]
      ext i; simp; field_simp [hc, u2]
    · rw [if_neg (mt h2.mp u2), if_neg u2]
      by_cases u1 : u 1 ≠ 0
      · rw [if_pos (h1.mpr u1), if_pos u1]
        ext i; simp; field_simp [hc, u1]
      · rw [if_neg (mt h1.mp u1), if_neg u1]
        by_cases u0 : u 0 ≠ 0
        · rw [if_pos (h0.mpr u0), if_pos u0]
          ext i; simp; field_simp [hc, u0]
        · exfalso; apply hu; ext i; fin_cases i <;> simp_all

@[simp] lemma canon_neg (u : Vec3) : canon (-u) = canon u := by
  have h : (-u : Vec3) = (-1 : ℝ) • u := by ext i; simp
  rw [h, canon_smul (by norm_num)]

@[simp] lemma canon_idem (u : Vec3) : canon (canon u) = canon u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rcases canon_exists_smul hu with ⟨c, hc, hcu⟩
    rw [hcu, canon_smul hc, ← hcu]

lemma canon_eq_iff {u v : Vec3} (hu : u ≠ 0) (hv : v ≠ 0) :
    canon u = canon v ↔ ∃ c : ℝ, c ≠ 0 ∧ u = c • v := by
  constructor
  · intro h
    rcases canon_exists_smul hu with ⟨cu, hcu, h1⟩
    rcases canon_exists_smul hv with ⟨cv, hcv, h2⟩
    refine ⟨cu⁻¹ * cv, mul_ne_zero (inv_ne_zero hcu) hcv, ?_⟩
    have h3 : cu • u = cv • v := by rw [← h1, ← h2, h]
    calc u = cu⁻¹ • (cu • u) := by rw [inv_smul_smul₀ hcu]
      _ = cu⁻¹ • (cv • v) := by rw [h3]
      _ = (cu⁻¹ * cv) • v := by rw [smul_smul]
  · rintro ⟨c, hc, rfl⟩
    exact canon_smul hc v

lemma dot_canon_eq_zero_iff {v u : Vec3} (hu : u ≠ 0) :
    dot v (canon u) = 0 ↔ dot v u = 0 := by
  rcases canon_exists_smul hu with ⟨c, hc, hcu⟩
  rw [hcu, dot_smul_right, mul_eq_zero]
  simp [hc]

/-! ### Collinearity and Projective Duality -/

lemma collinear_triple_iff_dot_cross {p q r : Pt2} (hpq : p ≠ q) :
    Collinear ℝ ({r, p, q} : Set Pt2) ↔ dot (lift r) (cross (lift p) (lift q)) = 0 := by
  constructor
  · intro hcol
    rcases (collinear_iff_of_mem (show p ∈ ({r, p, q} : Set Pt2) by simp)).mp hcol with ⟨v, hv⟩
    rcases hv r (by simp) with ⟨tr, htr⟩
    rcases hv q (by simp) with ⟨tq, htq⟩
    have htq_ne : tq ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_vadd] at htq
      exact hpq htq.symm
    rw [dot_cross_eq_zero_iff_span (cross_lift_ne_zero hpq)]
    refine ⟨1 - tr / tq, tr / tq, ?_⟩
    ext i
    fin_cases i
    · have hr0 := congr_arg (fun x : Pt2 => x 0) htr
      have hq0 := congr_arg (fun x : Pt2 => x 0) htq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hr0 hq0
      simp only [Fin.zero_eta, Fin.isValue, lift_0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [htq_ne]
      linear_combination tq * hr0 - tr * hq0
    · have hr1 := congr_arg (fun x : Pt2 => x 1) htr
      have hq1 := congr_arg (fun x : Pt2 => x 1) htq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hr1 hq1
      simp only [Fin.mk_one, Fin.isValue, lift_1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [htq_ne]
      linear_combination tq * hr1 - tr * hq1
    · simp only [Fin.reduceFinMk, Fin.isValue, lift_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · intro h0
    rcases (dot_cross_eq_zero_iff_span (cross_lift_ne_zero hpq)).mp h0 with ⟨a, b, hab⟩
    have hab2 := congr_fun hab 2
    simp only [Fin.isValue, lift_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hab2
    have ha : a = 1 - b := by linarith
    rw [collinear_iff_of_mem (show p ∈ ({r, p, q} : Set Pt2) by simp)]
    refine ⟨q - p, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨b, ?_⟩
      ext k
      fin_cases k
      · have hk := congr_fun hab 0
        simp only [Fin.isValue, lift_0, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, ha] at hk
        simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        linarith
      · have hk := congr_fun hab 1
        simp only [Fin.isValue, lift_1, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, ha] at hk
        simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        linarith
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

lemma card_ge_three_of_not_collinear {S : Finset Pt2}
    (hnc : ¬ Collinear ℝ (S : Set Pt2)) : 3 ≤ S.card := by
  by_contra hlt
  have hle : S.card ≤ 2 := by omega
  apply hnc
  interval_cases h : S.card
  · rw [Finset.card_eq_zero.mp h]; simp [collinear_empty]
  · rcases Finset.card_eq_one.mp h with ⟨a, rfl⟩; simp [collinear_singleton]
  · rcases Finset.card_eq_two.mp h with ⟨a, b, _, rfl⟩; simp [collinear_pair]

lemma exists_dot_ne_zero_of_not_collinear {S : Finset Pt2}
    (hnc : ¬ Collinear ℝ (S : Set Pt2)) {u : Vec3} (hu : u ≠ 0) :
    ∃ p ∈ S, dot (lift p) u ≠ 0 := by
  by_contra hall
  push Not at hall
  have hcard := card_ge_three_of_not_collinear hnc
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hp₀u := hall p₀ hp₀
  dsimp [dot, lift] at hp₀u
  have hu01 : u 0 ^ 2 + u 1 ^ 2 > 0 := by
    by_contra hle
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hu0 : u 0 = 0 := by nlinarith
    have hu1 : u 1 = 0 := by nlinarith
    rw [hu0, hu1] at hp₀u
    have hu2 : u 2 = 0 := by linarith
    apply hu; ext i; fin_cases i <;> assumption
  apply hnc
  rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp₀)]
  refine ⟨WithLp.toLp 2 ![-u 1, u 0], ?_⟩
  intro p hp
  have hpu := hall p (Finset.mem_coe.mp hp)
  dsimp [dot, lift] at hpu
  have hdiff : (p 0 - p₀ 0) * u 0 + (p 1 - p₀ 1) * u 1 = 0 := by linarith
  set D := u 0 ^ 2 + u 1 ^ 2
  have hD : D ≠ 0 := ne_of_gt hu01
  set t := ((p 0 - p₀ 0) * (-u 1) + (p 1 - p₀ 1) * u 0) / D
  have hp0_eq : p 0 = t * (-u 1) + p₀ 0 := by
    dsimp [t]; field_simp [hD]; dsimp [D]; linear_combination u 0 * hdiff
  have hp1_eq : p 1 = t * u 0 + p₀ 1 := by
    dsimp [t]; field_simp [hD]; dsimp [D]; linear_combination u 1 * hdiff
  refine ⟨t, ?_⟩
  ext k
  fin_cases k
  · simpa [vadd_eq_add] using hp0_eq
  · simpa [vadd_eq_add] using hp1_eq

/-! ### Dual Vertices, Ordinary Vertices, and Bijection with `ordinaryLines` -/

noncomputable def lineVert (p q : Pt2) : Vec3 :=
  canon (cross (lift p) (lift q))

lemma lineVert_symm (p q : Pt2) : lineVert p q = lineVert q p := by
  simp [lineVert, cross_anticomm (lift p) (lift q)]

lemma lineVert_ne_zero {p q : Pt2} (hpq : p ≠ q) : lineVert p q ≠ 0 :=
  canon_ne_zero (cross_lift_ne_zero hpq)

@[simp] lemma canon_lineVert (p q : Pt2) : canon (lineVert p q) = lineVert p q :=
  canon_idem _

lemma dot_lineVert_eq_zero_iff {p q r : Pt2} (hpq : p ≠ q) :
    dot (lift r) (lineVert p q) = 0 ↔ Collinear ℝ ({r, p, q} : Set Pt2) := by
  rw [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hpq),
      collinear_triple_iff_dot_cross hpq]

lemma canon_eq_lineVert_of_ortho {p q : Pt2} {u : Vec3}
    (hpq : p ≠ q) (hu : u ≠ 0)
    (hp : dot (lift p) u = 0) (hq : dot (lift q) u = 0) :
    canon u = lineVert p q := by
  have hbac := cross_bac_cab u (lift p) (lift q)
  rw [dot_comm u (lift q), hq, dot_comm u (lift p), hp, zero_smul, zero_smul, sub_zero] at hbac
  rcases (cross_eq_zero_iff hu).mp hbac with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc
    exact cross_lift_ne_zero hpq hc
  unfold lineVert
  rw [hc, canon_smul hc_ne]

noncomputable def vertices (S : Finset Pt2) : Finset Vec3 :=
  S.offDiag.image (fun pq => lineVert pq.1 pq.2)

lemma ne_zero_of_mem_vertices {S : Finset Pt2} {u : Vec3} (hu : u ∈ vertices S) :
    u ≠ 0 := by
  rcases Finset.mem_image.mp hu with ⟨⟨p, q⟩, hpq, rfl⟩
  exact lineVert_ne_zero (Finset.mem_offDiag.mp hpq).2.2

lemma canon_of_mem_vertices {S : Finset Pt2} {u : Vec3} (hu : u ∈ vertices S) :
    canon u = u := by
  rcases Finset.mem_image.mp hu with ⟨⟨p, q⟩, _, rfl⟩
  exact canon_idem _

lemma lineVert_mem_vertices {S : Finset Pt2} {p q : Pt2}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    lineVert p q ∈ vertices S :=
  Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩

noncomputable def incLines (S : Finset Pt2) (u : Vec3) : Finset Pt2 :=
  S.filter (fun r => dot (lift r) u = 0)

lemma two_le_card_incLines {S : Finset Pt2} {u : Vec3} (hu : u ∈ vertices S) :
    2 ≤ (incLines S u).card := by
  rcases Finset.mem_image.mp hu with ⟨⟨p, q⟩, hpq, rfl⟩
  rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
  have hp_mem : p ∈ incLines S (lineVert p q) := by
    simp [incLines, hp, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hne)]
  have hq_mem : q ∈ incLines S (lineVert p q) := by
    simp [incLines, hq, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hne)]
  exact Finset.one_lt_card.mpr ⟨p, hp_mem, q, hq_mem, hne⟩

def isOrdinary (S : Finset Pt2) (u : Vec3) : Prop :=
  u ∈ vertices S ∧ (incLines S u).card = 2

noncomputable def ordVertices (S : Finset Pt2) : Finset Vec3 :=
  (vertices S).filter (isOrdinary S)

lemma mem_ordVertices_iff {S : Finset Pt2} {u : Vec3} :
    u ∈ ordVertices S ↔ isOrdinary S u := by
  simp only [ordVertices, Finset.mem_filter, isOrdinary, and_iff_right_iff_imp]
  exact And.left

theorem card_ordVertices_eq_ordinaryLines (S : Finset Pt2) :
    (ordVertices S).card = ordinaryLines S := by
  unfold ordinaryLines
  refine Finset.card_bij (fun u _ => ((incLines S u : Finset Pt2) : Set Pt2)) ?_ ?_ ?_
  · intro u hu
    rcases (mem_ordVertices_iff.mp hu) with ⟨huv, hcard⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [Bind.bind, Pure.pure, Finset.mem_sup, Finset.mem_singleton]
      exact ⟨incLines S u, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ S, hcard⟩, rfl⟩
    · rcases Finset.card_eq_two.mp hcard with ⟨p, q, hpq, hpq_eq⟩
      have hp_in : p ∈ incLines S u := hpq_eq ▸ Finset.mem_insert_self p {q}
      have hq_in : q ∈ incLines S u :=
        hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      have hp : dot (lift p) u = 0 := (Finset.mem_filter.mp hp_in).2
      have hq : dot (lift q) u = 0 := (Finset.mem_filter.mp hq_in).2
      have hu_eq : u = lineVert p q := by
        rw [← canon_of_mem_vertices huv]
        exact canon_eq_lineVert_of_ortho hpq (ne_zero_of_mem_vertices huv) hp hq
      intro r hr hcol
      have hcoe : ((incLines S u : Finset Pt2) : Set Pt2) = {p, q} := by simp [hpq_eq]
      rw [hcoe] at hcol
      have hr0 : dot (lift r) u = 0 := by
        rw [hu_eq, dot_lineVert_eq_zero_iff hpq]
        exact hcol
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hr, hr0⟩)
  · intro u₁ hu₁ u₂ hu₂ heq
    have heq' : incLines S u₁ = incLines S u₂ := Finset.coe_injective heq
    rcases (mem_ordVertices_iff.mp hu₁) with ⟨huv₁, hcard₁⟩
    rcases (mem_ordVertices_iff.mp hu₂) with ⟨huv₂, _⟩
    rcases Finset.card_eq_two.mp hcard₁ with ⟨p, q, hpq, hpq_eq⟩
    have hp_in₁ : p ∈ incLines S u₁ := hpq_eq ▸ Finset.mem_insert_self p {q}
    have hq_in₁ : q ∈ incLines S u₁ :=
      hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hp₁ : dot (lift p) u₁ = 0 := (Finset.mem_filter.mp hp_in₁).2
    have hq₁ : dot (lift q) u₁ = 0 := (Finset.mem_filter.mp hq_in₁).2
    have hpq_eq₂ : incLines S u₂ = {p, q} := heq'.symm.trans hpq_eq
    have hp_in₂ : p ∈ incLines S u₂ := hpq_eq₂ ▸ Finset.mem_insert_self p {q}
    have hq_in₂ : q ∈ incLines S u₂ :=
      hpq_eq₂ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hp₂ : dot (lift p) u₂ = 0 := (Finset.mem_filter.mp hp_in₂).2
    have hq₂ : dot (lift q) u₂ = 0 := (Finset.mem_filter.mp hq_in₂).2
    calc u₁ = canon u₁ := (canon_of_mem_vertices huv₁).symm
      _ = lineVert p q := canon_eq_lineVert_of_ortho hpq (ne_zero_of_mem_vertices huv₁) hp₁ hq₁
      _ = canon u₂ := (canon_eq_lineVert_of_ortho hpq (ne_zero_of_mem_vertices huv₂) hp₂ hq₂).symm
      _ = u₂ := canon_of_mem_vertices huv₂
  · intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpow, hTord⟩
    simp only [Bind.bind, Pure.pure, Finset.mem_sup, Finset.mem_singleton] at hTpow
    rcases hTpow with ⟨A, hA, rfl⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hAS, hAcard⟩
    rcases Finset.card_eq_two.mp hAcard with ⟨p, q, hpq, rfl⟩
    have hp : p ∈ S := hAS (by simp)
    have hq : q ∈ S := hAS (by simp)
    set u := lineVert p q
    have huv : u ∈ vertices S := lineVert_mem_vertices hp hq hpq
    have hinc : incLines S u = {p, q} := by
      ext r
      simp only [incLines, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hr0⟩
        have hcol : Collinear ℝ ({r, p, q} : Set Pt2) :=
          (dot_lineVert_eq_zero_iff hpq).mp hr0
        have hcol' : Collinear ℝ (insert r (({p, q} : Finset Pt2) : Set Pt2)) := by
          simpa using hcol
        simpa using hTord r hr hcol'
      · rintro (rfl | rfl)
        · exact ⟨hp, by simp [u, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hpq)]⟩
        · exact ⟨hq, by simp [u, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hpq)]⟩
    refine ⟨u, mem_ordVertices_iff.mpr ⟨huv, by rw [hinc, Finset.card_pair hpq]⟩,
      congr_arg SetLike.coe hinc⟩

/-! ### Near-Pencil Case -/

def IsNearPencil (S : Finset Pt2) : Prop :=
  ∃ q₀ ∈ S, Collinear ℝ ((S.erase q₀ : Finset Pt2) : Set Pt2)

theorem ordinaryLines_ge_sub_one_of_nearPencil {S : Finset Pt2}
    (hnc : ¬ Collinear ℝ (S : Set Pt2)) (hnp : IsNearPencil S) :
    S.card - 1 ≤ ordinaryLines S := by
  rw [← card_ordVertices_eq_ordinaryLines]
  rcases hnp with ⟨q₀, hq₀, hcol_erase⟩
  have hsub : (S.erase q₀).image (fun q => lineVert q₀ q) ⊆ ordVertices S := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨q, hq_er, rfl⟩
    rcases Finset.mem_erase.mp hq_er with ⟨hqq₀, hqS⟩
    have hne : q₀ ≠ q := hqq₀.symm
    rw [mem_ordVertices_iff]
    refine ⟨lineVert_mem_vertices hq₀ hqS hne, ?_⟩
    have hinc : incLines S (lineVert q₀ q) = {q₀, q} := by
      ext r
      simp only [incLines, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hrS, hr0⟩
        by_contra hr_not
        push Not at hr_not
        rcases hr_not with ⟨hrq₀, hrq⟩
        have hr_er : r ∈ S.erase q₀ := Finset.mem_erase.mpr ⟨hrq₀, hrS⟩
        set n := cross (lift q) (lift r)
        have hn : n ≠ 0 := cross_lift_ne_zero (Ne.symm hrq)
        rcases exists_dot_ne_zero_of_not_collinear hnc hn with ⟨x, hxS, hxn⟩
        apply hxn
        by_cases hxq₀ : x = q₀
        · subst x
          rw [← collinear_triple_iff_dot_cross (Ne.symm hrq)]
          have hcol := (dot_lineVert_eq_zero_iff hne).mp hr0
          have hset : ({q₀, q, r} : Set Pt2) = {r, q₀, q} := by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rwa [hset]
        · have hx_er : x ∈ S.erase q₀ := Finset.mem_erase.mpr ⟨hxq₀, hxS⟩
          rw [← collinear_triple_iff_dot_cross (Ne.symm hrq)]
          apply hcol_erase.subset
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_coe.mpr hx_er
          · exact Finset.mem_coe.mpr hq_er
          · exact Finset.mem_coe.mpr hr_er
      · rintro (rfl | rfl)
        · exact ⟨hq₀, by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hne)]⟩
        · exact ⟨hqS, by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hne)]⟩
    rw [hinc, Finset.card_pair hne]
  have hinj : Set.InjOn (fun q => lineVert q₀ q) (S.erase q₀ : Set Pt2) := by
    intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    have hq₁_er : q₁ ∈ S.erase q₀ := Finset.mem_coe.mp hq₁
    have hq₂_er : q₂ ∈ S.erase q₀ := Finset.mem_coe.mp hq₂
    rcases Finset.mem_erase.mp hq₁_er with ⟨hne₁, hq₁S⟩
    rcases Finset.mem_erase.mp hq₂_er with ⟨hne₂, hq₂S⟩
    by_contra hq12
    have hcol12 : Collinear ℝ ({q₂, q₀, q₁} : Set Pt2) := by
      rw [← dot_lineVert_eq_zero_iff hne₁.symm, heq]
      simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hne₂.symm)]
    set n := cross (lift q₁) (lift q₂)
    have hn : n ≠ 0 := cross_lift_ne_zero hq12
    rcases exists_dot_ne_zero_of_not_collinear hnc hn with ⟨x, hxS, hxn⟩
    apply hxn
    by_cases hxq₀ : x = q₀
    · subst x
      rw [← collinear_triple_iff_dot_cross hq12]
      have hset : ({q₀, q₁, q₂} : Set Pt2) = {q₂, q₀, q₁} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset]
    · have hx_er : x ∈ S.erase q₀ := Finset.mem_erase.mpr ⟨hxq₀, hxS⟩
      rw [← collinear_triple_iff_dot_cross hq12]
      apply hcol_erase.subset
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_coe.mpr hx_er
      · exact Finset.mem_coe.mpr hq₁_er
      · exact Finset.mem_coe.mpr hq₂_er
  calc S.card - 1 = (S.erase q₀).card := (Finset.card_erase_of_mem hq₀).symm
    _ = ((S.erase q₀).image (fun q => lineVert q₀ q)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (ordVertices S).card := Finset.card_le_card hsub

theorem csima_sawyer_of_nearPencil {S : Finset Pt2}
    (hnc : ¬ Collinear ℝ (S : Set Pt2)) (hnp : IsNearPencil S) :
    6 * S.card ≤ 13 * ordinaryLines S := by
  have h3 := card_ge_three_of_not_collinear hnc
  have hord := ordinaryLines_ge_sub_one_of_nearPencil hnc hnp
  omega

/-! ### Oriented Projective Triangles in ℝ³ -/

lemma eq_of_smul_lift_pm {p q : Pt2} {α : Vec3} (hα : α = lift q ∨ α = -lift q)
    {c d : ℝ} (hc : c ≠ 0) (heq : c • lift p = d • α) : p = q := by
  rcases hα with rfl | rfl
  · have h2 := congr_fun heq 2
    simp only [Fin.isValue, Pi.smul_apply, lift_2, smul_eq_mul, mul_one] at h2
    subst h2
    apply lift_injective
    ext i
    have hi := congr_fun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hc hi
  · have h2 := congr_fun heq 2
    simp only [Fin.isValue, Pi.smul_apply, Pi.neg_apply, lift_2, smul_eq_mul,
      mul_one, mul_neg] at h2
    have hd : d = -c := by linarith
    subst hd
    apply lift_injective
    ext i
    have hi := congr_fun heq i
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_mul, mul_neg, neg_neg] at hi
    exact mul_left_cancel₀ hc hi

lemma cramer3_covec (α₁ α₂ α₃ v : Vec3) :
    dot (cross α₁ α₂) α₃ • v =
      dot v (cross α₂ α₃) • α₁ + dot v (cross α₃ α₁) • α₂ + dot v (cross α₁ α₂) • α₃ := by
  ext i; fin_cases i <;> simp [dot, cross] <;> ring

structure Tri (S : Finset Pt2) (p_l : Pt2) where
  p₁ : Pt2
  p₂ : Pt2
  hp₁ : p₁ ∈ S
  hp₂ : p₂ ∈ S
  hp_l : p_l ∈ S
  α₁ : Vec3
  α₂ : Vec3
  α_l : Vec3
  hα₁ : α₁ = lift p₁ ∨ α₁ = -lift p₁
  hα₂ : α₂ = lift p₂ ∨ α₂ = -lift p₂
  hα_l : α_l = lift p_l ∨ α_l = -lift p_l
  hdet : 0 < dot (cross α₁ α₂) α_l

namespace Tri

variable {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l)

def D : ℝ := dot (cross T.α₁ T.α₂) T.α_l
def e_P : Vec3 := cross T.α₁ T.α₂
def e_A : Vec3 := cross T.α_l T.α₁
def e_B : Vec3 := cross T.α₂ T.α_l

lemma D_pos : 0 < T.D := T.hdet
lemma D_ne_zero : T.D ≠ 0 := ne_of_gt T.hdet

@[simp] lemma dot_α₁_e_B : dot T.α₁ T.e_B = T.D := by
  simp [e_B, D, dot_cross_swap]

@[simp] lemma dot_α₂_e_B : dot T.α₂ T.e_B = 0 := by simp [e_B]
@[simp] lemma dot_α_l_e_B : dot T.α_l T.e_B = 0 := by simp [e_B]
@[simp] lemma dot_α₁_e_A : dot T.α₁ T.e_A = 0 := by simp [e_A]

@[simp] lemma dot_α₂_e_A : dot T.α₂ T.e_A = T.D := by
  dsimp [e_A, D]; simp [dot, cross]; ring

@[simp] lemma dot_α_l_e_A : dot T.α_l T.e_A = 0 := by simp [e_A]
@[simp] lemma dot_α₁_e_P : dot T.α₁ T.e_P = 0 := by simp [e_P]
@[simp] lemma dot_α₂_e_P : dot T.α₂ T.e_P = 0 := by simp [e_P]

@[simp] lemma dot_α_l_e_P : dot T.α_l T.e_P = T.D := by
  dsimp [e_P, D]; exact dot_comm _ _

lemma cross_e_B_e_A : cross T.e_B T.e_A = T.D • T.α_l := by
  ext i; fin_cases i <;> simp [e_B, e_A, D, dot, cross] <;> ring

lemma dot_lift_p₁_eq_zero_iff {w : Vec3} : dot (lift T.p₁) w = 0 ↔ dot T.α₁ w = 0 := by
  rcases T.hα₁ with h | h <;> simp [h]

lemma dot_lift_p₂_eq_zero_iff {w : Vec3} : dot (lift T.p₂) w = 0 ↔ dot T.α₂ w = 0 := by
  rcases T.hα₂ with h | h <;> simp [h]

lemma dot_lift_p_l_eq_zero_iff {w : Vec3} : dot (lift p_l) w = 0 ↔ dot T.α_l w = 0 := by
  rcases T.hα_l with h | h <;> simp [h]

lemma p₁_ne_p₂ : T.p₁ ≠ T.p₂ := by
  intro heq
  have h0 : cross T.α₁ T.α₂ = 0 := by
    rcases T.hα₁ with h1 | h1 <;> rcases T.hα₂ with h2 | h2 <;> simp [h1, h2, heq]
  have hd : T.D = 0 := by simp [D, h0]
  linarith [T.D_pos]

lemma p₁_ne_p_l : T.p₁ ≠ p_l := by
  intro heq
  have hd : T.D = 0 := by
    dsimp [D]
    rcases T.hα₁ with h1 | h1 <;> rcases T.hα_l with hl | hl <;>
      simp [h1, hl, heq, dot_comm (cross _ _)]
  linarith [T.D_pos]

lemma p₂_ne_p_l : T.p₂ ≠ p_l := by
  intro heq
  have hd : T.D = 0 := by
    dsimp [D]
    rcases T.hα₂ with h2 | h2 <;> rcases T.hα_l with hl | hl <;>
      simp [h2, hl, heq, dot_comm (cross _ _)]
  linarith [T.D_pos]

lemma e_P_ne_zero : T.e_P ≠ 0 := by
  intro h; have : dot T.α_l T.e_P = 0 := by simp [h]
  rw [T.dot_α_l_e_P] at this; exact T.D_ne_zero this

lemma e_A_ne_zero : T.e_A ≠ 0 := by
  intro h; have : dot T.α₂ T.e_A = 0 := by simp [h]
  rw [T.dot_α₂_e_A] at this; exact T.D_ne_zero this

lemma e_B_ne_zero : T.e_B ≠ 0 := by
  intro h; have : dot T.α₁ T.e_B = 0 := by simp [h]
  rw [T.dot_α₁_e_B] at this; exact T.D_ne_zero this

lemma canon_e_P_eq : canon T.e_P = lineVert T.p₁ T.p₂ := by
  apply canon_eq_lineVert_of_ortho T.p₁_ne_p₂ T.e_P_ne_zero
  · rw [T.dot_lift_p₁_eq_zero_iff]; simp
  · rw [T.dot_lift_p₂_eq_zero_iff]; simp

lemma canon_e_A_eq : canon T.e_A = lineVert p_l T.p₁ := by
  apply canon_eq_lineVert_of_ortho T.p₁_ne_p_l.symm T.e_A_ne_zero
  · rw [T.dot_lift_p_l_eq_zero_iff]; simp
  · rw [T.dot_lift_p₁_eq_zero_iff]; simp

lemma canon_e_B_eq : canon T.e_B = lineVert T.p₂ p_l := by
  apply canon_eq_lineVert_of_ortho T.p₂_ne_p_l T.e_B_ne_zero
  · rw [T.dot_lift_p₂_eq_zero_iff]; simp
  · rw [T.dot_lift_p_l_eq_zero_iff]; simp

lemma canon_e_P_mem : canon T.e_P ∈ vertices S := by
  rw [T.canon_e_P_eq]; exact lineVert_mem_vertices T.hp₁ T.hp₂ T.p₁_ne_p₂

lemma canon_e_A_mem : canon T.e_A ∈ vertices S := by
  rw [T.canon_e_A_eq]; exact lineVert_mem_vertices T.hp_l T.hp₁ T.p₁_ne_p_l.symm

lemma canon_e_B_mem : canon T.e_B ∈ vertices S := by
  rw [T.canon_e_B_eq]; exact lineVert_mem_vertices T.hp₂ T.hp_l T.p₂_ne_p_l

lemma decomp (w : Vec3) :
    T.D • w = dot T.α₁ w • T.e_B + dot T.α₂ w • T.e_A + dot T.α_l w • T.e_P :=
  cramer3 T.α₁ T.α₂ T.α_l w

lemma decomp_dot (v w : Vec3) :
    T.D * dot v w =
      dot T.α₁ w * dot v T.e_B + dot T.α₂ w * dot v T.e_A + dot T.α_l w * dot v T.e_P :=
  cramer3_dot T.α₁ T.α₂ T.α_l v w

lemma decomp_covec (v : Vec3) :
    T.D • v = dot v T.e_B • T.α₁ + dot v T.e_A • T.α₂ + dot v T.e_P • T.α_l :=
  cramer3_covec T.α₁ T.α₂ T.α_l v

end Tri

def inCone {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) (w : Vec3) : Prop :=
  0 ≤ dot T.α₁ w ∧ 0 ≤ dot T.α₂ w ∧ 0 ≤ dot T.α_l w

def inTri {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) (u : Vec3) : Prop :=
  inCone T u ∨ inCone T (-u)

lemma inCone_smul_pos {S : Finset Pt2} {p_l : Pt2} {T : Tri S p_l} {c : ℝ} {w : Vec3}
    (hc : 0 < c) (hw : inCone T w) : inCone T (c • w) :=
  ⟨by simp; exact mul_nonneg (le_of_lt hc) hw.1,
   by simp; exact mul_nonneg (le_of_lt hc) hw.2.1,
   by simp; exact mul_nonneg (le_of_lt hc) hw.2.2⟩

lemma inTri_smul_iff {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) {c : ℝ} (hc : c ≠ 0) (u : Vec3) :
    inTri T (c • u) ↔ inTri T u := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have h1 : (-c⁻¹) > 0 := by have := inv_lt_zero.mpr hneg; linarith
      rcases h with hc1 | hc2
      · right; have := inCone_smul_pos h1 hc1
        have heq : (-c⁻¹) • (c • u) = -u := by ext i; simp; field_simp [hc]
        rwa [heq] at this
      · left; have := inCone_smul_pos h1 hc2
        have heq : (-c⁻¹) • -(c • u) = u := by ext i; simp; field_simp [hc]
        rwa [heq] at this
    · rcases h with hc1 | hc2
      · left; have := inCone_smul_pos (inv_pos.mpr hpos) hc1
        rwa [inv_smul_smul₀ hc] at this
      · right; have := inCone_smul_pos (inv_pos.mpr hpos) hc2
        have heq : c⁻¹ • -(c • u) = -u := by ext i; simp; field_simp [hc]
        rwa [heq] at this
  · intro h
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rcases h with hc1 | hc2
      · right; have := inCone_smul_pos (neg_pos.mpr hneg) hc1
        have heq : (-c) • u = -(c • u) := by ext i; simp
        rwa [heq] at this
      · left; have := inCone_smul_pos (neg_pos.mpr hneg) hc2
        have heq : (-c) • (-u) = c • u := by ext i; simp
        rwa [heq] at this
    · rcases h with hc1 | hc2
      · exact Or.inl (inCone_smul_pos hpos hc1)
      · right; have := inCone_smul_pos hpos hc2
        have heq : c • (-u) = -(c • u) := by ext i; simp
        rwa [heq] at this

lemma inTri_canon_iff {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) {u : Vec3} (hu : u ≠ 0) :
    inTri T (canon u) ↔ inTri T u := by
  rcases canon_exists_smul hu with ⟨c, hc, hcu⟩
  rw [hcu, inTri_smul_iff T hc]

lemma inCone_of_inTri_pos {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) {w : Vec3}
    (ht : inTri T w) (hpos : 0 < dot T.α_l w) : inCone T w := by
  rcases ht with h | h
  · exact h
  · exfalso; have := h.2.2; simp at this; linarith

def isWide {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) : Prop :=
  ∀ h ∈ S, h ≠ p_l → dot (lift h) T.e_P = 0 →
    dot (lift h) T.e_A * dot (lift h) T.e_B ≤ 0

def isSolid {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) : Prop :=
  ∀ h ∈ S, ¬ (dot (lift h) T.e_P * dot (lift h) T.e_A < 0 ∧
              dot (lift h) T.e_P * dot (lift h) T.e_B < 0)

def isBlemished {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) : Prop :=
  ∃ q ∈ vertices S, inTri T q ∧ dot (lift p_l) q ≠ 0 ∧ q ≠ canon T.e_P

def isMinimal {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) : Prop :=
  isWide T ∧ ¬ isBlemished T

def isAttached (S : Finset Pt2) (p_l : Pt2) (u : Vec3) : Prop :=
  isOrdinary S u ∧ dot (lift p_l) u ≠ 0 ∧
    ∃ T : Tri S p_l, canon T.e_P = u ∧ isMinimal T

lemma exists_third_of_card_ne_two {α : Type*} [DecidableEq α] {A : Finset α} {a b : α}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hcard : A.card ≠ 2) :
    ∃ c ∈ A, c ≠ a ∧ c ≠ b := by
  by_contra hall
  push Not at hall
  apply hcard
  have hEq : A = {a, b} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx; by_contra hnot; push Not at hnot
      exact hnot.2 (hall x hx hnot.1)
    · rintro (rfl | rfl) <;> assumption
  rw [hEq, Finset.card_pair hab]

/-! ### Csima–Sawyer Lemma 2.5 -/

theorem lemma_2_5 {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) (hmin : isMinimal T) :
    isAttached S p_l (canon T.e_P) ∨
      ∃ u ∈ ordVertices S, inTri T u ∧ dot (lift p_l) u = 0 ∧
        u ≠ canon T.e_A ∧ u ≠ canon T.e_B := by
  have hD_pos := T.D_pos
  by_cases hordP : (incLines S (canon T.e_P)).card = 2
  · left
    refine ⟨⟨T.canon_e_P_mem, hordP⟩, ?_, ⟨T, rfl, hmin⟩⟩
    rw [ne_eq, dot_canon_eq_zero_iff T.e_P_ne_zero, T.dot_lift_p_l_eq_zero_iff]
    simp [T.D_ne_zero]
  · right
    have hp₁_inc : T.p₁ ∈ incLines S (canon T.e_P) := by
      simp [incLines, T.hp₁, dot_canon_eq_zero_iff T.e_P_ne_zero, T.dot_lift_p₁_eq_zero_iff]
    have hp₂_inc : T.p₂ ∈ incLines S (canon T.e_P) := by
      simp [incLines, T.hp₂, dot_canon_eq_zero_iff T.e_P_ne_zero, T.dot_lift_p₂_eq_zero_iff]
    obtain ⟨m, hm_inc, hmp₁, hmp₂⟩ :=
      exists_third_of_card_ne_two hp₁_inc hp₂_inc T.p₁_ne_p₂ hordP
    rcases Finset.mem_filter.mp hm_inc with ⟨hmS, hm0⟩
    rw [dot_canon_eq_zero_iff T.e_P_ne_zero] at hm0
    have hmp_l : m ≠ p_l := by
      intro rfl
      rw [T.dot_lift_p_l_eq_zero_iff, T.dot_α_l_e_P] at hm0
      exact T.D_ne_zero hm0
    have hmA_ne : dot (lift m) T.e_A ≠ 0 := by
      intro hA
      have hcov := T.decomp_covec (lift m)
      rw [hA, hm0, zero_smul, zero_smul, add_zero, add_zero] at hcov
      exact hmp₁ (eq_of_smul_lift_pm T.hα₁ T.D_ne_zero hcov)
    have hmB_ne : dot (lift m) T.e_B ≠ 0 := by
      intro hB
      have hcov := T.decomp_covec (lift m)
      rw [hB, hm0, zero_smul, zero_smul, zero_add, add_zero] at hcov
      exact hmp₂ (eq_of_smul_lift_pm T.hα₂ T.D_ne_zero hcov)
    have hwide := hmin.1 m hmS hmp_l hm0
    have hmAB_neg : dot (lift m) T.e_A * dot (lift m) T.e_B < 0 :=
      lt_of_le_of_ne hwide (mul_ne_zero hmA_ne hmB_ne)
    set vm : Vec3 := if 0 < dot (lift m) T.e_A then lift m else -lift m
    have hvm_pm : vm = lift m ∨ vm = -lift m := by
      dsimp [vm]; split_ifs <;> simp
    have hvmA : 0 < dot vm T.e_A := by
      dsimp [vm]; split_ifs with h
      · exact h
      · simp; exact lt_of_le_of_ne (not_lt.mp h) hmA_ne
    have hvmB : dot vm T.e_B < 0 := by
      rcases hvm_pm with h | h
      · rw [h] at hvmA ⊢; nlinarith
      · rw [h] at hvmA ⊢; simp at hvmA ⊢; nlinarith
    set sA : ℝ := -dot vm T.e_B
    set sB : ℝ := dot vm T.e_A
    have hsA : 0 < sA := by dsimp [sA]; linarith
    have hsB : 0 < sB := hvmA
    set w : Vec3 := sA • T.e_A + sB • T.e_B
    have hw_α₁ : dot T.α₁ w = sB * T.D := by simp [w]
    have hw_α₂ : dot T.α₂ w = sA * T.D := by simp [w]
    have hw_α_l : dot T.α_l w = 0 := by simp [w]
    have hw_ne : w ≠ 0 := by
      intro h0; have : dot T.α₁ w = 0 := by simp [h0]
      rw [hw_α₁] at this; nlinarith
    have hw_pl : dot (lift p_l) w = 0 := T.dot_lift_p_l_eq_zero_iff.mpr hw_α_l
    have hw_m : dot (lift m) w = 0 := by
      have hvm_w : dot vm w = 0 := by simp [w, sA, sB]; ring
      rcases hvm_pm with h | h
      · rwa [h] at hvm_w
      · rw [h, dot_neg_left, neg_eq_zero] at hvm_w; exact hvm_w
    have hu_eq : canon w = lineVert p_l m :=
      canon_eq_lineVert_of_ortho hmp_l.symm hw_ne hw_pl hw_m
    have hu_mem : canon w ∈ vertices S := by
      rw [hu_eq]; exact lineVert_mem_vertices T.hp_l hmS hmp_l.symm
    have hu_inTri : inTri T (canon w) := by
      rw [inTri_canon_iff T hw_ne]
      left
      exact ⟨by rw [hw_α₁]; positivity, by rw [hw_α₂]; positivity, by rw [hw_α_l]⟩
    have hu_pl : dot (lift p_l) (canon w) = 0 :=
      (dot_canon_eq_zero_iff hw_ne).mpr hw_pl
    have hu_ne_A : canon w ≠ canon T.e_A := by
      intro heq
      rcases (canon_eq_iff hw_ne T.e_A_ne_zero).mp heq with ⟨c, _, hcw⟩
      have h1 := congr_arg (dot T.α₁) hcw
      rw [hw_α₁, dot_smul_right, T.dot_α₁_e_A, mul_zero] at h1
      nlinarith
    have hu_ne_B : canon w ≠ canon T.e_B := by
      intro heq
      rcases (canon_eq_iff hw_ne T.e_B_ne_zero).mp heq with ⟨c, _, hcw⟩
      have h2 := congr_arg (dot T.α₂) hcw
      rw [hw_α₂, dot_smul_right, T.dot_α₂_e_B, mul_zero] at h2
      nlinarith
    have hu_ord : (incLines S (canon w)).card = 2 := by
      by_contra hne2
      have hpl_inc : p_l ∈ incLines S (canon w) := Finset.mem_filter.mpr ⟨T.hp_l, hu_pl⟩
      have hm_inc' : m ∈ incLines S (canon w) :=
        Finset.mem_filter.mpr ⟨hmS, (dot_canon_eq_zero_iff hw_ne).mpr hw_m⟩
      obtain ⟨q, hq_inc, hqpl, hqm⟩ :=
        exists_third_of_card_ne_two hpl_inc hm_inc' hmp_l.symm hne2
      rcases Finset.mem_filter.mp hq_inc with ⟨hqS, hq0⟩
      rw [dot_canon_eq_zero_iff hw_ne] at hq0
      have hqP_ne : dot (lift q) T.e_P ≠ 0 := by
        intro hqP
        have h1 : canon T.e_P = lineVert m q :=
          canon_eq_lineVert_of_ortho hqm.symm T.e_P_ne_zero hm0 hqP
        have h2 : canon w = lineVert m q :=
          canon_eq_lineVert_of_ortho hqm.symm hw_ne hw_m hq0
        have heq : canon T.e_P = canon w := h1.trans h2.symm
        rcases (canon_eq_iff T.e_P_ne_zero hw_ne).mp heq with ⟨c, _, hc⟩
        have h3 := congr_arg (dot T.α_l) hc
        rw [T.dot_α_l_e_P, dot_smul_right, hw_α_l, mul_zero] at h3
        exact T.D_ne_zero h3
      set vq : Vec3 := if 0 < dot (lift q) T.e_P then lift q else -lift q
      have hvq_pm : vq = lift q ∨ vq = -lift q := by dsimp [vq]; split_ifs <;> simp
      have hvqP : 0 < dot vq T.e_P := by
        dsimp [vq]; split_ifs with h
        · exact h
        · simp; exact lt_of_le_of_ne (not_lt.mp h) hqP_ne
      have hvqw : sA * dot vq T.e_A + sB * dot vq T.e_B = 0 := by
        have : dot vq w = 0 := by
          rcases hvq_pm with h | h <;> simp [h, hq0]
        simpa [w] using this
      have hnotboth : ¬ (dot vq T.e_A = 0 ∧ dot vq T.e_B = 0) := by
        rintro ⟨hA0, hB0⟩
        have hcov := T.decomp_covec vq
        rw [hA0, hB0, zero_smul, zero_smul, zero_add, zero_add] at hcov
        rcases hvq_pm with h | h
        · rw [h] at hcov
          exact hqpl (eq_of_smul_lift_pm T.hα_l T.D_ne_zero hcov)
        · have hcov' : (-T.D) • lift q = dot (-lift q) T.e_P • T.α_l := by
            rw [h] at hcov
            ext i; have hi := congr_fun hcov i; simp at hi ⊢; linarith
          exact hqpl (eq_of_smul_lift_pm T.hα_l (neg_ne_zero.mpr T.D_ne_zero) hcov')
      have hnegAB : dot vq T.e_A < 0 ∨ dot vq T.e_B < 0 := by
        by_contra hge
        push Not at hge
        have hA0 : dot vq T.e_A = 0 := by nlinarith
        have hB0 : dot vq T.e_B = 0 := by nlinarith
        exact hnotboth ⟨hA0, hB0⟩
      apply hmin.2
      rcases hnegAB with hA_neg | hB_neg
      · set z : Vec3 := dot vq T.e_P • T.e_A + (-dot vq T.e_A) • T.e_P
        have hz_α₁ : dot T.α₁ z = 0 := by simp [z]
        have hz_α₂ : dot T.α₂ z = dot vq T.e_P * T.D := by simp [z]
        have hz_α_l : dot T.α_l z = (-dot vq T.e_A) * T.D := by simp [z]
        have hz_ne : z ≠ 0 := by
          intro h0; have : dot T.α₂ z = 0 := by simp [h0]
          rw [hz_α₂] at this; nlinarith
        have hz_p₁ : dot (lift T.p₁) z = 0 := T.dot_lift_p₁_eq_zero_iff.mpr hz_α₁
        have hz_q : dot (lift q) z = 0 := by
          have hvqz : dot vq z = 0 := by simp [z]; ring
          rcases hvq_pm with h | h
          · rwa [h] at hvqz
          · rw [h, dot_neg_left, neg_eq_zero] at hvqz; exact hvqz
        have hqp₁ : q ≠ T.p₁ := by
          intro rfl
          rcases hvq_pm with h | h <;> rw [h] at hvqP
          · rw [T.dot_lift_p₁_eq_zero_iff.mpr T.dot_α₁_e_P] at hvqP; linarith
          · rw [dot_neg_left, T.dot_lift_p₁_eq_zero_iff.mpr T.dot_α₁_e_P, neg_zero] at hvqP; linarith
        refine ⟨canon z, ?_, ?_, ?_, ?_⟩
        · rw [canon_eq_lineVert_of_ortho hqp₁.symm hz_ne hz_p₁ hz_q]
          exact lineVert_mem_vertices T.hp₁ hqS hqp₁.symm
        · rw [inTri_canon_iff T hz_ne]; left
          exact ⟨by rw [hz_α₁], by rw [hz_α₂]; positivity,
                 by rw [hz_α_l]; exact mul_nonneg (by linarith) (le_of_lt hD_pos)⟩
        · rw [ne_eq, dot_canon_eq_zero_iff hz_ne, T.dot_lift_p_l_eq_zero_iff, hz_α_l]
          exact mul_ne_zero (by linarith) T.D_ne_zero
        · intro heq
          rcases (canon_eq_iff hz_ne T.e_P_ne_zero).mp heq with ⟨c, _, hcz⟩
          have h2 := congr_arg (dot T.α₂) hcz
          rw [hz_α₂, dot_smul_right, T.dot_α₂_e_P, mul_zero] at h2
          nlinarith
      · set z : Vec3 := dot vq T.e_P • T.e_B + (-dot vq T.e_B) • T.e_P
        have hz_α₁ : dot T.α₁ z = dot vq T.e_P * T.D := by simp [z]
        have hz_α₂ : dot T.α₂ z = 0 := by simp [z]
        have hz_α_l : dot T.α_l z = (-dot vq T.e_B) * T.D := by simp [z]
        have hz_ne : z ≠ 0 := by
          intro h0; have : dot T.α₁ z = 0 := by simp [h0]
          rw [hz_α₁] at this; nlinarith
        have hz_p₂ : dot (lift T.p₂) z = 0 := T.dot_lift_p₂_eq_zero_iff.mpr hz_α₂
        have hz_q : dot (lift q) z = 0 := by
          have hvqz : dot vq z = 0 := by simp [z]; ring
          rcases hvq_pm with h | h
          · rwa [h] at hvqz
          · rw [h, dot_neg_left, neg_eq_zero] at hvqz; exact hvqz
        have hqp₂ : q ≠ T.p₂ := by
          intro rfl
          rcases hvq_pm with h | h <;> rw [h] at hvqP
          · rw [T.dot_lift_p₂_eq_zero_iff.mpr T.dot_α₂_e_P] at hvqP; linarith
          · rw [dot_neg_left, T.dot_lift_p₂_eq_zero_iff.mpr T.dot_α₂_e_P, neg_zero] at hvqP; linarith
        refine ⟨canon z, ?_, ?_, ?_, ?_⟩
        · rw [canon_eq_lineVert_of_ortho hqp₂.symm hz_ne hz_p₂ hz_q]
          exact lineVert_mem_vertices T.hp₂ hqS hqp₂.symm
        · rw [inTri_canon_iff T hz_ne]; left
          exact ⟨by rw [hz_α₁]; positivity, by rw [hz_α₂],
                 by rw [hz_α_l]; exact mul_nonneg (by linarith) (le_of_lt hD_pos)⟩
        · rw [ne_eq, dot_canon_eq_zero_iff hz_ne, T.dot_lift_p_l_eq_zero_iff, hz_α_l]
          exact mul_ne_zero (by linarith) T.D_ne_zero
        · intro heq
          rcases (canon_eq_iff hz_ne T.e_P_ne_zero).mp heq with ⟨c, _, hcz⟩
          have h1 := congr_arg (dot T.α₁) hcz
          rw [hz_α₁, dot_smul_right, T.dot_α₁_e_P, mul_zero] at h1
          nlinarith
    exact ⟨canon w, mem_ordVertices_iff.mpr ⟨hu_mem, hu_ord⟩,
      hu_inTri, hu_pl, hu_ne_A, hu_ne_B⟩

/-! ### Csima–Sawyer Lemma 2.6 & Lemma 2.8 -/

lemma det3_mul_det3 (a₁ a₂ a₃ b₁ b₂ b₃ : Vec3) :
    dot (cross a₁ a₂) a₃ * dot (cross b₁ b₂) b₃ =
      dot a₁ b₁ * (dot a₂ b₂ * dot a₃ b₃ - dot a₂ b₃ * dot a₃ b₂) -
      dot a₁ b₂ * (dot a₂ b₁ * dot a₃ b₃ - dot a₂ b₃ * dot a₃ b₁) +
      dot a₁ b₃ * (dot a₂ b₁ * dot a₃ b₂ - dot a₂ b₂ * dot a₃ b₁) := by
  simp [dot, cross]; ring

lemma abs_oppo_cancel {a b : ℝ} (hab : a * b ≤ 0) :
    |a| * b + |b| * a = 0 := by
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · have : a * b = 0 := le_antisymm hab (mul_nonneg ha hb)
    rcases mul_eq_zero.mp this with rfl | rfl <;> simp
  · rw [abs_of_nonneg ha, abs_of_neg hb]; ring
  · rw [abs_of_neg ha, abs_of_nonneg hb]; ring
  · exfalso; nlinarith

theorem lemma_2_6 {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l)
    (hsol : isSolid T) (hblem : isBlemished T) :
    ∃ T' : Tri S p_l, isMinimal T' ∧
      canon T'.e_P ∈ vertices S ∧
      dot (lift p_l) (canon T'.e_P) ≠ 0 ∧
      (∀ u, inTri T' u → inTri T u) ∧
      (∀ u ∈ vertices S, inTri T' u → dot (lift p_l) u = 0 →
        u ≠ canon T'.e_A → u ≠ canon T'.e_B →
        u ≠ canon T.e_A ∧ u ≠ canon T.e_B) := by
  have hD_pos := T.D_pos
  set Blem := (vertices S).filter (fun q =>
    inTri T q ∧ dot (lift p_l) q ≠ 0 ∧ q ≠ canon T.e_P)
  have hBlem_ne : Blem.Nonempty := by
    rcases hblem with ⟨q, hqv, hqt, hqpl, hqP⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hqv, hqt, hqpl, hqP⟩⟩
  let normQ : Vec3 → Vec3 := fun q => (T.D / dot T.α_l q) • q
  let heightInv : Vec3 → ℝ := fun q => dot T.α₁ (normQ q) + dot T.α₂ (normQ q)
  obtain ⟨qStar, hqStar_mem, hqStar_max⟩ := Blem.exists_max_image heightInv hBlem_ne
  rcases Finset.mem_filter.mp hqStar_mem with ⟨hqStar_v, hqStar_tri, hqStar_pl, hqStar_neP⟩
  have hqStar_αl : dot T.α_l qStar ≠ 0 := mt T.dot_lift_p_l_eq_zero_iff.mpr hqStar_pl
  set wStar : Vec3 := normQ qStar
  have hwStar_smul : wStar = (T.D / dot T.α_l qStar) • qStar := rfl
  have hwStar_c_ne : T.D / dot T.α_l qStar ≠ 0 := div_ne_zero T.D_ne_zero hqStar_αl
  have hwStar_αl : dot T.α_l wStar = T.D := by
    simp [wStar, normQ]; exact div_mul_cancel₀ T.D hqStar_αl
  have hwStar_ne : wStar ≠ 0 := by
    intro h0; rw [h0, dot_zero_right] at hwStar_αl; exact T.D_ne_zero hwStar_αl.symm
  have hwStar_cone : inCone T wStar := by
    apply inCone_of_inTri_pos T _ (by rw [hwStar_αl]; exact hD_pos)
    rwa [hwStar_smul, inTri_smul_iff T hwStar_c_ne]
  set q₁ : ℝ := dot T.α₁ wStar / T.D
  set q₂ : ℝ := dot T.α₂ wStar / T.D
  have hq₁_nn : 0 ≤ q₁ := div_nonneg hwStar_cone.1 (le_of_lt hD_pos)
  have hq₂_nn : 0 ≤ q₂ := div_nonneg hwStar_cone.2.1 (le_of_lt hD_pos)
  have hwStar_eq : wStar = q₁ • T.e_B + q₂ • T.e_A + T.e_P := by
    have hdec := T.decomp wStar
    rw [hwStar_αl] at hdec
    ext i
    have hi := congr_fun hdec i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, q₁, q₂] at hi ⊢
    have hD := T.D_ne_zero
    field_simp [hD]
    linarith
  have hq12_pos : 0 < q₁ + q₂ := by
    by_contra hle
    have hq₁0 : q₁ = 0 := by linarith
    have hq₂0 : q₂ = 0 := by linarith
    have hwP : wStar = T.e_P := by rw [hwStar_eq, hq₁0, hq₂0]; simp
    have hcanon : qStar = canon T.e_P := by
      calc qStar = canon qStar := (canon_of_mem_vertices hqStar_v).symm
        _ = canon wStar := (canon_smul hwStar_c_ne qStar).symm
        _ = canon T.e_P := by rw [hwP]
    exact hqStar_neP hcanon
  set Hq := incLines S qStar
  have hHq_card : 2 ≤ Hq.card := two_le_card_incLines hqStar_v
  have h_oppo : ∀ h ∈ Hq, dot (lift h) T.e_A * dot (lift h) T.e_B ≤ 0 ∧
      0 < |dot (lift h) T.e_A| + |dot (lift h) T.e_B| := by
    intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hhS, hh_q⟩
    have hhw : dot (lift h) wStar = 0 := by simp [hwStar_smul, hh_q]
    rw [hwStar_eq] at hhw
    simp only [dot_add_right, dot_smul_right] at hhw
    have hle : dot (lift h) T.e_A * dot (lift h) T.e_B ≤ 0 := by
      by_contra hgt
      push Not at hgt
      apply hsol h hhS
      rcases lt_or_gt_of_ne (fun h0 => by rw [h0] at hgt; nlinarith : dot (lift h) T.e_A ≠ 0)
          with hA_neg | hA_pos
      · have hB_neg : dot (lift h) T.e_B < 0 := by nlinarith
        have hsum_neg : q₁ * dot (lift h) T.e_B + q₂ * dot (lift h) T.e_A < 0 := by
          rcases eq_or_lt_of_le hq₁_nn with hq1_0 | hq1p
          · rw [← hq1_0] at hq12_pos ⊢
            nlinarith
          · have : q₂ * dot (lift h) T.e_A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq₂_nn (le_of_lt hA_neg)
            nlinarith
        have hP_pos : 0 < dot (lift h) T.e_P := by linarith
        exact ⟨by nlinarith, by nlinarith⟩
      · have hB_pos : 0 < dot (lift h) T.e_B := by nlinarith
        have hsum_pos : 0 < q₁ * dot (lift h) T.e_B + q₂ * dot (lift h) T.e_A := by
          rcases eq_or_lt_of_le hq₁_nn with hq1_0 | hq1p
          · rw [← hq1_0] at hq12_pos ⊢
            nlinarith
          · have : 0 ≤ q₂ * dot (lift h) T.e_A := mul_nonneg hq₂_nn (le_of_lt hA_pos)
            nlinarith
        have hP_neg : dot (lift h) T.e_P < 0 := by linarith
        exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨hle, ?_⟩
    by_contra hle0
    have habs0 : |dot (lift h) T.e_A| + |dot (lift h) T.e_B| = 0 :=
      le_antisymm (not_lt.mp hle0) (by positivity)
    have hA0 : dot (lift h) T.e_A = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg (dot (lift h) T.e_A), abs_nonneg (dot (lift h) T.e_B)])
    have hB0 : dot (lift h) T.e_B = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg (dot (lift h) T.e_A), abs_nonneg (dot (lift h) T.e_B)])
    have hP0 : dot (lift h) T.e_P = 0 := by rw [hA0, hB0] at hhw; linarith
    have hcov := T.decomp_covec (lift h)
    rw [hA0, hB0, hP0, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hcov
    exact smul_vec3_ne_zero T.D_ne_zero (lift_ne_zero h) hcov
  let θ : Pt2 → ℝ := fun h =>
    |dot (lift h) T.e_A| / (|dot (lift h) T.e_A| + |dot (lift h) T.e_B|)
  let bVec : Pt2 → Vec3 := fun h => θ h • T.e_B + (1 - θ h) • T.e_A
  have hθ_mem : ∀ h ∈ Hq, 0 ≤ θ h ∧ θ h ≤ 1 := by
    intro h hh
    have hpos := (h_oppo h hh).2
    exact ⟨div_nonneg (abs_nonneg _) (le_of_lt hpos),
           (div_le_one hpos).mpr (by linarith [abs_nonneg (dot (lift h) T.e_B)])⟩
  have hbVec_ortho : ∀ h ∈ Hq, dot (lift h) (bVec h) = 0 := by
    intro h hh
    rcases h_oppo h hh with ⟨hle, hpos⟩
    have h1 : 1 - θ h = |dot (lift h) T.e_B| / (|dot (lift h) T.e_A| + |dot (lift h) T.e_B|) := by
      dsimp [θ]; field_simp [ne_of_gt hpos]; ring
    simp only [bVec, dot_add_right, dot_smul_right, h1, θ]
    have h2 := abs_oppo_cancel hle
    field_simp [ne_of_gt hpos]
    linarith
  have hbVec_ne : ∀ h ∈ Hq, bVec h ≠ 0 := by
    intro h hh h0
    have h1 := congr_arg (dot T.α₁) h0
    have h2 := congr_arg (dot T.α₂) h0
    simp only [bVec, dot_add_right, dot_smul_right, Tri.dot_α₁_e_B, Tri.dot_α₁_e_A,
      Tri.dot_α₂_e_B, Tri.dot_α₂_e_A, dot_zero_right, mul_zero, add_zero, zero_add] at h1 h2
    have hsum : (θ h + (1 - θ h)) * T.D = 0 := by linear_combination h1 + h2
    simp at hsum
    exact T.D_ne_zero hsum
  have hθ_inj : ∀ h₁ ∈ Hq, ∀ h₂ ∈ Hq, θ h₁ = θ h₂ → h₁ = h₂ := by
    intro h₁ hh₁ h₂ hh₂ heq
    by_contra hne
    have hb_eq : bVec h₁ = bVec h₂ := by simp [bVec, heq]
    have hc1 : canon wStar = lineVert h₁ h₂ := by
      apply canon_eq_lineVert_of_ortho hne hwStar_ne
      · simp [hwStar_smul, (Finset.mem_filter.mp hh₁).2]
      · simp [hwStar_smul, (Finset.mem_filter.mp hh₂).2]
    have hc2 : canon (bVec h₁) = lineVert h₁ h₂ := by
      apply canon_eq_lineVert_of_ortho hne (hbVec_ne h₁ hh₁) (hbVec_ortho h₁ hh₁)
      rw [hb_eq]; exact hbVec_ortho h₂ hh₂
    rcases (canon_eq_iff hwStar_ne (hbVec_ne h₁ hh₁)).mp (hc1.trans hc2.symm) with ⟨c, _, hc⟩
    have h3 := congr_arg (dot T.α_l) hc
    simp [bVec, hwStar_αl] at h3
    exact T.D_ne_zero h3
  have hHq_ne : Hq.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨h₁, hh₁, hh₁_min⟩ := Hq.exists_min_image θ hHq_ne
  obtain ⟨h₂, hh₂, hh₂_max⟩ := Hq.exists_max_image θ hHq_ne
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp hHq_card
  have hθ_lt : θ h₁ < θ h₂ := by
    have hle : θ h₁ ≤ θ h₂ := hh₁_min h₂ hh₂
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hx₁_eq : θ x₁ = θ h₁ := le_antisymm (heq ▸ hh₂_max x₁ hx₁) (hh₁_min x₁ hx₁)
    have hx₂_eq : θ x₂ = θ h₁ := le_antisymm (heq ▸ hh₂_max x₂ hx₂) (hh₁_min x₂ hx₂)
    exact hx12 (hθ_inj x₁ hx₁ x₂ hx₂ (hx₁_eq.trans hx₂_eq.symm))
  have hh₁₂_ne : h₁ ≠ h₂ := fun he => by subst he; linarith
  have hh₁S : h₁ ∈ S := (Finset.mem_filter.mp hh₁).1
  have hh₂S : h₂ ∈ S := (Finset.mem_filter.mp hh₂).1
  have h1_b2_ne : dot (lift h₁) (bVec h₂) ≠ 0 := by
    intro h0
    have hc1 : canon wStar = lineVert h₁ h₂ := by
      apply canon_eq_lineVert_of_ortho hh₁₂_ne hwStar_ne
      · simp [hwStar_smul, (Finset.mem_filter.mp hh₁).2]
      · simp [hwStar_smul, (Finset.mem_filter.mp hh₂).2]
    have hc2 : canon (bVec h₂) = lineVert h₁ h₂ :=
      canon_eq_lineVert_of_ortho hh₁₂_ne (hbVec_ne h₂ hh₂) h0 (hbVec_ortho h₂ hh₂)
    rcases (canon_eq_iff hwStar_ne (hbVec_ne h₂ hh₂)).mp (hc1.trans hc2.symm) with ⟨c, _, hc⟩
    have h3 := congr_arg (dot T.α_l) hc
    simp [bVec, hwStar_αl] at h3
    exact T.D_ne_zero h3
  have h2_b1_ne : dot (lift h₂) (bVec h₁) ≠ 0 := by
    intro h0
    have hc1 : canon wStar = lineVert h₁ h₂ := by
      apply canon_eq_lineVert_of_ortho hh₁₂_ne hwStar_ne
      · simp [hwStar_smul, (Finset.mem_filter.mp hh₁).2]
      · simp [hwStar_smul, (Finset.mem_filter.mp hh₂).2]
    have hc2 : canon (bVec h₁) = lineVert h₁ h₂ :=
      canon_eq_lineVert_of_ortho hh₁₂_ne (hbVec_ne h₁ hh₁) (hbVec_ortho h₁ hh₁) h0
    rcases (canon_eq_iff hwStar_ne (hbVec_ne h₁ hh₁)).mp (hc1.trans hc2.symm) with ⟨c, _, hc⟩
    have h3 := congr_arg (dot T.α_l) hc
    simp [bVec, hwStar_αl] at h3
    exact T.D_ne_zero h3
  set β₁ : Vec3 := if 0 < dot (lift h₁) (bVec h₂) then lift h₁ else -lift h₁
  set β₂ : Vec3 := if 0 < dot (lift h₂) (bVec h₁) then lift h₂ else -lift h₂
  have hβ₁_pm : β₁ = lift h₁ ∨ β₁ = -lift h₁ := by dsimp [β₁]; split_ifs <;> simp
  have hβ₂_pm : β₂ = lift h₂ ∨ β₂ = -lift h₂ := by dsimp [β₂]; split_ifs <;> simp
  have hβ₁_b2 : 0 < dot β₁ (bVec h₂) := by
    dsimp [β₁]; split_ifs with h; exact h; simp; exact lt_of_le_of_ne (not_lt.mp h) h1_b2_ne
  have hβ₂_b1 : 0 < dot β₂ (bVec h₁) := by
    dsimp [β₂]; split_ifs with h; exact h; simp; exact lt_of_le_of_ne (not_lt.mp h) h2_b1_ne
  have hβ₁_b1 : dot β₁ (bVec h₁) = 0 := by
    rcases hβ₁_pm with h | h <;> simp [h, hbVec_ortho h₁ hh₁]
  have hβ₂_b2 : dot β₂ (bVec h₂) = 0 := by
    rcases hβ₂_pm with h | h <;> simp [h, hbVec_ortho h₂ hh₂]
  have hβ₁_w : dot β₁ wStar = 0 := by
    rcases hβ₁_pm with h | h <;> simp [h, hwStar_smul, (Finset.mem_filter.mp hh₁).2]
  have hβ₂_w : dot β₂ wStar = 0 := by
    rcases hβ₂_pm with h | h <;> simp [h, hwStar_smul, (Finset.mem_filter.mp hh₂).2]
  have hdet_b2b1w : dot (cross (bVec h₂) (bVec h₁)) wStar = (θ h₂ - θ h₁) * T.D ^ 2 := by
    have hcb : cross (bVec h₂) (bVec h₁) = (θ h₂ - θ h₁) • cross T.e_B T.e_A := by
      ext i; fin_cases i <;> simp [bVec, cross] <;> ring
    rw [hcb, T.cross_e_B_e_A, smul_smul, dot_smul_left, hwStar_αl]
    ring
  have hdet_T' : 0 < dot (cross β₁ β₂) T.α_l := by
    have hm := det3_mul_det3 β₁ β₂ T.α_l (bVec h₂) (bVec h₁) wStar
    have hαl_b1 : dot T.α_l (bVec h₁) = 0 := by simp [bVec]
    have hαl_b2 : dot T.α_l (bVec h₂) = 0 := by simp [bVec]
    rw [hβ₁_b1, hβ₁_w, hβ₂_b2, hβ₂_w, hαl_b1, hαl_b2, hwStar_αl, hdet_b2b1w] at hm
    have hprod_pos : 0 < dot β₁ (bVec h₂) * (dot β₂ (bVec h₁) * T.D) := by positivity
    have hb_pos : 0 < (θ h₂ - θ h₁) * T.D ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos hD_pos)
    nlinarith
  set T' : Tri S p_l := {
    p₁ := h₁, p₂ := h₂, hp₁ := hh₁S, hp₂ := hh₂S, hp_l := T.hp_l,
    α₁ := β₁, α₂ := β₂, α_l := T.α_l,
    hα₁ := hβ₁_pm, hα₂ := hβ₂_pm, hα_l := T.hα_l, hdet := hdet_T'
  }
  have hD'_pos := T'.D_pos
  have hT'_α1 : T'.α₁ = β₁ := rfl
  have hT'_α2 : T'.α₂ = β₂ := rfl
  have hT'_αl : T'.α_l = T.α_l := rfl
  have hT'_eB : dot β₁ (bVec h₂) • T'.e_B = T'.D • bVec h₂ := by
    have hd := T'.decomp (bVec h₂)
    have hαl_b2 : dot T.α_l (bVec h₂) = 0 := by simp [bVec]
    rw [hT'_α1, hT'_α2, hT'_αl, hβ₂_b2, hαl_b2, zero_smul, zero_smul, add_zero, add_zero] at hd
    exact hd.symm
  have hT'_eA : dot β₂ (bVec h₁) • T'.e_A = T'.D • bVec h₁ := by
    have hd := T'.decomp (bVec h₁)
    have hαl_b1 : dot T.α_l (bVec h₁) = 0 := by simp [bVec]
    rw [hT'_α1, hT'_α2, hT'_αl, hβ₁_b1, hαl_b1, zero_smul, zero_smul, zero_add, add_zero] at hd
    exact hd.symm
  have hT'_eP : T.D • T'.e_P = T'.D • wStar := by
    have hd := T'.decomp wStar
    rw [hT'_α1, hT'_α2, hT'_αl, hβ₁_w, hβ₂_w, hwStar_αl, zero_smul, zero_smul, zero_add, zero_add] at hd
    exact hd.symm
  -- Clean vector expansion lemma in T'
  have hexpand_T' : ∀ z : Vec3,
      z = (dot β₁ z / dot β₁ (bVec h₂)) • bVec h₂ +
          (dot β₂ z / dot β₂ (bVec h₁)) • bVec h₁ +
          (dot T.α_l z / T.D) • wStar := by
    intro z
    have hd := T'.decomp z
    rw [hT'_α1, hT'_α2, hT'_αl] at hd
    ext i
    have hi := congr_fun hd i
    have hiB := congr_fun hT'_eB i
    have hiA := congr_fun hT'_eA i
    have hiP := congr_fun hT'_eP i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi hiB hiA hiP ⊢
    have hD' := T'.D_ne_zero
    have hb1_ne := ne_of_gt hβ₁_b2
    have hb2_ne := ne_of_gt hβ₂_b1
    have hD := T.D_ne_zero
    field_simp [hD', hb1_ne, hb2_ne, hD]
    have hEq1 : T'.D * (z i * dot β₁ (bVec h₂) * dot β₂ (bVec h₁) * T.D -
        (dot β₁ z * bVec h₂ i * dot β₂ (bVec h₁) * T.D +
         dot β₂ z * bVec h₁ i * dot β₁ (bVec h₂) * T.D +
         dot T.α_l z * wStar i * dot β₁ (bVec h₂) * dot β₂ (bVec h₁))) = 0 := by
      linear_combination
        dot β₁ (bVec h₂) * dot β₂ (bVec h₁) * T.D * hi +
        dot β₁ z * dot β₂ (bVec h₁) * T.D * hiB +
        dot β₂ z * dot β₁ (bVec h₂) * T.D * hiA +
        dot T.α_l z * dot β₁ (bVec h₂) * dot β₂ (bVec h₁) * hiP
    rcases mul_eq_zero.mp hEq1 with h0 | h0
    · exact absurd h0 hD'
    · linarith
  have hinCone_sub : ∀ z : Vec3, inCone T' z → inCone T z := by
    intro z hz
    have hc₁ : 0 ≤ dot β₁ z / dot β₁ (bVec h₂) := div_nonneg hz.1 (le_of_lt hβ₁_b2)
    have hc₂ : 0 ≤ dot β₂ z / dot β₂ (bVec h₁) := div_nonneg hz.2.1 (le_of_lt hβ₂_b1)
    have hc₃ : 0 ≤ dot T.α_l z / T.D := div_nonneg hz.2.2 (le_of_lt hD_pos)
    have hb2_cone : inCone T (bVec h₂) :=
      ⟨by simp [bVec]; exact mul_nonneg (hθ_mem h₂ hh₂).1 (le_of_lt hD_pos),
       by simp [bVec]; exact mul_nonneg (by linarith [(hθ_mem h₂ hh₂).2]) (le_of_lt hD_pos),
       by simp [bVec]⟩
    have hb1_cone : inCone T (bVec h₁) :=
      ⟨by simp [bVec]; exact mul_nonneg (hθ_mem h₁ hh₁).1 (le_of_lt hD_pos),
       by simp [bVec]; exact mul_nonneg (by linarith [(hθ_mem h₁ hh₁).2]) (le_of_lt hD_pos),
       by simp [bVec]⟩
    rw [hexpand_T' z]
    refine ⟨?_, ?_, ?_⟩
    · simp only [dot_add_right, dot_smul_right]
      exact add_nonneg (add_nonneg (mul_nonneg hc₁ hb2_cone.1) (mul_nonneg hc₂ hb1_cone.1))
        (mul_nonneg hc₃ hwStar_cone.1)
    · simp only [dot_add_right, dot_smul_right]
      exact add_nonneg (add_nonneg (mul_nonneg hc₁ hb2_cone.2.1) (mul_nonneg hc₂ hb1_cone.2.1))
        (mul_nonneg hc₃ hwStar_cone.2.1)
    · simp only [dot_add_right, dot_smul_right]
      exact add_nonneg (add_nonneg (mul_nonneg hc₁ hb2_cone.2.2) (mul_nonneg hc₂ hb1_cone.2.2))
        (mul_nonneg hc₃ hwStar_cone.2.2)
  have hinTri_sub : ∀ u : Vec3, inTri T' u → inTri T u := by
    rintro u (h | h)
    · exact Or.inl (hinCone_sub u h)
    · exact Or.inr (hinCone_sub (-u) h)
  have hcanon_eP_T' : canon T'.e_P = qStar := by
    have h1 : canon (T.D • T'.e_P) = canon (T'.D • wStar) := congr_arg canon hT'_eP
    rw [canon_smul T.D_ne_zero, canon_smul T'.D_ne_zero, hwStar_smul,
        canon_smul hwStar_c_ne, canon_of_mem_vertices hqStar_v] at h1
    exact h1
  have hwide_T' : isWide T' := by
    intro h hhS hhpl hhP
    have hh_Hq : h ∈ Hq := by
      refine Finset.mem_filter.mpr ⟨hhS, ?_⟩
      rw [← hcanon_eP_T', dot_canon_eq_zero_iff T'.e_P_ne_zero]
      exact hhP
    have hmin1 : θ h₁ ≤ θ h := hh₁_min h hh_Hq
    have hmax2 : θ h ≤ θ h₂ := hh₂_max h hh_Hq
    have hlin : (θ h₂ - θ h₁) • bVec h =
        (θ h - θ h₁) • bVec h₂ + (θ h₂ - θ h) • bVec h₁ := by
      ext i; simp [bVec]; ring
    have hd0 := congr_arg (dot (lift h)) hlin
    rw [dot_smul_right, hbVec_ortho h hh_Hq, mul_zero, dot_add_right,
        dot_smul_right, dot_smul_right] at hd0
    have hdA : dot β₂ (bVec h₁) * dot (lift h) T'.e_A = T'.D * dot (lift h) (bVec h₁) := by
      have := congr_arg (dot (lift h)) hT'_eA; simpa using this
    have hdB : dot β₁ (bVec h₂) * dot (lift h) T'.e_B = T'.D * dot (lift h) (bVec h₂) := by
      have := congr_arg (dot (lift h)) hT'_eB; simpa using this
    have hoppo_b : dot (lift h) (bVec h₁) * dot (lift h) (bVec h₂) ≤ 0 := by
      by_cases heq1 : θ h = θ h₁
      · have : bVec h = bVec h₁ := by simp [bVec, heq1]
        rw [← this, hbVec_ortho h hh_Hq, zero_mul]
      · have hpos1 : 0 < θ h - θ h₁ := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr heq1).symm
        have heq_b2 : dot (lift h) (bVec h₂) =
            -((θ h₂ - θ h) / (θ h - θ h₁)) * dot (lift h) (bVec h₁) := by
          field_simp [ne_of_gt hpos1]; linarith
        rw [heq_b2]
        have hratio : 0 ≤ (θ h₂ - θ h) / (θ h - θ h₁) :=
          div_nonneg (by linarith) (le_of_lt hpos1)
        nlinarith [sq_nonneg (dot (lift h) (bVec h₁))]
    have hscale_pos : 0 < dot β₂ (bVec h₁) * dot β₁ (bVec h₂) := mul_pos hβ₂_b1 hβ₁_b2
    have hprod : (dot β₂ (bVec h₁) * dot β₁ (bVec h₂)) *
        (dot (lift h) T'.e_A * dot (lift h) T'.e_B) =
        T'.D ^ 2 * (dot (lift h) (bVec h₁) * dot (lift h) (bVec h₂)) := by
      linear_combination
        dot (lift h) T'.e_B * dot β₁ (bVec h₂) * hdA +
        T'.D * dot (lift h) (bVec h₁) * hdB
    have hle_rhs : T'.D ^ 2 * (dot (lift h) (bVec h₁) * dot (lift h) (bVec h₂)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hoppo_b
    nlinarith
  have hnotblem_T' : ¬ isBlemished T' := by
    rintro ⟨r, hrv, hrt', hrpl, hrneQ⟩
    have hr_tri : inTri T r := hinTri_sub r hrt'
    have hr_αl : dot T.α_l r ≠ 0 := mt T.dot_lift_p_l_eq_zero_iff.mpr hrpl
    set wr : Vec3 := normQ r
    have hwr_smul : wr = (T.D / dot T.α_l r) • r := rfl
    have hwr_c_ne : T.D / dot T.α_l r ≠ 0 := div_ne_zero T.D_ne_zero hr_αl
    have hwr_αl : dot T.α_l wr = T.D := by
      simp [wr, normQ]; exact div_mul_cancel₀ T.D hr_αl
    have hwr_cone' : inCone T' wr := by
      apply inCone_of_inTri_pos T' _ (by rw [hT'_αl, hwr_αl]; exact hD_pos)
      rwa [hwr_smul, inTri_smul_iff T' hwr_c_ne]
    set s₁ := dot β₁ wr / dot β₁ (bVec h₂)
    set s₂ := dot β₂ wr / dot β₂ (bVec h₁)
    have hs₁ : 0 ≤ s₁ := div_nonneg hwr_cone'.1 (le_of_lt hβ₁_b2)
    have hs₂ : 0 ≤ s₂ := div_nonneg hwr_cone'.2.1 (le_of_lt hβ₂_b1)
    have hwr_eq : wr = s₁ • bVec h₂ + s₂ • bVec h₁ + wStar := by
      have hex := hexpand_T' wr
      rw [hwr_αl, div_self T.D_ne_zero, one_smul] at hex
      exact hex
    have hs12_pos : 0 < s₁ + s₂ := by
      by_contra hle
      have hs₁0 : s₁ = 0 := by linarith
      have hs₂0 : s₂ = 0 := by linarith
      have hwr_w : wr = wStar := by rw [hwr_eq, hs₁0, hs₂0]; simp
      have hr_eq : r = qStar := by
        calc r = canon r := (canon_of_mem_vertices hrv).symm
          _ = canon wr := (canon_smul hwr_c_ne r).symm
          _ = canon wStar := by rw [hwr_w]
          _ = qStar := by rw [hwStar_smul, canon_smul hwStar_c_ne, canon_of_mem_vertices hqStar_v]
      rw [hcanon_eP_T'] at hrneQ
      exact hrneQ hr_eq
    have hheight_r : heightInv r = heightInv qStar + (s₁ + s₂) * T.D := by
      change dot T.α₁ wr + dot T.α₂ wr = dot T.α₁ wStar + dot T.α₂ wStar + (s₁ + s₂) * T.D
      rw [hwr_eq]
      simp [bVec]
      ring
    have hr_neP : r ≠ canon T.e_P := by
      intro hrP
      have hheight_P : heightInv (canon T.e_P) = 0 := by
        rcases canon_exists_smul T.e_P_ne_zero with ⟨c, _, hc⟩
        dsimp [heightInv, normQ]
        rw [hc]
        simp
      have hheight_qStar : heightInv qStar = (q₁ + q₂) * T.D := by
        change dot T.α₁ wStar + dot T.α₂ wStar = (q₁ + q₂) * T.D
        rw [hwStar_eq]; simp; ring
      rw [hrP, hheight_P, hheight_qStar] at hheight_r
      have h1 : 0 < (q₁ + q₂) * T.D := mul_pos hq12_pos hD_pos
      have h2 : 0 < (s₁ + s₂) * T.D := mul_pos hs12_pos hD_pos
      linarith
    have hr_Blem : r ∈ Blem := Finset.mem_filter.mpr ⟨hrv, hr_tri, hrpl, hr_neP⟩
    have hle_max := hqStar_max r hr_Blem
    have h2 : 0 < (s₁ + s₂) * T.D := mul_pos hs12_pos hD_pos
    linarith
  -- Endpoint non-equality helper for interior base points of T'
  have hend : ∀ u ∈ vertices S, inTri T' u → dot (lift p_l) u = 0 →
      u ≠ canon T'.e_A → u ≠ canon T'.e_B →
      u ≠ canon T.e_A ∧ u ≠ canon T.e_B := by
    intro u huv hut' hupl huneA' huneB'
    have hu_ne : u ≠ 0 := ne_zero_of_mem_vertices huv
    set w : Vec3 := if inCone T' u then u else -u
    have hw_cone' : inCone T' w := by
      dsimp [w]; split_ifs with h; exact h; exact hut'.resolve_left h
    have hw_ne : w ≠ 0 := by
      dsimp [w]; split_ifs <;> [exact hu_ne; exact neg_ne_zero.mpr hu_ne]
    have hw_canon : canon w = u := by
      dsimp [w]; split_ifs <;> simp [canon_of_mem_vertices huv]
    have hw_αl : dot T.α_l w = 0 := by
      have h0 : dot T.α_l u = 0 := T.dot_lift_p_l_eq_zero_iff.mp hupl
      dsimp [w]; split_ifs <;> simp [h0]
    have hw_eq : w = (dot β₁ w / dot β₁ (bVec h₂)) • bVec h₂ +
        (dot β₂ w / dot β₂ (bVec h₁)) • bVec h₁ := by
      have hex := hexpand_T' w
      rw [hw_αl, zero_div, zero_smul, add_zero] at hex
      exact hex
    have hw_β1_pos : 0 < dot β₁ w := by
      refine lt_of_le_of_ne hw_cone'.1 ?_
      intro h0
      have hd := T'.decomp w
      rw [hT'_α1, hT'_α2, hT'_αl, ← h0, hw_αl, zero_smul, zero_smul, zero_add, add_zero] at hd
      have hc_ne : dot β₂ w ≠ 0 := by
        intro h20; rw [h20, zero_smul] at hd; exact smul_vec3_ne_zero T'.D_ne_zero hw_ne hd
      have hcan : u = canon T'.e_A := by
        rw [← hw_canon, ← canon_smul T'.D_ne_zero w, hd, canon_smul hc_ne]
      exact huneA' hcan
    have hw_β2_pos : 0 < dot β₂ w := by
      refine lt_of_le_of_ne hw_cone'.2.1 ?_
      intro h0
      have hd := T'.decomp w
      rw [hT'_α1, hT'_α2, hT'_αl, ← h0, hw_αl, zero_smul, zero_smul, add_zero, add_zero] at hd
      have hc_ne : dot β₁ w ≠ 0 := by
        intro h10; rw [h10, zero_smul] at hd; exact smul_vec3_ne_zero T'.D_ne_zero hw_ne hd
      have hcan : u = canon T'.e_B := by
        rw [← hw_canon, ← canon_smul T'.D_ne_zero w, hd, canon_smul hc_ne]
      exact huneB' hcan
    set r₁ : ℝ := dot β₁ w / dot β₁ (bVec h₂)
    set r₂ : ℝ := dot β₂ w / dot β₂ (bVec h₁)
    have hr₁_pos : 0 < r₁ := div_pos hw_β1_pos hβ₁_b2
    have hr₂_pos : 0 < r₂ := div_pos hw_β2_pos hβ₂_b1
    have hw_eq' : w = r₁ • bVec h₂ + r₂ • bVec h₁ := hw_eq
    have hθ2_pos : 0 < θ h₂ := lt_of_le_of_lt (hθ_mem h₁ hh₁).1 hθ_lt
    have h1_θ1_pos : 0 < 1 - θ h₁ := by linarith [(hθ_mem h₂ hh₂).2]
    constructor
    · intro huA
      have hw_α1_pos : 0 < dot T.α₁ w := by
        rw [hw_eq']
        simp only [bVec, dot_add_right, dot_smul_right, Tri.dot_α₁_e_B, Tri.dot_α₁_e_A,
          mul_zero, add_zero]
        have ht1 : 0 < r₁ * (θ h₂ * T.D) := by positivity
        have ht2 : 0 ≤ r₂ * (θ h₁ * T.D) :=
          mul_nonneg (le_of_lt hr₂_pos) (mul_nonneg (hθ_mem h₁ hh₁).1 (le_of_lt hD_pos))
        linarith
      have huA_0 : dot T.α₁ w = 0 := by
        have h0 : dot T.α₁ u = 0 := by
          rw [huA]; rcases canon_exists_smul T.e_A_ne_zero with ⟨c, _, hc⟩; rw [hc]; simp
        dsimp [w]; split_ifs <;> simp [h0]
      linarith
    · intro huB
      have hw_α2_pos : 0 < dot T.α₂ w := by
        rw [hw_eq']
        simp only [bVec, dot_add_right, dot_smul_right, Tri.dot_α₂_e_B, Tri.dot_α₂_e_A,
          mul_zero, zero_add]
        have ht1 : 0 ≤ r₁ * ((1 - θ h₂) * T.D) :=
          mul_nonneg (le_of_lt hr₁_pos)
            (mul_nonneg (by linarith [(hθ_mem h₂ hh₂).2]) (le_of_lt hD_pos))
        have ht2 : 0 < r₂ * ((1 - θ h₁) * T.D) := by positivity
        linarith
      have huB_0 : dot T.α₂ w = 0 := by
        have h0 : dot T.α₂ u = 0 := by
          rw [huB]; rcases canon_exists_smul T.e_B_ne_zero with ⟨c, _, hc⟩; rw [hc]; simp
        dsimp [w]; split_ifs <;> simp [h0]
      linarith
  exact ⟨T', ⟨hwide_T', hnotblem_T'⟩, hcanon_eP_T' ▸ hqStar_v,
    hcanon_eP_T' ▸ hqStar_pl, hinTri_sub, hend⟩

theorem lemma_2_8 {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l)
    (hsol : isSolid T) (hbw : isBlemished T ∨ isWide T) :
    ∃ u ∈ ordVertices S, inTri T u ∧ u ≠ canon T.e_A ∧ u ≠ canon T.e_B ∧
      (dot (lift p_l) u = 0 ∨ isAttached S p_l u) := by
  by_cases hblem : isBlemished T
  · obtain ⟨T', hmin', _, hP_pl, hsub, hend⟩ := lemma_2_6 T hsol hblem
    rcases lemma_2_5 T' hmin' with hatt | ⟨u, hu_ord, hu_tri', hu_pl, hu_neA', hu_neB'⟩
    · have hP_tri' : inTri T' (canon T'.e_P) := by
        rw [inTri_canon_iff T' T'.e_P_ne_zero]; left
        exact ⟨by simp, by simp, le_of_lt (by simp [T'.D_pos])⟩
      refine ⟨canon T'.e_P, mem_ordVertices_iff.mpr hatt.1, hsub _ hP_tri', ?_, ?_, Or.inr hatt⟩
      · intro heq; rw [heq, T.canon_e_A_eq] at hP_pl
        exact hP_pl (by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero T.p₁_ne_p_l.symm)])
      · intro heq; rw [heq, T.canon_e_B_eq] at hP_pl
        exact hP_pl (by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero T.p₂_ne_p_l)])
    · rcases hend u (mem_ordVertices_iff.mp hu_ord).1 hu_tri' hu_pl hu_neA' hu_neB' with
        ⟨huneA, huneB⟩
      exact ⟨u, hu_ord, hsub u hu_tri', huneA, huneB, Or.inl hu_pl⟩
  · have hwide : isWide T := hbw.resolve_left hblem
    have hmin : isMinimal T := ⟨hwide, hblem⟩
    rcases lemma_2_5 T hmin with hatt | ⟨u, hu_ord, hu_tri, hu_pl, hu_neA, hu_neB⟩
    · refine ⟨canon T.e_P, mem_ordVertices_iff.mpr hatt.1, ?_, ?_, ?_, Or.inr hatt⟩
      · rw [inTri_canon_iff T T.e_P_ne_zero]; left
        exact ⟨by simp, by simp, le_of_lt (by simp [T.D_pos])⟩
      · intro heq
        rcases (canon_eq_iff T.e_P_ne_zero T.e_A_ne_zero).mp heq with ⟨c, _, hc⟩
        have h := congr_arg (dot T.α_l) hc
        rw [T.dot_α_l_e_P, dot_smul_right, T.dot_α_l_e_A, mul_zero] at h
        exact T.D_ne_zero h
      · intro heq
        rcases (canon_eq_iff T.e_P_ne_zero T.e_B_ne_zero).mp heq with ⟨c, _, hc⟩
        have h := congr_arg (dot T.α_l) hc
        rw [T.dot_α_l_e_P, dot_smul_right, T.dot_α_l_e_B, mul_zero] at h
        exact T.D_ne_zero h
    · exact ⟨u, hu_ord, hu_tri, hu_neA, hu_neB, Or.inl hu_pl⟩

/-! ### Line Types (μ, ν), Lemma 2.11, and ≤ 4 Attachment Bound -/

noncomputable def mu (S : Finset Pt2) (p_l : Pt2) : ℕ :=
  ((ordVertices S).filter (fun u => dot (lift p_l) u = 0)).card

noncomputable def nu (S : Finset Pt2) (p_l : Pt2) : ℕ :=
  ((ordVertices S).filter (fun u => isAttached S p_l u)).card

def isBadLine (S : Finset Pt2) (p_l : Pt2) : Prop :=
  mu S p_l = 2 ∧ nu S p_l = 0

theorem lemma_2_11 {S : Finset Pt2} {p_l : Pt2} {Q : Vec3}
    (T₁ T₂ : Tri S p_l)
    (hQ_ord : Q ∈ ordVertices S) (hQ_on : dot (lift p_l) Q = 0)
    (hsol₁ : isSolid T₁) (hbw₁ : isBlemished T₁ ∨ isWide T₁)
    (hsol₂ : isSolid T₂) (hbw₂ : isBlemished T₂ ∨ isWide T₂)
    (hQ₁ : inTri T₁ Q → Q = canon T₁.e_A ∨ Q = canon T₁.e_B)
    (hQ₂ : inTri T₂ Q → Q = canon T₂.e_A ∨ Q = canon T₂.e_B)
    (hdisj : ∀ u, inTri T₁ u → inTri T₂ u → dot (lift p_l) u = 0 →
      u = canon T₁.e_A ∨ u = canon T₁.e_B ∨ u = canon T₂.e_A ∨ u = canon T₂.e_B) :
    ¬ isBadLine S p_l := by
  rintro ⟨hmu2, hnu0⟩
  obtain ⟨R₁, hR₁_ord, hR₁_tri, hR₁_neA, hR₁_neB, hR₁_case⟩ := lemma_2_8 T₁ hsol₁ hbw₁
  obtain ⟨R₂, hR₂_ord, hR₂_tri, hR₂_neA, hR₂_neB, hR₂_case⟩ := lemma_2_8 T₂ hsol₂ hbw₂
  have hnu_empty : ∀ u ∈ ordVertices S, ¬ isAttached S p_l u := by
    intro u hu hatt
    have hmem : u ∈ (ordVertices S).filter (fun u => isAttached S p_l u) :=
      Finset.mem_filter.mpr ⟨hu, hatt⟩
    have hpos : 0 < nu S p_l := Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  have hR₁_on : dot (lift p_l) R₁ = 0 := hR₁_case.resolve_right (hnu_empty R₁ hR₁_ord)
  have hR₂_on : dot (lift p_l) R₂ = 0 := hR₂_case.resolve_right (hnu_empty R₂ hR₂_ord)
  have hR₁_neQ : R₁ ≠ Q := by
    intro rfl
    rcases hQ₁ hR₁_tri with h | h
    · exact hR₁_neA h
    · exact hR₁_neB h
  have hR₂_neQ : R₂ ≠ Q := by
    intro rfl
    rcases hQ₂ hR₂_tri with h | h
    · exact hR₂_neA h
    · exact hR₂_neB h
  have hR₁_neR₂ : R₁ ≠ R₂ := by
    intro heq
    subst heq
    rcases hdisj R₁ hR₁_tri hR₂_tri hR₁_on with h | h | h | h
    · exact hR₁_neA h
    · exact hR₁_neB h
    · exact hR₂_neA h
    · exact hR₂_neB h
  set ordOn := (ordVertices S).filter (fun u => dot (lift p_l) u = 0)
  have hsub : ({Q, R₁, R₂} : Finset Vec3) ⊆ ordOn := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hQ_ord, hQ_on⟩
    · exact Finset.mem_filter.mpr ⟨hR₁_ord, hR₁_on⟩
    · exact Finset.mem_filter.mpr ⟨hR₂_ord, hR₂_on⟩
  have hcard3 : ({Q, R₁, R₂} : Finset Vec3).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hR₁_neQ.symm, hR₂_neQ.symm]),
        Finset.card_pair hR₁_neR₂]
  have hge3 : 3 ≤ mu S p_l := by
    change 3 ≤ ordOn.card
    rw [← hcard3]
    exact Finset.card_le_card hsub
  omega

/-! ### Symmetry of Minimal Triangles (Swapping p₁ and p₂) & ≤ 4 Attached Lines -/

def Tri.swap {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) : Tri S p_l where
  p₁ := T.p₂
  p₂ := T.p₁
  hp₁ := T.hp₂
  hp₂ := T.hp₁
  hp_l := T.hp_l
  α₁ := -T.α₂
  α₂ := -T.α₁
  α_l := -T.α_l
  hα₁ := by rcases T.hα₂ with h | h <;> [right; left] <;> simp [h]
  hα₂ := by rcases T.hα₁ with h | h <;> [right; left] <;> simp [h]
  hα_l := by rcases T.hα_l with h | h <;> [right; left] <;> simp [h]
  hdet := by
    have : dot (cross (-T.α₂) (-T.α₁)) (-T.α_l) = dot (cross T.α₁ T.α₂) T.α_l := by
      simp [cross_anticomm T.α₂ T.α₁]
    rw [this]; exact T.hdet

lemma swap_e_P {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) :
    T.swap.e_P = -T.e_P := by
  dsimp [Tri.swap, Tri.e_P]; simp [cross_anticomm T.α₂ T.α₁]

lemma swap_e_A {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) :
    T.swap.e_A = -T.e_B := by
  dsimp [Tri.swap, Tri.e_A, Tri.e_B]; simp [cross_anticomm T.α_l T.α₂]

lemma swap_e_B {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) :
    T.swap.e_B = -T.e_A := by
  dsimp [Tri.swap, Tri.e_B, Tri.e_A]; simp [cross_anticomm T.α₁ T.α_l]

lemma swap_inTri {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l) (u : Vec3) :
    inTri T.swap u ↔ inTri T u := by
  simp only [inTri, inCone, Tri.swap, dot_neg_left, dot_neg_right, neg_neg]
  tauto

lemma swap_isMinimal {S : Finset Pt2} {p_l : Pt2} (T : Tri S p_l)
    (hmin : isMinimal T) : isMinimal T.swap := by
  refine ⟨?_, ?_⟩
  · intro h hhS hhpl hhP
    rw [swap_e_P, dot_neg_right, neg_eq_zero] at hhP
    rw [swap_e_A, swap_e_B, dot_neg_right, dot_neg_right]
    have hw := hmin.1 h hhS hhpl hhP
    linarith
  · rintro ⟨q, hqv, hqt, hqpl, hqne⟩
    rw [swap_inTri] at hqt
    rw [swap_e_P, canon_neg] at hqne
    exact hmin.2 ⟨q, hqv, hqt, hqpl, hqne⟩

theorem attached_card_le_four {S : Finset Pt2} {u : Vec3} (hu : isOrdinary S u) :
    (S.filter (fun p_l => isAttached S p_l u)).card ≤ 4 := by
  rcases Finset.card_eq_two.mp hu.2 with ⟨q₁, q₂, hq12, hinc_eq⟩
  have hq₁_in : q₁ ∈ incLines S u := hinc_eq ▸ Finset.mem_insert_self q₁ {q₂}
  have hq₂_in : q₂ ∈ incLines S u :=
    hinc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
  have hq₁S : q₁ ∈ S := (Finset.mem_filter.mp hq₁_in).1
  have hq₂S : q₂ ∈ S := (Finset.mem_filter.mp hq₂_in).1
  have h_norm : ∀ p_l ∈ S.filter (fun p_l => isAttached S p_l u),
      ∃ s : Bool × Bool, ∃ T : Tri S p_l,
        T.p₁ = q₁ ∧ T.p₂ = q₂ ∧
        T.α₁ = (if s.1 then lift q₁ else -lift q₁) ∧
        T.α₂ = (if s.2 then lift q₂ else -lift q₂) ∧
        canon T.e_P = u ∧ isMinimal T := by
    intro p_l hp_l
    rcases (Finset.mem_filter.mp hp_l).2.2.2 with ⟨T₀, hT₀P, hT₀min⟩
    have hp₁_inc : T₀.p₁ ∈ incLines S u := by
      rw [← hT₀P]; simp [incLines, T₀.hp₁, dot_canon_eq_zero_iff T₀.e_P_ne_zero,
        T₀.dot_lift_p₁_eq_zero_iff]
    have hp₂_inc : T₀.p₂ ∈ incLines S u := by
      rw [← hT₀P]; simp [incLines, T₀.hp₂, dot_canon_eq_zero_iff T₀.e_P_ne_zero,
        T₀.dot_lift_p₂_eq_zero_iff]
    rw [hinc_eq] at hp₁_inc hp₂_inc
    have hT_aligned : ∃ T : Tri S p_l, T.p₁ = q₁ ∧ T.p₂ = q₂ ∧ canon T.e_P = u ∧ isMinimal T := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁_inc hp₂_inc
      rcases hp₁_inc with hp1q1 | hp1q2 <;> rcases hp₂_inc with hp2q1 | hp2q2
      · exfalso; exact T₀.p₁_ne_p₂ (hp1q1.trans hp2q1.symm)
      · exact ⟨T₀, hp1q1, hp2q2, hT₀P, hT₀min⟩
      · refine ⟨T₀.swap, hp2q1, hp1q2, ?_, swap_isMinimal T₀ hT₀min⟩
        rw [swap_e_P, canon_neg, hT₀P]
      · exfalso; exact T₀.p₁_ne_p₂ (hp1q2.trans hp2q2.symm)
    rcases hT_aligned with ⟨T, hp1, hp2, hTP, hTmin⟩
    subst hp1; subst hp2
    rcases T.hα₁ with h1 | h1 <;> rcases T.hα₂ with h2 | h2
    · exact ⟨(true, true), T, rfl, rfl, by simp [h1], by simp [h2], hTP, hTmin⟩
    · exact ⟨(true, false), T, rfl, rfl, by simp [h1], by simp [h2], hTP, hTmin⟩
    · exact ⟨(false, true), T, rfl, rfl, by simp [h1], by simp [h2], hTP, hTmin⟩
    · exact ⟨(false, false), T, rfl, rfl, by simp [h1], by simp [h2], hTP, hTmin⟩
  have h_nonneg : ∀ {p_l p_l' : Pt2} (T : Tri S p_l) (T' : Tri S p_l'),
      p_l ≠ p_l' → T.p₁ = q₁ → T.p₂ = q₂ → T'.p₁ = q₁ → T'.p₂ = q₂ →
      T.α₁ = T'.α₁ → T.α₂ = T'.α₂ → canon T.e_P = u → isMinimal T →
      0 ≤ dot T'.α_l T.e_A ∧ 0 ≤ dot T'.α_l T.e_B := by
    intro p_l p_l' T T' _ hp1 hp2 hp1' hp2' hα1 hα2 _ hTmin
    have hD_pos := T.D_pos
    have hP_eq : T'.e_P = T.e_P := by dsimp [Tri.e_P]; rw [hα1, hα2]
    have hd'_pos : 0 < dot T'.α_l T.e_P := by
      rw [← hP_eq, T'.dot_α_l_e_P]; exact T'.D_pos
    have hpl'_ne_q1 : p_l' ≠ q₁ := by rw [← hp1']; exact T'.p₁_ne_p_l.symm
    have hpl'_ne_q2 : p_l' ≠ q₂ := by rw [← hp2']; exact T'.p₂_ne_p_l.symm
    constructor
    · by_contra hlt
      push Not at hlt
      set z : Vec3 := dot T'.α_l T.e_P • T.e_A + (-dot T'.α_l T.e_A) • T.e_P
      have hz_α₁ : dot T.α₁ z = 0 := by simp [z]
      have hz_α₂ : dot T.α₂ z = dot T'.α_l T.e_P * T.D := by simp [z]
      have hz_α_l : dot T.α_l z = (-dot T'.α_l T.e_A) * T.D := by simp [z]
      have hz_ne : z ≠ 0 := by
        intro h0; have : dot T.α₂ z = 0 := by simp [h0]
        rw [hz_α₂] at this; nlinarith
      have hz_p₁ : dot (lift q₁) z = 0 := by
        rw [← hp1]; exact T.dot_lift_p₁_eq_zero_iff.mpr hz_α₁
      have hz_pl' : dot (lift p_l') z = 0 := by
        rw [T'.dot_lift_p_l_eq_zero_iff]; simp [z]; ring
      apply hTmin.2
      refine ⟨canon z, ?_, ?_, ?_, ?_⟩
      · rw [canon_eq_lineVert_of_ortho hpl'_ne_q1.symm hz_ne hz_p₁ hz_pl']
        exact lineVert_mem_vertices hq₁S T'.hp_l hpl'_ne_q1.symm
      · rw [inTri_canon_iff T hz_ne]; left
        exact ⟨by rw [hz_α₁], by rw [hz_α₂]; positivity,
               by rw [hz_α_l]; exact mul_nonneg (by linarith) (le_of_lt hD_pos)⟩
      · rw [ne_eq, dot_canon_eq_zero_iff hz_ne, T.dot_lift_p_l_eq_zero_iff, hz_α_l]
        exact mul_ne_zero (by linarith) T.D_ne_zero
      · intro heq
        rcases (canon_eq_iff hz_ne T.e_P_ne_zero).mp heq with ⟨c, _, hcz⟩
        have h2 := congr_arg (dot T.α₂) hcz
        rw [hz_α₂, dot_smul_right, T.dot_α₂_e_P, mul_zero] at h2; nlinarith
    · by_contra hlt
      push Not at hlt
      set z : Vec3 := dot T'.α_l T.e_P • T.e_B + (-dot T'.α_l T.e_B) • T.e_P
      have hz_α₁ : dot T.α₁ z = dot T'.α_l T.e_P * T.D := by simp [z]
      have hz_α₂ : dot T.α₂ z = 0 := by simp [z]
      have hz_α_l : dot T.α_l z = (-dot T'.α_l T.e_B) * T.D := by simp [z]
      have hz_ne : z ≠ 0 := by
        intro h0; have : dot T.α₁ z = 0 := by simp [h0]
        rw [hz_α₁] at this; nlinarith
      have hz_p₂ : dot (lift q₂) z = 0 := by
        rw [← hp2]; exact T.dot_lift_p₂_eq_zero_iff.mpr hz_α₂
      have hz_pl' : dot (lift p_l') z = 0 := by
        rw [T'.dot_lift_p_l_eq_zero_iff]; simp [z]; ring
      apply hTmin.2
      refine ⟨canon z, ?_, ?_, ?_, ?_⟩
      · rw [canon_eq_lineVert_of_ortho hpl'_ne_q2.symm hz_ne hz_p₂ hz_pl']
        exact lineVert_mem_vertices hq₂S T'.hp_l hpl'_ne_q2.symm
      · rw [inTri_canon_iff T hz_ne]; left
        exact ⟨by rw [hz_α₁]; positivity, by rw [hz_α₂],
               by rw [hz_α_l]; exact mul_nonneg (by linarith) (le_of_lt hD_pos)⟩
      · rw [ne_eq, dot_canon_eq_zero_iff hz_ne, T.dot_lift_p_l_eq_zero_iff, hz_α_l]
        exact mul_ne_zero (by linarith) T.D_ne_zero
      · intro heq
        rcases (canon_eq_iff hz_ne T.e_P_ne_zero).mp heq with ⟨c, _, hcz⟩
        have h1 := congr_arg (dot T.α₁) hcz
        rw [hz_α₁, dot_smul_right, T.dot_α₁_e_P, mul_zero] at h1; nlinarith
  set Att := S.filter (fun p_l => isAttached S p_l u)
  let sectorOf : Pt2 → Bool × Bool := fun p_l =>
    if h : p_l ∈ Att then (h_norm p_l h).choose else (false, false)
  have hinj : Set.InjOn sectorOf (Att : Set Pt2) := by
    intro p_l hp_l p_l' hp_l' heq
    have hp : p_l ∈ Att := Finset.mem_coe.mp hp_l
    have hp' : p_l' ∈ Att := Finset.mem_coe.mp hp_l'
    by_contra hne
    dsimp [sectorOf] at heq
    rw [dif_pos hp, dif_pos hp'] at heq
    rcases (h_norm p_l hp).choose_spec with ⟨T, hp1, hp2, hα1, hα2, hTP, hTmin⟩
    rcases (h_norm p_l' hp').choose_spec with ⟨T', hp1', hp2', hα1', hα2', hTP', hTmin'⟩
    have hα1_eq : T.α₁ = T'.α₁ := by rw [hα1, hα1', heq]
    have hα2_eq : T.α₂ = T'.α₂ := by rw [hα2, hα2', heq]
    rcases h_nonneg T T' hne hp1 hp2 hp1' hp2' hα1_eq hα2_eq hTP hTmin with ⟨hA_nn, hB_nn⟩
    rcases h_nonneg T' T (Ne.symm hne) hp1' hp2' hp1 hp2 hα1_eq.symm hα2_eq.symm hTP' hTmin' with
      ⟨hA'_nn, hB'_nn⟩
    have hantiA : dot T.α_l T'.e_A = -dot T'.α_l T.e_A := by
      dsimp [Tri.e_A]; rw [← hα1_eq]; simp [dot, cross]; ring
    have hantiB : dot T.α_l T'.e_B = -dot T'.α_l T.e_B := by
      dsimp [Tri.e_B]; rw [← hα2_eq]; simp [dot, cross]; ring
    have hA0 : dot T'.α_l T.e_A = 0 := by linarith
    have hB0 : dot T'.α_l T.e_B = 0 := by linarith
    have hcov := T.decomp_covec T'.α_l
    rw [hA0, hB0, zero_smul, zero_smul, zero_add, zero_add] at hcov
    rcases T'.hα_l with h | h
    · rw [h] at hcov
      exact hne (eq_of_smul_lift_pm T.hα_l T.D_ne_zero hcov).symm
    · have hcov' : (-T.D) • lift p_l' = dot (-lift p_l') T.e_P • T.α_l := by
        rw [h] at hcov
        ext i; have hi := congr_fun hcov i; simp at hi ⊢; linarith
      exact hne (eq_of_smul_lift_pm T.hα_l (neg_ne_zero.mpr T.D_ne_zero) hcov').symm
  calc Att.card = (Att.image sectorOf).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Bool × Bool)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 4 := by decide

theorem sum_mu_eq_two_mul_ord (S : Finset Pt2) :
    ∑ p ∈ S, mu S p = 2 * (ordVertices S).card := by
  unfold mu
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ u ∈ ordVertices S, (∑ p ∈ S, if dot (lift p) u = 0 then 1 else 0) = 2 := by
    intro u hu
    rw [← Finset.card_filter]
    exact (mem_ordVertices_iff.mp hu).2
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_nu_le_four_mul_ord (S : Finset Pt2) :
    ∑ p ∈ S, nu S p ≤ 4 * (ordVertices S).card := by
  unfold nu
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hle : ∀ u ∈ ordVertices S,
      (∑ p ∈ S, if isAttached S p u then 1 else 0) ≤ 4 := by
    intro u hu
    rw [← Finset.card_filter]
    exact attached_card_le_four (mem_ordVertices_iff.mp hu)
  calc ∑ y ∈ ordVertices S, ∑ x ∈ S, (if isAttached S x y then 1 else 0)
      ≤ ∑ _y ∈ ordVertices S, 4 := Finset.sum_le_sum hle
    _ = 4 * (ordVertices S).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_mu_add_nu_le_six_mul_ord (S : Finset Pt2) :
    ∑ p ∈ S, (mu S p + nu S p) ≤ 6 * (ordVertices S).card := by
  rw [Finset.sum_add_distrib, sum_mu_eq_two_mul_ord]
  have h4 := sum_nu_le_four_mul_ord S
  omega

/-! ### Step 3: Kelly–Moser / Kelly–Rottenberg Weight Bound (`w₁(l) ≥ 3` if `T(l) ≠ (2, 0)`) -/

noncomputable def offVerts (S : Finset Pt2) (p_l : Pt2) : Finset Vec3 :=
  (vertices S).filter (fun u => dot (lift p_l) u ≠ 0)

noncomputable def projL (p_l : Pt2) (u : Vec3) : Vec3 :=
  (dot (lift p_l) u)⁻¹ • u

lemma dot_lift_projL {p_l : Pt2} {u : Vec3} (hu : dot (lift p_l) u ≠ 0) :
    dot (lift p_l) (projL p_l u) = 1 := by
  dsimp [projL]; rw [dot_smul_right, inv_mul_cancel₀ hu]

lemma canon_projL {S : Finset Pt2} {p_l : Pt2} {u : Vec3} (hu : u ∈ offVerts S p_l) :
    canon (projL p_l u) = u := by
  rcases Finset.mem_filter.mp hu with ⟨huv, hpl⟩
  dsimp [projL]
  rw [canon_smul (inv_ne_zero hpl), canon_of_mem_vertices huv]

lemma projL_injOn {S : Finset Pt2} {p_l : Pt2} :
    Set.InjOn (projL p_l) (offVerts S p_l : Set Vec3) := by
  intro u₁ hu₁ u₂ hu₂ heq
  rw [← canon_projL (Finset.mem_coe.mp hu₁), ← canon_projL (Finset.mem_coe.mp hu₂), heq]

lemma collinear_of_forall_dot_eq_zero {A : Finset Pt2} {d : Vec3}
    (hd : d ≠ 0) (hall : ∀ p ∈ A, dot (lift p) d = 0) :
    Collinear ℝ (A : Set Pt2) := by
  by_contra hnc
  rcases exists_dot_ne_zero_of_not_collinear hnc hd with ⟨p, hp, hne⟩
  exact hne (hall p hp)

theorem exists_offVert_not_ortho {S : Finset Pt2} {p_l : Pt2}
    (hnc : ¬ Collinear ℝ (S : Set Pt2))
    (hnnp : ¬ IsNearPencil S)
    (hp_l : p_l ∈ S)
    {v_t : Vec3} (hvt : cross v_t (lift p_l) ≠ 0) :
    ∃ u ∈ offVerts S p_l, dot v_t u ≠ 0 := by
  by_contra hall
  push Not at hall
  set d_t := cross v_t (lift p_l)
  have hdt_ne : d_t ≠ 0 := hvt
  have hvt_ne : v_t ≠ 0 := fun h0 => by simp [d_t, h0] at hdt_ne
  set P_par := (S.erase p_l).filter (fun h => dot (lift h) d_t = 0)
  set P_trans := (S.erase p_l).filter (fun h => dot (lift h) d_t ≠ 0)
  have hP_trans_ge2 : 2 ≤ P_trans.card := by
    by_contra hlt
    have hle1 : P_trans.card ≤ 1 := by omega
    interval_cases hc : P_trans.card
    · have hemp : P_trans = ∅ := Finset.card_eq_zero.mp hc
      apply hnc
      apply collinear_of_forall_dot_eq_zero hdt_ne
      intro p hp
      by_cases hppl : p = p_l
      · subst hppl; simp [d_t]
      · by_contra hne0
        have hp_in : p ∈ P_trans :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hppl, hp⟩, hne0⟩
        rw [hemp] at hp_in; exact Finset.notMem_empty p hp_in
    · rcases Finset.card_eq_one.mp hc with ⟨q₀, hq₀_eq⟩
      have hq₀_in : q₀ ∈ P_trans := hq₀_eq ▸ Finset.mem_singleton_self q₀
      have hq₀S : q₀ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₀_in).1).2
      apply hnnp
      refine ⟨q₀, hq₀S, collinear_of_forall_dot_eq_zero hdt_ne ?_⟩
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hpq₀, hpS⟩
      by_cases hppl : p = p_l
      · subst hppl; simp [d_t]
      · by_contra hne0
        have hp_in : p ∈ P_trans :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hppl, hpS⟩, hne0⟩
        rw [hq₀_eq, Finset.mem_singleton] at hp_in
        exact hpq₀ hp_in
  have htrans_not_prop_vt : ∀ h ∈ P_trans, cross (lift h) v_t ≠ 0 := by
    intro h hh h0
    rcases (cross_eq_zero_iff hvt_ne).mp (by rw [cross_anticomm] at h0; exact neg_eq_zero.mp h0)
      with ⟨c, hc⟩
    have hdt0 : dot (lift h) d_t = 0 := by rw [hc]; simp [d_t]
    exact (Finset.mem_filter.mp hh).2 hdt0
  by_cases hex_nonpar : ∃ h₁ ∈ P_trans, ∃ h₂ ∈ P_trans,
      h₁ ≠ h₂ ∧ dot (lift p_l) (lineVert h₁ h₂) ≠ 0
  · rcases hex_nonpar with ⟨h₁, hh₁, h₂, hh₂, hh12, hu12_off⟩
    have hh₁S : h₁ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp hh₁).1).2
    have hh₂S : h₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp hh₂).1).2
    set u₁₂ := lineVert h₁ h₂
    have hu12_mem : u₁₂ ∈ offVerts S p_l :=
      Finset.mem_filter.mpr ⟨lineVert_mem_vertices hh₁S hh₂S hh12, hu12_off⟩
    have hvtu12 : dot v_t u₁₂ = 0 := hall u₁₂ hu12_mem
    have hu12_ne : u₁₂ ≠ 0 := lineVert_ne_zero hh12
    apply hnnp
    refine ⟨p_l, hp_l, collinear_of_forall_dot_eq_zero hu12_ne ?_⟩
    intro h₃ hh₃
    rcases Finset.mem_erase.mp hh₃ with ⟨hh₃pl, hh₃S⟩
    by_cases hh₃1 : h₃ = h₁
    · subst hh₃1; simp [u₁₂, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh12)]
    · by_cases hh₃2 : h₃ = h₂
      · subst hh₃2; simp [u₁₂, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh12)]
      · have hor_off : dot (lift p_l) (lineVert h₁ h₃) ≠ 0 ∨
            dot (lift p_l) (lineVert h₂ h₃) ≠ 0 := by
          by_contra hboth
          push Not at hboth
          have hc1 : lineVert p_l h₃ = lineVert h₁ h₃ := by
            symm
            rw [← canon_lineVert h₁ h₃]
            apply canon_eq_lineVert_of_ortho hh₃pl.symm (lineVert_ne_zero (Ne.symm hh₃1)) hboth.1
            simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hh₃1))]
          have hc2 : lineVert p_l h₃ = lineVert h₂ h₃ := by
            symm
            rw [← canon_lineVert h₂ h₃]
            apply canon_eq_lineVert_of_ortho hh₃pl.symm (lineVert_ne_zero (Ne.symm hh₃2)) hboth.2
            simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hh₃2))]
          have hp_on_12 : dot (lift h₁) (lineVert p_l h₃) = 0 ∧
              dot (lift h₂) (lineVert p_l h₃) = 0 := by
            constructor
            · rw [hc1]; simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hh₃1))]
            · rw [hc2]; simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hh₃2))]
          have heq12 : lineVert p_l h₃ = u₁₂ := by
            rw [← canon_lineVert p_l h₃]
            exact canon_eq_lineVert_of_ortho hh12 (lineVert_ne_zero hh₃pl.symm) hp_on_12.1 hp_on_12.2
          apply hu12_off
          rw [← heq12]
          simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh₃pl.symm)]
        rcases hor_off with hoff1 | hoff2
        · set u₁₃ := lineVert h₁ h₃
          have hu13_mem : u₁₃ ∈ offVerts S p_l :=
            Finset.mem_filter.mpr ⟨lineVert_mem_vertices hh₁S hh₃S (Ne.symm hh₃1), hoff1⟩
          have hvtu13 : dot v_t u₁₃ = 0 := hall u₁₃ hu13_mem
          have hcr1 : cross (lift h₁) v_t ≠ 0 := htrans_not_prop_vt h₁ hh₁
          have hb1 : cross u₁₂ (cross (lift h₁) v_t) = 0 := by
            rw [cross_bac_cab, dot_comm u₁₂ v_t, hvtu12, dot_comm u₁₂ (lift h₁)]
            simp [u₁₂, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh12)]
          have hb2 : cross u₁₃ (cross (lift h₁) v_t) = 0 := by
            rw [cross_bac_cab, dot_comm u₁₃ v_t, hvtu13, dot_comm u₁₃ (lift h₁)]
            simp [u₁₃, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hh₃1))]
          rcases (cross_eq_zero_iff hu12_ne).mp hb1 with ⟨c₁, hc₁⟩
          rcases (cross_eq_zero_iff (lineVert_ne_zero (Ne.symm hh₃1))).mp hb2 with ⟨c₂, hc₂⟩
          have hc₁_ne : c₁ ≠ 0 := fun h0 => by rw [h0, zero_smul] at hc₁; exact hcr1 hc₁
          have hu_eq : u₁₂ = (c₁⁻¹ * c₂) • u₁₃ := by
            calc u₁₂ = c₁⁻¹ • (c₁ • u₁₂) := by rw [inv_smul_smul₀ hc₁_ne]
              _ = c₁⁻¹ • (c₂ • u₁₃) := by rw [← hc₁, ← hc₂]
              _ = (c₁⁻¹ * c₂) • u₁₃ := by rw [smul_smul]
          rw [hu_eq, dot_smul_right]
          simp [u₁₃, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hh₃1))]
        · set u₂₃ := lineVert h₂ h₃
          have hu23_mem : u₂₃ ∈ offVerts S p_l :=
            Finset.mem_filter.mpr ⟨lineVert_mem_vertices hh₂S hh₃S (Ne.symm hh₃2), hoff2⟩
          have hvtu23 : dot v_t u₂₃ = 0 := hall u₂₃ hu23_mem
          have hcr2 : cross (lift h₂) v_t ≠ 0 := htrans_not_prop_vt h₂ hh₂
          have hb1 : cross u₁₂ (cross (lift h₂) v_t) = 0 := by
            rw [cross_bac_cab, dot_comm u₁₂ v_t, hvtu12, dot_comm u₁₂ (lift h₂)]
            simp [u₁₂, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh12)]
          have hb2 : cross u₂₃ (cross (lift h₂) v_t) = 0 := by
            rw [cross_bac_cab, dot_comm u₂₃ v_t, hvtu23, dot_comm u₂₃ (lift h₂)]
            simp [u₂₃, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hh₃2))]
          rcases (cross_eq_zero_iff hu12_ne).mp hb1 with ⟨c₁, hc₁⟩
          rcases (cross_eq_zero_iff (lineVert_ne_zero (Ne.symm hh₃2))).mp hb2 with ⟨c₂, hc₂⟩
          have hc₁_ne : c₁ ≠ 0 := fun h0 => by rw [h0, zero_smul] at hc₁; exact hcr2 hc₁
          have hu_eq : u₁₂ = (c₁⁻¹ * c₂) • u₂₃ := by
            calc u₁₂ = c₁⁻¹ • (c₁ • u₁₂) := by rw [inv_smul_smul₀ hc₁_ne]
              _ = c₁⁻¹ • (c₂ • u₂₃) := by rw [← hc₁, ← hc₂]
              _ = (c₁⁻¹ * c₂) • u₂₃ := by rw [smul_smul]
          rw [hu_eq, dot_smul_right]
          simp [u₂₃, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hh₃2))]
  · push Not at hex_nonpar
    obtain ⟨h₁, hh₁, h₂, hh₂, hh12⟩ := Finset.one_lt_card.mp hP_trans_ge2
    have hh₁_er : h₁ ∈ S.erase p_l := (Finset.mem_filter.mp hh₁).1
    have hh₂_er : h₂ ∈ S.erase p_l := (Finset.mem_filter.mp hh₂).1
    have hh₁pl : h₁ ≠ p_l := (Finset.mem_erase.mp hh₁_er).1
    have hh₁S : h₁ ∈ S := (Finset.mem_erase.mp hh₁_er).2
    have hh₂S : h₂ ∈ S := (Finset.mem_erase.mp hh₂_er).2
    set d' := cross (lift h₁) (lift p_l)
    have hd'_ne : d' ≠ 0 := cross_lift_ne_zero hh₁pl
    have htrans_d' : ∀ h ∈ P_trans, dot (lift h) d' = 0 := by
      intro h hh
      by_cases hhh₁ : h = h₁
      · subst hhh₁; simp [d']
      · have hoff0 := hex_nonpar h₁ hh₁ h hh (Ne.symm hhh₁)
        have hcan : canon d' = lineVert h₁ h := by
          have h1 : canon d' = lineVert h₁ p_l := rfl
          have h2 : lineVert h₁ p_l = lineVert h₁ h := by
            symm
            rw [← canon_lineVert h₁ h]
            apply canon_eq_lineVert_of_ortho hh₁pl (lineVert_ne_zero (Ne.symm hhh₁)) _ hoff0
            simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hhh₁))]
          exact h1.trans h2
        have h0 : dot (lift h) (canon d') = 0 := by
          rw [hcan]; simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero (Ne.symm hhh₁))]
        exact (dot_canon_eq_zero_iff hd'_ne).mp h0
    have hP_par_ge2 : 2 ≤ P_par.card := by
      by_contra hlt
      have hle1 : P_par.card ≤ 1 := by omega
      interval_cases hc : P_par.card
      · have hemp : P_par = ∅ := Finset.card_eq_zero.mp hc
        apply hnc
        apply collinear_of_forall_dot_eq_zero hd'_ne
        intro p hp
        by_cases hppl : p = p_l
        · subst hppl; simp [d']
        · by_cases hp_dt : dot (lift p) d_t = 0
          · have hp_in : p ∈ P_par :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hppl, hp⟩, hp_dt⟩
            rw [hemp] at hp_in; exact False.elim (Finset.notMem_empty p hp_in)
          · exact htrans_d' p (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hppl, hp⟩, hp_dt⟩)
      · rcases Finset.card_eq_one.mp hc with ⟨m₀, hm₀_eq⟩
        have hm₀_in : m₀ ∈ P_par := hm₀_eq ▸ Finset.mem_singleton_self m₀
        have hm₀S : m₀ ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp hm₀_in).1).2
        apply hnnp
        refine ⟨m₀, hm₀S, collinear_of_forall_dot_eq_zero hd'_ne ?_⟩
        intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hpm₀, hpS⟩
        by_cases hppl : p = p_l
        · subst hppl; simp [d']
        · by_cases hp_dt : dot (lift p) d_t = 0
          · have hp_in : p ∈ P_par :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hppl, hpS⟩, hp_dt⟩
            rw [hm₀_eq, Finset.mem_singleton] at hp_in
            exact False.elim (hpm₀ hp_in)
          · exact htrans_d' p (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hppl, hpS⟩, hp_dt⟩)
    obtain ⟨m_a, hm_a, m_b, hm_b, hmab⟩ := Finset.one_lt_card.mp hP_par_ge2
    have hex_m : ∃ m ∈ P_par, cross (lift m) v_t ≠ 0 := by
      by_cases ha : cross (lift m_a) v_t ≠ 0
      · exact ⟨m_a, hm_a, ha⟩
      · push Not at ha
        refine ⟨m_b, hm_b, ?_⟩
        intro hb
        rcases (cross_eq_zero_iff hvt_ne).mp (by rw [cross_anticomm] at ha; exact neg_eq_zero.mp ha)
          with ⟨ca, hca⟩
        rcases (cross_eq_zero_iff hvt_ne).mp (by rw [cross_anticomm] at hb; exact neg_eq_zero.mp hb)
          with ⟨cb, hcb⟩
        have hcb_ne : cb ≠ 0 := fun h0 => by rw [h0, zero_smul] at hcb; exact lift_ne_zero m_b hcb
        have heq_ab : cb • lift m_a = ca • lift m_b := by
          rw [hca, hcb, smul_smul, smul_smul, mul_comm]
        exact hmab (eq_of_smul_lift_pm (Or.inl rfl) hcb_ne heq_ab)
    rcases hex_m with ⟨m, hm, hmvt⟩
    have hm_er : m ∈ S.erase p_l := (Finset.mem_filter.mp hm).1
    have hmpl : m ≠ p_l := (Finset.mem_erase.mp hm_er).1
    have hmS : m ∈ S := (Finset.mem_erase.mp hm_er).2
    have hm_dt : dot (lift m) d_t = 0 := (Finset.mem_filter.mp hm).2
    have hm_off : ∀ h ∈ P_trans, h ≠ m ∧ dot (lift p_l) (lineVert m h) ≠ 0 := by
      intro h hh
      have hh_dt : dot (lift h) d_t ≠ 0 := (Finset.mem_filter.mp hh).2
      have hhm : h ≠ m := fun he => by subst he; exact hh_dt hm_dt
      refine ⟨hhm, ?_⟩
      intro hpl0
      have hcan1 : canon d_t = lineVert p_l m :=
        canon_eq_lineVert_of_ortho hmpl.symm hdt_ne (by simp [d_t]) hm_dt
      have hcan2 : lineVert m h = lineVert p_l m := by
        rw [← canon_lineVert m h]
        apply canon_eq_lineVert_of_ortho hmpl.symm (lineVert_ne_zero hhm.symm) hpl0
        simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hhm.symm)]
      have hh0 : dot (lift h) (canon d_t) = 0 := by
        rw [hcan1, ← hcan2]
        simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hhm.symm)]
      exact hh_dt ((dot_canon_eq_zero_iff hdt_ne).mp hh0)
    rcases hm_off h₁ hh₁ with ⟨hh₁m, hoff1⟩
    rcases hm_off h₂ hh₂ with ⟨hh₂m, hoff2⟩
    set u₁ := lineVert m h₁
    set u₂ := lineVert m h₂
    have hu₁_mem : u₁ ∈ offVerts S p_l :=
      Finset.mem_filter.mpr ⟨lineVert_mem_vertices hmS hh₁S hh₁m.symm, hoff1⟩
    have hu₂_mem : u₂ ∈ offVerts S p_l :=
      Finset.mem_filter.mpr ⟨lineVert_mem_vertices hmS hh₂S hh₂m.symm, hoff2⟩
    have hvtu₁ : dot v_t u₁ = 0 := hall u₁ hu₁_mem
    have hvtu₂ : dot v_t u₂ = 0 := hall u₂ hu₂_mem
    have hb1 : cross u₁ (cross (lift m) v_t) = 0 := by
      rw [cross_bac_cab, dot_comm u₁ v_t, hvtu₁, dot_comm u₁ (lift m)]
      simp [u₁, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh₁m.symm)]
    have hb2 : cross u₂ (cross (lift m) v_t) = 0 := by
      rw [cross_bac_cab, dot_comm u₂ v_t, hvtu₂, dot_comm u₂ (lift m)]
      simp [u₂, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh₂m.symm)]
    rcases (cross_eq_zero_iff (lineVert_ne_zero hh₁m.symm)).mp hb1 with ⟨c₁, hc₁⟩
    rcases (cross_eq_zero_iff (lineVert_ne_zero hh₂m.symm)).mp hb2 with ⟨c₂, hc₂⟩
    have hc₁_ne : c₁ ≠ 0 := fun h0 => by rw [h0, zero_smul] at hc₁; exact hmvt hc₁
    have hu12_eq : u₁ = (c₁⁻¹ * c₂) • u₂ := by
      calc u₁ = c₁⁻¹ • (c₁ • u₁) := by rw [inv_smul_smul₀ hc₁_ne]
        _ = c₁⁻¹ • (c₂ • u₂) := by rw [← hc₁, ← hc₂]
        _ = (c₁⁻¹ * c₂) • u₂ := by rw [smul_smul]
    have hh₂_u₁ : dot (lift h₂) u₁ = 0 := by
      rw [hu12_eq, dot_smul_right]
      simp [u₂, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh₂m.symm)]
    have hh₁_u₁ : dot (lift h₁) u₁ = 0 := by
      simp [u₁, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh₁m.symm)]
    have hu₁_eq_12 : u₁ = lineVert h₁ h₂ := by
      change lineVert m h₁ = lineVert h₁ h₂
      rw [← canon_lineVert m h₁]
      exact canon_eq_lineVert_of_ortho hh12 (lineVert_ne_zero hh₁m.symm) hh₁_u₁ hh₂_u₁
    exact hoff1 (hu₁_eq_12 ▸ hex_nonpar h₁ hh₁ h₂ hh₂ hh12)

lemma offVerts_nonempty {S : Finset Pt2} {p_l : Pt2}
    (hnc : ¬ Collinear ℝ (S : Set Pt2))
    (hnnp : ¬ IsNearPencil S)
    (hp_l : p_l ∈ S) :
    (offVerts S p_l).Nonempty := by
  have hcr : cross (![1, 0, 0] : Vec3) (lift p_l) ≠ 0 := by
    intro h0
    have h1 := congr_fun h0 1
    simp [cross] at h1
  rcases exists_offVert_not_ortho hnc hnnp hp_l hcr with ⟨u, hu, _⟩
  exact ⟨u, hu⟩

/-! ### Lexicographic Maximizers on `offVerts S p_l` -/

def isLexMax (S : Finset Pt2) (p_l : Pt2) (f₁ f₂ uStar : Vec3) : Prop :=
  dot (cross f₁ f₂) (lift p_l) ≠ 0 ∧
  uStar ∈ offVerts S p_l ∧
  ∀ u ∈ offVerts S p_l, u ≠ uStar →
    dot f₁ (projL p_l u) < dot f₁ (projL p_l uStar) ∨
      (dot f₁ (projL p_l u) = dot f₁ (projL p_l uStar) ∧
       dot f₂ (projL p_l u) < dot f₂ (projL p_l uStar))

lemma exists_lexMax {S : Finset Pt2} {p_l : Pt2}
    (hne : (offVerts S p_l).Nonempty) {f₁ f₂ : Vec3}
    (hdet : dot (cross f₁ f₂) (lift p_l) ≠ 0) :
    ∃ uStar, isLexMax S p_l f₁ f₂ uStar := by
  obtain ⟨u₀, hu₀, hu₀_max⟩ :=
    (offVerts S p_l).exists_max_image (fun u => dot f₁ (projL p_l u)) hne
  set M₁ := dot f₁ (projL p_l u₀)
  set Top := (offVerts S p_l).filter (fun u => dot f₁ (projL p_l u) = M₁)
  have hTop_ne : Top.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, rfl⟩⟩
  obtain ⟨uStar, huStar_Top, huStar_max2⟩ :=
    Top.exists_max_image (fun u => dot f₂ (projL p_l u)) hTop_ne
  rcases Finset.mem_filter.mp huStar_Top with ⟨huStar_off, huStar_M₁⟩
  refine ⟨uStar, hdet, huStar_off, ?_⟩
  intro u hu hu_ne
  have hle1 : dot f₁ (projL p_l u) ≤ dot f₁ (projL p_l uStar) := by
    rw [huStar_M₁]; exact hu₀_max u hu
  rcases lt_or_eq_of_le hle1 with hlt1 | heq1
  · exact Or.inl hlt1
  · right
    refine ⟨heq1, ?_⟩
    have hu_Top : u ∈ Top := Finset.mem_filter.mpr ⟨hu, heq1.trans huStar_M₁⟩
    have hle2 : dot f₂ (projL p_l u) ≤ dot f₂ (projL p_l uStar) := huStar_max2 u hu_Top
    refine lt_of_le_of_ne hle2 ?_
    intro heq2
    set diff := projL p_l u - projL p_l uStar
    have hdiff_f1 : dot f₁ diff = 0 := by simp [diff, heq1]
    have hdiff_f2 : dot f₂ diff = 0 := by simp [diff, heq2]
    have hdiff_pl : dot (lift p_l) diff = 0 := by
      have h1 := dot_lift_projL (Finset.mem_filter.mp hu).2
      have h2 := dot_lift_projL (Finset.mem_filter.mp huStar_off).2
      simp [diff, h1, h2]
    have hcr := cramer3 f₁ f₂ (lift p_l) diff
    rw [hdiff_f1, hdiff_f2, hdiff_pl, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hcr
    have hdiff0 : diff = 0 := by
      by_contra hd0
      exact smul_vec3_ne_zero hdet hd0 hcr
    have hproj_eq : projL p_l u = projL p_l uStar := sub_eq_zero.mp hdiff0
    exact hu_ne (projL_injOn (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr huStar_off) hproj_eq)

/-! ### Lemma 3A: Ordinary Lexicographic Maximizer is Attached -/

theorem isAttached_of_ordinary_lexMax {S : Finset Pt2} {p_l : Pt2} {f₁ f₂ uStar : Vec3}
    (hp_l : p_l ∈ S) (hord : isOrdinary S uStar) (hlex : isLexMax S p_l f₁ f₂ uStar) :
    isAttached S p_l uStar := by
  rcases hlex with ⟨hdet_f, huStar_off, hmax⟩
  have huStar_pl : dot (lift p_l) uStar ≠ 0 := (Finset.mem_filter.mp huStar_off).2
  rcases Finset.card_eq_two.mp hord.2 with ⟨q₁, q₂, hq12, hinc_eq⟩
  have hq₁_in : q₁ ∈ incLines S uStar := hinc_eq ▸ Finset.mem_insert_self q₁ {q₂}
  have hq₂_in : q₂ ∈ incLines S uStar :=
    hinc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
  rcases Finset.mem_filter.mp hq₁_in with ⟨hq₁S, hq₁0⟩
  rcases Finset.mem_filter.mp hq₂_in with ⟨hq₂S, hq₂0⟩
  have hq₁_ne_pl : q₁ ≠ p_l := fun he => by subst he; exact huStar_pl hq₁0
  have hq₂_ne_pl : q₂ ≠ p_l := fun he => by subst he; exact huStar_pl hq₂0
  set wStar := projL p_l uStar
  have hwStar_pl : dot (lift p_l) wStar = 1 := dot_lift_projL huStar_pl
  have hwStar_q1 : dot (lift q₁) wStar = 0 := by simp [wStar, projL, hq₁0]
  have hwStar_q2 : dot (lift q₂) wStar = 0 := by simp [wStar, projL, hq₂0]
  let raw₁ := cross (lift q₁) (lift p_l)
  let raw₂ := cross (lift q₂) (lift p_l)
  have hraw₁_ne : raw₁ ≠ 0 := cross_lift_ne_zero hq₁_ne_pl
  have hraw₂_ne : raw₂ ≠ 0 := cross_lift_ne_zero hq₂_ne_pl
  have hlex_nonzero : ∀ d : Vec3, d ≠ 0 → dot (lift p_l) d = 0 →
      ¬ (dot f₁ d = 0 ∧ dot f₂ d = 0) := by
    intro d hd hpld ⟨hf1, hf2⟩
    have hcr := cramer3 f₁ f₂ (lift p_l) d
    rw [hf1, hf2, hpld, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hcr
    exact smul_vec3_ne_zero hdet_f hd hcr
  set d₁ : Vec3 :=
    if 0 < dot f₁ raw₁ ∨ (dot f₁ raw₁ = 0 ∧ 0 < dot f₂ raw₁) then raw₁ else -raw₁
  set d₂ : Vec3 :=
    if 0 < dot f₁ raw₂ ∨ (dot f₁ raw₂ = 0 ∧ 0 < dot f₂ raw₂) then raw₂ else -raw₂
  have hd₁_pm : d₁ = raw₁ ∨ d₁ = -raw₁ := by dsimp [d₁]; split_ifs <;> simp
  have hd₂_pm : d₂ = raw₂ ∨ d₂ = -raw₂ := by dsimp [d₂]; split_ifs <;> simp
  have hd₁_lex : 0 < dot f₁ d₁ ∨ (dot f₁ d₁ = 0 ∧ 0 < dot f₂ d₁) := by
    dsimp [d₁]; split_ifs with h
    · exact h
    · have hnz := hlex_nonzero raw₁ hraw₁_ne (by simp [raw₁])
      push Not at h
      rcases lt_or_eq_of_le h.1 with hlt1 | heq1
      · left; simp; linarith
      · right; refine ⟨by simp [heq1], ?_⟩
        have hle2 := h.2 heq1
        have hne2 : dot f₂ raw₁ ≠ 0 := fun h20 => hnz ⟨heq1, h20⟩
        simp; exact lt_of_le_of_ne hle2 hne2
  have hd₂_lex : 0 < dot f₁ d₂ ∨ (dot f₁ d₂ = 0 ∧ 0 < dot f₂ d₂) := by
    dsimp [d₂]; split_ifs with h
    · exact h
    · have hnz := hlex_nonzero raw₂ hraw₂_ne (by simp [raw₂])
      push Not at h
      rcases lt_or_eq_of_le h.1 with hlt1 | heq1
      · left; simp; linarith
      · right; refine ⟨by simp [heq1], ?_⟩
        have hle2 := h.2 heq1
        have hne2 : dot f₂ raw₂ ≠ 0 := fun h20 => hnz ⟨heq1, h20⟩
        simp; exact lt_of_le_of_ne hle2 hne2
  have hd₁_pl : dot (lift p_l) d₁ = 0 := by rcases hd₁_pm with h | h <;> simp [h, raw₁]
  have hd₂_pl : dot (lift p_l) d₂ = 0 := by rcases hd₂_pm with h | h <;> simp [h, raw₂]
  have hd₁_q1 : dot (lift q₁) d₁ = 0 := by rcases hd₁_pm with h | h <;> simp [h, raw₁]
  have hd₂_q2 : dot (lift q₂) d₂ = 0 := by rcases hd₂_pm with h | h <;> simp [h, raw₂]
  have hdet_q12l : dot (cross (lift q₁) (lift q₂)) (lift p_l) ≠ 0 := by
    intro h0
    have hcan : uStar = lineVert q₁ q₂ := by
      rw [← canon_of_mem_vertices hord.1]
      exact canon_eq_lineVert_of_ortho hq12 (ne_zero_of_mem_vertices hord.1) hq₁0 hq₂0
    apply huStar_pl
    rw [hcan, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hq12), dot_comm]
    exact h0
  have hq1_d2_ne : dot (lift q₁) d₂ ≠ 0 := by
    rcases hd₂_pm with h | h <;> rw [h]
    · simp only [raw₂, ← dot_cross_swap]; exact hdet_q12l
    · simp only [raw₂, dot_neg_right, neg_ne_zero, ← dot_cross_swap]; exact hdet_q12l
  have hq2_d1_ne : dot (lift q₂) d₁ ≠ 0 := by
    rcases hd₁_pm with h | h <;> rw [h]
    · simp only [raw₁, ← dot_cross_swap, cross_anticomm (lift q₂), dot_neg_left, neg_ne_zero]
      exact hdet_q12l
    · simp only [raw₁, dot_neg_right, ← dot_cross_swap, cross_anticomm (lift q₂),
        dot_neg_left, neg_neg]
      exact hdet_q12l
  set β₁ : Vec3 := if 0 < dot (lift q₁) d₂ then lift q₁ else -lift q₁
  set β₂ : Vec3 := if 0 < dot (lift q₂) d₁ then lift q₂ else -lift q₂
  have hβ₁_pm : β₁ = lift q₁ ∨ β₁ = -lift q₁ := by dsimp [β₁]; split_ifs <;> simp
  have hβ₂_pm : β₂ = lift q₂ ∨ β₂ = -lift q₂ := by dsimp [β₂]; split_ifs <;> simp
  have hβ₁_d2 : 0 < dot β₁ d₂ := by
    dsimp [β₁]; split_ifs with h; exact h; simp; exact lt_of_le_of_ne (not_lt.mp h) hq1_d2_ne
  have hβ₂_d1 : 0 < dot β₂ d₁ := by
    dsimp [β₂]; split_ifs with h; exact h; simp; exact lt_of_le_of_ne (not_lt.mp h) hq2_d1_ne
  have hβ₁_d1 : dot β₁ d₁ = 0 := by rcases hβ₁_pm with h | h <;> simp [h, hd₁_q1]
  have hβ₂_d2 : dot β₂ d₂ = 0 := by rcases hβ₂_pm with h | h <;> simp [h, hd₂_q2]
  have hβ₁_w : dot β₁ wStar = 0 := by rcases hβ₁_pm with h | h <;> simp [h, hwStar_q1]
  have hβ₂_w : dot β₂ wStar = 0 := by rcases hβ₂_pm with h | h <;> simp [h, hwStar_q2]
  have hdet_β12l_ne : dot (cross β₁ β₂) (lift p_l) ≠ 0 := by
    rcases hβ₁_pm with h1 | h1 <;> rcases hβ₂_pm with h2 | h2 <;>
      simp [h1, h2, hdet_q12l]
  have hbuild_tri : ∀ (r₁ r₂ : Pt2) (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S)
      (γ₁ γ₂ e₁ e₂ : Vec3),
      (γ₁ = lift r₁ ∨ γ₁ = -lift r₁) →
      (γ₂ = lift r₂ ∨ γ₂ = -lift r₂) →
      dot γ₁ wStar = 0 → dot γ₂ wStar = 0 →
      dot γ₁ e₁ = 0 → dot γ₂ e₂ = 0 →
      0 < dot γ₁ e₂ → 0 < dot γ₂ e₁ →
      dot (lift p_l) e₁ = 0 → dot (lift p_l) e₂ = 0 →
      (0 < dot f₁ e₁ ∨ (dot f₁ e₁ = 0 ∧ 0 < dot f₂ e₁)) →
      (0 < dot f₁ e₂ ∨ (dot f₁ e₂ = 0 ∧ 0 < dot f₂ e₂)) →
      0 < dot (cross γ₁ γ₂) (lift p_l) →
      ∃ T : Tri S p_l, canon T.e_P = uStar ∧ isMinimal T := by
    intro r₁ r₂ hr₁ hr₂ γ₁ γ₂ e₁ e₂ hγ₁ hγ₂ hγ₁w hγ₂w hγ₁e1 hγ₂e2
      hγ₁e2 hγ₂e1 hple1 hple2 he1_lex he2_lex hdet_pos
    set T : Tri S p_l := {
      p₁ := r₁, p₂ := r₂, hp₁ := hr₁, hp₂ := hr₂, hp_l := hp_l,
      α₁ := γ₁, α₂ := γ₂, α_l := lift p_l,
      hα₁ := hγ₁, hα₂ := hγ₂, hα_l := Or.inl rfl, hdet := hdet_pos
    }
    have hTP : canon T.e_P = uStar := by
      rw [T.canon_e_P_eq, ← canon_of_mem_vertices hord.1]
      symm
      apply canon_eq_lineVert_of_ortho T.p₁_ne_p₂ (ne_zero_of_mem_vertices hord.1)
      · have : dot γ₁ (projL p_l uStar) = 0 := hγ₁w
        dsimp [projL] at this
        rw [dot_smul_right, mul_eq_zero] at this
        have h0 := this.resolve_left (inv_ne_zero huStar_pl)
        rcases hγ₁ with h | h <;> simp [h] at h0 <;> exact h0
      · have : dot γ₂ (projL p_l uStar) = 0 := hγ₂w
        dsimp [projL] at this
        rw [dot_smul_right, mul_eq_zero] at this
        have h0 := this.resolve_left (inv_ne_zero huStar_pl)
        rcases hγ₂ with h | h <;> simp [h] at h0 <;> exact h0
    have hwide : isWide T := by
      intro h hhS hhpl hhP
      have hh_inc : h ∈ incLines S uStar := by
        refine Finset.mem_filter.mpr ⟨hhS, ?_⟩
        rw [← hTP, dot_canon_eq_zero_iff T.e_P_ne_zero]; exact hhP
      have hp1_inc : r₁ ∈ incLines S uStar := by
        rw [← hTP]
        refine Finset.mem_filter.mpr ⟨hr₁, (dot_canon_eq_zero_iff T.e_P_ne_zero).mpr ?_⟩
        exact T.dot_lift_p₁_eq_zero_iff.mpr T.dot_α₁_e_P
      have hp2_inc : r₂ ∈ incLines S uStar := by
        rw [← hTP]
        refine Finset.mem_filter.mpr ⟨hr₂, (dot_canon_eq_zero_iff T.e_P_ne_zero).mpr ?_⟩
        exact T.dot_lift_p₂_eq_zero_iff.mpr T.dot_α₂_e_P
      have hinc_r12 : incLines S uStar = {r₁, r₂} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hord.2, Finset.card_pair T.p₁_ne_p₂]
      rw [hinc_r12, Finset.mem_insert, Finset.mem_singleton] at hh_inc
      rcases hh_inc with hh1 | hh2
      · rw [hh1]
        have : dot (lift r₁) T.e_A = 0 := T.dot_lift_p₁_eq_zero_iff.mpr T.dot_α₁_e_A
        rw [this, zero_mul]
      · rw [hh2]
        have : dot (lift r₂) T.e_B = 0 := T.dot_lift_p₂_eq_zero_iff.mpr T.dot_α₂_e_B
        rw [this, mul_zero]
    have hnotblem : ¬ isBlemished T := by
      rintro ⟨q, hqv, hqt, hqpl, hqne⟩
      have hq_off : q ∈ offVerts S p_l := Finset.mem_filter.mpr ⟨hqv, hqpl⟩
      have hq_ne_uStar : q ≠ uStar := by rwa [← hTP]
      set wq := projL p_l q
      have hwq_pl : dot (lift p_l) wq = 1 := dot_lift_projL hqpl
      have hwq_cone : inCone T wq := by
        apply inCone_of_inTri_pos T _ (by change 0 < dot (lift p_l) wq; linarith)
        dsimp [wq, projL]; rwa [inTri_smul_iff T (inv_ne_zero hqpl)]
      set t₁ := dot γ₂ wq / dot γ₂ e₁
      set t₂ := dot γ₁ wq / dot γ₁ e₂
      have ht₁ : 0 ≤ t₁ := div_nonneg hwq_cone.2.1 (le_of_lt hγ₂e1)
      have ht₂ : 0 ≤ t₂ := div_nonneg hwq_cone.1 (le_of_lt hγ₁e2)
      set rem := wq - (wStar + t₁ • e₁ + t₂ • e₂)
      have hrem_γ1 : dot γ₁ rem = 0 := by
        simp [rem, t₂, hγ₁w, hγ₁e1, div_mul_cancel₀ _ (ne_of_gt hγ₁e2)]
      have hrem_γ2 : dot γ₂ rem = 0 := by
        simp [rem, t₁, hγ₂w, hγ₂e2, div_mul_cancel₀ _ (ne_of_gt hγ₂e1)]
      have hrem_pl : dot (lift p_l) rem = 0 := by simp [rem, hwq_pl, hwStar_pl, hple1, hple2]
      have hcr := T.decomp rem
      change T.D • rem = dot γ₁ rem • T.e_B + dot γ₂ rem • T.e_A + dot (lift p_l) rem • T.e_P at hcr
      rw [hrem_γ1, hrem_γ2, hrem_pl, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hcr
      have hrem0 : rem = 0 := by
        by_contra hr0; exact smul_vec3_ne_zero T.D_ne_zero hr0 hcr
      have hwq_eq : wq = wStar + t₁ • e₁ + t₂ • e₂ := sub_eq_zero.mp hrem0
      have ht12_pos : 0 < t₁ + t₂ := by
        by_contra hle
        have ht₁0 : t₁ = 0 := by linarith
        have ht₂0 : t₂ = 0 := by linarith
        rw [ht₁0, ht₂0, zero_smul, zero_smul, add_zero, add_zero] at hwq_eq
        exact hq_ne_uStar (projL_injOn (Finset.mem_coe.mpr hq_off) (Finset.mem_coe.mpr huStar_off) hwq_eq)
      have hmax_q := hmax q hq_off hq_ne_uStar
      change dot f₁ wq < dot f₁ wStar ∨ (dot f₁ wq = dot f₁ wStar ∧ dot f₂ wq < dot f₂ wStar) at hmax_q
      have hf1_eq : dot f₁ wq = dot f₁ wStar + t₁ * dot f₁ e₁ + t₂ * dot f₁ e₂ := by
        rw [hwq_eq]; simp [add_assoc]
      have hf2_eq : dot f₂ wq = dot f₂ wStar + t₁ * dot f₂ e₁ + t₂ * dot f₂ e₂ := by
        rw [hwq_eq]; simp [add_assoc]
      have hf1_e1_nn : 0 ≤ dot f₁ e₁ := by rcases he1_lex with h | ⟨h, _⟩ <;> linarith
      have hf1_e2_nn : 0 ≤ dot f₁ e₂ := by rcases he2_lex with h | ⟨h, _⟩ <;> linarith
      rcases hmax_q with hlt1 | ⟨heq1, hlt2⟩
      · have : 0 ≤ t₁ * dot f₁ e₁ + t₂ * dot f₁ e₂ :=
          add_nonneg (mul_nonneg ht₁ hf1_e1_nn) (mul_nonneg ht₂ hf1_e2_nn)
        linarith
      · have ht1_f1_0 : t₁ * dot f₁ e₁ = 0 := by
          have := mul_nonneg ht₁ hf1_e1_nn
          have := mul_nonneg ht₂ hf1_e2_nn
          linarith
        have ht2_f1_0 : t₂ * dot f₁ e₂ = 0 := by
          have := mul_nonneg ht₁ hf1_e1_nn
          have := mul_nonneg ht₂ hf1_e2_nn
          linarith
        have ht1_f2_nn : 0 ≤ t₁ * dot f₂ e₁ := by
          rcases eq_or_lt_of_le ht₁ with ht10 | ht1p
          · rw [← ht10, zero_mul]
          · have hf10 : dot f₁ e₁ = 0 := (mul_eq_zero.mp ht1_f1_0).resolve_left (ne_of_gt ht1p)
            rcases he1_lex with h | ⟨_, h2⟩
            · linarith
            · exact mul_nonneg ht₁ (le_of_lt h2)
        have ht2_f2_nn : 0 ≤ t₂ * dot f₂ e₂ := by
          rcases eq_or_lt_of_le ht₂ with ht20 | ht2p
          · rw [← ht20, zero_mul]
          · have hf10 : dot f₁ e₂ = 0 := (mul_eq_zero.mp ht2_f1_0).resolve_left (ne_of_gt ht2p)
            rcases he2_lex with h | ⟨_, h2⟩
            · linarith
            · exact mul_nonneg ht₂ (le_of_lt h2)
        rcases lt_or_ge 0 t₁ with ht1p | ht1_le
        · have hf10 : dot f₁ e₁ = 0 := (mul_eq_zero.mp ht1_f1_0).resolve_left (ne_of_gt ht1p)
          rcases he1_lex with h | ⟨_, h2⟩
          · linarith
          · have : 0 < t₁ * dot f₂ e₁ := mul_pos ht1p h2
            linarith
        · have ht2p : 0 < t₂ := by linarith
          have hf10 : dot f₁ e₂ = 0 := (mul_eq_zero.mp ht2_f1_0).resolve_left (ne_of_gt ht2p)
          rcases he2_lex with h | ⟨_, h2⟩
          · linarith
          · have : 0 < t₂ * dot f₂ e₂ := mul_pos ht2p h2
            linarith
    exact ⟨T, hTP, hwide, hnotblem⟩
  refine ⟨hord, huStar_pl, ?_⟩
  rcases lt_or_gt_of_ne hdet_β12l_ne with hneg | hpos
  · apply hbuild_tri q₂ q₁ hq₂S hq₁S β₂ β₁ d₂ d₁ hβ₂_pm hβ₁_pm
      hβ₂_w hβ₁_w hβ₂_d2 hβ₁_d1 hβ₂_d1 hβ₁_d2 hd₂_pl hd₁_pl hd₂_lex hd₁_lex
    rw [cross_anticomm β₂ β₁, dot_neg_left]; linarith
  · exact hbuild_tri q₁ q₂ hq₁S hq₂S β₁ β₂ d₁ d₂ hβ₁_pm hβ₂_pm
      hβ₁_w hβ₂_w hβ₁_d1 hβ₂_d2 hβ₁_d2 hβ₂_d1 hd₁_pl hd₂_pl hd₁_lex hd₂_lex hpos

/-! ### Lemma 3B: KR Theorem 3.3 (Unified 3-Line Slope Lemma) -/

/-- Helper: Any `d` with `dot (lift p_l) d = 0` expands in `e₀ = (dot f₂ (cross (lift p_l) f₁))⁻¹ • cross (lift p_l) f₁`
and any `em` with `dot (lift p_l) em = 0, dot f₁ em = 1` as
`d = dot f₁ d • em + (dot f₂ d - dot f₁ d * dot f₂ em) • e₀`. -/
lemma expand_in_tangent {p_l : Pt2} {f₁ f₂ : Vec3}
    (hdet : dot (cross f₁ f₂) (lift p_l) ≠ 0)
    {e₀ em d : Vec3}
    (he₀_pl : dot (lift p_l) e₀ = 0) (he₀_f1 : dot f₁ e₀ = 0) (he₀_f2 : dot f₂ e₀ = 1)
    (hem_pl : dot (lift p_l) em = 0) (hem_f1 : dot f₁ em = 1)
    (hd_pl : dot (lift p_l) d = 0) :
    d = dot f₁ d • em + (dot f₂ d - dot f₁ d * dot f₂ em) • e₀ := by
  set rem := d - (dot f₁ d • em + (dot f₂ d - dot f₁ d * dot f₂ em) • e₀)
  have hr1 : dot f₁ rem = 0 := by simp [rem, he₀_f1, hem_f1]
  have hr2 : dot f₂ rem = 0 := by
    simp only [rem, dot_sub_right, dot_add_right, dot_smul_right, he₀_f2, mul_one]; ring
  have hr3 : dot (lift p_l) rem = 0 := by simp [rem, hd_pl, hem_pl, he₀_pl]
  have hcr := cramer3 f₁ f₂ (lift p_l) rem
  rw [hr1, hr2, hr3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hcr
  have hr0 : rem = 0 := by by_contra h; exact smul_vec3_ne_zero hdet h hcr
  exact sub_eq_zero.mp hr0

/-- Core slope-squeeze lemma: At a `lexMax` vertex `uStar` for `(f₁, f₂)`:
1. If `h₁, hm, h₂ ∈ incLines S uStar` are non-horizontal (`dot f₁ (cross (lift h) (lift p_l)) ≠ 0`)
   with slopes `s₁ < sm < s₂`, then `lineVert p_l hm ∈ ordVertices S`.
2. If `h₀, h₁, hm ∈ incLines S uStar` where `h₀` IS horizontal (`dot f₁ (cross (lift h₀) (lift p_l)) = 0`)
   and `h₁, hm` are non-horizontal with slopes `s₁ < sm`, then `lineVert p_l hm ∈ ordVertices S`. -/
lemma slope_squeeze_core {S : Finset Pt2} {p_l : Pt2} {f₁ f₂ uStar : Vec3}
    (hp_l : p_l ∈ S) (hlex : isLexMax S p_l f₁ f₂ uStar)
    {h₁ hm : Pt2}
    (hh₁ : h₁ ∈ incLines S uStar) (hhm : hm ∈ incLines S uStar)
    (hd1 : dot f₁ (cross (lift h₁) (lift p_l)) ≠ 0)
    (hdm : dot f₁ (cross (lift hm) (lift p_l)) ≠ 0)
    (hlt1 : dot f₂ (cross (lift h₁) (lift p_l)) / dot f₁ (cross (lift h₁) (lift p_l)) <
            dot f₂ (cross (lift hm) (lift p_l)) / dot f₁ (cross (lift hm) (lift p_l)))
    (h_upper :
      (∃ h₂ ∈ incLines S uStar,
        dot f₁ (cross (lift h₂) (lift p_l)) ≠ 0 ∧
        dot f₂ (cross (lift hm) (lift p_l)) / dot f₁ (cross (lift hm) (lift p_l)) <
          dot f₂ (cross (lift h₂) (lift p_l)) / dot f₁ (cross (lift h₂) (lift p_l))) ∨
      (∃ h₀ ∈ incLines S uStar, dot f₁ (cross (lift h₀) (lift p_l)) = 0)) :
    lineVert p_l hm ∈ ordVertices S := by
  rcases hlex with ⟨hdet_f, huStar_off, hmax⟩
  rcases Finset.mem_filter.mp huStar_off with ⟨huStar_v, huStar_pl⟩
  rcases Finset.mem_filter.mp hh₁ with ⟨hh₁S, hh₁0⟩
  rcases Finset.mem_filter.mp hhm with ⟨hhmS, hhm0⟩
  have hhm_ne_pl : hm ≠ p_l := fun he => by subst he; exact huStar_pl hhm0
  have hh₁_ne_pl : h₁ ≠ p_l := fun he => by subst he; exact huStar_pl hh₁0
  set vM := lineVert p_l hm
  rw [mem_ordVertices_iff]
  refine ⟨lineVert_mem_vertices hp_l hhmS hhm_ne_pl.symm, ?_⟩
  by_contra hcard_ne2
  have hpl_in : p_l ∈ incLines S vM := by
    simp [incLines, hp_l, vM, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hhm_ne_pl.symm)]
  have hhm_in : hm ∈ incLines S vM := by
    simp [incLines, hhmS, vM, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hhm_ne_pl.symm)]
  obtain ⟨t, ht_in, htpl, hthm⟩ :=
    exists_third_of_card_ne_two hpl_in hhm_in hhm_ne_pl.symm hcard_ne2
  rcases Finset.mem_filter.mp ht_in with ⟨htS, ht_vM⟩
  set wStar := projL p_l uStar
  have hwStar_pl : dot (lift p_l) wStar = 1 := dot_lift_projL huStar_pl
  have hdet_e0 : dot f₂ (cross (lift p_l) f₁) ≠ 0 := by
    have : dot f₂ (cross (lift p_l) f₁) = dot (cross f₁ f₂) (lift p_l) := by
      simp [dot, cross]; ring
    rw [this]; exact hdet_f
  set e₀ : Vec3 := (dot f₂ (cross (lift p_l) f₁))⁻¹ • cross (lift p_l) f₁
  have he₀_pl : dot (lift p_l) e₀ = 0 := by simp [e₀]
  have he₀_f1 : dot f₁ e₀ = 0 := by simp [e₀]
  have he₀_f2 : dot f₂ e₀ = 1 := by dsimp [e₀]; rw [dot_smul_right, inv_mul_cancel₀ hdet_e0]
  let eOf : Pt2 → Vec3 := fun h =>
    (dot f₁ (cross (lift h) (lift p_l)))⁻¹ • cross (lift h) (lift p_l)
  set e₁ := eOf h₁
  set em := eOf hm
  have he₁_pl : dot (lift p_l) e₁ = 0 := by simp [e₁, eOf]
  have hem_pl : dot (lift p_l) em = 0 := by simp [em, eOf]
  have he₁_f1 : dot f₁ e₁ = 1 := by dsimp [e₁, eOf]; rw [dot_smul_right, inv_mul_cancel₀ hd1]
  have hem_f1 : dot f₁ em = 1 := by dsimp [em, eOf]; rw [dot_smul_right, inv_mul_cancel₀ hdm]
  set s₁ := dot f₂ e₁
  set sm := dot f₂ em
  have hs1_lt_sm : s₁ < sm := by
    dsimp [s₁, sm, e₁, em, eOf]
    rwa [dot_smul_right, dot_smul_right, ← div_eq_inv_mul, ← div_eq_inv_mul]
  have ht_em : dot (lift t) em = 0 := by
    have hcan : vM = canon (cross (lift p_l) (lift hm)) := rfl
    rw [hcan, dot_canon_eq_zero_iff (cross_lift_ne_zero hhm_ne_pl.symm)] at ht_vM
    simp [em, eOf, cross_anticomm (lift hm) (lift p_l), ht_vM]
  have ht_wStar_ne : dot (lift t) wStar ≠ 0 := by
    intro htw0
    have htu0 : dot (lift t) uStar = 0 := by
      dsimp [wStar, projL] at htw0; rw [dot_smul_right, mul_eq_zero] at htw0
      exact htw0.resolve_left (inv_ne_zero huStar_pl)
    have hc1 : uStar = lineVert hm t := by
      rw [← canon_of_mem_vertices huStar_v]
      exact canon_eq_lineVert_of_ortho hthm.symm (ne_zero_of_mem_vertices huStar_v) hhm0 htu0
    have hc2 : vM = lineVert hm t := by
      change lineVert p_l hm = lineVert hm t
      rw [← canon_lineVert p_l hm]
      exact canon_eq_lineVert_of_ortho hthm.symm (lineVert_ne_zero hhm_ne_pl.symm)
        (by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hhm_ne_pl.symm)]) ht_vM
    apply huStar_pl
    rw [hc1, ← hc2]
    simp [vM, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hhm_ne_pl.symm)]
  have ht_e0_ne : dot (lift t) e₀ ≠ 0 := by
    intro hte0
    set vdiff := lift t - dot (lift t) wStar • lift p_l
    have hvd_w : dot vdiff wStar = 0 := by simp [vdiff, hwStar_pl]
    have hvd_em : dot vdiff em = 0 := by simp [vdiff, ht_em, hem_pl]
    have hvd_e0 : dot vdiff e₀ = 0 := by simp [vdiff, hte0, he₀_pl]
    have hvdiff0 : vdiff = 0 := by
      ext i
      set z : Vec3 := Pi.single i 1
      set z' : Vec3 := z - dot (lift p_l) z • wStar
      have hz'_pl : dot (lift p_l) z' = 0 := by simp [z', hwStar_pl]
      have hz'_eq := expand_in_tangent hdet_f he₀_pl he₀_f1 he₀_f2 hem_pl hem_f1 hz'_pl
      have hdz : dot vdiff z = 0 := by
        have h1 : z = z' + dot (lift p_l) z • wStar := by simp [z']
        rw [h1, hz'_eq]
        simp [hvd_em, hvd_e0, hvd_w]
      have hdz_val : dot vdiff z = vdiff i := by
        fin_cases i <;> simp [dot, z]
      simp only [Pi.zero_apply]
      linarith
    have heq_t : (1 : ℝ) • lift t = dot (lift t) wStar • lift p_l := by
      rw [one_smul]; exact sub_eq_zero.mp hvdiff0
    exact htpl (eq_of_smul_lift_pm (Or.inl rfl) one_ne_zero heq_t)
  set x₀ : ℝ := -dot (lift t) wStar / dot (lift t) e₀
  have hx₀_ne : x₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht_wStar_ne) ht_e0_ne
  have hy_neg_of_slope : ∀ (hk : Pt2), hk ∈ incLines S uStar →
      ∀ (hdk : dot f₁ (cross (lift hk) (lift p_l)) ≠ 0),
      dot f₂ (eOf hk) ≠ sm →
      x₀ / (dot f₂ (eOf hk) - sm) < 0 := by
    intro hk hhk hdk hsk_ne
    rcases Finset.mem_filter.mp hhk with ⟨hhkS, hhk0⟩
    set ek := eOf hk
    have hek_pl : dot (lift p_l) ek = 0 := by simp [ek, eOf]
    have hek_f1 : dot f₁ ek = 1 := by dsimp [ek, eOf]; rw [dot_smul_right, inv_mul_cancel₀ hdk]
    have hek_hk : dot (lift hk) ek = 0 := by simp [ek, eOf]
    have hek_exp := expand_in_tangent hdet_f he₀_pl he₀_f1 he₀_f2 hem_pl hem_f1 hek_pl
    rw [hek_f1, one_smul, one_mul] at hek_exp
    have ht_ek : dot (lift t) ek = (dot f₂ ek - sm) * dot (lift t) e₀ := by
      conv_lhs => rw [hek_exp]
      rw [dot_add_right, ht_em, zero_add, dot_smul_right]
    set yk := x₀ / (dot f₂ ek - sm)
    have hdiff_ne : dot f₂ ek - sm ≠ 0 := sub_ne_zero.mpr hsk_ne
    have hyk_ne : yk ≠ 0 := div_ne_zero hx₀_ne hdiff_ne
    set wk := wStar + yk • ek
    have hwk_pl : dot (lift p_l) wk = 1 := by simp [wk, hwStar_pl, hek_pl]
    have hwk_hk : dot (lift hk) wk = 0 := by
      have hhk_w : dot (lift hk) wStar = 0 := by simp [wStar, projL, hhk0]
      simp [wk, hhk_w, hek_hk]
    have hwk_t : dot (lift t) wk = 0 := by
      simp only [wk, dot_add_right, dot_smul_right, ht_ek, yk, x₀]
      field_simp [hdiff_ne, ht_e0_ne]
      ring
    have hthk : t ≠ hk := by
      intro rfl; apply ht_wStar_ne; simp [wStar, projL, hhk0]
    have hwk_ne : wk ≠ 0 := fun h0 => by rw [h0, dot_zero_right] at hwk_pl; norm_num at hwk_pl
    have hcan_wk : canon wk = lineVert hk t :=
      canon_eq_lineVert_of_ortho hthk.symm hwk_ne hwk_hk hwk_t
    have hwk_off : canon wk ∈ offVerts S p_l := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [hcan_wk]; exact lineVert_mem_vertices hhkS htS hthk.symm
      · rw [ne_eq, dot_canon_eq_zero_iff hwk_ne, hwk_pl]; exact one_ne_zero
    have hproj_wk : projL p_l (canon wk) = wk := by
      rcases canon_exists_smul hwk_ne with ⟨c, hc, hcw⟩
      dsimp [projL]; rw [hcw, smul_smul]
      have hc1 : dot (lift p_l) (c • wk) = c := by rw [dot_smul_right, hwk_pl, mul_one]
      rw [hc1, inv_mul_cancel₀ hc, one_smul]
    have hne_uStar : canon wk ≠ uStar := by
      intro heq
      have hp := congr_arg (projL p_l) heq
      rw [hproj_wk] at hp
      have hf1 := congr_arg (dot f₁) hp
      simp [wk, wStar, hek_f1] at hf1
      exact hyk_ne hf1
    have hmax_k := hmax (canon wk) hwk_off hne_uStar
    rw [hproj_wk] at hmax_k
    have hf1_wk : dot f₁ wk = dot f₁ wStar + yk := by simp [wk, hek_f1]
    rcases hmax_k with hlt | ⟨heq, _⟩
    · linarith
    · exfalso; exact hyk_ne (by linarith)
  -- Apply hy_neg_of_slope to h₁: y₁ = x₀ / (s₁ - sm) < 0, since s₁ < sm, we get x₀ > 0!
  have hy₁_neg : x₀ / (s₁ - sm) < 0 :=
    hy_neg_of_slope h₁ hh₁ hd1 (ne_of_lt hs1_lt_sm)
  have hx₀_pos : 0 < x₀ := by
    have hneg_denom : s₁ - sm < 0 := by linarith
    by_contra hle
    have hx₀_le : x₀ ≤ 0 := not_lt.mp hle
    have : 0 ≤ x₀ / (s₁ - sm) := div_nonneg_of_nonpos hx₀_le (le_of_lt hneg_denom)
    linarith
  -- Now h_upper gives x₀ < 0 in BOTH branches — contradiction!
  rcases h_upper with ⟨h₂, hh₂, hd2, hlt2⟩ | ⟨h₀, hh₀, hd0⟩
  · have hsm_lt_s2 : sm < dot f₂ (eOf h₂) := by
      dsimp [sm, em, eOf]
      rwa [dot_smul_right, dot_smul_right, ← div_eq_inv_mul, ← div_eq_inv_mul]
    have hy₂_neg : x₀ / (dot f₂ (eOf h₂) - sm) < 0 :=
      hy_neg_of_slope h₂ hh₂ hd2 (ne_of_gt hsm_lt_s2)
    have : 0 < x₀ / (dot f₂ (eOf h₂) - sm) := div_pos hx₀_pos (by linarith)
    linarith
  · -- Horizontal branch: h₀ has dot f₁ (cross (lift h₀) (lift p_l)) = 0, so dot (lift h₀) e₀ = 0!
    rcases Finset.mem_filter.mp hh₀ with ⟨hh₀S, hh₀0⟩
    have hh₀_ne_pl : h₀ ≠ p_l := fun he => by subst he; exact huStar_pl hh₀0
    set d₀ := cross (lift h₀) (lift p_l)
    have hd₀_ne : d₀ ≠ 0 := cross_lift_ne_zero hh₀_ne_pl
    have hd₀_exp := expand_in_tangent hdet_f he₀_pl he₀_f1 he₀_f2 hem_pl hem_f1
      (by simp [d₀] : dot (lift p_l) d₀ = 0)
    have hd₀_f1 : dot f₁ d₀ = 0 := hd0
    rw [hd₀_f1, zero_smul, zero_mul, sub_zero, zero_add] at hd₀_exp
    have hd₀_f2_ne : dot f₂ d₀ ≠ 0 := fun h0 => by rw [h0, zero_smul] at hd₀_exp; exact hd₀_ne hd₀_exp
    have he₀_h0 : dot (lift h₀) e₀ = 0 := by
      have : dot (lift h₀) d₀ = 0 := by simp [d₀]
      rw [hd₀_exp, dot_smul_right, mul_eq_zero] at this
      exact this.resolve_left hd₀_f2_ne
    set w₀ := wStar + x₀ • e₀
    have hw₀_pl : dot (lift p_l) w₀ = 1 := by simp [w₀, hwStar_pl, he₀_pl]
    have hw₀_h0 : dot (lift h₀) w₀ = 0 := by
      have hh₀_w : dot (lift h₀) wStar = 0 := by simp [wStar, projL, hh₀0]
      simp [w₀, hh₀_w, he₀_h0]
    have hw₀_t : dot (lift t) w₀ = 0 := by
      simp only [w₀, dot_add_right, dot_smul_right, x₀]
      field_simp [ht_e0_ne]; ring
    have hth₀ : t ≠ h₀ := by
      intro rfl; apply ht_wStar_ne; simp [wStar, projL, hh₀0]
    have hw₀_ne : w₀ ≠ 0 := fun h0 => by rw [h0, dot_zero_right] at hw₀_pl; norm_num at hw₀_pl
    have hcan_w0 : canon w₀ = lineVert h₀ t :=
      canon_eq_lineVert_of_ortho hth₀.symm hw₀_ne hw₀_h0 hw₀_t
    have hw₀_off : canon w₀ ∈ offVerts S p_l := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [hcan_w0]; exact lineVert_mem_vertices hh₀S htS hth₀.symm
      · rw [ne_eq, dot_canon_eq_zero_iff hw₀_ne, hw₀_pl]; exact one_ne_zero
    have hproj_w0 : projL p_l (canon w₀) = w₀ := by
      rcases canon_exists_smul hw₀_ne with ⟨c, hc, hcw⟩
      dsimp [projL]; rw [hcw, smul_smul]
      have hc1 : dot (lift p_l) (c • w₀) = c := by rw [dot_smul_right, hw₀_pl, mul_one]
      rw [hc1, inv_mul_cancel₀ hc, one_smul]
    have hne_uStar : canon w₀ ≠ uStar := by
      intro heq
      have hp := congr_arg (projL p_l) heq
      rw [hproj_w0] at hp
      have hf2 := congr_arg (dot f₂) hp
      simp [w₀, wStar, he₀_f2] at hf2
      exact hx₀_ne hf2
    have hmax_0 := hmax (canon w₀) hw₀_off hne_uStar
    rw [hproj_w0] at hmax_0
    have hf1_w0 : dot f₁ w₀ = dot f₁ wStar := by simp [w₀, he₀_f1]
    have hf2_w0 : dot f₂ w₀ = dot f₂ wStar + x₀ := by simp [w₀, he₀_f2]
    rcases hmax_0 with hlt | ⟨_, hlt2⟩ <;> linarith

/-- Slope injectivity on `incLines S uStar`: distinct lines through `uStar` cannot both be
horizontal, nor have equal finite slopes! -/
lemma slope_inj_incLines {S : Finset Pt2} {p_l : Pt2} {f₁ f₂ uStar : Vec3}
    (hlex : isLexMax S p_l f₁ f₂ uStar)
    {ha hb : Pt2} (hha : ha ∈ incLines S uStar) (hhb : hb ∈ incLines S uStar) (hab : ha ≠ hb) :
    ¬ (dot f₁ (cross (lift ha) (lift p_l)) = 0 ∧ dot f₁ (cross (lift hb) (lift p_l)) = 0) ∧
    (dot f₁ (cross (lift ha) (lift p_l)) ≠ 0 → dot f₁ (cross (lift hb) (lift p_l)) ≠ 0 →
      dot f₂ (cross (lift ha) (lift p_l)) / dot f₁ (cross (lift ha) (lift p_l)) ≠
      dot f₂ (cross (lift hb) (lift p_l)) / dot f₁ (cross (lift hb) (lift p_l))) := by
  rcases hlex with ⟨hdet_f, huStar_off, _⟩
  have huStar_pl : dot (lift p_l) uStar ≠ 0 := (Finset.mem_filter.mp huStar_off).2
  rcases Finset.mem_filter.mp hha with ⟨_, hha0⟩
  rcases Finset.mem_filter.mp hhb with ⟨_, hhb0⟩
  have hha_pl : ha ≠ p_l := fun he => by subst he; exact huStar_pl hha0
  have hhb_pl : hb ≠ p_l := fun he => by subst he; exact huStar_pl hhb0
  set da := cross (lift ha) (lift p_l)
  set db := cross (lift hb) (lift p_l)
  have hda_ne : da ≠ 0 := cross_lift_ne_zero hha_pl
  have hdb_ne : db ≠ 0 := cross_lift_ne_zero hhb_pl
  -- Common contradiction when da and db are proportional!
  have hnot_prop : ∀ c : ℝ, da ≠ c • db := by
    intro c hprop
    have hc_ne : c ≠ 0 := fun h0 => by rw [h0, zero_smul] at hprop; exact hda_ne hprop
    have hha_db : dot (lift ha) db = 0 := by
      have : dot (lift ha) da = 0 := by simp [da]
      rw [hprop, dot_smul_right, mul_eq_zero] at this
      exact this.resolve_left hc_ne
    have hcan1 : canon db = lineVert ha hb :=
      canon_eq_lineVert_of_ortho hab hdb_ne hha_db (by simp [db])
    have hcan2 : uStar = lineVert ha hb := by
      rw [← canon_of_mem_vertices (Finset.mem_filter.mp huStar_off).1]
      exact canon_eq_lineVert_of_ortho hab (ne_zero_of_mem_vertices (Finset.mem_filter.mp huStar_off).1)
        hha0 hhb0
    apply huStar_pl
    rw [hcan2, ← hcan1, dot_canon_eq_zero_iff hdb_ne]
    simp [db]
  have hdet_e0 : dot f₂ (cross (lift p_l) f₁) ≠ 0 := by
    have : dot f₂ (cross (lift p_l) f₁) = dot (cross f₁ f₂) (lift p_l) := by simp [dot, cross]; ring
    rw [this]; exact hdet_f
  set e₀ : Vec3 := (dot f₂ (cross (lift p_l) f₁))⁻¹ • cross (lift p_l) f₁
  have he₀_pl : dot (lift p_l) e₀ = 0 := by simp [e₀]
  have he₀_f1 : dot f₁ e₀ = 0 := by simp [e₀]
  have he₀_f2 : dot f₂ e₀ = 1 := by dsimp [e₀]; rw [dot_smul_right, inv_mul_cancel₀ hdet_e0]
  constructor
  · rintro ⟨ha1, hb1⟩
    -- Both da and db are scalar multiples of cross (lift p_l) f₁, hence proportional!
    have ha_cr : cross da (cross (lift p_l) f₁) = 0 := by
      rw [cross_bac_cab, dot_comm da f₁, ha1, zero_smul, show dot da (lift p_l) = 0 by simp [da],
          zero_smul, sub_zero]
    have hb_cr : cross db (cross (lift p_l) f₁) = 0 := by
      rw [cross_bac_cab, dot_comm db f₁, hb1, zero_smul, show dot db (lift p_l) = 0 by simp [db],
          zero_smul, sub_zero]
    have hplf1_ne : cross (lift p_l) f₁ ≠ 0 := fun h0 => by simp [h0] at hdet_e0
    rcases (cross_eq_zero_iff hda_ne).mp ha_cr with ⟨ca, hca⟩
    rcases (cross_eq_zero_iff hdb_ne).mp hb_cr with ⟨cb, hcb⟩
    have hca_ne : ca ≠ 0 := fun h0 => by rw [h0, zero_smul] at hca; exact hplf1_ne hca
    apply hnot_prop (ca⁻¹ * cb)
    calc da = ca⁻¹ • (ca • da) := by rw [inv_smul_smul₀ hca_ne]
      _ = ca⁻¹ • (cb • db) := by rw [← hca, ← hcb]
      _ = (ca⁻¹ * cb) • db := by rw [smul_smul]
  · intro ha1 hb1 hseq
    set ea := (dot f₁ da)⁻¹ • da
    set eb := (dot f₁ db)⁻¹ • db
    have hdiff_0 : ea - eb = 0 := by
      set rem := ea - eb
      have hr1 : dot f₁ rem = 0 := by
        simp [rem, ea, eb, inv_mul_cancel₀ ha1, inv_mul_cancel₀ hb1]
      have hr2 : dot f₂ rem = 0 := by
        simp only [rem, ea, eb, dot_sub_right, dot_smul_right, ← div_eq_inv_mul]
        linarith
      have hr3 : dot (lift p_l) rem = 0 := by simp [rem, ea, eb, da, db]
      have hcr := cramer3 f₁ f₂ (lift p_l) rem
      rw [hr1, hr2, hr3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hcr
      by_contra hne0; exact smul_vec3_ne_zero hdet_f hne0 hcr
    have hea_eq_eb : ea = eb := sub_eq_zero.mp hdiff_0
    apply hnot_prop (dot f₁ da * (dot f₁ db)⁻¹)
    calc da = dot f₁ da • ea := by dsimp [ea]; rw [smul_inv_smul₀ ha1]
      _ = dot f₁ da • eb := by rw [hea_eq_eb]
      _ = (dot f₁ da * (dot f₁ db)⁻¹) • db := by dsimp [eb]; rw [smul_smul]

/-- Consequence of `slope_squeeze_core` + `slope_inj_incLines`:
At a non-ordinary `lexMax` vertex `uStar`:
- (1) There exists SOME `h ∈ incLines S uStar` with `lineVert p_l h ∈ ordVertices S`.
- (2) If `h₀ ∈ incLines S uStar` has `dot f₁ (cross (lift h₀) (lift p_l)) = 0`, there exists
      `h ∈ incLines S uStar` with `h ≠ h₀` and `lineVert p_l h ∈ ordVertices S`! -/
theorem exists_ord_on_l_of_nonordinary_lexMax {S : Finset Pt2} {p_l : Pt2} {f₁ f₂ uStar : Vec3}
    (hp_l : p_l ∈ S) (hlex : isLexMax S p_l f₁ f₂ uStar)
    (hnotord : ¬ isOrdinary S uStar) :
    (∃ h ∈ incLines S uStar, lineVert p_l h ∈ ordVertices S) ∧
    (∀ h₀ ∈ incLines S uStar, dot f₁ (cross (lift h₀) (lift p_l)) = 0 →
      ∃ h ∈ incLines S uStar, h ≠ h₀ ∧ lineVert p_l h ∈ ordVertices S) := by
  have huStar_v : uStar ∈ vertices S := (Finset.mem_filter.mp hlex.2.1).1
  have hcard_ne2 : (incLines S uStar).card ≠ 2 := fun hc => hnotord ⟨huStar_v, hc⟩
  have hcard_ge2 : 2 ≤ (incLines S uStar).card := two_le_card_incLines huStar_v
  have hcard_ge3 : 3 ≤ (incLines S uStar).card := by omega
  have hpart2 : ∀ h₀ ∈ incLines S uStar, dot f₁ (cross (lift h₀) (lift p_l)) = 0 →
      ∃ h ∈ incLines S uStar, h ≠ h₀ ∧ lineVert p_l h ∈ ordVertices S := by
    intro h₀ hh₀ hd0
    have her_ge2 : 2 ≤ ((incLines S uStar).erase h₀).card := by
      rw [Finset.card_erase_of_mem hh₀]; omega
    obtain ⟨h₁, hh₁_er, h₂, hh₂_er, hh12⟩ := Finset.one_lt_card.mp her_ge2
    rcases Finset.mem_erase.mp hh₁_er with ⟨hh₁0, hh₁⟩
    rcases Finset.mem_erase.mp hh₂_er with ⟨hh₂0, hh₂⟩
    have hd1 : dot f₁ (cross (lift h₁) (lift p_l)) ≠ 0 := fun h0 =>
      (slope_inj_incLines hlex hh₀ hh₁ hh₁0.symm).1 ⟨hd0, h0⟩
    have hd2 : dot f₁ (cross (lift h₂) (lift p_l)) ≠ 0 := fun h0 =>
      (slope_inj_incLines hlex hh₀ hh₂ hh₂0.symm).1 ⟨hd0, h0⟩
    have hs_ne := (slope_inj_incLines hlex hh₁ hh₂ hh12).2 hd1 hd2
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · exact ⟨h₂, hh₂, hh₂0, slope_squeeze_core hp_l hlex hh₁ hh₂ hd1 hd2 hlt (Or.inr ⟨h₀, hh₀, hd0⟩)⟩
    · exact ⟨h₁, hh₁, hh₁0, slope_squeeze_core hp_l hlex hh₂ hh₁ hd2 hd1 hgt (Or.inr ⟨h₀, hh₀, hd0⟩)⟩
  refine ⟨?_, hpart2⟩
  by_cases hex0 : ∃ h₀ ∈ incLines S uStar, dot f₁ (cross (lift h₀) (lift p_l)) = 0
  · rcases hex0 with ⟨h₀, hh₀, hd0⟩
    rcases hpart2 h₀ hh₀ hd0 with ⟨h, hh, _, hord⟩
    exact ⟨h, hh, hord⟩
  · push Not at hex0
    -- Pick 3 distinct lines a, b, c ∈ incLines S uStar; all 3 have finite distinct slopes!
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_ge2
    obtain ⟨c, hc, hca, hcb⟩ := exists_third_of_card_ne_two ha hb hab hcard_ne2
    have hda := hex0 a ha
    have hdb := hex0 b hb
    have hdc := hex0 c hc
    let sl : Pt2 → ℝ := fun h =>
      dot f₂ (cross (lift h) (lift p_l)) / dot f₁ (cross (lift h) (lift p_l))
    have hsab : sl a ≠ sl b := (slope_inj_incLines hlex ha hb hab).2 hda hdb
    have hsbc : sl b ≠ sl c := (slope_inj_incLines hlex hb hc hcb.symm).2 hdb hdc
    have hsca : sl c ≠ sl a := (slope_inj_incLines hlex hc ha hca).2 hdc hda
    -- Sort the 3 distinct reals sl a, sl b, sl c into the middle element!
    rcases lt_or_gt_of_ne hsab with hab_lt | hba_lt
    · rcases lt_or_gt_of_ne hsbc with hbc_lt | hcb_lt
      · exact ⟨b, hb, slope_squeeze_core hp_l hlex ha hb hda hdb hab_lt (Or.inl ⟨c, hc, hdc, hbc_lt⟩)⟩
      · rcases lt_or_gt_of_ne hsca.symm with hac_lt | hca_lt
        · exact ⟨c, hc, slope_squeeze_core hp_l hlex ha hc hda hdc hac_lt (Or.inl ⟨b, hb, hdb, hcb_lt⟩)⟩
        · exact ⟨a, ha, slope_squeeze_core hp_l hlex hc ha hdc hda hca_lt (Or.inl ⟨b, hb, hdb, hab_lt⟩)⟩
    · rcases lt_or_gt_of_ne hsbc.symm with hcb_lt | hbc_lt
      · exact ⟨b, hb, slope_squeeze_core hp_l hlex hc hb hdc hdb hcb_lt (Or.inl ⟨a, ha, hda, hba_lt⟩)⟩
      · rcases lt_or_gt_of_ne hsca with hca_lt | hac_lt
        · exact ⟨c, hc, slope_squeeze_core hp_l hlex hb hc hdb hdc hbc_lt (Or.inl ⟨a, ha, hda, hca_lt⟩)⟩
        · exact ⟨a, ha, slope_squeeze_core hp_l hlex hb ha hdb hda hba_lt (Or.inl ⟨c, hc, hdc, hac_lt⟩)⟩

/-! ### Helper: `f₂ = cross f₁ (lift p_l)` forms a basis whenever `cross f₁ (lift p_l) ≠ 0` -/

lemma det_with_cross_ne_zero {p_l : Pt2} {f₁ : Vec3} (hcr : cross f₁ (lift p_l) ≠ 0) :
    dot (cross f₁ (cross f₁ (lift p_l))) (lift p_l) ≠ 0 := by
  have hid : dot (cross f₁ (cross f₁ (lift p_l))) (lift p_l) =
      -dot (cross f₁ (lift p_l)) (cross f₁ (lift p_l)) := by
    simp [dot, cross]; ring
  rw [hid, neg_ne_zero, ne_eq, dot_self_eq_zero]
  exact hcr

/-- Two opposite primary functionals `f₁` and `-f₁` (with `cross f₁ (lift p_l) ≠ 0`) always yield
DISTINCT `lexMax` vertices in `offVerts S p_l`! -/
lemma lexMax_pm_distinct {S : Finset Pt2} {p_l : Pt2}
    (hnc : ¬ Collinear ℝ (S : Set Pt2))
    (hnnp : ¬ IsNearPencil S)
    (hp_l : p_l ∈ S)
    {f₁ uPos uNeg : Vec3} (hcr : cross f₁ (lift p_l) ≠ 0)
    (hpos : isLexMax S p_l f₁ (cross f₁ (lift p_l)) uPos)
    (hneg : isLexMax S p_l (-f₁) (cross (-f₁) (lift p_l)) uNeg) :
    uPos ≠ uNeg := by
  intro heq
  subst uNeg
  set c := dot f₁ (projL p_l uPos)
  set v_t := f₁ - c • lift p_l
  have hvt_cr : cross v_t (lift p_l) ≠ 0 := by
    have : cross v_t (lift p_l) = cross f₁ (lift p_l) := by
      ext i; fin_cases i <;> simp [v_t, cross] <;> ring
    rw [this]; exact hcr
  rcases exists_offVert_not_ortho hnc hnnp hp_l hvt_cr with ⟨u, hu, hvu_ne⟩
  have hu_ne : u ≠ uPos := by
    intro hu_eq
    rw [hu_eq] at hvu_ne
    apply hvu_ne
    have hpl1 := dot_lift_projL (Finset.mem_filter.mp hpos.2.1).2
    have hproj_smul : uPos = dot (lift p_l) uPos • projL p_l uPos := by
      dsimp [projL]; rw [smul_inv_smul₀ (Finset.mem_filter.mp hpos.2.1).2]
    rw [hproj_smul, dot_smul_right, mul_eq_zero]; right
    simp [v_t, c, hpl1]
  have h1 : dot f₁ (projL p_l u) ≤ c := by
    rcases hpos.2.2 u hu hu_ne with h | ⟨h, _⟩ <;> linarith
  have h2 : c ≤ dot f₁ (projL p_l u) := by
    have hneg_u := hneg.2.2 u hu hu_ne
    simp only [dot_neg_left] at hneg_u
    rcases hneg_u with h | ⟨h, _⟩ <;> linarith
  have hfc : dot f₁ (projL p_l u) = c := le_antisymm h1 h2
  apply hvu_ne
  have hpl_u : dot (lift p_l) u ≠ 0 := (Finset.mem_filter.mp hu).2
  have hproj_u : u = dot (lift p_l) u • projL p_l u := by
    dsimp [projL]; rw [smul_inv_smul₀ hpl_u]
  rw [hproj_u, dot_smul_right, mul_eq_zero]; right
  simp [v_t, hfc, dot_lift_projL hpl_u]

/-! ### Main Theorem of Step 3: Csima–Sawyer Theorem 2.13 / Kelly–Rottenberg Theorem 3.4 -/

theorem weight_ge_three_of_not_bad {S : Finset Pt2} {p_l : Pt2}
    (hnc : ¬ Collinear ℝ (S : Set Pt2))
    (hnnp : ¬ IsNearPencil S)
    (hp_l : p_l ∈ S)
    (hnotbad : ¬ isBadLine S p_l) :
    3 ≤ mu S p_l + nu S p_l := by
  have hoff_ne := offVerts_nonempty hnc hnnp hp_l
  rcases lt_or_ge (mu S p_l) 3 with hmu_lt3 | hmu_ge3
  · interval_cases hmu : mu S p_l
    · -- Case 1: mu S p_l = 0 → construct 3 distinct ordinary attached vertices u₁, u₂, u₃!
      have hord_of_lex : ∀ {f₁ f₂ u : Vec3}, isLexMax S p_l f₁ f₂ u →
          u ∈ ordVertices S ∧ isAttached S p_l u := by
        intro f₁ f₂ u hlex
        have hord : isOrdinary S u := by
          by_contra hnotord
          rcases (exists_ord_on_l_of_nonordinary_lexMax hp_l hlex hnotord).1 with ⟨h, hh, hord_on⟩
          have h_on : dot (lift p_l) (lineVert p_l h) = 0 := by
            have hh_ne : h ≠ p_l := fun he => by
              subst he
              exact (Finset.mem_filter.mp hlex.2.1).2 (Finset.mem_filter.mp hh).2
            simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh_ne.symm)]
          have hmem : lineVert p_l h ∈ (ordVertices S).filter (fun v => dot (lift p_l) v = 0) :=
            Finset.mem_filter.mpr ⟨hord_on, h_on⟩
          have hpos : 0 < mu S p_l := Finset.card_pos.mpr ⟨lineVert p_l h, hmem⟩
          omega
        exact ⟨mem_ordVertices_iff.mpr hord, isAttached_of_ordinary_lexMax hp_l hord hlex⟩
      set g₁ : Vec3 := ![1, 0, 0]
      have hg₁_cr : cross g₁ (lift p_l) ≠ 0 := by
        intro h0; have := congr_fun h0 1; simp [g₁, cross] at this
      have hng₁_cr : cross (-g₁) (lift p_l) ≠ 0 := by simp [hg₁_cr]
      obtain ⟨u₁, hu₁_lex⟩ := exists_lexMax hoff_ne (det_with_cross_ne_zero hg₁_cr)
      obtain ⟨u₂, hu₂_lex⟩ := exists_lexMax hoff_ne (det_with_cross_ne_zero hng₁_cr)
      have hu12_ne : u₁ ≠ u₂ := lexMax_pm_distinct hnc hnnp hp_l hg₁_cr hu₁_lex hu₂_lex
      set w₁ := projL p_l u₁
      set w₂ := projL p_l u₂
      have hw12_ne : w₁ ≠ w₂ := fun heq =>
        hu12_ne (projL_injOn (Finset.mem_coe.mpr hu₁_lex.2.1) (Finset.mem_coe.mpr hu₂_lex.2.1) heq)
      have hw₁_pl : dot (lift p_l) w₁ = 1 := dot_lift_projL (Finset.mem_filter.mp hu₁_lex.2.1).2
      have hw₂_pl : dot (lift p_l) w₂ = 1 := dot_lift_projL (Finset.mem_filter.mp hu₂_lex.2.1).2
      set v₁₂ := cross w₁ w₂
      have hv₁₂_ne : v₁₂ ≠ 0 := by
        intro h0
        have hw1_nz : w₁ ≠ 0 := fun z => by rw [z, dot_zero_right] at hw₁_pl; norm_num at hw₁_pl
        rcases (cross_eq_zero_iff hw1_nz).mp h0 with ⟨c, hc⟩
        have hc1 : c = 1 := by
          have := congr_arg (dot (lift p_l)) hc
          rw [hw₂_pl, dot_smul_right, hw₁_pl, mul_one] at this
          exact this.symm
        rw [hc1, one_smul] at hc
        exact hw12_ne hc.symm
      have hv₁₂_cr : cross v₁₂ (lift p_l) ≠ 0 := by
        intro h0
        rcases (cross_eq_zero_iff (lift_ne_zero p_l)).mp
          (by rw [cross_anticomm] at h0; exact neg_eq_zero.mp h0) with ⟨c, hc⟩
        have hc0 : c = 0 := by
          have h1 : dot v₁₂ w₁ = 0 := by simp [v₁₂]
          rw [hc, dot_smul_left, hw₁_pl, mul_one] at h1
          exact h1
        rw [hc0, zero_smul] at hc
        exact hv₁₂_ne hc
      rcases exists_offVert_not_ortho hnc hnnp hp_l hv₁₂_cr with ⟨u₀, hu₀, hvu₀_ne⟩
      have hpl_u₀ : dot (lift p_l) u₀ ≠ 0 := (Finset.mem_filter.mp hu₀).2
      have hvw₀_ne : dot v₁₂ (projL p_l u₀) ≠ 0 := by
        dsimp [projL]; rw [dot_smul_right]; exact mul_ne_zero (inv_ne_zero hpl_u₀) hvu₀_ne
      set g₃ : Vec3 := if 0 < dot v₁₂ (projL p_l u₀) then v₁₂ else -v₁₂
      have hg₃_w0_pos : 0 < dot g₃ (projL p_l u₀) := by
        dsimp [g₃]; split_ifs with h; exact h; simp; exact lt_of_le_of_ne (not_lt.mp h) hvw₀_ne
      have hg₃_cr : cross g₃ (lift p_l) ≠ 0 := by
        dsimp [g₃]; split_ifs <;> simp [hv₁₂_cr]
      obtain ⟨u₃, hu₃_lex⟩ := exists_lexMax hoff_ne (det_with_cross_ne_zero hg₃_cr)
      have hg₃_w3_pos : 0 < dot g₃ (projL p_l u₃) := by
        by_cases hu30 : u₃ = u₀
        · subst hu30; exact hg₃_w0_pos
        · rcases hu₃_lex.2.2 u₀ hu₀ (Ne.symm hu30) with h | ⟨h, _⟩ <;> linarith
      have hg₃_w1 : dot g₃ w₁ = 0 := by dsimp [g₃]; split_ifs <;> simp [v₁₂]
      have hg₃_w2 : dot g₃ w₂ = 0 := by dsimp [g₃]; split_ifs <;> simp [v₁₂]
      have hu31_ne : u₃ ≠ u₁ := by
        intro rfl; change dot g₃ w₁ > 0 at hg₃_w3_pos; linarith
      have hu32_ne : u₃ ≠ u₂ := by
        intro rfl; change dot g₃ w₂ > 0 at hg₃_w3_pos; linarith
      rcases hord_of_lex hu₁_lex with ⟨hu₁_ord, hu₁_att⟩
      rcases hord_of_lex hu₂_lex with ⟨hu₂_ord, hu₂_att⟩
      rcases hord_of_lex hu₃_lex with ⟨hu₃_ord, hu₃_att⟩
      have hsub : ({u₁, u₂, u₃} : Finset Vec3) ⊆
          (ordVertices S).filter (fun u => isAttached S p_l u) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hu₁_ord, hu₁_att⟩
        · exact Finset.mem_filter.mpr ⟨hu₂_ord, hu₂_att⟩
        · exact Finset.mem_filter.mpr ⟨hu₃_ord, hu₃_att⟩
      have hcard3 : ({u₁, u₂, u₃} : Finset Vec3).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu12_ne, hu31_ne.symm]),
            Finset.card_pair hu32_ne.symm]
      have hnu3 : 3 ≤ nu S p_l := by
        change 3 ≤ ((ordVertices S).filter (fun u => isAttached S p_l u)).card
        rw [← hcard3]; exact Finset.card_le_card hsub
      omega
    · -- Case 2: mu S p_l = 1 → construct 2 distinct ordinary attached vertices uPos, uNeg!
      rcases Finset.card_eq_one.mp hmu with ⟨M, hM_eq⟩
      have hM_mem : M ∈ (ordVertices S).filter (fun u => dot (lift p_l) u = 0) :=
        hM_eq ▸ Finset.mem_singleton_self M
      rcases Finset.mem_filter.mp hM_mem with ⟨hM_ordv, hM_pl0⟩
      have hM_ord : isOrdinary S M := mem_ordVertices_iff.mp hM_ordv
      -- Extract the second line m ∈ incLines S M \ {p_l}
      have hpl_inM : p_l ∈ incLines S M := Finset.mem_filter.mpr ⟨hp_l, hM_pl0⟩
      have hM_er_card : ((incLines S M).erase p_l).card = 1 := by
        rw [Finset.card_erase_of_mem hpl_inM, hM_ord.2]
      rcases Finset.card_eq_one.mp hM_er_card with ⟨m, hm_er_eq⟩
      have hm_er : m ∈ (incLines S M).erase p_l := hm_er_eq ▸ Finset.mem_singleton_self m
      rcases Finset.mem_erase.mp hm_er with ⟨hmpl, hm_inM⟩
      have hincM : incLines S M = {p_l, m} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxpl : x = p_l
          · exact Or.inl hxpl
          · right; have : x ∈ (incLines S M).erase p_l := Finset.mem_erase.mpr ⟨hxpl, hx⟩
            rwa [hm_er_eq, Finset.mem_singleton] at this
        · rintro (rfl | rfl) <;> assumption
      have hm_cr : cross (lift m) (lift p_l) ≠ 0 := cross_lift_ne_zero hmpl
      have hnm_cr : cross (-lift m) (lift p_l) ≠ 0 := by simp [hm_cr]
      obtain ⟨uPos, huPos_lex⟩ := exists_lexMax hoff_ne (det_with_cross_ne_zero hm_cr)
      obtain ⟨uNeg, huNeg_lex⟩ := exists_lexMax hoff_ne (det_with_cross_ne_zero hnm_cr)
      have huPN_ne : uPos ≠ uNeg := lexMax_pm_distinct hnc hnnp hp_l hm_cr huPos_lex huNeg_lex
      -- Both uPos and uNeg are ordinary!
      have hord_pm : ∀ {f₁ u : Vec3}, (f₁ = lift m ∨ f₁ = -lift m) →
          isLexMax S p_l f₁ (cross f₁ (lift p_l)) u →
          u ∈ ordVertices S ∧ isAttached S p_l u := by
        intro f₁ u hf₁_pm hlex
        have hord : isOrdinary S u := by
          by_contra hnotord
          rcases exists_ord_on_l_of_nonordinary_lexMax hp_l hlex hnotord with ⟨hex_any, hex_ne⟩
          have hu_pl : dot (lift p_l) u ≠ 0 := (Finset.mem_filter.mp hlex.2.1).2
          by_cases hm_in_u : m ∈ incLines S u
          · have hdm0 : dot f₁ (cross (lift m) (lift p_l)) = 0 := by
              rcases hf₁_pm with rfl | rfl <;> simp
            rcases hex_ne m hm_in_u hdm0 with ⟨h, hh, hhm, hord_on⟩
            have hh_ne_pl : h ≠ p_l := fun he => by
              subst he; exact hu_pl (Finset.mem_filter.mp hh).2
            have h_in_Mset : lineVert p_l h ∈ (ordVertices S).filter (fun v => dot (lift p_l) v = 0) :=
              Finset.mem_filter.mpr ⟨hord_on,
                by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh_ne_pl.symm)]⟩
            rw [hM_eq, Finset.mem_singleton] at h_in_Mset
            have hh_inM : h ∈ incLines S M := by
              rw [← h_in_Mset]
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1,
                by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh_ne_pl.symm)]⟩
            rw [hincM, Finset.mem_insert, Finset.mem_singleton] at hh_inM
            exact hh_inM.elim hh_ne_pl hhm
          · rcases hex_any with ⟨h, hh, hord_on⟩
            have hh_ne_pl : h ≠ p_l := fun he => by
              subst he; exact hu_pl (Finset.mem_filter.mp hh).2
            have h_in_Mset : lineVert p_l h ∈ (ordVertices S).filter (fun v => dot (lift p_l) v = 0) :=
              Finset.mem_filter.mpr ⟨hord_on,
                by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh_ne_pl.symm)]⟩
            rw [hM_eq, Finset.mem_singleton] at h_in_Mset
            have hh_inM : h ∈ incLines S M := by
              rw [← h_in_Mset]
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1,
                by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh_ne_pl.symm)]⟩
            rw [hincM, Finset.mem_insert, Finset.mem_singleton] at hh_inM
            rcases hh_inM with rfl | rfl
            · exact hh_ne_pl rfl
            · exact hm_in_u hh
        exact ⟨mem_ordVertices_iff.mpr hord, isAttached_of_ordinary_lexMax hp_l hord hlex⟩
      rcases hord_pm (Or.inl rfl) huPos_lex with ⟨huP_ord, huP_att⟩
      rcases hord_pm (Or.inr rfl) huNeg_lex with ⟨huN_ord, huN_att⟩
      have hsub : ({uPos, uNeg} : Finset Vec3) ⊆
          (ordVertices S).filter (fun u => isAttached S p_l u) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨huP_ord, huP_att⟩
        · exact Finset.mem_filter.mpr ⟨huN_ord, huN_att⟩
      have hnu2 : 2 ≤ nu S p_l := by
        change 2 ≤ ((ordVertices S).filter (fun u => isAttached S p_l u)).card
        rw [← Finset.card_pair huPN_ne]; exact Finset.card_le_card hsub
      omega
    · -- Case 3: mu S p_l = 2 and ¬ isBadLine S p_l → nu S p_l ≥ 1!
      have hnu_ne0 : nu S p_l ≠ 0 := fun h0 => hnotbad ⟨hmu, h0⟩
      omega
  · omega

/-! ### Universal Dual-Basis Triangle Builder `mkTriOfDualBasis` -/

/-- Given lines `q₁, q₂, p_l ∈ S` and dual-basis vectors `e_B, e_A, e_P : Vec3` satisfying
the 6 incidence zeros and 3 non-incidences, builds an oriented `T : Tri S p_l` (swapping `q₁, q₂`
if needed so `T.D > 0` while keeping `T.α_l = ± lift p_l` aligned with `e_P`) and exposes clean
sign-product criteria for `isSolid T`, `isWide T`, and `inTri T`. -/
theorem mkTriOfDualBasis {S : Finset Pt2} {p_l q₁ q₂ : Pt2}
    (hp_l : p_l ∈ S) (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S)
    {e_B e_A e_P : Vec3}
    (h1P : dot (lift q₁) e_P = 0) (h2P : dot (lift q₂) e_P = 0) (hlP : dot (lift p_l) e_P ≠ 0)
    (hlA : dot (lift p_l) e_A = 0) (h1A : dot (lift q₁) e_A = 0) (h2A : dot (lift q₂) e_A ≠ 0)
    (hlB : dot (lift p_l) e_B = 0) (h2B : dot (lift q₂) e_B = 0) (h1B : dot (lift q₁) e_B ≠ 0) :
    ∃ T : Tri S p_l,
      canon T.e_P = canon e_P ∧
      ({canon T.e_A, canon T.e_B} : Set Vec3) = {canon e_A, canon e_B} ∧
      (∀ w : Vec3, inTri T w ↔
        (∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧ ∃ sP : ℝ, 0 ≤ sP ∧
          w = sB • e_B + sA • e_A + sP • e_P) ∨
        (∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧ ∃ sP : ℝ, 0 ≤ sP ∧
          -w = sB • e_B + sA • e_A + sP • e_P)) ∧
      ((∀ h ∈ S, ¬ (dot (lift h) e_P * dot (lift h) e_A < 0 ∧
                    dot (lift h) e_P * dot (lift h) e_B < 0)) → isSolid T) ∧
      ((∀ h ∈ S, h ≠ p_l → dot (lift h) e_P = 0 →
          dot (lift h) e_A * dot (lift h) e_B ≤ 0) → isWide T) := by
  set β₁ : Vec3 := if 0 < dot (lift q₁) e_B then lift q₁ else -lift q₁
  set β₂ : Vec3 := if 0 < dot (lift q₂) e_A then lift q₂ else -lift q₂
  set β_l : Vec3 := if 0 < dot (lift p_l) e_P then lift p_l else -lift p_l
  have hβ₁_pm : β₁ = lift q₁ ∨ β₁ = -lift q₁ := by dsimp [β₁]; split_ifs <;> simp
  have hβ₂_pm : β₂ = lift q₂ ∨ β₂ = -lift q₂ := by dsimp [β₂]; split_ifs <;> simp
  have hβ_l_pm : β_l = lift p_l ∨ β_l = -lift p_l := by dsimp [β_l]; split_ifs <;> simp
  have hβ₁_B : 0 < dot β₁ e_B := by
    dsimp [β₁]; split_ifs with h; exact h; simp; exact lt_of_le_of_ne (not_lt.mp h) h1B
  have hβ₂_A : 0 < dot β₂ e_A := by
    dsimp [β₂]; split_ifs with h; exact h; simp; exact lt_of_le_of_ne (not_lt.mp h) h2A
  have hβ_l_P : 0 < dot β_l e_P := by
    dsimp [β_l]; split_ifs with h; exact h; simp; exact lt_of_le_of_ne (not_lt.mp h) hlP
  have hβ₁_A : dot β₁ e_A = 0 := by rcases hβ₁_pm with h | h <;> simp [h, h1A]
  have hβ₁_P : dot β₁ e_P = 0 := by rcases hβ₁_pm with h | h <;> simp [h, h1P]
  have hβ₂_B : dot β₂ e_B = 0 := by rcases hβ₂_pm with h | h <;> simp [h, h2B]
  have hβ₂_P : dot β₂ e_P = 0 := by rcases hβ₂_pm with h | h <;> simp [h, h2P]
  have hβ_l_A : dot β_l e_A = 0 := by rcases hβ_l_pm with h | h <;> simp [h, hlA]
  have hβ_l_B : dot β_l e_B = 0 := by rcases hβ_l_pm with h | h <;> simp [h, hlB]
  have hdet_prod : dot (cross β₁ β₂) β_l * dot (cross e_B e_A) e_P =
      dot β₁ e_B * (dot β₂ e_A * dot β_l e_P) := by
    have hm := det3_mul_det3 β₁ β₂ β_l e_B e_A e_P
    rw [hβ₁_A, hβ₁_P, hβ₂_B, hβ₂_P, hβ_l_B, hβ_l_A] at hm
    linarith
  have hdet_ne : dot (cross β₁ β₂) β_l ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdet_prod
    have : 0 < dot β₁ e_B * (dot β₂ e_A * dot β_l e_P) := by positivity
    linarith
  -- Helper when det(γ₁, γ₂, β_l) > 0 for (r₁, r₂, γ₁, γ₂, f_B, f_A)
  have hcore : ∀ (r₁ r₂ : Pt2) (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S)
      (γ₁ γ₂ f_B f_A : Vec3),
      (γ₁ = lift r₁ ∨ γ₁ = -lift r₁) →
      (γ₂ = lift r₂ ∨ γ₂ = -lift r₂) →
      0 < dot γ₁ f_B → dot γ₁ f_A = 0 → dot γ₁ e_P = 0 →
      dot γ₂ f_B = 0 → 0 < dot γ₂ f_A → dot γ₂ e_P = 0 →
      dot β_l f_B = 0 → dot β_l f_A = 0 →
      0 < dot (cross γ₁ γ₂) β_l →
      ∃ T : Tri S p_l,
        canon T.e_P = canon e_P ∧
        canon T.e_A = canon f_A ∧
        canon T.e_B = canon f_B ∧
        (∀ w : Vec3, inCone T w ↔
          ∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧ ∃ sP : ℝ, 0 ≤ sP ∧
            w = sB • f_B + sA • f_A + sP • e_P) ∧
        ((∀ h ∈ S, ¬ (dot (lift h) e_P * dot (lift h) f_A < 0 ∧
                      dot (lift h) e_P * dot (lift h) f_B < 0)) → isSolid T) ∧
        ((∀ h ∈ S, h ≠ p_l → dot (lift h) e_P = 0 →
            dot (lift h) f_A * dot (lift h) f_B ≤ 0) → isWide T) := by
    intro r₁ r₂ hr₁ hr₂ γ₁ γ₂ f_B f_A hγ₁ hγ₂ h1fB h1fA h1eP h2fB h2fA h2eP hlfB hlfA hdet_pos
    let T₀ : Tri S p_l := {
      p₁ := r₁, p₂ := r₂, hp₁ := hr₁, hp₂ := hr₂, hp_l := hp_l,
      α₁ := γ₁, α₂ := γ₂, α_l := β_l,
      hα₁ := hγ₁, hα₂ := hγ₂, hα_l := hβ_l_pm, hdet := hdet_pos
    }
    have hT_α₁ : T₀.α₁ = γ₁ := rfl
    have hT_α₂ : T₀.α₂ = γ₂ := rfl
    have hT_α_l : T₀.α_l = β_l := rfl
    generalize hT_eq : T₀ = T at hT_α₁ hT_α₂ hT_α_l
    clear T₀ hT_eq
    have hD_pos := T.D_pos
    have hD_ne := T.D_ne_zero
    have hTeB : dot γ₁ f_B • T.e_B = T.D • f_B := by
      have hd := T.decomp f_B
      rw [hT_α₁, hT_α₂, hT_α_l, h2fB, hlfB, zero_smul, zero_smul, add_zero, add_zero] at hd
      exact hd.symm
    have hTeA : dot γ₂ f_A • T.e_A = T.D • f_A := by
      have hd := T.decomp f_A
      rw [hT_α₁, hT_α₂, hT_α_l, h1fA, hlfA, zero_smul, zero_smul, zero_add, add_zero] at hd
      exact hd.symm
    have hTeP : dot β_l e_P • T.e_P = T.D • e_P := by
      have hd := T.decomp e_P
      rw [hT_α₁, hT_α₂, hT_α_l, h1eP, h2eP, zero_smul, zero_smul, zero_add, zero_add] at hd
      exact hd.symm
    have hcanP : canon T.e_P = canon e_P := by
      have := congr_arg canon hTeP
      rwa [canon_smul (ne_of_gt hβ_l_P), canon_smul hD_ne] at this
    have hcanA : canon T.e_A = canon f_A := by
      have := congr_arg canon hTeA
      rwa [canon_smul (ne_of_gt h2fA), canon_smul hD_ne] at this
    have hcanB : canon T.e_B = canon f_B := by
      have := congr_arg canon hTeB
      rwa [canon_smul (ne_of_gt h1fB), canon_smul hD_ne] at this
    have hexpand : ∀ w : Vec3,
        w = (dot γ₁ w / dot γ₁ f_B) • f_B + (dot γ₂ w / dot γ₂ f_A) • f_A +
            (dot β_l w / dot β_l e_P) • e_P := by
      intro w
      have hd := T.decomp w
      rw [hT_α₁, hT_α₂, hT_α_l] at hd
      ext i
      have hi := congr_fun hd i
      have hiB := congr_fun hTeB i
      have hiA := congr_fun hTeA i
      have hiP := congr_fun hTeP i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi hiB hiA hiP ⊢
      have hc1 := ne_of_gt h1fB
      have hc2 := ne_of_gt h2fA
      have hc3 := ne_of_gt hβ_l_P
      field_simp [hD_ne, hc1, hc2, hc3]
      have hEq : T.D * (w i * dot γ₁ f_B * dot γ₂ f_A * dot β_l e_P -
          (dot γ₁ w * f_B i * dot γ₂ f_A * dot β_l e_P +
           dot γ₂ w * f_A i * dot γ₁ f_B * dot β_l e_P +
           dot β_l w * e_P i * dot γ₁ f_B * dot γ₂ f_A)) = 0 := by
        linear_combination
          dot γ₁ f_B * dot γ₂ f_A * dot β_l e_P * hi +
          dot γ₁ w * dot γ₂ f_A * dot β_l e_P * hiB +
          dot γ₂ w * dot γ₁ f_B * dot β_l e_P * hiA +
          dot β_l w * dot γ₁ f_B * dot γ₂ f_A * hiP
      rcases mul_eq_zero.mp hEq with h0 | h0
      · exact absurd h0 hD_ne
      · linarith
    have hinCone_iff : ∀ w : Vec3, inCone T w ↔
        ∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧ ∃ sP : ℝ, 0 ≤ sP ∧
          w = sB • f_B + sA • f_A + sP • e_P := by
      intro w
      constructor
      · intro hw
        rcases hw with ⟨hw1, hw2, hw3⟩
        rw [hT_α₁] at hw1; rw [hT_α₂] at hw2; rw [hT_α_l] at hw3
        exact ⟨dot γ₁ w / dot γ₁ f_B, div_nonneg hw1 (le_of_lt h1fB),
               dot γ₂ w / dot γ₂ f_A, div_nonneg hw2 (le_of_lt h2fA),
               dot β_l w / dot β_l e_P, div_nonneg hw3 (le_of_lt hβ_l_P),
               hexpand w⟩
      · rintro ⟨sB, hsB, sA, hsA, sP, hsP, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hT_α₁]; simp only [dot_add_right, dot_smul_right, h1fA, h1eP, mul_zero, add_zero]
          exact mul_nonneg hsB (le_of_lt h1fB)
        · rw [hT_α₂]; simp only [dot_add_right, dot_smul_right, h2fB, h2eP, mul_zero, zero_add, add_zero]
          exact mul_nonneg hsA (le_of_lt h2fA)
        · rw [hT_α_l]; simp only [dot_add_right, dot_smul_right, hlfB, hlfA, mul_zero, zero_add]
          exact mul_nonneg hsP (le_of_lt hβ_l_P)
    have hsol_imp : (∀ h ∈ S, ¬ (dot (lift h) e_P * dot (lift h) f_A < 0 ∧
                                 dot (lift h) e_P * dot (lift h) f_B < 0)) → isSolid T := by
      intro hsol h hhS ⟨hPA, hPB⟩
      apply hsol h hhS
      have hdP := congr_arg (dot (lift h)) hTeP
      have hdA := congr_arg (dot (lift h)) hTeA
      have hdB := congr_arg (dot (lift h)) hTeB
      simp only [dot_smul_right] at hdP hdA hdB
      have h1 : (dot β_l e_P * dot γ₂ f_A) * (dot (lift h) T.e_P * dot (lift h) T.e_A) =
          T.D ^ 2 * (dot (lift h) e_P * dot (lift h) f_A) := by
        linear_combination
          dot (lift h) T.e_A * dot γ₂ f_A * hdP + T.D * dot (lift h) e_P * hdA
      have h2 : (dot β_l e_P * dot γ₁ f_B) * (dot (lift h) T.e_P * dot (lift h) T.e_B) =
          T.D ^ 2 * (dot (lift h) e_P * dot (lift h) f_B) := by
        linear_combination
          dot (lift h) T.e_B * dot γ₁ f_B * hdP + T.D * dot (lift h) e_P * hdB
      have hp1 : 0 < dot β_l e_P * dot γ₂ f_A := mul_pos hβ_l_P h2fA
      have hp2 : 0 < dot β_l e_P * dot γ₁ f_B := mul_pos hβ_l_P h1fB
      have hD2 : 0 < T.D ^ 2 := sq_pos_of_pos hD_pos
      have hn1 : T.D ^ 2 * (dot (lift h) e_P * dot (lift h) f_A) < 0 :=
        h1 ▸ mul_neg_of_pos_of_neg hp1 hPA
      have hn2 : T.D ^ 2 * (dot (lift h) e_P * dot (lift h) f_B) < 0 :=
        h2 ▸ mul_neg_of_pos_of_neg hp2 hPB
      exact ⟨neg_of_mul_neg_right hn1 (le_of_lt hD2),
             neg_of_mul_neg_right hn2 (le_of_lt hD2)⟩
    have hwide_imp : (∀ h ∈ S, h ≠ p_l → dot (lift h) e_P = 0 →
        dot (lift h) f_A * dot (lift h) f_B ≤ 0) → isWide T := by
      intro hwide h hhS hhpl hhTP
      have hdP := congr_arg (dot (lift h)) hTeP
      have hdA := congr_arg (dot (lift h)) hTeA
      have hdB := congr_arg (dot (lift h)) hTeB
      simp only [dot_smul_right] at hdP hdA hdB
      rw [hhTP, mul_zero] at hdP
      have hhP : dot (lift h) e_P = 0 := (mul_eq_zero.mp hdP.symm).resolve_left hD_ne
      have hw := hwide h hhS hhpl hhP
      have hAB : (dot γ₂ f_A * dot γ₁ f_B) * (dot (lift h) T.e_A * dot (lift h) T.e_B) =
          T.D ^ 2 * (dot (lift h) f_A * dot (lift h) f_B) := by
        linear_combination
          dot (lift h) T.e_B * dot γ₁ f_B * hdA + T.D * dot (lift h) f_A * hdB
      have hpAB : 0 < dot γ₂ f_A * dot γ₁ f_B := mul_pos h2fA h1fB
      have hrhs : T.D ^ 2 * (dot (lift h) f_A * dot (lift h) f_B) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hw
      exact nonpos_of_mul_nonpos_right (hAB.trans_le hrhs) hpAB
    exact ⟨T, hcanP, hcanA, hcanB, hinCone_iff, hsol_imp, hwide_imp⟩
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · have hpos' : 0 < dot (cross β₂ β₁) β_l := by
      rw [cross_anticomm β₂ β₁, dot_neg_left]; linarith
    rcases hcore q₂ q₁ hq₂ hq₁ β₂ β₁ e_A e_B hβ₂_pm hβ₁_pm
      hβ₂_A hβ₂_B hβ₂_P hβ₁_A hβ₁_B hβ₁_P hβ_l_A hβ_l_B hpos' with
      ⟨T, hcanP, hcanA, hcanB, hinCone_iff, hsol_imp, hwide_imp⟩
    refine ⟨T, hcanP, ?_, ?_, ?_, ?_⟩
    · rw [hcanA, hcanB]; ext x; simp [or_comm]
    · intro w
      simp only [inTri, hinCone_iff]
      constructor
      · rintro (⟨sA, hsA, sB, hsB, sP, hsP, heq⟩ | ⟨sA, hsA, sB, hsB, sP, hsP, heq⟩)
        · left; refine ⟨sB, hsB, sA, hsA, sP, hsP, ?_⟩; rw [heq]; abel
        · right; refine ⟨sB, hsB, sA, hsA, sP, hsP, ?_⟩; rw [heq]; abel
      · rintro (⟨sB, hsB, sA, hsA, sP, hsP, heq⟩ | ⟨sB, hsB, sA, hsA, sP, hsP, heq⟩)
        · left; refine ⟨sA, hsA, sB, hsB, sP, hsP, ?_⟩; rw [heq]; abel
        · right; refine ⟨sA, hsA, sB, hsB, sP, hsP, ?_⟩; rw [heq]; abel
    · intro hsol; apply hsol_imp; intro h hhS ⟨h1, h2⟩; exact hsol h hhS ⟨h2, h1⟩
    · intro hwide; apply hwide_imp; intro h hhS hhpl hhP
      rw [mul_comm]; exact hwide h hhS hhpl hhP
  · rcases hcore q₁ q₂ hq₁ hq₂ β₁ β₂ e_B e_A hβ₁_pm hβ₂_pm
      hβ₁_B hβ₁_A hβ₁_P hβ₂_B hβ₂_A hβ₂_P hβ_l_B hβ_l_A hpos with
      ⟨T, hcanP, hcanA, hcanB, hinCone_iff, hsol_imp, hwide_imp⟩
    refine ⟨T, hcanP, ?_, ?_, hsol_imp, hwide_imp⟩
    · rw [hcanA, hcanB]
    · intro w; simp only [inTri, hinCone_iff]

/-! ### Rectangle Setup `RectSetup S` and Symmetries (`swap12`, `flipX`) -/

structure RectSetup (S : Finset Pt2) where
  p₁ : Pt2
  p₂ : Pt2
  hp₁ : p₁ ∈ S
  hp₂ : p₂ ∈ S
  hp12 : p₁ ≠ p₂
  hbad₁ : isBadLine S p₁
  hbad₂ : isBadLine S p₂
  hQ_ord : lineVert p₁ p₂ ∈ ordVertices S
  b_X : Vec3
  b_U : Vec3
  b_V : Vec3
  hp₁_X : dot (lift p₁) b_X = 0
  hp₁_U : dot (lift p₁) b_U = 0
  hp₁_V : 0 < dot (lift p₁) b_V
  hp₂_X : dot (lift p₂) b_X = 0
  hp₂_U : 0 < dot (lift p₂) b_U
  hp₂_V : dot (lift p₂) b_V = 0
  hu_bounds : ∀ h ∈ (S.erase p₁).erase p₂,
    0 ≤ -dot (lift h) b_U / dot (lift h) b_X ∧ -dot (lift h) b_U / dot (lift h) b_X ≤ 1
  hv_bounds : ∀ h ∈ (S.erase p₁).erase p₂,
    0 ≤ -dot (lift h) b_V / dot (lift h) b_X ∧ -dot (lift h) b_V / dot (lift h) b_X ≤ 1
  hex_u0 : ∃ h ∈ (S.erase p₁).erase p₂, -dot (lift h) b_U / dot (lift h) b_X = 0
  hex_u1 : ∃ h ∈ (S.erase p₁).erase p₂, -dot (lift h) b_U / dot (lift h) b_X = 1
  hex_v0 : ∃ h ∈ (S.erase p₁).erase p₂, -dot (lift h) b_V / dot (lift h) b_X = 0
  hex_v1 : ∃ h ∈ (S.erase p₁).erase p₂, -dot (lift h) b_V / dot (lift h) b_X = 1

namespace RectSetup

variable {S : Finset Pt2} (R : RectSetup S)

noncomputable def H : Finset Pt2 := (S.erase R.p₁).erase R.p₂
noncomputable def u (h : Pt2) : ℝ := -dot (lift h) R.b_U / dot (lift h) R.b_X
noncomputable def v (h : Pt2) : ℝ := -dot (lift h) R.b_V / dot (lift h) R.b_X
def vec (X Y W : ℝ) : Vec3 := X • R.b_X + Y • R.b_U + W • R.b_V

lemma b_X_ne_zero : R.b_X ≠ 0 := by
  intro h0
  rcases R.hex_u1 with ⟨h, _, hu1⟩
  simp [h0] at hu1

lemma canon_b_X_eq_Q : canon R.b_X = lineVert R.p₁ R.p₂ :=
  canon_eq_lineVert_of_ortho R.hp12 R.b_X_ne_zero R.hp₁_X R.hp₂_X

lemma dot_b_X_ne_zero {h : Pt2} (hh : h ∈ R.H) : dot (lift h) R.b_X ≠ 0 := by
  intro hx0
  rcases Finset.mem_erase.mp hh with ⟨hh2, hh1_er⟩
  rcases Finset.mem_erase.mp hh1_er with ⟨hh1, hhS⟩
  set Q := lineVert R.p₁ R.p₂
  have hQ : isOrdinary S Q := mem_ordVertices_iff.mp R.hQ_ord
  have hh_inQ : h ∈ incLines S Q := by
    refine Finset.mem_filter.mpr ⟨hhS, ?_⟩
    have hQ_eq : Q = canon R.b_X := R.canon_b_X_eq_Q.symm
    rw [hQ_eq, dot_canon_eq_zero_iff R.b_X_ne_zero]; exact hx0
  have hp1_inQ : R.p₁ ∈ incLines S Q :=
    Finset.mem_filter.mpr ⟨R.hp₁, by simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero R.hp12)]⟩
  have hp2_inQ : R.p₂ ∈ incLines S Q :=
    Finset.mem_filter.mpr ⟨R.hp₂, by simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero R.hp12)]⟩
  have hsub : ({R.p₁, R.p₂, h} : Finset Pt2) ⊆ incLines S Q := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc3 : ({R.p₁, R.p₂, h} : Finset Pt2).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [R.hp12, hh1.symm]),
        Finset.card_pair hh2.symm]
  have := Finset.card_le_card hsub
  rw [hc3, hQ.2] at this; omega

lemma dot_lift_p₁_vec (X Y W : ℝ) :
    dot (lift R.p₁) (R.vec X Y W) = W * dot (lift R.p₁) R.b_V := by
  simp [vec, R.hp₁_X, R.hp₁_U]

lemma dot_lift_p₂_vec (X Y W : ℝ) :
    dot (lift R.p₂) (R.vec X Y W) = Y * dot (lift R.p₂) R.b_U := by
  simp [vec, R.hp₂_X, R.hp₂_V]

lemma dot_lift_H_vec {h : Pt2} (hh : h ∈ R.H) (X Y W : ℝ) :
    dot (lift h) (R.vec X Y W) =
      dot (lift h) R.b_X * (X - R.u h * Y - R.v h * W) := by
  have hx := R.dot_b_X_ne_zero hh
  simp only [vec, u, v, dot_add_right, dot_smul_right]
  field_simp [hx]
  ring

lemma vec_eq_zero_iff {X Y W : ℝ} :
    R.vec X Y W = 0 ↔ X = 0 ∧ Y = 0 ∧ W = 0 := by
  constructor
  · intro h0
    have h1 := congr_arg (dot (lift R.p₁)) h0
    have h2 := congr_arg (dot (lift R.p₂)) h0
    rw [R.dot_lift_p₁_vec, dot_zero_right] at h1
    rw [R.dot_lift_p₂_vec, dot_zero_right] at h2
    have hW : W = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt R.hp₁_V)
    have hY : Y = 0 := (mul_eq_zero.mp h2).resolve_right (ne_of_gt R.hp₂_U)
    rw [vec, hY, hW, zero_smul, zero_smul, add_zero, add_zero] at h0
    have hX : X = 0 := by
      by_contra hx; exact smul_vec3_ne_zero hx R.b_X_ne_zero h0
    exact ⟨hX, hY, hW⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp [vec]

lemma uv_inj {h₁ h₂ : Pt2} (hh₁ : h₁ ∈ R.H) (hh₂ : h₂ ∈ R.H)
    (hu : R.u h₁ = R.u h₂) (hv : R.v h₁ = R.v h₂) : h₁ = h₂ := by
  set c₁ := dot (lift h₁) R.b_X
  set c₂ := dot (lift h₂) R.b_X
  have hc₁ : c₁ ≠ 0 := R.dot_b_X_ne_zero hh₁
  have hc₂ : c₂ ≠ 0 := R.dot_b_X_ne_zero hh₂
  -- Show c₂ • lift h₁ - c₁ • lift h₂ is orthogonal to b_X, b_U, b_V, hence 0!
  set diff := c₂ • lift h₁ - c₁ • lift h₂
  have hd_vec : ∀ X Y W : ℝ, dot diff (R.vec X Y W) = 0 := by
    intro X Y W
    simp only [diff, dot_sub_left, dot_smul_left, R.dot_lift_H_vec hh₁, R.dot_lift_H_vec hh₂,
      hu, hv, c₁, c₂]
    ring
  -- Since (b_X, b_U, b_V) has nonzero determinant (R.vec_eq_zero_iff), diff = 0!
  have hdet_b : dot (cross R.b_X R.b_U) R.b_V ≠ 0 := by
    intro h0
    -- cross R.b_X R.b_U ≠ 0 because R.vec X Y 0 = 0 → X = 0 ∧ Y = 0
    have hcr_XU : cross R.b_X R.b_U ≠ 0 := by
      intro hcr0
      rcases (cross_eq_zero_iff R.b_X_ne_zero).mp hcr0 with ⟨c, hc⟩
      have : R.vec (-c) 1 0 = 0 := by ext i; simp [vec, hc]
      exact one_ne_zero (R.vec_eq_zero_iff.mp this).2.1
    rcases (dot_cross_eq_zero_iff_span hcr_XU).mp (by rw [dot_comm]; exact h0) with ⟨a, b, hab⟩
    have : R.vec (-a) (-b) 1 = 0 := by simp [vec, hab]; ext i; simp; ring
    exact one_ne_zero (R.vec_eq_zero_iff.mp this).2.2
  have hdX : dot diff R.b_X = 0 := by simpa [vec] using hd_vec 1 0 0
  have hdU : dot diff R.b_U = 0 := by simpa [vec] using hd_vec 0 1 0
  have hdV : dot diff R.b_V = 0 := by simpa [vec] using hd_vec 0 0 1
  have hdiff0 : diff = 0 := by
    by_contra hne
    have hbac := cross_bac_cab diff R.b_X R.b_U
    rw [hdU, hdX, zero_smul, zero_smul, sub_zero] at hbac
    rcases (cross_eq_zero_iff hne).mp hbac with ⟨c, hc⟩
    have hd := congr_arg (fun w => dot w R.b_V) hc
    rw [dot_smul_left, hdV, mul_zero] at hd
    exact hdet_b hd
  have heq : c₂ • lift h₁ = c₁ • lift h₂ := sub_eq_zero.mp hdiff0
  exact eq_of_smul_lift_pm (Or.inl rfl) hc₂ heq

lemma mem_H_iff {h : Pt2} : h ∈ R.H ↔ h ∈ S ∧ h ≠ R.p₁ ∧ h ≠ R.p₂ := by
  simp only [H, Finset.mem_erase]
  tauto

lemma mem_S_cases {h : Pt2} (hh : h ∈ S) : h = R.p₁ ∨ h = R.p₂ ∨ h ∈ R.H := by
  by_cases h1 : h = R.p₁
  · exact Or.inl h1
  · by_cases h2 : h = R.p₂
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (R.mem_H_iff.mpr ⟨hh, h1, h2⟩))

lemma u_nonneg {h : Pt2} (hh : h ∈ R.H) : 0 ≤ R.u h := (R.hu_bounds h hh).1
lemma u_le_one {h : Pt2} (hh : h ∈ R.H) : R.u h ≤ 1 := (R.hu_bounds h hh).2
lemma v_nonneg {h : Pt2} (hh : h ∈ R.H) : 0 ≤ R.v h := (R.hv_bounds h hh).1
lemma v_le_one {h : Pt2} (hh : h ∈ R.H) : R.v h ≤ 1 := (R.hv_bounds h hh).2

lemma vec_ne_zero {X Y W : ℝ} (h : X ≠ 0 ∨ Y ≠ 0 ∨ W ≠ 0) : R.vec X Y W ≠ 0 := by
  intro h0
  rcases R.vec_eq_zero_iff.mp h0 with ⟨rfl, rfl, rfl⟩
  rcases h with h | h | h <;> exact h rfl

/-! ### Symmetries `swap12` and `flipX` on `RectSetup S` -/

noncomputable def swap12 : RectSetup S where
  p₁ := R.p₂
  p₂ := R.p₁
  hp₁ := R.hp₂
  hp₂ := R.hp₁
  hp12 := R.hp12.symm
  hbad₁ := R.hbad₂
  hbad₂ := R.hbad₁
  hQ_ord := by rw [lineVert_symm]; exact R.hQ_ord
  b_X := R.b_X
  b_U := R.b_V
  b_V := R.b_U
  hp₁_X := R.hp₂_X
  hp₁_U := R.hp₂_V
  hp₁_V := R.hp₂_U
  hp₂_X := R.hp₁_X
  hp₂_U := R.hp₁_V
  hp₂_V := R.hp₁_U
  hu_bounds := by
    intro h hh; rw [Finset.erase_right_comm] at hh; exact R.hv_bounds h hh
  hv_bounds := by
    intro h hh; rw [Finset.erase_right_comm] at hh; exact R.hu_bounds h hh
  hex_u0 := by
    rcases R.hex_v0 with ⟨h, hh, hv⟩
    exact ⟨h, by rwa [Finset.erase_right_comm], hv⟩
  hex_u1 := by
    rcases R.hex_v1 with ⟨h, hh, hv⟩
    exact ⟨h, by rwa [Finset.erase_right_comm], hv⟩
  hex_v0 := by
    rcases R.hex_u0 with ⟨h, hh, hu⟩
    exact ⟨h, by rwa [Finset.erase_right_comm], hu⟩
  hex_v1 := by
    rcases R.hex_u1 with ⟨h, hh, hu⟩
    exact ⟨h, by rwa [Finset.erase_right_comm], hu⟩

@[simp] lemma swap12_H : R.swap12.H = R.H := Finset.erase_right_comm
@[simp] lemma swap12_u (h : Pt2) : R.swap12.u h = R.v h := rfl
@[simp] lemma swap12_v (h : Pt2) : R.swap12.v h = R.u h := rfl
lemma swap12_vec (X Y W : ℝ) : R.swap12.vec X Y W = R.vec X W Y := by
  dsimp [swap12, vec]; abel

noncomputable def flipX : RectSetup S where
  p₁ := R.p₁
  p₂ := R.p₂
  hp₁ := R.hp₁
  hp₂ := R.hp₂
  hp12 := R.hp12
  hbad₁ := R.hbad₁
  hbad₂ := R.hbad₂
  hQ_ord := R.hQ_ord
  b_X := -R.b_X
  b_U := R.b_U + R.b_X
  b_V := R.b_V + R.b_X
  hp₁_X := by simp [R.hp₁_X]
  hp₁_U := by simp [R.hp₁_U, R.hp₁_X]
  hp₁_V := by simp [R.hp₁_X, R.hp₁_V]
  hp₂_X := by simp [R.hp₂_X]
  hp₂_U := by simp [R.hp₂_X, R.hp₂_U]
  hp₂_V := by simp [R.hp₂_V, R.hp₂_X]
  hu_bounds := by
    intro h hh
    have hx : dot (lift h) R.b_X ≠ 0 := R.dot_b_X_ne_zero hh
    have heq : -dot (lift h) (R.b_U + R.b_X) / dot (lift h) (-R.b_X) = 1 - R.u h := by
      dsimp [u]; simp only [dot_add_right, dot_neg_right]; field_simp [hx]; ring
    rw [heq]
    exact ⟨by linarith [R.u_le_one hh], by linarith [R.u_nonneg hh]⟩
  hv_bounds := by
    intro h hh
    have hx : dot (lift h) R.b_X ≠ 0 := R.dot_b_X_ne_zero hh
    have heq : -dot (lift h) (R.b_V + R.b_X) / dot (lift h) (-R.b_X) = 1 - R.v h := by
      dsimp [v]; simp only [dot_add_right, dot_neg_right]; field_simp [hx]; ring
    rw [heq]
    exact ⟨by linarith [R.v_le_one hh], by linarith [R.v_nonneg hh]⟩
  hex_u0 := by
    rcases R.hex_u1 with ⟨h, hh, hu1⟩
    have hx : dot (lift h) R.b_X ≠ 0 := R.dot_b_X_ne_zero hh
    refine ⟨h, hh, ?_⟩
    have heq : -dot (lift h) (R.b_U + R.b_X) / dot (lift h) (-R.b_X) = 1 - R.u h := by
      dsimp [u]; simp only [dot_add_right, dot_neg_right]; field_simp [hx]; ring
    rw [heq]; dsimp [u] at *; linarith
  hex_u1 := by
    rcases R.hex_u0 with ⟨h, hh, hu0⟩
    have hx : dot (lift h) R.b_X ≠ 0 := R.dot_b_X_ne_zero hh
    refine ⟨h, hh, ?_⟩
    have heq : -dot (lift h) (R.b_U + R.b_X) / dot (lift h) (-R.b_X) = 1 - R.u h := by
      dsimp [u]; simp only [dot_add_right, dot_neg_right]; field_simp [hx]; ring
    rw [heq]; dsimp [u] at *; linarith
  hex_v0 := by
    rcases R.hex_v1 with ⟨h, hh, hv1⟩
    have hx : dot (lift h) R.b_X ≠ 0 := R.dot_b_X_ne_zero hh
    refine ⟨h, hh, ?_⟩
    have heq : -dot (lift h) (R.b_V + R.b_X) / dot (lift h) (-R.b_X) = 1 - R.v h := by
      dsimp [v]; simp only [dot_add_right, dot_neg_right]; field_simp [hx]; ring
    rw [heq]; dsimp [v] at *; linarith
  hex_v1 := by
    rcases R.hex_v0 with ⟨h, hh, hv0⟩
    have hx : dot (lift h) R.b_X ≠ 0 := R.dot_b_X_ne_zero hh
    refine ⟨h, hh, ?_⟩
    have heq : -dot (lift h) (R.b_V + R.b_X) / dot (lift h) (-R.b_X) = 1 - R.v h := by
      dsimp [v]; simp only [dot_add_right, dot_neg_right]; field_simp [hx]; ring
    rw [heq]; dsimp [v] at *; linarith

@[simp] lemma flipX_H : R.flipX.H = R.H := rfl

lemma flipX_u {h : Pt2} (hh : h ∈ R.H) : R.flipX.u h = 1 - R.u h := by
  have hx : dot (lift h) R.b_X ≠ 0 := R.dot_b_X_ne_zero hh
  dsimp [flipX, u]; simp only [dot_add_right, dot_neg_right]; field_simp [hx]; ring

lemma flipX_v {h : Pt2} (hh : h ∈ R.H) : R.flipX.v h = 1 - R.v h := by
  have hx : dot (lift h) R.b_X ≠ 0 := R.dot_b_X_ne_zero hh
  dsimp [flipX, v]; simp only [dot_add_right, dot_neg_right]; field_simp [hx]; ring

/-! ### Strengthened Lemma 2.11 and Master Split Contradiction `contradict_p₁_split` -/

lemma lemma_2_11_vert {S : Finset Pt2} {p_l : Pt2} {Q : Vec3}
    (T₁ T₂ : Tri S p_l)
    (hQ_ord : Q ∈ ordVertices S) (hQ_on : dot (lift p_l) Q = 0)
    (hsol₁ : isSolid T₁) (hbw₁ : isBlemished T₁ ∨ isWide T₁)
    (hsol₂ : isSolid T₂) (hbw₂ : isBlemished T₂ ∨ isWide T₂)
    (hQ₁ : ¬ inTri T₁ Q) (hQ₂ : ¬ inTri T₂ Q)
    (hdisj : ∀ u ∈ vertices S, inTri T₁ u → inTri T₂ u → dot (lift p_l) u = 0 →
      u = canon T₁.e_A ∨ u = canon T₁.e_B) :
    ¬ isBadLine S p_l := by
  rintro ⟨hmu2, hnu0⟩
  obtain ⟨R₁, hR₁_ord, hR₁_tri, hR₁_neA, hR₁_neB, hR₁_case⟩ := lemma_2_8 T₁ hsol₁ hbw₁
  obtain ⟨R₂, hR₂_ord, hR₂_tri, hR₂_neA, hR₂_neB, hR₂_case⟩ := lemma_2_8 T₂ hsol₂ hbw₂
  have hnu_empty : ∀ u ∈ ordVertices S, ¬ isAttached S p_l u := by
    intro u hu hatt
    have hmem : u ∈ (ordVertices S).filter (fun u => isAttached S p_l u) :=
      Finset.mem_filter.mpr ⟨hu, hatt⟩
    have hpos : 0 < nu S p_l := Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  have hR₁_on : dot (lift p_l) R₁ = 0 := hR₁_case.resolve_right (hnu_empty R₁ hR₁_ord)
  have hR₂_on : dot (lift p_l) R₂ = 0 := hR₂_case.resolve_right (hnu_empty R₂ hR₂_ord)
  have hR₁_neQ : R₁ ≠ Q := by rintro rfl; exact hQ₁ hR₁_tri
  have hR₂_neQ : R₂ ≠ Q := by rintro rfl; exact hQ₂ hR₂_tri
  have hR₁_neR₂ : R₁ ≠ R₂ := by
    intro heq
    subst heq
    rcases hdisj R₁ (mem_ordVertices_iff.mp hR₁_ord).1 hR₁_tri hR₂_tri hR₁_on with h | h
    · exact hR₁_neA h
    · exact hR₁_neB h
  set ordOn := (ordVertices S).filter (fun u => dot (lift p_l) u = 0)
  have hsub : ({Q, R₁, R₂} : Finset Vec3) ⊆ ordOn := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hQ_ord, hQ_on⟩
    · exact Finset.mem_filter.mpr ⟨hR₁_ord, hR₁_on⟩
    · exact Finset.mem_filter.mpr ⟨hR₂_ord, hR₂_on⟩
  have hcard3 : ({Q, R₁, R₂} : Finset Vec3).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hR₁_neQ.symm, hR₂_neQ.symm]),
        Finset.card_pair hR₁_neR₂]
  have hge3 : 3 ≤ mu S p_l := by
    change 3 ≤ ordOn.card; rw [← hcard3]; exact Finset.card_le_card hsub
  omega

theorem contradict_p₁_split
    {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    {qL qM qR : Pt2} (hqL : qL ∈ R.H) (hqM : qM ∈ R.H) (hqR : qR ∈ R.H)
    (huL : R.u qL = 0) (huM : R.u qM = x₀) (huR : R.u qR = 1)
    {X₁ Y₁ W₁ X₂ Y₂ W₂ : ℝ}
    (hY₁ : 0 < Y₁) (hW₁ : W₁ ≠ 0) (hY₂ : 0 < Y₂) (hW₂ : W₂ ≠ 0)
    (hLP₁ : X₁ - R.u qL * Y₁ - R.v qL * W₁ = 0)
    (hMP₁ : X₁ - R.u qM * Y₁ - R.v qM * W₁ = 0)
    (hMP₂ : X₂ - R.u qM * Y₂ - R.v qM * W₂ = 0)
    (hRP₂ : X₂ - R.u qR * Y₂ - R.v qR * W₂ = 0)
    (hsol₁ : ∀ h ∈ R.H, ¬ ((X₁ - R.u h * Y₁ - R.v h * W₁) * (x₀ - R.u h) < 0 ∧
                           (X₁ - R.u h * Y₁ - R.v h * W₁) * (-R.u h) < 0))
    (hbw₁ : (∃ q₀ ∈ vertices S, dot (lift R.p₁) q₀ ≠ 0 ∧ q₀ ≠ canon (R.vec X₁ Y₁ W₁) ∧
              ∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧ ∃ sP : ℝ, 0 ≤ sP ∧
                q₀ = canon (sB • R.vec 0 1 0 + sA • R.vec x₀ 1 0 + sP • R.vec X₁ Y₁ W₁)) ∨
            (∀ h ∈ R.H, X₁ - R.u h * Y₁ - R.v h * W₁ = 0 → (x₀ - R.u h) * (-R.u h) ≤ 0))
    (hsol₂ : ∀ h ∈ R.H, ¬ ((X₂ - R.u h * Y₂ - R.v h * W₂) * (1 - R.u h) < 0 ∧
                           (X₂ - R.u h * Y₂ - R.v h * W₂) * (x₀ - R.u h) < 0))
    (hwide₂ : ∀ h ∈ R.H, X₂ - R.u h * Y₂ - R.v h * W₂ = 0 → (1 - R.u h) * (x₀ - R.u h) ≤ 0) :
    False := by
  have hqL_S : qL ∈ S := (R.mem_H_iff.mp hqL).1
  have hqM_S : qM ∈ S := (R.mem_H_iff.mp hqM).1
  have hqR_S : qR ∈ S := (R.mem_H_iff.mp hqR).1
  have hcL : dot (lift qL) R.b_X ≠ 0 := R.dot_b_X_ne_zero hqL
  have hcM : dot (lift qM) R.b_X ≠ 0 := R.dot_b_X_ne_zero hqM
  have hcR : dot (lift qR) R.b_X ≠ 0 := R.dot_b_X_ne_zero hqR
  have hκ₁ : 0 < dot (lift R.p₁) R.b_V := R.hp₁_V
  have hκ₂ : 0 < dot (lift R.p₂) R.b_U := R.hp₂_U
  set e_B₁ := R.vec 0 1 0
  set e_A₁ := R.vec x₀ 1 0
  set e_P₁ := R.vec X₁ Y₁ W₁
  set e_B₂ := R.vec x₀ 1 0
  set e_A₂ := R.vec 1 1 0
  set e_P₂ := R.vec X₂ Y₂ W₂
  -- Build T₁ on R.p₁ with q₁ = qM, q₂ = qL
  rcases mkTriOfDualBasis R.hp₁ hqM_S hqL_S
    (e_B := e_B₁) (e_A := e_A₁) (e_P := e_P₁)
    (by rw [R.dot_lift_H_vec hqM, hMP₁, mul_zero])
    (by rw [R.dot_lift_H_vec hqL, hLP₁, mul_zero])
    (by rw [R.dot_lift_p₁_vec]; exact mul_ne_zero hW₁ (ne_of_gt hκ₁))
    (by rw [R.dot_lift_p₁_vec, zero_mul])
    (by rw [R.dot_lift_H_vec hqM, huM]; ring)
    (by rw [R.dot_lift_H_vec hqL, huL]; simp [hcL, ne_of_gt hx0])
    (by rw [R.dot_lift_p₁_vec, zero_mul])
    (by rw [R.dot_lift_H_vec hqL, huL]; ring)
    (by rw [R.dot_lift_H_vec hqM, huM]; simp [hcM, ne_of_gt hx0])
    with ⟨T₁, hcanP₁, hsetAB₁, hinTri₁, hsol₁_imp, hwide₁_imp⟩
  -- Build T₂ on R.p₁ with q₁ = qR, q₂ = qM
  rcases mkTriOfDualBasis R.hp₁ hqR_S hqM_S
    (e_B := e_B₂) (e_A := e_A₂) (e_P := e_P₂)
    (by rw [R.dot_lift_H_vec hqR, hRP₂, mul_zero])
    (by rw [R.dot_lift_H_vec hqM, hMP₂, mul_zero])
    (by rw [R.dot_lift_p₁_vec]; exact mul_ne_zero hW₂ (ne_of_gt hκ₁))
    (by rw [R.dot_lift_p₁_vec, zero_mul])
    (by rw [R.dot_lift_H_vec hqR, huR]; ring)
    (by rw [R.dot_lift_H_vec hqM, huM]; exact mul_ne_zero hcM (by linarith))
    (by rw [R.dot_lift_p₁_vec, zero_mul])
    (by rw [R.dot_lift_H_vec hqM, huM]; ring)
    (by rw [R.dot_lift_H_vec hqR, huR]; exact mul_ne_zero hcR (by linarith))
    with ⟨T₂, hcanP₂, hsetAB₂, hinTri₂, hsol₂_imp, hwide₂_imp⟩
  have hT₁_sol : isSolid T₁ := by
    apply hsol₁_imp
    intro h hhS ⟨h1, h2⟩
    rcases R.mem_S_cases hhS with rfl | rfl | hhH
    · rw [R.dot_lift_p₁_vec x₀ 1 0, zero_mul, mul_zero] at h1; linarith
    · rw [R.dot_lift_p₂_vec X₁ Y₁ W₁, R.dot_lift_p₂_vec x₀ 1 0] at h1
      have : 0 < (Y₁ * dot (lift R.p₂) R.b_U) * (1 * dot (lift R.p₂) R.b_U) := by positivity
      linarith
    · apply hsol₁ h hhH
      have hc2 : 0 < (dot (lift h) R.b_X) ^ 2 := sq_pos_of_ne_zero (R.dot_b_X_ne_zero hhH)
      rw [R.dot_lift_H_vec hhH, R.dot_lift_H_vec hhH] at h1 h2
      have h1' : (dot (lift h) R.b_X) ^ 2 *
          ((X₁ - R.u h * Y₁ - R.v h * W₁) * (x₀ - R.u h)) < 0 := by linarith
      have h2' : (dot (lift h) R.b_X) ^ 2 *
          ((X₁ - R.u h * Y₁ - R.v h * W₁) * (-R.u h)) < 0 := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
  have hT₂_sol : isSolid T₂ := by
    apply hsol₂_imp
    intro h hhS ⟨h1, h2⟩
    rcases R.mem_S_cases hhS with rfl | rfl | hhH
    · rw [R.dot_lift_p₁_vec 1 1 0, zero_mul, mul_zero] at h1; linarith
    · rw [R.dot_lift_p₂_vec X₂ Y₂ W₂, R.dot_lift_p₂_vec 1 1 0] at h1
      have : 0 < (Y₂ * dot (lift R.p₂) R.b_U) * (1 * dot (lift R.p₂) R.b_U) := by positivity
      linarith
    · apply hsol₂ h hhH
      have hc2 : 0 < (dot (lift h) R.b_X) ^ 2 := sq_pos_of_ne_zero (R.dot_b_X_ne_zero hhH)
      rw [R.dot_lift_H_vec hhH, R.dot_lift_H_vec hhH] at h1 h2
      have h1' : (dot (lift h) R.b_X) ^ 2 *
          ((X₂ - R.u h * Y₂ - R.v h * W₂) * (1 - R.u h)) < 0 := by linarith
      have h2' : (dot (lift h) R.b_X) ^ 2 *
          ((X₂ - R.u h * Y₂ - R.v h * W₂) * (x₀ - R.u h)) < 0 := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
  have hT₁_bw : isBlemished T₁ ∨ isWide T₁ := by
    rcases hbw₁ with ⟨q₀, hq₀_v, hq₀_p₁, hq₀_neP, sB, hsB, sA, hsA, sP, hsP, hq₀_eq⟩ | hwide₁
    · left
      set w₀ := sB • e_B₁ + sA • e_A₁ + sP • e_P₁
      have hw₀_ne : w₀ ≠ 0 := by
        intro h0; rw [h0, canon_zero] at hq₀_eq
        exact ne_zero_of_mem_vertices hq₀_v hq₀_eq
      have hw₀_tri : inTri T₁ w₀ := (hinTri₁ w₀).mpr (Or.inl ⟨sB, hsB, sA, hsA, sP, hsP, rfl⟩)
      have hq₀_tri : inTri T₁ q₀ := by rw [hq₀_eq, inTri_canon_iff T₁ hw₀_ne]; exact hw₀_tri
      exact ⟨q₀, hq₀_v, hq₀_tri, hq₀_p₁, by rwa [hcanP₁]⟩
    · right
      apply hwide₁_imp
      intro h hhS hhp₁ hhP
      rcases R.mem_S_cases hhS with rfl | rfl | hhH
      · exact absurd rfl hhp₁
      · exfalso
        rw [R.dot_lift_p₂_vec] at hhP
        exact mul_ne_zero (ne_of_gt hY₁) (ne_of_gt hκ₂) hhP
      · rw [R.dot_lift_H_vec hhH] at hhP
        have hg0 : X₁ - R.u h * Y₁ - R.v h * W₁ = 0 :=
          (mul_eq_zero.mp hhP).resolve_left (R.dot_b_X_ne_zero hhH)
        have hle := hwide₁ h hhH hg0
        rw [R.dot_lift_H_vec hhH, R.dot_lift_H_vec hhH]
        have heq : (dot (lift h) R.b_X * (x₀ - R.u h * 1 - R.v h * 0)) *
            (dot (lift h) R.b_X * (0 - R.u h * 1 - R.v h * 0)) =
            (dot (lift h) R.b_X) ^ 2 * ((x₀ - R.u h) * (-R.u h)) := by ring
        rw [heq]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
  have hT₂_wide : isWide T₂ := by
    apply hwide₂_imp
    intro h hhS hhp₁ hhP
    rcases R.mem_S_cases hhS with rfl | rfl | hhH
    · exact absurd rfl hhp₁
    · exfalso
      rw [R.dot_lift_p₂_vec] at hhP
      exact mul_ne_zero (ne_of_gt hY₂) (ne_of_gt hκ₂) hhP
    · rw [R.dot_lift_H_vec hhH] at hhP
      have hg0 : X₂ - R.u h * Y₂ - R.v h * W₂ = 0 :=
        (mul_eq_zero.mp hhP).resolve_left (R.dot_b_X_ne_zero hhH)
      have hle := hwide₂ h hhH hg0
      rw [R.dot_lift_H_vec hhH, R.dot_lift_H_vec hhH]
      have heq : (dot (lift h) R.b_X * (1 - R.u h * 1 - R.v h * 0)) *
          (dot (lift h) R.b_X * (x₀ - R.u h * 1 - R.v h * 0)) =
          (dot (lift h) R.b_X) ^ 2 * ((1 - R.u h) * (x₀ - R.u h)) := by ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
  -- Check Q ∉ T₁, Q ∉ T₂, and base intersection = canon (vec x₀ 1 0)
  set Q := lineVert R.p₁ R.p₂
  have hQ_ne : Q ≠ 0 := lineVert_ne_zero R.hp12
  have hQ_p₁ : dot (lift R.p₁) Q = 0 := by
    simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero R.hp12)]
  have hQ_p₂ : dot (lift R.p₂) Q = 0 := by
    simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero R.hp12)]
  -- Helper extracting base representation when dot (lift R.p₁) u = 0
  have hbase₁ : ∀ u : Vec3, inTri T₁ u → dot (lift R.p₁) u = 0 →
      ∃ w : Vec3, (w = u ∨ w = -u) ∧ ∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧
        w = R.vec (sA * x₀) (sB + sA) 0 := by
    intro u hu hp₁u
    have hiff := (hinTri₁ u).mp hu
    have hcase : ∀ w : Vec3, w = u ∨ w = -u →
        (∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧ ∃ sP : ℝ, 0 ≤ sP ∧
          w = sB • e_B₁ + sA • e_A₁ + sP • e_P₁) →
        ∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧ w = R.vec (sA * x₀) (sB + sA) 0 := by
      rintro w hwu ⟨sB, hsB, sA, hsA, sP, hsP, hw_eq⟩
      have hpw : dot (lift R.p₁) w = 0 := by rcases hwu with rfl | rfl <;> simp [hp₁u]
      rw [hw_eq] at hpw
      dsimp only [e_B₁, e_A₁, e_P₁] at hpw
      simp only [dot_add_right, dot_smul_right, R.dot_lift_p₁_vec,
        zero_mul, mul_zero, add_zero, zero_add] at hpw
      have hsP0 : sP = 0 := by
        rcases mul_eq_zero.mp hpw with h | h
        · exact h
        · exfalso; exact mul_ne_zero hW₁ (ne_of_gt hκ₁) h
      refine ⟨sB, hsB, sA, hsA, ?_⟩
      rw [hw_eq, hsP0, zero_smul, add_zero]
      dsimp [e_B₁, e_A₁, vec]; ext i; simp; ring
    rcases hiff with h1 | h2
    · obtain ⟨sB, hsB, sA, hsA, hweq⟩ := hcase u (Or.inl rfl) h1
      exact ⟨u, Or.inl rfl, sB, hsB, sA, hsA, hweq⟩
    · obtain ⟨sB, hsB, sA, hsA, hweq⟩ := hcase (-u) (Or.inr rfl) h2
      exact ⟨-u, Or.inr rfl, sB, hsB, sA, hsA, hweq⟩
  have hbase₂ : ∀ u : Vec3, inTri T₂ u → dot (lift R.p₁) u = 0 →
      ∃ w : Vec3, (w = u ∨ w = -u) ∧ ∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧
        w = R.vec (sB * x₀ + sA) (sB + sA) 0 := by
    intro u hu hp₁u
    have hiff := (hinTri₂ u).mp hu
    have hcase : ∀ w : Vec3, w = u ∨ w = -u →
        (∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧ ∃ sP : ℝ, 0 ≤ sP ∧
          w = sB • e_B₂ + sA • e_A₂ + sP • e_P₂) →
        ∃ sB : ℝ, 0 ≤ sB ∧ ∃ sA : ℝ, 0 ≤ sA ∧ w = R.vec (sB * x₀ + sA) (sB + sA) 0 := by
      rintro w hwu ⟨sB, hsB, sA, hsA, sP, hsP, hw_eq⟩
      have hpw : dot (lift R.p₁) w = 0 := by rcases hwu with rfl | rfl <;> simp [hp₁u]
      rw [hw_eq] at hpw
      dsimp only [e_B₂, e_A₂, e_P₂] at hpw
      simp only [dot_add_right, dot_smul_right, R.dot_lift_p₁_vec,
        zero_mul, mul_zero, add_zero, zero_add] at hpw
      have hsP0 : sP = 0 := by
        rcases mul_eq_zero.mp hpw with h | h
        · exact h
        · exfalso; exact mul_ne_zero hW₂ (ne_of_gt hκ₁) h
      refine ⟨sB, hsB, sA, hsA, ?_⟩
      rw [hw_eq, hsP0, zero_smul, add_zero]
      dsimp [e_B₂, e_A₂, vec]; ext i; simp; ring
    rcases hiff with h1 | h2
    · obtain ⟨sB, hsB, sA, hsA, hweq⟩ := hcase u (Or.inl rfl) h1
      exact ⟨u, Or.inl rfl, sB, hsB, sA, hsA, hweq⟩
    · obtain ⟨sB, hsB, sA, hsA, hweq⟩ := hcase (-u) (Or.inr rfl) h2
      exact ⟨-u, Or.inr rfl, sB, hsB, sA, hsA, hweq⟩
  have hQ₁ : ¬ inTri T₁ Q := by
    intro hQt
    obtain ⟨w, hwu, sB, hsB, sA, hsA, hw_eq⟩ := hbase₁ Q hQt hQ_p₁
    have hpw₂ : dot (lift R.p₂) w = 0 := by rcases hwu with rfl | rfl <;> simp [hQ_p₂]
    rw [hw_eq, R.dot_lift_p₂_vec] at hpw₂
    have hsum0 : sB + sA = 0 := (mul_eq_zero.mp hpw₂).resolve_right (ne_of_gt hκ₂)
    have hsB0 : sB = 0 := by linarith
    have hsA0 : sA = 0 := by linarith
    rw [hsB0, hsA0] at hw_eq; simp [vec] at hw_eq
    rcases hwu with rfl | hneg
    · exact hQ_ne hw_eq
    · exact hQ_ne (neg_eq_zero.mp (hneg.symm.trans hw_eq))
  have hQ₂ : ¬ inTri T₂ Q := by
    intro hQt
    obtain ⟨w, hwu, sB, hsB, sA, hsA, hw_eq⟩ := hbase₂ Q hQt hQ_p₁
    have hpw₂ : dot (lift R.p₂) w = 0 := by rcases hwu with rfl | rfl <;> simp [hQ_p₂]
    rw [hw_eq, R.dot_lift_p₂_vec] at hpw₂
    have hsum0 : sB + sA = 0 := (mul_eq_zero.mp hpw₂).resolve_right (ne_of_gt hκ₂)
    have hsB0 : sB = 0 := by linarith
    have hsA0 : sA = 0 := by linarith
    rw [hsB0, hsA0] at hw_eq; simp [vec] at hw_eq
    rcases hwu with rfl | hneg
    · exact hQ_ne hw_eq
    · exact hQ_ne (neg_eq_zero.mp (hneg.symm.trans hw_eq))
  have hdisj : ∀ u ∈ vertices S, inTri T₁ u → inTri T₂ u → dot (lift R.p₁) u = 0 →
      u = canon T₁.e_A ∨ u = canon T₁.e_B := by
    intro u huv hu₁ hu₂ hp₁u
    have hu_ne : u ≠ 0 := ne_zero_of_mem_vertices huv
    obtain ⟨w₁, hw₁u, sB₁, hsB₁, sA₁, hsA₁, hw₁_eq⟩ := hbase₁ u hu₁ hp₁u
    obtain ⟨w₂, hw₂u, sB₂, hsB₂, sA₂, hsA₂, hw₂_eq⟩ := hbase₂ u hu₂ hp₁u
    have hw₁_ne : w₁ ≠ 0 := by rcases hw₁u with rfl | rfl <;> simp [hu_ne]
    have hsum₁_pos : 0 < sB₁ + sA₁ := by
      by_contra hle
      have hsB₁0 : sB₁ = 0 := by linarith
      have hsA₁0 : sA₁ = 0 := by linarith
      rw [hsB₁0, hsA₁0] at hw₁_eq; simp [vec] at hw₁_eq
      exact hw₁_ne hw₁_eq
    have hw₂_ne : w₂ ≠ 0 := by rcases hw₂u with rfl | rfl <;> simp [hu_ne]
    have hsum₂_pos : 0 < sB₂ + sA₂ := by
      by_contra hle
      have hsB₂0 : sB₂ = 0 := by linarith
      have hsA₂0 : sA₂ = 0 := by linarith
      rw [hsB₂0, hsA₂0] at hw₂_eq; simp [vec] at hw₂_eq
      exact hw₂_ne hw₂_eq
    have hw_pm : w₁ = w₂ ∨ w₁ = -w₂ := by
      rcases hw₁u with rfl | rfl <;> rcases hw₂u with rfl | rfl <;> simp
    have hw_eq : w₁ = w₂ := by
      rcases hw_pm with h | h
      · exact h
      · exfalso
        have hd1 : 0 < dot (lift R.p₂) w₁ := by rw [hw₁_eq, R.dot_lift_p₂_vec]; positivity
        have hd2 : 0 < dot (lift R.p₂) w₂ := by rw [hw₂_eq, R.dot_lift_p₂_vec]; positivity
        rw [h, dot_neg_right] at hd1; linarith
    have hdiff : R.vec (sA₁ * x₀ - (sB₂ * x₀ + sA₂)) ((sB₁ + sA₁) - (sB₂ + sA₂)) 0 = 0 := by
      have : w₁ - w₂ = 0 := sub_eq_zero.mpr hw_eq
      rw [hw₁_eq, hw₂_eq] at this
      dsimp [vec] at this ⊢; ext i; have hi := congr_fun this i; simp at hi ⊢; linarith
    rcases R.vec_eq_zero_iff.mp hdiff with ⟨hXeq, hYeq, _⟩
    have hkey : sB₁ * x₀ + sA₂ * (1 - x₀) = 0 := by linear_combination -hXeq + x₀ * hYeq
    have hsB₁0 : sB₁ = 0 := by nlinarith
    have hsA₁_ne : sA₁ ≠ 0 := by linarith
    have hw₁_smul : w₁ = sA₁ • e_A₁ := by
      rw [hw₁_eq, hsB₁0, zero_add]; dsimp [e_A₁, vec]; ext i; simp; ring
    have hu_can : u = canon e_A₁ := by
      calc u = canon u := (canon_of_mem_vertices huv).symm
        _ = canon w₁ := by rcases hw₁u with rfl | rfl <;> simp
        _ = canon e_A₁ := by rw [hw₁_smul, canon_smul hsA₁_ne]
    have hmem_set : canon e_A₁ ∈ ({canon T₁.e_A, canon T₁.e_B} : Set Vec3) := by
      rw [hsetAB₁]; exact Set.mem_insert _ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_set
    rwa [hu_can]
  exact lemma_2_11_vert T₁ T₂ R.hQ_ord hQ_p₁ hT₁_sol hT₁_bw hT₂_sol (Or.inr hT₂_wide)
    hQ₁ hQ₂ hdisj R.hbad₁

/-! ### Step 1: Boundary Endpoints `A, B, C, D` Are Not Ordinary -/

theorem A_not_ordinary {m : Pt2} (hm : m ∈ R.H) (hum : R.u m = 0) :
    lineVert R.p₁ m ∉ ordVertices S := by
  intro hA_ord
  have hm_S : m ∈ S := (R.mem_H_iff.mp hm).1
  have hmp₁ : R.p₁ ≠ m := (R.mem_H_iff.mp hm).2.1.symm
  have hcm : dot (lift m) R.b_X ≠ 0 := R.dot_b_X_ne_zero hm
  set A := lineVert R.p₁ m
  set Q := lineVert R.p₁ R.p₂
  set e_B := R.vec 0 1 0
  set e_A := R.vec 1 0 0
  set e_P := R.vec (R.v m) 0 1
  have he_B_ne : e_B ≠ 0 := R.vec_ne_zero (Or.inr (Or.inl one_ne_zero))
  have he_A_ne : e_A ≠ 0 := R.vec_ne_zero (Or.inl one_ne_zero)
  have hcanB : canon e_B = A := by
    apply canon_eq_lineVert_of_ortho hmp₁ he_B_ne
    · rw [R.dot_lift_p₁_vec, zero_mul]
    · rw [R.dot_lift_H_vec hm, hum]; ring
  have hcanA : canon e_A = Q := by
    have : e_A = R.b_X := by simp [e_A, vec]
    rw [this]; exact R.canon_b_X_eq_Q
  -- Every h ∈ R.H with h ≠ m has 0 < R.u h
  have hu_pos : ∀ h ∈ R.H, h ≠ m → 0 < R.u h := by
    intro h hh hhm
    refine lt_of_le_of_ne (R.u_nonneg hh) ?_
    intro huh0
    have hh_S : h ∈ S := (R.mem_H_iff.mp hh).1
    have hhp₁ : h ≠ R.p₁ := (R.mem_H_iff.mp hh).2.1
    have hA_ord' : isOrdinary S A := mem_ordVertices_iff.mp hA_ord
    have hp₁_in : R.p₁ ∈ incLines S A :=
      Finset.mem_filter.mpr ⟨R.hp₁, by simp [A, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hmp₁)]⟩
    have hm_in : m ∈ incLines S A :=
      Finset.mem_filter.mpr ⟨hm_S, by simp [A, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hmp₁)]⟩
    have hh_in : h ∈ incLines S A := by
      refine Finset.mem_filter.mpr ⟨hh_S, ?_⟩
      rw [← hcanB, dot_canon_eq_zero_iff he_B_ne, R.dot_lift_H_vec hh, ← huh0]
      ring
    have hsub : ({R.p₁, m, h} : Finset Pt2) ⊆ incLines S A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({R.p₁, m, h} : Finset Pt2).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hmp₁, hhp₁.symm]),
          Finset.card_pair hhm.symm]
    have := Finset.card_le_card hsub
    rw [hc3, hA_ord'.2] at this; omega
  -- Build T on R.p₁ with q₁ = R.p₂, q₂ = m
  rcases mkTriOfDualBasis R.hp₁ R.hp₂ hm_S
    (e_B := e_B) (e_A := e_A) (e_P := e_P)
    (by rw [R.dot_lift_p₂_vec, zero_mul])
    (by rw [R.dot_lift_H_vec hm]; ring)
    (by rw [R.dot_lift_p₁_vec, one_mul]; exact ne_of_gt R.hp₁_V)
    (by rw [R.dot_lift_p₁_vec, zero_mul])
    (by rw [R.dot_lift_p₂_vec, zero_mul])
    (by rw [R.dot_lift_H_vec hm]; simp [hcm])
    (by rw [R.dot_lift_p₁_vec, zero_mul])
    (by rw [R.dot_lift_H_vec hm, hum]; ring)
    (by rw [R.dot_lift_p₂_vec, one_mul]; exact ne_of_gt R.hp₂_U)
    with ⟨T, _, hsetAB, _, hsol_imp, hwide_imp⟩
  have hsol : isSolid T := by
    apply hsol_imp
    intro h hhS ⟨h1, h2⟩
    rcases R.mem_S_cases hhS with rfl | rfl | hhH
    · rw [R.dot_lift_p₁_vec 1 0 0, zero_mul, mul_zero] at h1; linarith
    · rw [R.dot_lift_p₂_vec (R.v m) 0 1, zero_mul, zero_mul] at h1; linarith
    · by_cases hhm : h = m
      · subst hhm
        have hmP : dot (lift h) e_P = 0 := by rw [R.dot_lift_H_vec hhH]; ring
        rw [hmP, zero_mul] at h1; linarith
      · have hup : 0 < R.u h := hu_pos h hhH hhm
        have hAB : dot (lift h) e_A * dot (lift h) e_B < 0 := by
          rw [R.dot_lift_H_vec hhH, R.dot_lift_H_vec hhH]
          have hc2 : 0 < (dot (lift h) R.b_X) ^ 2 := sq_pos_of_ne_zero (R.dot_b_X_ne_zero hhH)
          have heq : (dot (lift h) R.b_X * (1 - R.u h * 0 - R.v h * 0)) *
              (dot (lift h) R.b_X * (0 - R.u h * 1 - R.v h * 0)) =
              -(dot (lift h) R.b_X) ^ 2 * R.u h := by ring
          rw [heq]; nlinarith
        have hpos_prod : 0 < (dot (lift h) e_P * dot (lift h) e_A) *
            (dot (lift h) e_P * dot (lift h) e_B) := mul_pos_of_neg_of_neg h1 h2
        have hnonpos_prod : (dot (lift h) e_P * dot (lift h) e_A) *
            (dot (lift h) e_P * dot (lift h) e_B) ≤ 0 := by
          have : (dot (lift h) e_P * dot (lift h) e_A) * (dot (lift h) e_P * dot (lift h) e_B) =
              (dot (lift h) e_P) ^ 2 * (dot (lift h) e_A * dot (lift h) e_B) := by ring
          rw [this]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hAB)
        linarith
  have hwide : isWide T := by
    apply hwide_imp
    intro h hhS hhp₁ _
    rcases R.mem_S_cases hhS with rfl | rfl | hhH
    · exact absurd rfl hhp₁
    · rw [R.dot_lift_p₂_vec 1 0 0, zero_mul, zero_mul]
    · by_cases hhm : h = m
      · subst hhm
        rw [R.dot_lift_H_vec hhH 0 1 0, hum]; simp
      · have hup : 0 < R.u h := hu_pos h hhH hhm
        rw [R.dot_lift_H_vec hhH, R.dot_lift_H_vec hhH]
        have hc2 : 0 < (dot (lift h) R.b_X) ^ 2 := sq_pos_of_ne_zero (R.dot_b_X_ne_zero hhH)
        have heq : (dot (lift h) R.b_X * (1 - R.u h * 0 - R.v h * 0)) *
            (dot (lift h) R.b_X * (0 - R.u h * 1 - R.v h * 0)) =
            -(dot (lift h) R.b_X) ^ 2 * R.u h := by ring
        rw [heq]; nlinarith
  obtain ⟨R₀, hR₀_ord, _, hR₀_neA, hR₀_neB, hR₀_case⟩ := lemma_2_8 T hsol (Or.inr hwide)
  have hnu_empty : ¬ isAttached S R.p₁ R₀ := by
    intro hatt
    have hpos : 0 < nu S R.p₁ := Finset.card_pos.mpr ⟨R₀, Finset.mem_filter.mpr ⟨hR₀_ord, hatt⟩⟩
    have := R.hbad₁.2; omega
  have hR₀_on : dot (lift R.p₁) R₀ = 0 := hR₀_case.resolve_right hnu_empty
  have hR₀_notin : R₀ ∉ ({canon e_A, canon e_B} : Set Vec3) := by
    rw [← hsetAB]; simp [hR₀_neA, hR₀_neB]
  rw [hcanA, hcanB] at hR₀_notin
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hR₀_notin
  have hQA_ne : Q ≠ A := by
    intro heq
    have hp₂Q : dot (lift R.p₂) Q = 0 := by
      simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero R.hp12)]
    rw [heq, ← hcanB, dot_canon_eq_zero_iff he_B_ne, R.dot_lift_p₂_vec, one_mul] at hp₂Q
    exact ne_of_gt R.hp₂_U hp₂Q
  set ordOn := (ordVertices S).filter (fun u => dot (lift R.p₁) u = 0)
  have hsub : ({Q, A, R₀} : Finset Vec3) ⊆ ordOn := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨R.hQ_ord, by simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero R.hp12)]⟩
    · exact Finset.mem_filter.mpr ⟨hA_ord, by simp [A, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hmp₁)]⟩
    · exact Finset.mem_filter.mpr ⟨hR₀_ord, hR₀_on⟩
  have hc3 : ({Q, A, R₀} : Finset Vec3).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hQA_ne, Ne.symm hR₀_notin.1]),
        Finset.card_pair (Ne.symm hR₀_notin.2)]
  have hge3 : 3 ≤ mu S R.p₁ := by
    change 3 ≤ ordOn.card; rw [← hc3]; exact Finset.card_le_card hsub
  have := R.hbad₁.1; omega

/-! ### Step 2: No Interior Boundary Points & Extraction of Four Corner Lines `l₃, l₄, l₅, l₆` -/

lemma exists_two_u0 :
    ∃ m₀ ∈ R.H, ∃ m₁ ∈ R.H, m₀ ≠ m₁ ∧ R.u m₀ = 0 ∧ R.u m₁ = 0 := by
  rcases R.hex_u0 with ⟨m₀, hm₀, hu0⟩
  have hu_m₀ : R.u m₀ = 0 := hu0
  have hnot_ord : lineVert R.p₁ m₀ ∉ ordVertices S := R.A_not_ordinary hm₀ hu_m₀
  have hm₀_S : m₀ ∈ S := (R.mem_H_iff.mp hm₀).1
  have hmp₁ : R.p₁ ≠ m₀ := (R.mem_H_iff.mp hm₀).2.1.symm
  set A := lineVert R.p₁ m₀
  have hA_v : A ∈ vertices S := lineVert_mem_vertices R.hp₁ hm₀_S hmp₁
  have hcard_ne : (incLines S A).card ≠ 2 := fun hc2 =>
    hnot_ord (mem_ordVertices_iff.mpr ⟨hA_v, hc2⟩)
  have hp₁_in : R.p₁ ∈ incLines S A :=
    Finset.mem_filter.mpr ⟨R.hp₁, by simp [A, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hmp₁)]⟩
  have hm₀_in : m₀ ∈ incLines S A :=
    Finset.mem_filter.mpr ⟨hm₀_S, by simp [A, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hmp₁)]⟩
  obtain ⟨m₁, hm₁_in, hm₁_p₁, hm₁_m₀⟩ :=
    exists_third_of_card_ne_two hp₁_in hm₀_in hmp₁ hcard_ne
  rcases Finset.mem_filter.mp hm₁_in with ⟨hm₁_S, hm₁_A⟩
  have heB_ne : R.vec 0 1 0 ≠ 0 := R.vec_ne_zero (Or.inr (Or.inl one_ne_zero))
  have hcanB : canon (R.vec 0 1 0) = A := by
    apply canon_eq_lineVert_of_ortho hmp₁ heB_ne
    · rw [R.dot_lift_p₁_vec, zero_mul]
    · rw [R.dot_lift_H_vec hm₀, hu_m₀]; ring
  rw [← hcanB, dot_canon_eq_zero_iff heB_ne] at hm₁_A
  have hm₁_p₂ : m₁ ≠ R.p₂ := by
    intro rfl
    rw [R.dot_lift_p₂_vec, one_mul] at hm₁_A
    exact ne_of_gt R.hp₂_U hm₁_A
  have hm₁ : m₁ ∈ R.H := R.mem_H_iff.mpr ⟨hm₁_S, hm₁_p₁, hm₁_p₂⟩
  rw [R.dot_lift_H_vec hm₁] at hm₁_A
  have hu_m₁ : R.u m₁ = 0 := by
    have := (mul_eq_zero.mp hm₁_A).resolve_left (R.dot_b_X_ne_zero hm₁)
    linarith
  exact ⟨m₀, hm₀, m₁, hm₁, hm₁_m₀.symm, hu_m₀, hu_m₁⟩

lemma exists_two_u1 :
    ∃ n₀ ∈ R.H, ∃ n₁ ∈ R.H, n₀ ≠ n₁ ∧ R.u n₀ = 1 ∧ R.u n₁ = 1 := by
  obtain ⟨n₀, hn₀, n₁, hn₁, hne, hu0, hu1⟩ := R.flipX.exists_two_u0
  rw [R.flipX_H] at hn₀ hn₁
  rw [R.flipX_u hn₀] at hu0
  rw [R.flipX_u hn₁] at hu1
  exact ⟨n₀, hn₀, n₁, hn₁, hne, by linarith, by linarith⟩

theorem no_v0_interior {l : Pt2} (hl : l ∈ R.H) (hvl : R.v l = 0) :
    R.u l = 0 ∨ R.u l = 1 := by
  by_contra hnot
  push Not at hnot
  have hul_pos : 0 < R.u l := lt_of_le_of_ne (R.u_nonneg hl) hnot.1.symm
  have hul_lt1 : R.u l < 1 := lt_of_le_of_ne (R.u_le_one hl) hnot.2
  -- Extract m ∈ R.H with R.u m = 0 and 0 < R.v m
  obtain ⟨m₀, hm₀, m₁, hm₁, hm_ne, hum₀, hum₁⟩ := R.exists_two_u0
  have hvm_exists : ∃ m ∈ R.H, R.u m = 0 ∧ 0 < R.v m := by
    by_cases hv0 : R.v m₀ = 0
    · refine ⟨m₁, hm₁, hum₁, lt_of_le_of_ne (R.v_nonneg hm₁) ?_⟩
      intro hv1
      exact hm_ne (R.uv_inj hm₀ hm₁ (hum₀.trans hum₁.symm) (hv0.trans hv1))
    · exact ⟨m₀, hm₀, hum₀, lt_of_le_of_ne (R.v_nonneg hm₀) (Ne.symm hv0)⟩
  -- Extract n ∈ R.H with R.u n = 1 and 0 < R.v n
  obtain ⟨n₀, hn₀, n₁, hn₁, hn_ne, hun₀, hun₁⟩ := R.exists_two_u1
  have hvn_exists : ∃ n ∈ R.H, R.u n = 1 ∧ 0 < R.v n := by
    by_cases hv0 : R.v n₀ = 0
    · refine ⟨n₁, hn₁, hun₁, lt_of_le_of_ne (R.v_nonneg hn₁) ?_⟩
      intro hv1
      exact hn_ne (R.uv_inj hn₀ hn₁ (hun₀.trans hun₁.symm) (hv0.trans hv1))
    · exact ⟨n₀, hn₀, hun₀, lt_of_le_of_ne (R.v_nonneg hn₀) (Ne.symm hv0)⟩
  rcases hvm_exists with ⟨m, hm, hum, hvm⟩
  rcases hvn_exists with ⟨n, hn, hun, hvn⟩
  exact R.contradict_p₁_split hul_pos hul_lt1 hm hl hn hum rfl hun
    (X₁ := R.u l * R.v m) (Y₁ := R.v m) (W₁ := R.u l)
    (X₂ := R.u l * R.v n) (Y₂ := R.v n) (W₂ := -(1 - R.u l))
    hvm (ne_of_gt hul_pos) hvn (by linarith)
    (by rw [hum]; ring)
    (by rw [hvl]; ring)
    (by rw [hvl]; ring)
    (by rw [hun]; ring)
    (by
      intro h hh ⟨h1, h2⟩
      have hvh : 0 ≤ R.v h := R.v_nonneg hh
      have huh : 0 ≤ R.u h := R.u_nonneg hh
      have heq : R.u l * R.v m - R.u h * R.v m - R.v h * R.u l =
          R.v m * (R.u l - R.u h) - R.v h * R.u l := by ring
      rw [heq] at h1 h2
      have hvh_ul : 0 ≤ R.v h * R.u l := mul_nonneg hvh (le_of_lt hul_pos)
      have hgP : 0 < R.v m * (R.u l - R.u h) - R.v h * R.u l := by nlinarith
      have hdiff_neg : R.u l - R.u h < 0 := by nlinarith
      nlinarith)
    (Or.inr (by
      intro h hh hg0
      have hvh : 0 ≤ R.v h := R.v_nonneg hh
      have huh : 0 ≤ R.u h := R.u_nonneg hh
      have hvh_ul : 0 ≤ R.v h * R.u l := mul_nonneg hvh (le_of_lt hul_pos)
      have hge : 0 ≤ R.u l - R.u h := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hge (by linarith)))
    (by
      intro h hh ⟨h1, h2⟩
      have hvh : 0 ≤ R.v h := R.v_nonneg hh
      have huh1 : R.u h ≤ 1 := R.u_le_one hh
      have heq : R.u l * R.v n - R.u h * R.v n - R.v h * -(1 - R.u l) =
          R.v n * (R.u l - R.u h) + R.v h * (1 - R.u l) := by ring
      rw [heq] at h1 h2
      have hvh_1ul : 0 ≤ R.v h * (1 - R.u l) := mul_nonneg hvh (by linarith)
      have hgP : R.v n * (R.u l - R.u h) + R.v h * (1 - R.u l) < 0 := by nlinarith
      have hdiff_pos : 0 < R.u l - R.u h := by nlinarith
      nlinarith)
    (by
      intro h hh hg0
      have hvh : 0 ≤ R.v h := R.v_nonneg hh
      have huh1 : R.u h ≤ 1 := R.u_le_one hh
      have hvh_1ul : 0 ≤ R.v h * (1 - R.u l) := mul_nonneg hvh (by linarith)
      have hle : R.u l - R.u h ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hle)

theorem no_v1_interior {l : Pt2} (hl : l ∈ R.H) (hvl : R.v l = 1) :
    R.u l = 0 ∨ R.u l = 1 := by
  have hl' : l ∈ R.flipX.H := hl
  have hv' : R.flipX.v l = 0 := by rw [R.flipX_v hl, hvl, sub_self]
  rcases R.flipX.no_v0_interior hl' hv' with h | h
  · rw [R.flipX_u hl] at h; exact Or.inr (by linarith)
  · rw [R.flipX_u hl] at h; exact Or.inl (by linarith)

theorem no_u0_interior {l : Pt2} (hl : l ∈ R.H) (hul : R.u l = 0) :
    R.v l = 0 ∨ R.v l = 1 := by
  have hl' : l ∈ R.swap12.H := by rwa [R.swap12_H]
  exact R.swap12.no_v0_interior hl' hul

theorem no_u1_interior {l : Pt2} (hl : l ∈ R.H) (hul : R.u l = 1) :
    R.v l = 0 ∨ R.v l = 1 := by
  have hl' : l ∈ R.swap12.H := by rwa [R.swap12_H]
  exact R.swap12.no_v1_interior hl' hul

/-- Extracts the four corner lines `l₃:(0,0)`, `l₄:(1,1)`, `l₅:(1,0)`, `l₆:(0,1)` in `R.H`
and shows every remaining `h ∈ R.H` lies strictly inside `(0, 1) × (0, 1)`. -/
theorem exists_corners :
    ∃ l₃ ∈ R.H, ∃ l₄ ∈ R.H, ∃ l₅ ∈ R.H, ∃ l₆ ∈ R.H,
      R.u l₃ = 0 ∧ R.v l₃ = 0 ∧
      R.u l₄ = 1 ∧ R.v l₄ = 1 ∧
      R.u l₅ = 1 ∧ R.v l₅ = 0 ∧
      R.u l₆ = 0 ∧ R.v l₆ = 1 ∧
      ({l₃, l₄, l₅, l₆} : Finset Pt2).card = 4 ∧
      ∀ h ∈ R.H, h ∉ ({l₃, l₄, l₅, l₆} : Finset Pt2) →
        0 < R.u h ∧ R.u h < 1 ∧ 0 < R.v h ∧ R.v h < 1 := by
  obtain ⟨m₀, hm₀, m₁, hm₁, hm_ne, hum₀, hum₁⟩ := R.exists_two_u0
  have hc_u0 : (∃ l₃ ∈ R.H, R.u l₃ = 0 ∧ R.v l₃ = 0) ∧
               (∃ l₆ ∈ R.H, R.u l₆ = 0 ∧ R.v l₆ = 1) := by
    rcases R.no_u0_interior hm₀ hum₀ with hv0 | hv0 <;>
    rcases R.no_u0_interior hm₁ hum₁ with hv1 | hv1
    · exfalso; exact hm_ne (R.uv_inj hm₀ hm₁ (hum₀.trans hum₁.symm) (hv0.trans hv1.symm))
    · exact ⟨⟨m₀, hm₀, hum₀, hv0⟩, ⟨m₁, hm₁, hum₁, hv1⟩⟩
    · exact ⟨⟨m₁, hm₁, hum₁, hv1⟩, ⟨m₀, hm₀, hum₀, hv0⟩⟩
    · exfalso; exact hm_ne (R.uv_inj hm₀ hm₁ (hum₀.trans hum₁.symm) (hv0.trans hv1.symm))
  obtain ⟨n₀, hn₀, n₁, hn₁, hn_ne, hun₀, hun₁⟩ := R.exists_two_u1
  have hc_u1 : (∃ l₅ ∈ R.H, R.u l₅ = 1 ∧ R.v l₅ = 0) ∧
               (∃ l₄ ∈ R.H, R.u l₄ = 1 ∧ R.v l₄ = 1) := by
    rcases R.no_u1_interior hn₀ hun₀ with hv0 | hv0 <;>
    rcases R.no_u1_interior hn₁ hun₁ with hv1 | hv1
    · exfalso; exact hn_ne (R.uv_inj hn₀ hn₁ (hun₀.trans hun₁.symm) (hv0.trans hv1.symm))
    · exact ⟨⟨n₀, hn₀, hun₀, hv0⟩, ⟨n₁, hn₁, hun₁, hv1⟩⟩
    · exact ⟨⟨n₁, hn₁, hun₁, hv1⟩, ⟨n₀, hn₀, hun₀, hv0⟩⟩
    · exfalso; exact hn_ne (R.uv_inj hn₀ hn₁ (hun₀.trans hun₁.symm) (hv0.trans hv1.symm))
  rcases hc_u0 with ⟨⟨l₃, hl₃, hu3, hv3⟩, ⟨l₆, hl₆, hu6, hv6⟩⟩
  rcases hc_u1 with ⟨⟨l₅, hl₅, hu5, hv5⟩, ⟨l₄, hl₄, hu4, hv4⟩⟩
  have h34 : l₃ ≠ l₄ := by rintro rfl; linarith
  have h35 : l₃ ≠ l₅ := by rintro rfl; linarith
  have h36 : l₃ ≠ l₆ := by rintro rfl; linarith
  have h45 : l₄ ≠ l₅ := by rintro rfl; linarith
  have h46 : l₄ ≠ l₆ := by rintro rfl; linarith
  have h56 : l₅ ≠ l₆ := by rintro rfl; linarith
  have hcard4 : ({l₃, l₄, l₅, l₆} : Finset Pt2).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h34, h35, h36]),
        Finset.card_insert_of_notMem (by simp [h45, h46]),
        Finset.card_pair h56]
  refine ⟨l₃, hl₃, l₄, hl₄, l₅, hl₅, l₆, hl₆,
    hu3, hv3, hu4, hv4, hu5, hv5, hu6, hv6, hcard4, ?_⟩
  intro h hh hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rcases hnot with ⟨hne3, hne4, hne5, hne6⟩
  have hu0_ne : R.u h ≠ 0 := by
    intro hu0
    rcases R.no_u0_interior hh hu0 with hv0 | hv1
    · exact hne3 (R.uv_inj hh hl₃ (hu0.trans hu3.symm) (hv0.trans hv3.symm))
    · exact hne6 (R.uv_inj hh hl₆ (hu0.trans hu6.symm) (hv1.trans hv6.symm))
  have hu1_ne : R.u h ≠ 1 := by
    intro hu1
    rcases R.no_u1_interior hh hu1 with hv0 | hv1
    · exact hne5 (R.uv_inj hh hl₅ (hu1.trans hu5.symm) (hv0.trans hv5.symm))
    · exact hne4 (R.uv_inj hh hl₄ (hu1.trans hu4.symm) (hv1.trans hv4.symm))
  have hv0_ne : R.v h ≠ 0 := by
    intro hv0
    rcases R.no_v0_interior hh hv0 with hu0 | hu1
    · exact hu0_ne hu0
    · exact hu1_ne hu1
  have hv1_ne : R.v h ≠ 1 := by
    intro hv1
    rcases R.no_v1_interior hh hv1 with hu0 | hu1
    · exact hu0_ne hu0
    · exact hu1_ne hu1
  exact ⟨lt_of_le_of_ne (R.u_nonneg hh) hu0_ne.symm,
         lt_of_le_of_ne (R.u_le_one hh) hu1_ne,
         lt_of_le_of_ne (R.v_nonneg hh) hv0_ne.symm,
         lt_of_le_of_ne (R.v_le_one hh) hv1_ne⟩

end RectSetup

/-! ### Constructing `RectSetup S` from Two Intersecting Bad Lines -/

theorem mkRectSetup {S : Finset Pt2}
    (hnp : ¬ IsNearPencil S)
    {p₁ p₂ : Pt2} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp12 : p₁ ≠ p₂)
    (hbad₁ : isBadLine S p₁) (hbad₂ : isBadLine S p₂)
    (hQ_ord : lineVert p₁ p₂ ∈ ordVertices S) :
    Nonempty (RectSetup S) := by
  set Q := lineVert p₁ p₂
  have hQ_ne : Q ≠ 0 := lineVert_ne_zero hp12
  have hQ_p₁ : dot (lift p₁) Q = 0 := by
    simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hp12)]
  have hQ_p₂ : dot (lift p₂) Q = 0 := by
    simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hp12)]
  set Hset := (S.erase p₁).erase p₂
  have hdQ_ne : ∀ h ∈ Hset, dot (lift h) Q ≠ 0 := by
    intro h hh hx0
    rcases Finset.mem_erase.mp hh with ⟨hh2, hh1_er⟩
    rcases Finset.mem_erase.mp hh1_er with ⟨hh1, hhS⟩
    have hQ : isOrdinary S Q := mem_ordVertices_iff.mp hQ_ord
    have hp1_in : p₁ ∈ incLines S Q := Finset.mem_filter.mpr ⟨hp₁, hQ_p₁⟩
    have hp2_in : p₂ ∈ incLines S Q := Finset.mem_filter.mpr ⟨hp₂, hQ_p₂⟩
    have hh_in : h ∈ incLines S Q := Finset.mem_filter.mpr ⟨hhS, hx0⟩
    have hsub : ({p₁, p₂, h} : Finset Pt2) ⊆ incLines S Q := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({p₁, p₂, h} : Finset Pt2).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hp12, hh1.symm]),
          Finset.card_pair hh2.symm]
    have := Finset.card_le_card hsub
    rw [hc3, hQ.2] at this; omega
  -- Helper constructing r_U for an arbitrary ordered pair (q₁, q₂) with lineVert q₁ q₂ = Q
  have hex_coord : ∀ (q₁ q₂ : Pt2), q₁ ∈ S → q₂ ∈ S → q₁ ≠ q₂ →
      isBadLine S q₁ → dot (lift q₁) Q = 0 → dot (lift q₂) Q = 0 →
      (∀ h ∈ Hset, h ≠ q₁ ∧ h ≠ q₂) →
      (S.erase q₂ ⊆ insert q₁ Hset) →
      ∃ b : Vec3, dot (lift q₁) b = 0 ∧ 0 < dot (lift q₂) b ∧
        (∀ h ∈ Hset, 0 ≤ -dot (lift h) b / dot (lift h) Q ∧
                     -dot (lift h) b / dot (lift h) Q ≤ 1) ∧
        (∃ h ∈ Hset, -dot (lift h) b / dot (lift h) Q = 0) ∧
        (∃ h ∈ Hset, -dot (lift h) b / dot (lift h) Q = 1) := by
    intro q₁ q₂ hq₁ hq₂ hq12 hbad hQ1 hQ2 hH_ne hS_sub
    have hQ_eq : Q = lineVert q₁ q₂ := by
      have hcQ : canon Q = Q := canon_lineVert p₁ p₂
      rw [← hcQ]
      exact canon_eq_lineVert_of_ortho hq12 hQ_ne hQ1 hQ2
    set r₀ := cross Q (lift q₁)
    have hr₀_q₁ : dot (lift q₁) r₀ = 0 := by simp [r₀]
    have hr₀_q₂ : dot (lift q₂) r₀ ≠ 0 := by
      have heq : dot (lift q₂) r₀ = dot Q (cross (lift q₁) (lift q₂)) := by
        dsimp [r₀]; rw [dot_comm, dot_cross_swap]
      rw [heq]
      rcases canon_exists_smul (cross_lift_ne_zero hq12) with ⟨c, hc, hcan⟩
      have hQ_c : Q = c • cross (lift q₁) (lift q₂) := hQ_eq.trans hcan
      rw [hQ_c, dot_smul_left]
      exact mul_ne_zero hc (mt dot_self_eq_zero.mp (cross_lift_ne_zero hq12))
    set r := if 0 < dot (lift q₂) r₀ then r₀ else -r₀
    have hr_q₁ : dot (lift q₁) r = 0 := by dsimp [r]; split_ifs <;> simp [hr₀_q₁]
    have hr_q₂ : 0 < dot (lift q₂) r := by
      dsimp [r]; split_ifs with h; exact h; simp; exact lt_of_le_of_ne (not_lt.mp h) hr₀_q₂
    set f : Pt2 → ℝ := fun h => -dot (lift h) r / dot (lift h) Q
    -- Since mu S q₁ = 2 and Q ∈ ordOn q₁, there exists M₁ ∈ ordOn q₁ with M₁ ≠ Q
    set ordOn := (ordVertices S).filter (fun u => dot (lift q₁) u = 0)
    have hQ_in : Q ∈ ordOn := Finset.mem_filter.mpr ⟨hQ_ord, hQ1⟩
    have hcard_ne1 : ordOn.card ≠ 1 := by have := hbad.1; change ordOn.card = 2 at this; omega
    have hex_M : ∃ M ∈ ordOn, M ≠ Q := by
      by_contra hall
      push Not at hall
      apply hcard_ne1
      have hEq : ordOn = {Q} := by
        ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx => hall x hx, by rintro rfl; exact hQ_in⟩
      rw [hEq, Finset.card_singleton]
    rcases hex_M with ⟨M, hM_in, hM_neQ⟩
    rcases Finset.mem_filter.mp hM_in with ⟨hM_ord, hM_q₁⟩
    rcases mem_ordVertices_iff.mp hM_ord with ⟨hM_v, hM_c2⟩
    have hq₁_incM : q₁ ∈ incLines S M := Finset.mem_filter.mpr ⟨hq₁, hM_q₁⟩
    have hex_h₁ : ∃ h₁ ∈ incLines S M, h₁ ≠ q₁ := by
      by_contra hall; push Not at hall
      have hEq : incLines S M = {q₁} := by
        ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx => hall x hx, by rintro rfl; exact hq₁_incM⟩
      rw [hEq, Finset.card_singleton] at hM_c2; omega
    rcases hex_h₁ with ⟨h₁, hh₁_inc, hh₁_ne1⟩
    rcases Finset.mem_filter.mp hh₁_inc with ⟨hh₁_S, hh₁_M⟩
    have hM_eq : M = lineVert q₁ h₁ := by
      rw [← canon_of_mem_vertices hM_v]
      exact canon_eq_lineVert_of_ortho hh₁_ne1.symm (ne_zero_of_mem_vertices hM_v) hM_q₁ hh₁_M
    have hh₁_ne2 : h₁ ≠ q₂ := by
      intro rfl; exact hM_neQ (hM_eq.trans hQ_eq.symm)
    have hh₁_H : h₁ ∈ Hset := by
      have hh_er2 : h₁ ∈ S.erase q₂ := Finset.mem_erase.mpr ⟨hh₁_ne2, hh₁_S⟩
      rcases Finset.mem_insert.mp (hS_sub hh_er2) with rfl | hhH
      · exact absurd rfl hh₁_ne1
      · exact hhH
    -- Show f is non-constant on Hset (otherwise S.erase q₂ ⊆ {q₁, h₁}, near-pencil!)
    have hex_h₂ : ∃ h₂ ∈ Hset, f h₂ ≠ f h₁ := by
      by_contra hall
      push Not at hall
      set w := f h₁ • Q + r
      have hw_q₂ : 0 < dot (lift q₂) w := by simp [w, hQ2, hr_q₂]
      have hw_ne : w ≠ 0 := fun h0 => by simp [h0] at hw_q₂
      have hw_q₁ : dot (lift q₁) w = 0 := by simp [w, hQ1, hr_q₁]
      have hw_H : ∀ h ∈ Hset, dot (lift h) w = 0 := by
        intro h hh
        have hfh := hall h hh
        have hdQ := hdQ_ne h hh
        simp only [w, dot_add_right, dot_smul_right]
        rw [← hfh]; dsimp [f]; field_simp [hdQ]; ring
      have hcan_w : canon w = M := by
        rw [hM_eq]
        exact canon_eq_lineVert_of_ortho hh₁_ne1.symm hw_ne hw_q₁ (hw_H h₁ hh₁_H)
      have hH_sub : Hset ⊆ {h₁} := by
        intro h hh
        simp only [Finset.mem_singleton]
        by_contra hne
        have hh_S : h ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).2
        have hh_ne1 : h ≠ q₁ := (hH_ne h hh).1
        have hh_M : dot (lift h) M = 0 := by
          rw [← hcan_w, dot_canon_eq_zero_iff hw_ne]; exact hw_H h hh
        have hh_inc : h ∈ incLines S M := Finset.mem_filter.mpr ⟨hh_S, hh_M⟩
        have hsub : ({q₁, h₁, h} : Finset Pt2) ⊆ incLines S M := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({q₁, h₁, h} : Finset Pt2).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hh₁_ne1.symm, hh_ne1.symm]),
              Finset.card_pair (Ne.symm hne)]
        have := Finset.card_le_card hsub
        rw [hc3, hM_c2] at this; omega
      apply hnp
      refine ⟨q₂, hq₂, ?_⟩
      apply (collinear_pair ℝ q₁ h₁).subset
      intro x hx
      have hx_er : x ∈ S.erase q₂ := Finset.mem_coe.mp hx
      rcases Finset.mem_insert.mp (hS_sub hx_er) with rfl | hxH
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Finset.mem_singleton.mp (hH_sub hxH))
    rcases hex_h₂ with ⟨h₂, hh₂_H, hfh_ne⟩
    have himg_ne : (Hset.image f).Nonempty := ⟨f h₁, Finset.mem_image_of_mem f hh₁_H⟩
    set fmin := (Hset.image f).min' himg_ne
    set fmax := (Hset.image f).max' himg_ne
    have hfmin_le : ∀ h ∈ Hset, fmin ≤ f h :=
      fun h hh => Finset.min'_le _ _ (Finset.mem_image_of_mem f hh)
    have hfmax_ge : ∀ h ∈ Hset, f h ≤ fmax :=
      fun h hh => Finset.le_max' _ _ (Finset.mem_image_of_mem f hh)
    have hf_lt : fmin < fmax := by
      have h1a := hfmin_le h₁ hh₁_H
      have h1b := hfmax_ge h₁ hh₁_H
      have h2a := hfmin_le h₂ hh₂_H
      have h2b := hfmax_ge h₂ hh₂_H
      rcases lt_or_gt_of_ne hfh_ne with hlt | hgt <;> linarith
    rcases Finset.mem_image.mp (Finset.min'_mem (Hset.image f) himg_ne) with ⟨hm₀, hhm₀, hfm₀⟩
    rcases Finset.mem_image.mp (Finset.max'_mem (Hset.image f) himg_ne) with ⟨hm₁, hhm₁, hfm₁⟩
    set Δ := fmax - fmin
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
    set b := Δ⁻¹ • (r + fmin • Q)
    have hval : ∀ h ∈ Hset, -dot (lift h) b / dot (lift h) Q = (f h - fmin) / Δ := by
      intro h hh
      have hdQ := hdQ_ne h hh
      dsimp [b, f]
      simp only [dot_smul_right, dot_add_right]
      field_simp [hdQ, hΔ_ne]
      ring
    refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
    · simp [b, hr_q₁, hQ1]
    · simp only [b, dot_smul_right, dot_add_right, hQ2, mul_zero, add_zero]
      exact mul_pos (inv_pos.mpr hΔ_pos) hr_q₂
    · intro h hh
      rw [hval h hh]
      exact ⟨div_nonneg (by linarith [hfmin_le h hh]) (le_of_lt hΔ_pos),
             (div_le_one hΔ_pos).mpr (by dsimp [Δ]; linarith [hfmax_ge h hh])⟩
    · refine ⟨hm₀, hhm₀, ?_⟩
      rw [hval hm₀ hhm₀, hfm₀, sub_self, zero_div]
    · refine ⟨hm₁, hhm₁, ?_⟩
      rw [hval hm₁ hhm₁, hfm₁]; exact div_self hΔ_ne
  obtain ⟨b_U, hp₁_U, hp₂_U, hu_b, hex_u0, hex_u1⟩ :=
    hex_coord p₁ p₂ hp₁ hp₂ hp12 hbad₁ hQ_p₁ hQ_p₂
      (fun h hh => ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1,
                    (Finset.mem_erase.mp hh).1⟩)
      (fun x hx => by
        rcases Finset.mem_erase.mp hx with ⟨hxp₂, hxS⟩
        by_cases hxp₁ : x = p₁
        · subst hxp₁; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxp₂, Finset.mem_erase.mpr ⟨hxp₁, hxS⟩⟩))
  obtain ⟨b_V, hp₂_V, hp₁_V, hv_b, hex_v0, hex_v1⟩ :=
    hex_coord p₂ p₁ hp₂ hp₁ hp12.symm hbad₂ hQ_p₂ hQ_p₁
      (fun h hh => ⟨(Finset.mem_erase.mp hh).1,
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1⟩)
      (fun x hx => by
        rcases Finset.mem_erase.mp hx with ⟨hxp₁, hxS⟩
        by_cases hxp₂ : x = p₂
        · subst hxp₂; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxp₂, Finset.mem_erase.mpr ⟨hxp₁, hxS⟩⟩))
  exact ⟨{
    p₁ := p₁, p₂ := p₂, hp₁ := hp₁, hp₂ := hp₂, hp12 := hp12,
    hbad₁ := hbad₁, hbad₂ := hbad₂, hQ_ord := hQ_ord,
    b_X := Q, b_U := b_U, b_V := b_V,
    hp₁_X := hQ_p₁, hp₁_U := hp₁_U, hp₁_V := hp₁_V,
    hp₂_X := hQ_p₂, hp₂_U := hp₂_U, hp₂_V := hp₂_V,
    hu_bounds := hu_b, hv_bounds := hv_b,
    hex_u0 := hex_u0, hex_u1 := hex_u1,
    hex_v0 := hex_v0, hex_v1 := hex_v1
  }⟩

namespace RectSetup

/-! ### Step 3: Diagonal Reduction (`R.u h = R.v h` for all interior lines `h ∈ H₀`) -/

/-- Shared `T₂ = SRB` check on `R.p₁` used in both Subcase 3a (`u_l + v_l < 1`)
and Subcase 3c (`u_l + v_l = 1`). -/
lemma T₂_SRB_props {S : Finset Pt2} (R : RectSetup S)
    {l l₅ : Pt2} (hul0 : 0 < R.u l) (hul1 : R.u l < 1) (hvlt : R.v l < R.u l)
    (hu5 : R.u l₅ = 1)
    (hslope : ∀ h ∈ R.H, h ≠ l₅ → R.u h * R.v l ≤ R.v h * R.u l) :
    (∀ h ∈ R.H,
      ¬ (((R.u l - R.v l) - R.u h * (1 - R.v l) - R.v h * -(1 - R.u l)) * (1 - R.u h) < 0 ∧
         ((R.u l - R.v l) - R.u h * (1 - R.v l) - R.v h * -(1 - R.u l)) * (R.u l - R.u h) < 0)) ∧
    (∀ h ∈ R.H,
      (R.u l - R.v l) - R.u h * (1 - R.v l) - R.v h * -(1 - R.u l) = 0 →
      (1 - R.u h) * (R.u l - R.u h) ≤ 0) := by
  have huv_pos : 0 < R.u l - R.v l := by linarith
  have h1ul_pos : 0 < 1 - R.u l := by linarith
  have hid : ∀ h : Pt2,
      R.u l * ((R.u l - R.v l) - R.u h * (1 - R.v l) - R.v h * -(1 - R.u l)) =
        (R.u l - R.v l) * (R.u l - R.u h) +
        (1 - R.u l) * (R.v h * R.u l - R.u h * R.v l) := by
    intro h; ring
  constructor
  · intro h hh ⟨h1, h2⟩
    by_cases hh5 : h = l₅
    · subst hh5; rw [hu5, sub_self, mul_zero] at h1; linarith
    · have hsl : 0 ≤ R.v h * R.u l - R.u h * R.v l := by linarith [hslope h hh hh5]
      have hterm2 : 0 ≤ (1 - R.u l) * (R.v h * R.u l - R.u h * R.v l) :=
        mul_nonneg (le_of_lt h1ul_pos) hsl
      have huh1 : 0 ≤ 1 - R.u h := by linarith [R.u_le_one hh]
      set g₂ := (R.u l - R.v l) - R.u h * (1 - R.v l) - R.v h * -(1 - R.u l)
      have hg₂_neg : g₂ < 0 := by nlinarith
      have hdiff_pos : 0 < R.u l - R.u h := by nlinarith
      have hprod_pos : 0 < (R.u l - R.v l) * (R.u l - R.u h) := mul_pos huv_pos hdiff_pos
      have hid_h : R.u l * g₂ = (R.u l - R.v l) * (R.u l - R.u h) +
          (1 - R.u l) * (R.v h * R.u l - R.u h * R.v l) := hid h
      have hlhs_neg : R.u l * g₂ < 0 := mul_neg_of_pos_of_neg hul0 hg₂_neg
      linarith
  · intro h hh hg0
    by_cases hh5 : h = l₅
    · subst hh5; rw [hu5, sub_self, zero_mul]
    · have hsl : 0 ≤ R.v h * R.u l - R.u h * R.v l := by linarith [hslope h hh hh5]
      have hterm2 : 0 ≤ (1 - R.u l) * (R.v h * R.u l - R.u h * R.v l) :=
        mul_nonneg (le_of_lt h1ul_pos) hsl
      have hid_h := hid h
      rw [hg0, mul_zero] at hid_h
      have hprod_le : (R.u l - R.v l) * (R.u l - R.u h) ≤ 0 := by linarith
      have hdiff_le : R.u l - R.u h ≤ 0 := nonpos_of_mul_nonpos_right hprod_le huv_pos
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [R.u_le_one hh]) hdiff_le

/-- Subcase 3a: `l ∈ R.H` with `0 < v_l < u_l < 1`, `u_l + v_l < 1`, and minimal `v / (u - v)`. -/
lemma subcase_3a {S : Finset Pt2} (R : RectSetup S)
    {l₄ l₅ l₆ l : Pt2}
    (hl₄ : l₄ ∈ R.H) (hl₅ : l₅ ∈ R.H) (hl₆ : l₆ ∈ R.H) (hl : l ∈ R.H)
    (hu4 : R.u l₄ = 1) (hv4 : R.v l₄ = 1)
    (hu5 : R.u l₅ = 1) (hv5 : R.v l₅ = 0)
    (hu6 : R.u l₆ = 0) (hv6 : R.v l₆ = 1)
    (hvl0 : 0 < R.v l) (hvlt : R.v l < R.u l) (hul1 : R.u l < 1)
    (hsum_lt : R.u l + R.v l < 1)
    (hslope : ∀ h ∈ R.H, h ≠ l₅ → R.u h * R.v l ≤ R.v h * R.u l) :
    False := by
  have hul0 : 0 < R.u l := lt_trans hvl0 hvlt
  have h1vl : 0 < 1 - R.v l := by linarith
  rcases R.T₂_SRB_props hul0 hul1 hvlt hu5 hslope with ⟨hsol₂, hwide₂⟩
  exact R.contradict_p₁_split hul0 hul1 hl₆ hl hl₄ hu6 rfl hu4
    (X₁ := R.u l) (Y₁ := 1 - R.v l) (W₁ := R.u l)
    (X₂ := R.u l - R.v l) (Y₂ := 1 - R.v l) (W₂ := -(1 - R.u l))
    h1vl (ne_of_gt hul0) h1vl (by linarith)
    (by rw [hu6, hv6]; ring)
    (by ring)
    (by ring)
    (by rw [hu4, hv4]; ring)
    (by
      intro h hh ⟨h1, h2⟩
      by_cases hh5 : h = l₅
      · subst hh5
        rw [hu5, hv5] at h1
        have hg_neg : R.u l - 1 * (1 - R.v l) - 0 * R.u l < 0 := by linarith
        have hx_neg : R.u l - 1 < 0 := by linarith
        have : 0 < (R.u l - 1 * (1 - R.v l) - 0 * R.u l) * (R.u l - 1) :=
          mul_pos_of_neg_of_neg hg_neg hx_neg
        linarith
      · have hsl : 0 ≤ R.v h * R.u l - R.u h * R.v l := by linarith [hslope h hh hh5]
        have huh : 0 ≤ R.u h := R.u_nonneg hh
        set g₁ := R.u l - R.u h * (1 - R.v l) - R.v h * R.u l
        have hg₁_pos : 0 < g₁ := by nlinarith
        have hg₁_le : g₁ ≤ R.u l - R.u h := by
          have : g₁ = (R.u l - R.u h) - (R.v h * R.u l - R.u h * R.v l) := by dsimp [g₁]; ring
          linarith
        have hdiff_pos : 0 < R.u l - R.u h := lt_of_lt_of_le hg₁_pos hg₁_le
        have : 0 < g₁ * (R.u l - R.u h) := mul_pos hg₁_pos hdiff_pos
        linarith)
    (Or.inr (by
      intro h hh hg0
      by_cases hh5 : h = l₅
      · subst hh5; rw [hu5, hv5] at hg0; exfalso; linarith
      · have hsl : 0 ≤ R.v h * R.u l - R.u h * R.v l := by linarith [hslope h hh hh5]
        have hge : 0 ≤ R.u l - R.u h := by
          have : R.u l - R.u h = (R.u l - R.u h * (1 - R.v l) - R.v h * R.u l) +
              (R.v h * R.u l - R.u h * R.v l) := by ring
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hge (by linarith [R.u_nonneg hh])))
    hsol₂ hwide₂

/-- Subcase 3b: `l ∈ R.H` with `0 < v_l < u_l < 1`, `1 < u_l + v_l`, minimal `v / (u - v)`,
and maximal `v` among lines achieving that minimum. -/
lemma subcase_3b {S : Finset Pt2} (R : RectSetup S)
    {l₃ l₅ l₆ l : Pt2}
    (hl₃ : l₃ ∈ R.H) (hl₅ : l₅ ∈ R.H) (hl₆ : l₆ ∈ R.H) (hl : l ∈ R.H)
    (hu3 : R.u l₃ = 0) (hv3 : R.v l₃ = 0)
    (hu5 : R.u l₅ = 1) (hv5 : R.v l₅ = 0)
    (hu6 : R.u l₆ = 0) (hv6 : R.v l₆ = 1)
    (hvl0 : 0 < R.v l) (hvlt : R.v l < R.u l) (hul1 : R.u l < 1)
    (hsum_gt : 1 < R.u l + R.v l)
    (hslope : ∀ h ∈ R.H, h ≠ l₅ → R.u h * R.v l ≤ R.v h * R.u l)
    (htie : ∀ h ∈ R.H, h ≠ l₅ → R.u h * R.v l = R.v h * R.u l → R.v h ≤ R.v l) :
    False := by
  have hul0 : 0 < R.u l := lt_trans hvl0 hvlt
  have hvl1 : R.v l < 1 := lt_trans hvlt hul1
  have h1vl : 0 < 1 - R.v l := by linarith
  have hl₃' : l₃ ∈ R.swap12.H := by rwa [R.swap12_H]
  have hl' : l ∈ R.swap12.H := by rwa [R.swap12_H]
  have hl₆' : l₆ ∈ R.swap12.H := by rwa [R.swap12_H]
  have hid₂ : ∀ h : Pt2,
      R.v l * (R.u l - R.v h * R.u l - R.u h * (1 - R.v l)) =
        R.u l * (R.v l - R.v h) + (1 - R.v l) * (R.v h * R.u l - R.u h * R.v l) := by
    intro h; ring
  exact R.swap12.contradict_p₁_split hvl0 hvl1 hl₃' hl' hl₆' hv3 rfl hv6
    (X₁ := 0) (Y₁ := R.u l) (W₁ := -R.v l)
    (X₂ := R.u l) (Y₂ := R.u l) (W₂ := 1 - R.v l)
    hul0 (by linarith) hul0 (ne_of_gt h1vl)
    (by simp [hu3, hv3])
    (by simp; ring)
    (by simp; ring)
    (by simp [hu6, hv6])
    (by
      intro h hh' ⟨h1, h2⟩
      have hh : h ∈ R.H := by rwa [← R.swap12_H]
      simp only [swap12_u, swap12_v] at h1 h2
      by_cases hh5 : h = l₅
      · subst hh5
        rw [hu5, hv5] at h1
        have : 0 < (0 - 0 * R.u l - 1 * -R.v l) * (R.v l - 0) := by
          have heq : (0 - 0 * R.u l - 1 * -R.v l) * (R.v l - 0) = (R.v l) ^ 2 := by ring
          rw [heq]; exact sq_pos_of_pos hvl0
        linarith
      · have hg₁_le : 0 - R.v h * R.u l - R.u h * -R.v l ≤ 0 := by
          linarith [hslope h hh hh5]
        have hnv : -R.v h ≤ 0 := by linarith [R.v_nonneg hh]
        have : 0 ≤ (0 - R.v h * R.u l - R.u h * -R.v l) * -R.v h :=
          mul_nonneg_of_nonpos_of_nonpos hg₁_le hnv
        linarith)
    (Or.inr (by
      intro h hh' hg0
      have hh : h ∈ R.H := by rwa [← R.swap12_H]
      simp only [swap12_u, swap12_v] at hg0 ⊢
      by_cases hh5 : h = l₅
      · subst hh5; rw [hu5, hv5] at hg0; exfalso; linarith
      · have heq : R.u h * R.v l = R.v h * R.u l := by linarith
        have hvle : R.v h ≤ R.v l := htie h hh hh5 heq
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [R.v_nonneg hh])))
    (by
      intro h hh' ⟨h1, h2⟩
      have hh : h ∈ R.H := by rwa [← R.swap12_H]
      simp only [swap12_u, swap12_v] at h1 h2
      by_cases hh5 : h = l₅
      · subst hh5
        rw [hu5, hv5] at h1
        have hg_pos : 0 < R.u l - 0 * R.u l - 1 * (1 - R.v l) := by linarith
        linarith
      · have hsl : 0 ≤ R.v h * R.u l - R.u h * R.v l := by linarith [hslope h hh hh5]
        have hterm2 : 0 ≤ (1 - R.v l) * (R.v h * R.u l - R.u h * R.v l) :=
          mul_nonneg (le_of_lt h1vl) hsl
        have hvh1 : 0 ≤ 1 - R.v h := by linarith [R.v_le_one hh]
        set g₂ := R.u l - R.v h * R.u l - R.u h * (1 - R.v l)
        have hg₂_neg : g₂ < 0 := by nlinarith
        have hdiff_pos : 0 < R.v l - R.v h := by nlinarith
        have hprod_pos : 0 < R.u l * (R.v l - R.v h) := mul_pos hul0 hdiff_pos
        have hid_h : R.v l * g₂ = R.u l * (R.v l - R.v h) +
            (1 - R.v l) * (R.v h * R.u l - R.u h * R.v l) := hid₂ h
        have hlhs_neg : R.v l * g₂ < 0 := mul_neg_of_pos_of_neg hvl0 hg₂_neg
        linarith)
    (by
      intro h hh' hg0
      have hh : h ∈ R.H := by rwa [← R.swap12_H]
      simp only [swap12_u, swap12_v] at hg0 ⊢
      by_cases hh5 : h = l₅
      · subst hh5; rw [hu5, hv5] at hg0; exfalso; linarith
      · have hsl : 0 ≤ R.v h * R.u l - R.u h * R.v l := by linarith [hslope h hh hh5]
        have hterm2 : 0 ≤ (1 - R.v l) * (R.v h * R.u l - R.u h * R.v l) :=
          mul_nonneg (le_of_lt h1vl) hsl
        have hid_h := hid₂ h
        rw [hg0, mul_zero] at hid_h
        have hprod_le : R.u l * (R.v l - R.v h) ≤ 0 := by linarith
        have hdiff_le : R.v l - R.v h ≤ 0 := nonpos_of_mul_nonpos_right hprod_le hul0
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [R.v_le_one hh]) hdiff_le)

/-- Subcase 3c: `l` is the unique line in `H₀` achieving minimal `v / (u - v)`,
and `R.u l + R.v l = 1`. -/
lemma subcase_3c {S : Finset Pt2} (R : RectSetup S)
    {l₃ l₄ l₅ l₆ l : Pt2}
    (hl₃ : l₃ ∈ R.H) (hl₄ : l₄ ∈ R.H) (hl₅ : l₅ ∈ R.H) (hl₆ : l₆ ∈ R.H) (hl : l ∈ R.H)
    (hu3 : R.u l₃ = 0) (hv3 : R.v l₃ = 0)
    (hu4 : R.u l₄ = 1) (hv4 : R.v l₄ = 1)
    (hu5 : R.u l₅ = 1) (hv5 : R.v l₅ = 0)
    (hu6 : R.u l₆ = 0) (hv6 : R.v l₆ = 1)
    (hinterior : ∀ h ∈ R.H, h ∉ ({l₃, l₄, l₅, l₆} : Finset Pt2) →
      0 < R.u h ∧ R.u h < 1 ∧ 0 < R.v h ∧ R.v h < 1)
    (hvl0 : 0 < R.v l) (hvlt : R.v l < R.u l) (hul1 : R.u l < 1)
    (hsum_eq : R.u l + R.v l = 1)
    (hslope : ∀ h ∈ R.H, h ≠ l₅ → R.u h * R.v l ≤ R.v h * R.u l)
    (huniq : ∀ h ∈ R.H, h ≠ l₅ → R.u h * R.v l = R.v h * R.u l → h = l₃ ∨ h = l) :
    False := by
  have hul0 : 0 < R.u l := lt_trans hvl0 hvlt
  have h1vl : 0 < 1 - R.v l := by linarith
  -- Step 3c.1: E = canon (vec 0 (-v_l) u_l) = lineVert l₃ l is an ordinary vertex!
  set e_E := R.vec 0 (-R.v l) (R.u l)
  have he_E_ne : e_E ≠ 0 := R.vec_ne_zero (Or.inr (Or.inr (ne_of_gt hul0)))
  have hl₃_S : l₃ ∈ S := (R.mem_H_iff.mp hl₃).1
  have hl_S : l ∈ S := (R.mem_H_iff.mp hl).1
  have hl₃_ne_l : l₃ ≠ l := by rintro rfl; linarith
  set E := lineVert l₃ l
  have hcanE : canon e_E = E := by
    apply canon_eq_lineVert_of_ortho hl₃_ne_l he_E_ne
    · rw [R.dot_lift_H_vec hl₃, hu3, hv3]; ring
    · rw [R.dot_lift_H_vec hl]; ring
  have hE_p₂ : dot (lift R.p₂) E ≠ 0 := by
    rw [← hcanE, ne_eq, dot_canon_eq_zero_iff he_E_ne, R.dot_lift_p₂_vec]
    exact mul_ne_zero (by linarith) (ne_of_gt R.hp₂_U)
  have hincE : incLines S E = {l₃, l} := by
    ext h
    simp only [incLines, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hhS, hhE⟩
      rw [← hcanE, dot_canon_eq_zero_iff he_E_ne] at hhE
      rcases R.mem_S_cases hhS with rfl | rfl | hhH
      · exfalso; rw [R.dot_lift_p₁_vec] at hhE
        exact mul_ne_zero (ne_of_gt hul0) (ne_of_gt R.hp₁_V) hhE
      · exfalso; rw [R.dot_lift_p₂_vec] at hhE
        exact mul_ne_zero (by linarith) (ne_of_gt R.hp₂_U) hhE
      · rw [R.dot_lift_H_vec hhH] at hhE
        have hg0 : 0 - R.u h * -R.v l - R.v h * R.u l = 0 :=
          (mul_eq_zero.mp hhE).resolve_left (R.dot_b_X_ne_zero hhH)
        have hh5 : h ≠ l₅ := by
          rintro rfl; rw [hu5, hv5] at hg0; linarith
        exact huniq h hhH hh5 (by linarith)
    · rintro (rfl | rfl)
      · exact ⟨hl₃_S, by simp [E, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hl₃_ne_l)]⟩
      · exact ⟨hl_S, by simp [E, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hl₃_ne_l)]⟩
  have hE_ord : isOrdinary S E :=
    ⟨lineVert_mem_vertices hl₃_S hl_S hl₃_ne_l, by rw [hincE, Finset.card_pair hl₃_ne_l]⟩
  -- Step 3c.2: Build T_ECM on R.p₂ (q₁ = l, q₂ = l₃) and deduce isBlemished T_ECM from nu S p₂ = 0
  set e_B_E := R.vec 0 0 1
  set e_A_E := R.vec (R.v l) 0 1
  rcases mkTriOfDualBasis R.hp₂ hl_S hl₃_S
    (e_B := e_B_E) (e_A := e_A_E) (e_P := e_E)
    (by rw [R.dot_lift_H_vec hl]; ring)
    (by rw [R.dot_lift_H_vec hl₃, hu3, hv3]; ring)
    (by rw [R.dot_lift_p₂_vec]; exact mul_ne_zero (by linarith) (ne_of_gt R.hp₂_U))
    (by rw [R.dot_lift_p₂_vec, zero_mul])
    (by rw [R.dot_lift_H_vec hl]; ring)
    (by rw [R.dot_lift_H_vec hl₃, hu3, hv3]; simp [R.dot_b_X_ne_zero hl₃, ne_of_gt hvl0])
    (by rw [R.dot_lift_p₂_vec, zero_mul])
    (by rw [R.dot_lift_H_vec hl₃, hu3, hv3]; ring)
    (by rw [R.dot_lift_H_vec hl]; simp [R.dot_b_X_ne_zero hl, ne_of_gt hvl0])
    with ⟨T_ECM, hcanP_E, _, hinTri_E, _, hwide_E_imp⟩
  have hT_ECM_wide : isWide T_ECM := by
    apply hwide_E_imp
    intro h hhS hhp₂ hhE
    have hh_inc : h ∈ incLines S E := by
      refine Finset.mem_filter.mpr ⟨hhS, ?_⟩
      rwa [← hcanE, dot_canon_eq_zero_iff he_E_ne]
    rw [hincE] at hh_inc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh_inc
    rcases hh_inc with rfl | rfl
    · rw [R.dot_lift_H_vec hl₃ 0 0 1, hu3, hv3]; simp
    · rw [R.dot_lift_H_vec hl (R.v h) 0 1]; simp
  have hT_ECM_blem : isBlemished T_ECM := by
    by_contra hnotblem
    have hatt : isAttached S R.p₂ E :=
      ⟨hE_ord, hE_p₂, ⟨T_ECM, hcanP_E.trans hcanE, ⟨hT_ECM_wide, hnotblem⟩⟩⟩
    have hpos : 0 < nu S R.p₂ :=
      Finset.card_pos.mpr ⟨E, Finset.mem_filter.mpr ⟨mem_ordVertices_iff.mpr hE_ord, hatt⟩⟩
    have := R.hbad₂.2; omega
  -- Step 3c.3: Extract blemishing vertex q₀ ∈ vertices S and an interior line m ∈ H₀ through q₀
  rcases hT_ECM_blem with ⟨q₀, hq₀_v, hq₀_tri, hq₀_p₂, hq₀_neE⟩
  rw [hcanP_E, hcanE] at hq₀_neE
  have hq₀_ne : q₀ ≠ 0 := ne_zero_of_mem_vertices hq₀_v
  have hex_w₀ : ∃ w₀ : Vec3, (w₀ = q₀ ∨ w₀ = -q₀) ∧
      ∃ tB : ℝ, 0 ≤ tB ∧ ∃ tA : ℝ, 0 ≤ tA ∧ ∃ tP : ℝ, 0 ≤ tP ∧
        w₀ = R.vec (tA * R.v l) (-tP * R.v l) (tB + tA + tP * R.u l) := by
    have hvec : ∀ tB tA tP : ℝ,
        tB • e_B_E + tA • e_A_E + tP • e_E =
          R.vec (tA * R.v l) (-tP * R.v l) (tB + tA + tP * R.u l) := by
      intro tB tA tP; dsimp [e_B_E, e_A_E, e_E, vec]; ext i; simp; ring
    rcases (hinTri_E q₀).mp hq₀_tri with ⟨tB, htB, tA, htA, tP, htP, heq⟩ |
        ⟨tB, htB, tA, htA, tP, htP, heq⟩
    · exact ⟨q₀, Or.inl rfl, tB, htB, tA, htA, tP, htP, heq.trans (hvec tB tA tP)⟩
    · exact ⟨-q₀, Or.inr rfl, tB, htB, tA, htA, tP, htP, heq.trans (hvec tB tA tP)⟩
  rcases hex_w₀ with ⟨w₀, hw₀_pm, tB, htB, tA, htA, tP, htP, hw₀_eq⟩
  have hw₀_ne : w₀ ≠ 0 := by rcases hw₀_pm with rfl | rfl <;> simp [hq₀_ne]
  have hcan_w₀ : canon w₀ = q₀ := by
    rcases hw₀_pm with rfl | rfl <;> simp [canon_of_mem_vertices hq₀_v]
  have htP_pos : 0 < tP := by
    refine lt_of_le_of_ne htP ?_
    intro htP0
    have hp₂w : dot (lift R.p₂) w₀ = 0 := by
      rw [hw₀_eq, R.dot_lift_p₂_vec, ← htP0]; simp
    rcases hw₀_pm with rfl | hneg
    · exact hq₀_p₂ hp₂w
    · rw [hneg, dot_neg_right, neg_eq_zero] at hp₂w; exact hq₀_p₂ hp₂w
  have htBA_pos : 0 < tB + tA := by
    by_contra hle
    have htB0 : tB = 0 := by linarith
    have htA0 : tA = 0 := by linarith
    have hw_smul : w₀ = tP • e_E := by
      rw [hw₀_eq, htB0, htA0]; dsimp [e_E, vec]; ext i; simp; ring
    have : q₀ = E := by
      rw [← hcan_w₀, hw_smul, canon_smul (ne_of_gt htP_pos), hcanE]
    exact hq₀_neE this
  -- Since (incLines S q₀).card ≥ 2 and q₀ ≠ E = lineVert l₃ l, find m ∈ incLines S q₀ \ {l₃, l}
  have hc2 : 2 ≤ (incLines S q₀).card := two_le_card_incLines hq₀_v
  have hex_m : ∃ m ∈ incLines S q₀, m ≠ l₃ ∧ m ≠ l := by
    by_contra hall
    push Not at hall
    have hsub : incLines S q₀ ⊆ {l₃, l} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hx3 : x = l₃
      · exact Or.inl hx3
      · exact Or.inr (hall x hx hx3)
    have heq_set : incLines S q₀ = {l₃, l} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hl₃_ne_l]; exact hc2)
    have hl₃_in : l₃ ∈ incLines S q₀ := heq_set ▸ Finset.mem_insert_self _ _
    have hl_in : l ∈ incLines S q₀ := heq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hd3 : dot (lift l₃) q₀ = 0 := (Finset.mem_filter.mp hl₃_in).2
    have hdl : dot (lift l) q₀ = 0 := (Finset.mem_filter.mp hl_in).2
    exact hq₀_neE ((canon_of_mem_vertices hq₀_v).symm.trans
      (canon_eq_lineVert_of_ortho hl₃_ne_l hq₀_ne hd3 hdl))
  rcases hex_m with ⟨m, hm_inc, hml₃, hml⟩
  rcases Finset.mem_filter.mp hm_inc with ⟨hm_S, hm_q₀⟩
  rw [← hcan_w₀, dot_canon_eq_zero_iff hw₀_ne] at hm_q₀
  have hm_H : m ∈ R.H := by
    rcases R.mem_S_cases hm_S with rfl | rfl | hmH
    · exfalso; rw [hw₀_eq, R.dot_lift_p₁_vec] at hm_q₀
      have hW_pos : 0 < tB + tA + tP * R.u l := by positivity
      exact mul_ne_zero (ne_of_gt hW_pos) (ne_of_gt R.hp₁_V) hm_q₀
    · exfalso; rw [hw₀_eq, R.dot_lift_p₂_vec] at hm_q₀
      have hY_neg : -tP * R.v l < 0 := by nlinarith
      exact mul_ne_zero (ne_of_gt hY_neg).symm (ne_of_gt R.hp₂_U) hm_q₀
    · exact hmH
  rw [hw₀_eq, R.dot_lift_H_vec hm_H] at hm_q₀
  have hgm0 : tA * R.v l - R.u m * (-tP * R.v l) - R.v m * (tB + tA + tP * R.u l) = 0 :=
    (mul_eq_zero.mp hm_q₀).resolve_left (R.dot_b_X_ne_zero hm_H)
  have hgm_lin : tB * (-R.v m) + tA * (R.v l - R.v m) +
      tP * (R.u m * R.v l - R.v m * R.u l) = 0 := by linear_combination hgm0
  have hml₅ : m ≠ l₅ := by
    rintro rfl; rw [hu5, hv5] at hgm_lin
    have : 0 < tP * (1 * R.v l - 0 * R.u l) := mul_pos htP_pos (by linarith)
    have : 0 ≤ tA * (R.v l - 0) := mul_nonneg htA (by linarith)
    linarith
  have hsl_m_strict : R.u m * R.v l < R.v m * R.u l := by
    refine lt_of_le_of_ne (hslope m hm_H hml₅) ?_
    intro heq
    rcases huniq m hm_H hml₅ heq with rfl | rfl
    · exact hml₃ rfl
    · exact hml rfl
  have htP_neg : tP * (R.u m * R.v l - R.v m * R.u l) < 0 :=
    mul_neg_of_pos_of_neg htP_pos (by linarith)
  have hm_notin4 : m ∉ ({l₃, l₄, l₅, l₆} : Finset Pt2) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hml₃, ?_, hml₅, ?_⟩
    · rintro rfl; rw [hu4, hv4] at hgm_lin htP_neg
      have hvl1 : R.v l < 1 := lt_trans hvlt hul1
      have : tB * -1 + tA * (R.v l - 1) < 0 := by nlinarith
      linarith
    · rintro rfl; rw [hu6, hv6] at hgm_lin htP_neg
      have hvl1 : R.v l < 1 := lt_trans hvlt hul1
      have : tB * -1 + tA * (R.v l - 1) < 0 := by nlinarith
      linarith
  rcases hinterior m hm_H hm_notin4 with ⟨hum0, hum1, hvm0, hvm1⟩
  have hv_m_lt_l : R.v m < R.v l := by
    have htB_nonpos : tB * (-R.v m) ≤ 0 := by nlinarith
    have htA_pos : 0 < tA * (R.v l - R.v m) := by linarith
    nlinarith
  -- Step 3c.4: Key inequality 1 - u_m - v_m > 0 and blemish q_blem = lineVert m l₆ in T₁ = PAN!
  have h1_um_vm_pos : 0 < 1 - R.u m - R.v m := by
    have hid : R.v l * (1 - R.u m - R.v m) =
        (R.v l - R.v m) + (R.v m * R.u l - R.u m * R.v l) := by
      linear_combination -R.v m * hsum_eq
    have hrhs_pos : 0 < (R.v l - R.v m) + (R.v m * R.u l - R.u m * R.v l) := by linarith
    nlinarith
  set q_blem := lineVert m l₆
  set w_blem := R.vec (R.u m) (1 - R.v m) (R.u m)
  have hw_blem_ne : w_blem ≠ 0 := R.vec_ne_zero (Or.inl (ne_of_gt hum0))
  have hm_ne_l₆ : m ≠ l₆ := by rintro rfl; linarith
  have hl₆_S : l₆ ∈ S := (R.mem_H_iff.mp hl₆).1
  have hq_blem_v : q_blem ∈ vertices S := lineVert_mem_vertices hm_S hl₆_S hm_ne_l₆
  have hcan_blem : canon w_blem = q_blem := by
    apply canon_eq_lineVert_of_ortho hm_ne_l₆ hw_blem_ne
    · rw [R.dot_lift_H_vec hm_H]; ring
    · rw [R.dot_lift_H_vec hl₆, hu6, hv6]; ring
  have hq_blem_p₁ : dot (lift R.p₁) q_blem ≠ 0 := by
    rw [← hcan_blem, ne_eq, dot_canon_eq_zero_iff hw_blem_ne, R.dot_lift_p₁_vec]
    exact mul_ne_zero (ne_of_gt hum0) (ne_of_gt R.hp₁_V)
  set e_P₁ := R.vec (R.u l) (1 - R.v l) (R.u l)
  have he_P₁_ne : e_P₁ ≠ 0 := R.vec_ne_zero (Or.inl (ne_of_gt hul0))
  have hq_blem_neP₁ : q_blem ≠ canon e_P₁ := by
    intro heq
    have hl_P₁ : dot (lift l) (canon e_P₁) = 0 := by
      rw [dot_canon_eq_zero_iff he_P₁_ne, R.dot_lift_H_vec hl]; ring
    rw [← heq, ← hcan_blem, dot_canon_eq_zero_iff hw_blem_ne, R.dot_lift_H_vec hl] at hl_P₁
    have hg_l : R.u m - R.u l * (1 - R.v m) - R.v l * R.u m = 0 :=
      (mul_eq_zero.mp hl_P₁).resolve_left (R.dot_b_X_ne_zero hl)
    have hid_l : R.u m - R.u l * (1 - R.v m) - R.v l * R.u m =
        -R.u l * (1 - R.u m - R.v m) := by linear_combination -R.u m * hsum_eq
    rw [hid_l] at hg_l
    nlinarith
  have hw_blem_comb : w_blem =
      (1 - R.u m - R.v m) • R.vec 0 1 0 + (0 : ℝ) • R.vec (R.u l) 1 0 +
      (R.u m / R.u l) • e_P₁ := by
    have hul_ne : R.u l ≠ 0 := ne_of_gt hul0
    have h1vl_eq : 1 - R.v l = R.u l := by linarith
    dsimp [w_blem, e_P₁, vec]
    rw [h1vl_eq]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hul_ne]; ring
  rcases R.T₂_SRB_props hul0 hul1 hvlt hu5 hslope with ⟨hsol₂, hwide₂⟩
  exact R.contradict_p₁_split hul0 hul1 hl₆ hl hl₄ hu6 rfl hu4
    (X₁ := R.u l) (Y₁ := 1 - R.v l) (W₁ := R.u l)
    (X₂ := R.u l - R.v l) (Y₂ := 1 - R.v l) (W₂ := -(1 - R.u l))
    h1vl (ne_of_gt hul0) h1vl (by linarith)
    (by rw [hu6, hv6]; ring)
    (by ring)
    (by ring)
    (by rw [hu4, hv4]; ring)
    (by
      intro h hh ⟨h1, h2⟩
      by_cases hh5 : h = l₅
      · subst hh5
        have hg0 : R.u l - R.u h * (1 - R.v l) - R.v h * R.u l = 0 := by
          rw [hu5, hv5]; linarith
        rw [hg0, zero_mul] at h1; linarith
      · have hsl : 0 ≤ R.v h * R.u l - R.u h * R.v l := by linarith [hslope h hh hh5]
        have huh : 0 ≤ R.u h := R.u_nonneg hh
        set g₁ := R.u l - R.u h * (1 - R.v l) - R.v h * R.u l
        have hg₁_pos : 0 < g₁ := by nlinarith
        have hg₁_le : g₁ ≤ R.u l - R.u h := by
          have : g₁ = (R.u l - R.u h) - (R.v h * R.u l - R.u h * R.v l) := by dsimp [g₁]; ring
          linarith
        have hdiff_pos : 0 < R.u l - R.u h := lt_of_lt_of_le hg₁_pos hg₁_le
        have : 0 < g₁ * (R.u l - R.u h) := mul_pos hg₁_pos hdiff_pos
        linarith)
    (Or.inl ⟨q_blem, hq_blem_v, hq_blem_p₁, hq_blem_neP₁,
      1 - R.u m - R.v m, le_of_lt h1_um_vm_pos,
      0, le_rfl,
      R.u m / R.u l, div_nonneg (le_of_lt hum0) (le_of_lt hul0),
      by rw [← hcan_blem, hw_blem_comb]⟩)
    hsol₂ hwide₂

/-- No interior line `h ∈ H₀` can satisfy `R.v h < R.u h`. -/
theorem no_interior_v_lt_u {S : Finset Pt2} (R : RectSetup S)
    {l₃ l₄ l₅ l₆ : Pt2}
    (hl₃ : l₃ ∈ R.H) (hl₄ : l₄ ∈ R.H) (hl₅ : l₅ ∈ R.H) (hl₆ : l₆ ∈ R.H)
    (hu3 : R.u l₃ = 0) (hv3 : R.v l₃ = 0)
    (hu4 : R.u l₄ = 1) (hv4 : R.v l₄ = 1)
    (hu5 : R.u l₅ = 1) (hv5 : R.v l₅ = 0)
    (hu6 : R.u l₆ = 0) (hv6 : R.v l₆ = 1)
    (hinterior : ∀ h ∈ R.H, h ∉ ({l₃, l₄, l₅, l₆} : Finset Pt2) →
      0 < R.u h ∧ R.u h < 1 ∧ 0 < R.v h ∧ R.v h < 1) :
    ∀ h ∈ R.H \ ({l₃, l₄, l₅, l₆} : Finset Pt2), ¬ (R.v h < R.u h) := by
  set H₀ := R.H \ ({l₃, l₄, l₅, l₆} : Finset Pt2)
  set H_gt := H₀.filter (fun h => R.v h < R.u h)
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨h₀, hh₀_H₀, hh₀_lt⟩
  have hH_gt_ne : H_gt.Nonempty := ⟨h₀, Finset.mem_filter.mpr ⟨hh₀_H₀, hh₀_lt⟩⟩
  set ratio : Pt2 → ℝ := fun h => R.v h / (R.u h - R.v h)
  have himg_ne : (H_gt.image ratio).Nonempty := hH_gt_ne.image ratio
  set emin := (H_gt.image ratio).min' himg_ne
  rcases Finset.mem_image.mp (Finset.min'_mem (H_gt.image ratio) himg_ne) with ⟨l₀, hl₀_gt, hrl₀⟩
  set Cand := H_gt.filter (fun h => ratio h = emin)
  have hCand_ne : Cand.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨hl₀_gt, hrl₀⟩⟩
  -- Every l ∈ Cand satisfies the universal slope bound for all h ∈ R.H \ {l₅}
  have hCand_slope : ∀ l ∈ Cand, ∀ h ∈ R.H, h ≠ l₅ → R.u h * R.v l ≤ R.v h * R.u l := by
    intro l hl_c h hh hh5
    rcases Finset.mem_filter.mp hl_c with ⟨hl_gt, hrl⟩
    rcases Finset.mem_filter.mp hl_gt with ⟨hl_H₀, hvlt_l⟩
    rcases Finset.mem_sdiff.mp hl_H₀ with ⟨hl_H, hl_not4⟩
    rcases hinterior l hl_H hl_not4 with ⟨hul0, hul1, hvl0, _⟩
    by_cases hh4_mem : h ∈ ({l₃, l₄, l₅, l₆} : Finset Pt2)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hh4_mem
      rcases hh4_mem with rfl | rfl | rfl | rfl
      · simp [hu3, hv3]
      · rw [hu4, hv4]; linarith
      · exact absurd rfl hh5
      · rw [hu6, hv6]; linarith
    · rcases hinterior h hh hh4_mem with ⟨huh0, huh1, hvh0, hvh1⟩
      by_cases hvlt_h : R.v h < R.u h
      · have hh_gt : h ∈ H_gt := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh, hh4_mem⟩, hvlt_h⟩
        have hle_r : ratio l ≤ ratio h := by
          rw [hrl]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem ratio hh_gt)
        dsimp [ratio] at hle_r
        have hd_l : 0 < R.u l - R.v l := by linarith
        have hd_h : 0 < R.u h - R.v h := by linarith
        rw [div_le_div_iff₀ hd_l hd_h] at hle_r
        nlinarith
      · have hle_uh : R.u h ≤ R.v h := not_lt.mp hvlt_h
        nlinarith
  -- Conversely, if l ∈ Cand and h ∈ R.H \ {l₅} satisfies u_h * v_l = v_h * u_l, then h = l₃ ∨ h ∈ Cand
  have hCand_eq : ∀ l ∈ Cand, ∀ h ∈ R.H, h ≠ l₅ →
      R.u h * R.v l = R.v h * R.u l → h = l₃ ∨ h ∈ Cand := by
    intro l hl_c h hh hh5 heq
    rcases Finset.mem_filter.mp hl_c with ⟨hl_gt, hrl⟩
    rcases Finset.mem_filter.mp hl_gt with ⟨hl_H₀, hvlt_l⟩
    rcases Finset.mem_sdiff.mp hl_H₀ with ⟨hl_H, hl_not4⟩
    rcases hinterior l hl_H hl_not4 with ⟨hul0, _, hvl0, _⟩
    by_cases hh4_mem : h ∈ ({l₃, l₄, l₅, l₆} : Finset Pt2)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hh4_mem
      rcases hh4_mem with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [hu4, hv4] at heq; linarith
      · exact absurd rfl hh5
      · rw [hu6, hv6] at heq; linarith
    · right
      rcases hinterior h hh hh4_mem with ⟨huh0, _, hvh0, _⟩
      have hvlt_h : R.v h < R.u h := by nlinarith
      have hh_gt : h ∈ H_gt := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh, hh4_mem⟩, hvlt_h⟩
      refine Finset.mem_filter.mpr ⟨hh_gt, ?_⟩
      rw [← hrl]; dsimp [ratio]
      have hd_l : R.u l - R.v l ≠ 0 := by linarith
      have hd_h : R.u h - R.v h ≠ 0 := by linarith
      rw [div_eq_div_iff hd_h hd_l]
      linarith
  -- Three exhaustive cases on u + v over Cand
  by_cases hcase_lt : ∃ l ∈ Cand, R.u l + R.v l < 1
  · rcases hcase_lt with ⟨l, hl_c, hsum_lt⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hl_c).1 with ⟨hl_H₀, hvlt_l⟩
    rcases Finset.mem_sdiff.mp hl_H₀ with ⟨hl_H, hl_not4⟩
    rcases hinterior l hl_H hl_not4 with ⟨_, hul1, hvl0, _⟩
    exact R.subcase_3a hl₄ hl₅ hl₆ hl_H hu4 hv4 hu5 hv5 hu6 hv6
      hvl0 hvlt_l hul1 hsum_lt (hCand_slope l hl_c)
  · by_cases hcase_gt : ∃ l' ∈ Cand, 1 < R.u l' + R.v l'
    · rcases hcase_gt with ⟨l', hl'_c, hsum_gt'⟩
      -- Choose l ∈ Cand maximizing R.v
      have hv_ne : (Cand.image R.v).Nonempty := hCand_ne.image R.v
      rcases Finset.mem_image.mp (Finset.max'_mem (Cand.image R.v) hv_ne) with ⟨l, hl_c, hvl_max⟩
      have hv_le_l : ∀ h ∈ Cand, R.v h ≤ R.v l := by
        intro h hh_c; rw [hvl_max]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem R.v hh_c)
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hl_c).1 with ⟨hl_H₀, hvlt_l⟩
      rcases Finset.mem_sdiff.mp hl_H₀ with ⟨hl_H, hl_not4⟩
      rcases hinterior l hl_H hl_not4 with ⟨hul0, hul1, hvl0, _⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hl'_c).1 with ⟨hl'_H₀, _⟩
      rcases Finset.mem_sdiff.mp hl'_H₀ with ⟨hl'_H, hl'_not4⟩
      have hl'5 : l' ≠ l₅ := by rintro rfl; exact hl'_not4 (by simp)
      have heq_ll' : R.u l' * R.v l = R.v l' * R.u l := by
        have h1 := hCand_slope l hl_c l' hl'_H hl'5
        have hl5 : l ≠ l₅ := by rintro rfl; exact hl_not4 (by simp)
        have h2 := hCand_slope l' hl'_c l hl_H hl5
        linarith
      have hvl'_le : R.v l' ≤ R.v l := hv_le_l l' hl'_c
      have hul'_le : R.u l' ≤ R.u l := by nlinarith
      have hsum_gt : 1 < R.u l + R.v l := by linarith
      exact R.subcase_3b hl₃ hl₅ hl₆ hl_H hu3 hv3 hu5 hv5 hu6 hv6
        hvl0 hvlt_l hul1 hsum_gt (hCand_slope l hl_c)
        (fun h hh hh5 heq => by
          rcases hCand_eq l hl_c h hh hh5 heq with rfl | hh_c
          · rw [hv3]; exact le_of_lt hvl0
          · exact hv_le_l h hh_c)
    · -- Every l ∈ Cand has R.u l + R.v l = 1!
      have hall_eq1 : ∀ h ∈ Cand, R.u h + R.v h = 1 := by
        intro h hh_c
        have h1 : ¬ (R.u h + R.v h < 1) := fun hlt => hcase_lt ⟨h, hh_c, hlt⟩
        have h2 : ¬ (1 < R.u h + R.v h) := fun hgt => hcase_gt ⟨h, hh_c, hgt⟩
        linarith
      rcases hCand_ne with ⟨l, hl_c⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hl_c).1 with ⟨hl_H₀, hvlt_l⟩
      rcases Finset.mem_sdiff.mp hl_H₀ with ⟨hl_H, hl_not4⟩
      rcases hinterior l hl_H hl_not4 with ⟨_, hul1, hvl0, _⟩
      have hsum_eq : R.u l + R.v l = 1 := hall_eq1 l hl_c
      exact R.subcase_3c hl₃ hl₄ hl₅ hl₆ hl_H hu3 hv3 hu4 hv4 hu5 hv5 hu6 hv6
        hinterior hvl0 hvlt_l hul1 hsum_eq (hCand_slope l hl_c)
        (fun h hh hh5 heq => by
          rcases hCand_eq l hl_c h hh hh5 heq with rfl | hh_c
          · exact Or.inl rfl
          · right
            have hsum_h : R.u h + R.v h = 1 := hall_eq1 h hh_c
            have hvh : R.v h = R.v l := by
              linear_combination R.v l * hsum_h - R.v h * hsum_eq - heq
            have huh : R.u h = R.u l := by linarith
            exact R.uv_inj hh hl_H huh hvh)

/-! ### Step 4: Isolating the Kelly–Moser `n = 7` Configuration -/

/-- Any `RectSetup S` forces `S.card = 7`. -/
theorem card_eq_seven {S : Finset Pt2} (R : RectSetup S) : S.card = 7 := by
  obtain ⟨l₃, hl₃, l₄, hl₄, l₅, hl₅, l₆, hl₆,
    hu3, hv3, hu4, hv4, hu5, hv5, hu6, hv6, hcard4, hinterior⟩ := R.exists_corners
  set C4 : Finset Pt2 := {l₃, l₄, l₅, l₆}
  set H₀ : Finset Pt2 := R.H \ C4
  have hno_v_lt_u : ∀ h ∈ H₀, ¬ (R.v h < R.u h) :=
    R.no_interior_v_lt_u hl₃ hl₄ hl₅ hl₆ hu3 hv3 hu4 hv4 hu5 hv5 hu6 hv6 hinterior
  -- Apply no_interior_v_lt_u to R.swap12 (where l₅ and l₆ swap roles!)
  have hl₃' : l₃ ∈ R.swap12.H := by rwa [R.swap12_H]
  have hl₄' : l₄ ∈ R.swap12.H := by rwa [R.swap12_H]
  have hl₆' : l₆ ∈ R.swap12.H := by rwa [R.swap12_H]
  have hl₅' : l₅ ∈ R.swap12.H := by rwa [R.swap12_H]
  have hC4_swap : ({l₃, l₄, l₆, l₅} : Finset Pt2) = C4 := by
    ext x; simp only [C4, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hinterior' : ∀ h ∈ R.swap12.H, h ∉ ({l₃, l₄, l₆, l₅} : Finset Pt2) →
      0 < R.swap12.u h ∧ R.swap12.u h < 1 ∧ 0 < R.swap12.v h ∧ R.swap12.v h < 1 := by
    intro h hh' hnot'
    rw [R.swap12_H] at hh'
    rw [hC4_swap] at hnot'
    rcases hinterior h hh' hnot' with ⟨hu0, hu1, hv0, hv1⟩
    exact ⟨hv0, hv1, hu0, hu1⟩
  have hno_u_lt_v' := R.swap12.no_interior_v_lt_u hl₃' hl₄' hl₆' hl₅'
    hv3 hu3 hv4 hu4 hv6 hu6 hv5 hu5 hinterior'
  have hu_eq_v : ∀ h ∈ H₀, R.u h = R.v h := by
    intro h hh₀
    have h1 := hno_v_lt_u h hh₀
    have hh₀' : h ∈ R.swap12.H \ ({l₃, l₄, l₆, l₅} : Finset Pt2) := by
      rwa [R.swap12_H, hC4_swap]
    have h2 := hno_u_lt_v' h hh₀'
    simp only [swap12_u, swap12_v] at h2
    linarith
  -- Now show ordOn₁ = insert Q (H₀.image (lineVert R.p₁))
  set Q := lineVert R.p₁ R.p₂
  set ordOn₁ := (ordVertices S).filter (fun z => dot (lift R.p₁) z = 0)
  have hinc_H₀ : ∀ h ∈ H₀, incLines S (lineVert R.p₁ h) = {R.p₁, h} := by
    intro h hh₀
    rcases Finset.mem_sdiff.mp hh₀ with ⟨hh_H, hh_not4⟩
    rcases R.mem_H_iff.mp hh_H with ⟨hh_S, hhp₁, _⟩
    rcases hinterior h hh_H hh_not4 with ⟨huh0, huh1, _, _⟩
    set eh := R.vec (R.u h) 1 0
    have heh_ne : eh ≠ 0 := R.vec_ne_zero (Or.inr (Or.inl one_ne_zero))
    have hcan_eh : canon eh = lineVert R.p₁ h := by
      apply canon_eq_lineVert_of_ortho hhp₁.symm heh_ne
      · rw [R.dot_lift_p₁_vec, zero_mul]
      · rw [R.dot_lift_H_vec hh_H]; ring
    ext r
    simp only [incLines, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr_S, hr_z⟩
      rw [← hcan_eh, dot_canon_eq_zero_iff heh_ne] at hr_z
      rcases R.mem_S_cases hr_S with rfl | rfl | hr_H
      · exact Or.inl rfl
      · exfalso; rw [R.dot_lift_p₂_vec, one_mul] at hr_z
        exact ne_of_gt R.hp₂_U hr_z
      · right
        rw [R.dot_lift_H_vec hr_H] at hr_z
        have hur : R.u r = R.u h := by
          have := (mul_eq_zero.mp hr_z).resolve_left (R.dot_b_X_ne_zero hr_H)
          linarith
        have hr_not4 : r ∉ C4 := by
          simp only [C4, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl) <;> linarith
        have hr_H₀ : r ∈ H₀ := Finset.mem_sdiff.mpr ⟨hr_H, hr_not4⟩
        have hvr : R.v r = R.v h := by
          rw [← hu_eq_v r hr_H₀, ← hu_eq_v h hh₀, hur]
        exact R.uv_inj hr_H hh_H hur hvr
    · rintro (rfl | rfl)
      · exact ⟨R.hp₁, by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hhp₁.symm)]⟩
      · exact ⟨hh_S, by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hhp₁.symm)]⟩
  have hordOn_eq : ordOn₁ = insert Q (H₀.image (fun h => lineVert R.p₁ h)) := by
    ext z
    simp only [ordOn₁, Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hz_ord, hz_p₁⟩
      by_cases hzQ : z = Q
      · exact Or.inl hzQ
      · right
        rcases mem_ordVertices_iff.mp hz_ord with ⟨hz_v, hz_c2⟩
        have hp₁_in : R.p₁ ∈ incLines S z := Finset.mem_filter.mpr ⟨R.hp₁, hz_p₁⟩
        have hex_h : ∃ h ∈ incLines S z, h ≠ R.p₁ := by
          by_contra hall; push Not at hall
          have hEq : incLines S z = {R.p₁} := by
            ext x; simp only [Finset.mem_singleton]
            exact ⟨fun hx => hall x hx, by rintro rfl; exact hp₁_in⟩
          rw [hEq, Finset.card_singleton] at hz_c2; omega
        rcases hex_h with ⟨h, hh_in, hhp₁⟩
        rcases Finset.mem_filter.mp hh_in with ⟨hh_S, hh_z⟩
        have hz_eq : z = lineVert R.p₁ h := by
          rw [← canon_of_mem_vertices hz_v]
          exact canon_eq_lineVert_of_ortho hhp₁.symm (ne_zero_of_mem_vertices hz_v) hz_p₁ hh_z
        have hhp₂ : h ≠ R.p₂ := by rintro rfl; exact hzQ hz_eq
        have hh_H : h ∈ R.H := R.mem_H_iff.mpr ⟨hh_S, hhp₁, hhp₂⟩
        have hh_not4 : h ∉ C4 := by
          simp only [C4, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl | rfl)
          · exact R.A_not_ordinary hl₃ hu3 (hz_eq ▸ hz_ord)
          · have hu4' : R.flipX.u h = 0 := by rw [R.flipX_u hl₄, hu4, sub_self]
            exact R.flipX.A_not_ordinary hl₄ hu4' (hz_eq ▸ hz_ord)
          · have hu5' : R.flipX.u h = 0 := by rw [R.flipX_u hl₅, hu5, sub_self]
            exact R.flipX.A_not_ordinary hl₅ hu5' (hz_eq ▸ hz_ord)
          · exact R.A_not_ordinary hl₆ hu6 (hz_eq ▸ hz_ord)
        exact ⟨h, Finset.mem_sdiff.mpr ⟨hh_H, hh_not4⟩, hz_eq.symm⟩
    · rintro (rfl | ⟨h, hh₀, rfl⟩)
      · exact ⟨R.hQ_ord, by simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero R.hp12)]⟩
      · rcases R.mem_H_iff.mp (Finset.mem_sdiff.mp hh₀).1 with ⟨hh_S, hhp₁, _⟩
        refine ⟨mem_ordVertices_iff.mpr ⟨lineVert_mem_vertices R.hp₁ hh_S hhp₁.symm, ?_⟩,
                by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hhp₁.symm)]⟩
        rw [hinc_H₀ h hh₀, Finset.card_pair hhp₁.symm]
  have hQ_notin : Q ∉ H₀.image (fun h => lineVert R.p₁ h) := by
    rw [Finset.mem_image]
    rintro ⟨h, hh₀, heq⟩
    rcases R.mem_H_iff.mp (Finset.mem_sdiff.mp hh₀).1 with ⟨_, _, hhp₂⟩
    have hp₂_in : R.p₂ ∈ incLines S Q :=
      Finset.mem_filter.mpr ⟨R.hp₂, by simp [Q, lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero R.hp12)]⟩
    rw [← heq, hinc_H₀ h hh₀] at hp₂_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp₂_in
    rcases hp₂_in with hp21 | hp2h
    · exact R.hp12 hp21.symm
    · exact hhp₂ hp2h.symm
  have hinj_H₀ : Set.InjOn (fun h => lineVert R.p₁ h) (H₀ : Set Pt2) := by
    intro h₁ hh₁ h₂ hh₂ heq
    dsimp only at heq
    have hh₁' : h₁ ∈ H₀ := Finset.mem_coe.mp hh₁
    have hh₂' : h₂ ∈ H₀ := Finset.mem_coe.mp hh₂
    rcases R.mem_H_iff.mp (Finset.mem_sdiff.mp hh₂').1 with ⟨hh₂_S, hh₂p₁, _⟩
    have hh₂_in : h₂ ∈ incLines S (lineVert R.p₁ h₂) :=
      Finset.mem_filter.mpr ⟨hh₂_S, by simp [lineVert, dot_canon_eq_zero_iff (cross_lift_ne_zero hh₂p₁.symm)]⟩
    rw [← heq, hinc_H₀ h₁ hh₁'] at hh₂_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh₂_in
    rcases hh₂_in with rfl | rfl
    · exact absurd rfl hh₂p₁
    · rfl
  have hmu_eq : mu S R.p₁ = 1 + H₀.card := by
    change ordOn₁.card = 1 + H₀.card
    rw [hordOn_eq, Finset.card_insert_of_notMem hQ_notin, Finset.card_image_of_injOn hinj_H₀]
    omega
  have hH₀_card : H₀.card = 1 := by have := R.hbad₁.1; omega
  have hC4_sub : C4 ⊆ R.H := by
    intro x hx; simp only [C4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hH_card : R.H.card = 5 := by
    have := Finset.card_sdiff_add_card_eq_card hC4_sub
    change H₀.card + C4.card = R.H.card at this
    rw [hH₀_card, hcard4] at this; omega
  have hp₂_er₁ : R.p₂ ∈ S.erase R.p₁ := Finset.mem_erase.mpr ⟨R.hp12.symm, R.hp₂⟩
  have hcard_er₂ : R.H.card = (S.erase R.p₁).card - 1 := Finset.card_erase_of_mem hp₂_er₁
  have hcard_er₁ : (S.erase R.p₁).card = S.card - 1 := Finset.card_erase_of_mem R.hp₁
  have hp₁_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨R.p₁, R.hp₁⟩
  have hp₂_pos : 1 ≤ (S.erase R.p₁).card := Finset.card_pos.mpr ⟨R.p₂, hp₂_er₁⟩
  omega

end RectSetup

/-- **Csima–Sawyer Theorem 2.12**: If `S` is not a near-pencil and `S.card ≠ 7`,
no two distinct `(2, 0)` bad lines intersect at an ordinary vertex. -/
theorem no_adj_bad_lines {S : Finset Pt2}
    (hnp : ¬ IsNearPencil S) (hne7 : S.card ≠ 7)
    {p₁ p₂ : Pt2} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp12 : p₁ ≠ p₂)
    (hbad₁ : isBadLine S p₁) (hbad₂ : isBadLine S p₂) :
    lineVert p₁ p₂ ∉ ordVertices S := by
  intro hQ_ord
  obtain ⟨R⟩ := mkRectSetup hnp hp₁ hp₂ hp12 hbad₁ hbad₂ hQ_ord
  exact hne7 R.card_eq_seven

/-! ### Csima–Sawyer Theorem 2.15 ("Note added in proof"): `6 * S.card ≤ 13 * ordinaryLines S` -/

theorem csima_sawyer_6n_13 {S : Finset Pt2}
    (hnc : ¬ Collinear ℝ (S : Set Pt2)) (hne7 : S.card ≠ 7) :
    6 * S.card ≤ 13 * ordinaryLines S := by
  by_cases hnp : IsNearPencil S
  · exact csima_sawyer_of_nearPencil hnc hnp
  · set Bad := S.filter (isBadLine S)
    set ordOn : Pt2 → Finset Vec3 := fun p => (ordVertices S).filter (fun z => dot (lift p) z = 0)
    -- 1. Pairwise disjointness of ordOn p over p ∈ Bad gives 2 * Bad.card ≤ (ordVertices S).card
    have hdisj : (Bad : Set Pt2).PairwiseDisjoint ordOn := by
      intro p₁ hp₁ p₂ hp₂ hp12
      change Disjoint (ordOn p₁) (ordOn p₂)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_filter.mp hp₁ with ⟨hp₁_S, hbad₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂_S, hbad₂⟩
      rcases Finset.mem_filter.mp hz₁ with ⟨hz_ord, hz_p₁⟩
      rcases Finset.mem_filter.mp hz₂ with ⟨_, hz_p₂⟩
      have hz_v : z ∈ vertices S := (mem_ordVertices_iff.mp hz_ord).1
      have hz_eq : z = lineVert p₁ p₂ := by
        rw [← canon_of_mem_vertices hz_v]
        exact canon_eq_lineVert_of_ortho hp12 (ne_zero_of_mem_vertices hz_v) hz_p₁ hz_p₂
      exact no_adj_bad_lines hnp hne7 hp₁_S hp₂_S hp12 hbad₁ hbad₂ (hz_eq ▸ hz_ord)
    have hbiUnion_sub : Bad.biUnion ordOn ⊆ ordVertices S := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨p, _, hzp⟩
      exact (Finset.mem_filter.mp hzp).1
    have hsum_bad : ∑ p ∈ Bad, (ordOn p).card = 2 * Bad.card := by
      have hcongr : ∀ p ∈ Bad, (ordOn p).card = 2 :=
        fun p hp => (Finset.mem_filter.mp hp).2.1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2B_le : 2 * Bad.card ≤ (ordVertices S).card := by
      calc 2 * Bad.card = ∑ p ∈ Bad, (ordOn p).card := hsum_bad.symm
        _ = (Bad.biUnion ordOn).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (ordVertices S).card := Finset.card_le_card hbiUnion_sub
    -- 2. Pointwise weight bound: 3 ≤ mu S p + nu S p + (if isBadLine S p then 1 else 0)
    have hpt : ∀ p ∈ S, 3 ≤ mu S p + nu S p + (if isBadLine S p then 1 else 0) := by
      intro p hp
      by_cases hbad : isBadLine S p
      · simp [hbad, hbad.1]
      · simp only [hbad, ↓reduceIte, add_zero]
        exact weight_ge_three_of_not_bad hnc hnp hp hbad
    have h3n_le : 3 * S.card ≤ (∑ p ∈ S, (mu S p + nu S p)) + Bad.card := by
      have hsum_pt := Finset.sum_le_sum hpt
      simp only [Finset.sum_const, smul_eq_mul, mul_comm _ 3] at hsum_pt
      rw [Finset.sum_add_distrib] at hsum_pt
      have hboole : (∑ p ∈ S, if isBadLine S p then 1 else 0) = Bad.card := by
        simp [Bad]
      linarith
    -- 3. Combine with ∑ (mu + nu) ≤ 6 * (ordVertices S).card
    have hsum_le_6s : ∑ p ∈ S, (mu S p + nu S p) ≤ 6 * (ordVertices S).card :=
      sum_mu_add_nu_le_six_mul_ord S
    have hs_eq : (ordVertices S).card = ordinaryLines S := card_ordVertices_eq_ordinaryLines S
    omega

end
end CsimaSawyer

theorem OMA.solution : OMA.R_wp_orchard_planting_problem_R1.H2 := by
  classical
  intro P hne7 hnc
  have h := CsimaSawyer.csima_sawyer_6n_13 hnc hne7
  have hcard :
      CsimaSawyer.ordinaryLines P =
      ((P.powersetCard 2).filter fun (e : Finset OMA.S_wp_orchard_planting_problem.Plane) =>
        ∀ x ∈ P, Collinear ℝ (insert x (e : Set OMA.S_wp_orchard_planting_problem.Plane)) → x ∈ e).card := by
    unfold CsimaSawyer.ordinaryLines
    symm
    refine Finset.card_bij (fun e _ => (e : Set (EuclideanSpace ℝ (Fin 2)))) ?_ ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he2, hcol⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [Bind.bind, Pure.pure, Finset.mem_sup, Finset.mem_singleton]
        exact ⟨e, he2, rfl⟩
      · intro r hr hcr
        exact Finset.mem_coe.mpr (hcol r hr hcr)
    · intro e₁ _ e₂ _ h12
      exact Finset.coe_injective h12
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hT2, hcol⟩
      simp only [Bind.bind, Pure.pure, Finset.mem_sup, Finset.mem_singleton] at hT2
      rcases hT2 with ⟨e, he2, rfl⟩
      refine ⟨e, Finset.mem_filter.mpr ⟨he2, fun x hx hcx => Finset.mem_coe.mp (hcol x hx hcx)⟩, rfl⟩
  change 6 * P.card ≤ 13 * ((P.powersetCard 2).filter fun (e : Finset OMA.S_wp_orchard_planting_problem.Plane) =>
    ∀ x ∈ P, Collinear ℝ (insert x (e : Set OMA.S_wp_orchard_planting_problem.Plane)) → x ∈ e).card
  rwa [hcard] at h
