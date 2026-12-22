import OMAReductions.R_mo_271972_R1

namespace MO271972

/-! # Local 1D, 2D, and 3D Mod-2 Parity Lemmas -/

/-- 2D determinant of two vectors in `ℝ × ℝ`. -/
def det2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- 3D determinant of three vectors in `ℝ × (ℝ × ℝ)`. -/
def det3 (a b c : ℝ × (ℝ × ℝ)) : ℝ :=
  a.1 * det2 b.2 c.2 + b.1 * det2 c.2 a.2 + c.1 * det2 a.2 b.2

lemma det2_swap (a b : ℝ × ℝ) : det2 b a = -det2 a b := by
  unfold det2; ring

lemma plucker (q0 q1 q2 q3 : ℝ × ℝ) :
    det2 q0 q1 * det2 q2 q3 - det2 q0 q2 * det2 q1 q3 + det2 q0 q3 * det2 q1 q2 = 0 := by
  unfold det2; ring

lemma det2_linear_comb_1 (a b c : ℝ × ℝ) :
    det2 b c * a.1 + det2 c a * b.1 + det2 a b * c.1 = 0 := by
  unfold det2; ring

lemma det2_linear_comb_2 (a b c : ℝ × ℝ) :
    det2 b c * a.2 + det2 c a * b.2 + det2 a b * c.2 = 0 := by
  unfold det2; ring

/-- Indicator `Prop → ZMod 2`. -/
noncomputable def ind2 (P : Prop) : ZMod 2 :=
  by classical exact if P then 1 else 0

lemma ind2_congr {P Q : Prop} (h : P ↔ Q) : ind2 P = ind2 Q := by
  unfold ind2; classical simp only [h]

lemma ind2_true {P : Prop} (h : P) : ind2 P = 1 := by
  unfold ind2; classical exact if_pos h

lemma ind2_false {P : Prop} (h : ¬P) : ind2 P = 0 := by
  unfold ind2; classical exact if_neg h

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-- `hitsOrigin2P a b c` holds iff `(0, 0)` lies in the open triangle `conv°(a, b, c)`. -/
def hitsOrigin2P (a b c : ℝ × ℝ) : Prop :=
  (0 < det2 b c ∧ 0 < det2 c a ∧ 0 < det2 a b) ∨
  (det2 b c < 0 ∧ det2 c a < 0 ∧ det2 a b < 0)

noncomputable def hitsOrigin2 (a b c : ℝ × ℝ) : ZMod 2 := ind2 (hitsOrigin2P a b c)

/-- `hitsRay3P a b c` holds iff the open triangle `conv°(a, b, c)` hits `{(t, 0, 0) | t > 0}`. -/
def hitsRay3P (a b c : ℝ × (ℝ × ℝ)) : Prop :=
  (0 < det2 b.2 c.2 ∧ 0 < det2 c.2 a.2 ∧ 0 < det2 a.2 b.2 ∧ 0 < det3 a b c) ∨
  (det2 b.2 c.2 < 0 ∧ det2 c.2 a.2 < 0 ∧ det2 a.2 b.2 < 0 ∧ det3 a b c < 0)

noncomputable def hitsRay3 (a b c : ℝ × (ℝ × ℝ)) : ZMod 2 := ind2 (hitsRay3P a b c)

/-- `crossesPosXP a b` holds iff the open segment `(a, b)` crosses `{(x, 0) | x > 0}`. -/
def crossesPosXP (a b : ℝ × ℝ) : Prop :=
  (a.2 < 0 ∧ 0 < b.2 ∧ 0 < det2 a b) ∨ (b.2 < 0 ∧ 0 < a.2 ∧ det2 a b < 0)

noncomputable def crossesPosX (a b : ℝ × ℝ) : ZMod 2 := ind2 (crossesPosXP a b)

/-- Quadrant / half-plane indicators for Lemma 1D. -/
noncomputable def inQ1 (a : ℝ × ℝ) : ZMod 2 := ind2 (0 < a.1 ∧ 0 < a.2)
noncomputable def inQ4 (a : ℝ × ℝ) : ZMod 2 := ind2 (0 < a.1 ∧ a.2 < 0)
noncomputable def inHPos (a : ℝ × ℝ) : ZMod 2 := ind2 (0 < a.2)

/-! ### Symmetry lemmas -/

lemma det3_perm_12 (a b c : ℝ × (ℝ × ℝ)) : det3 b a c = -det3 a b c := by
  unfold det3 det2; ring

lemma det3_perm_23 (a b c : ℝ × (ℝ × ℝ)) : det3 a c b = -det3 a b c := by
  unfold det3 det2; ring

lemma det3_cyc (a b c : ℝ × (ℝ × ℝ)) : det3 b c a = det3 a b c := by
  unfold det3 det2; ring

lemma hitsOrigin2P_cyc (a b c : ℝ × ℝ) : hitsOrigin2P b c a ↔ hitsOrigin2P a b c := by
  unfold hitsOrigin2P; tauto

lemma hitsOrigin2P_swap12 (a b c : ℝ × ℝ) : hitsOrigin2P b a c ↔ hitsOrigin2P a b c := by
  unfold hitsOrigin2P
  rw [det2_swap c a, det2_swap a b, det2_swap b c]
  constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩

lemma hitsOrigin2_cyc (a b c : ℝ × ℝ) : hitsOrigin2 b c a = hitsOrigin2 a b c :=
  ind2_congr (hitsOrigin2P_cyc a b c)

lemma hitsOrigin2_swap12 (a b c : ℝ × ℝ) : hitsOrigin2 b a c = hitsOrigin2 a b c :=
  ind2_congr (hitsOrigin2P_swap12 a b c)

lemma hitsOrigin2_swap23 (a b c : ℝ × ℝ) : hitsOrigin2 a c b = hitsOrigin2 a b c := by
  rw [← hitsOrigin2_cyc, hitsOrigin2_swap12, hitsOrigin2_cyc, hitsOrigin2_cyc]

lemma hitsRay3P_cyc (a b c : ℝ × (ℝ × ℝ)) : hitsRay3P b c a ↔ hitsRay3P a b c := by
  unfold hitsRay3P; rw [det3_cyc]; tauto

lemma hitsRay3P_swap12 (a b c : ℝ × (ℝ × ℝ)) : hitsRay3P b a c ↔ hitsRay3P a b c := by
  unfold hitsRay3P
  rw [det2_swap c.2 a.2, det2_swap a.2 b.2, det2_swap b.2 c.2, det3_perm_12]
  constructor <;> rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma hitsRay3_cyc (a b c : ℝ × (ℝ × ℝ)) : hitsRay3 b c a = hitsRay3 a b c :=
  ind2_congr (hitsRay3P_cyc a b c)

lemma hitsRay3_swap12 (a b c : ℝ × (ℝ × ℝ)) : hitsRay3 b a c = hitsRay3 a b c :=
  ind2_congr (hitsRay3P_swap12 a b c)

lemma hitsRay3_swap23 (a b c : ℝ × (ℝ × ℝ)) : hitsRay3 a c b = hitsRay3 a b c := by
  rw [← hitsRay3_cyc, hitsRay3_swap12, hitsRay3_cyc, hitsRay3_cyc]

lemma crossesPosXP_symm (a b : ℝ × ℝ) : crossesPosXP b a ↔ crossesPosXP a b := by
  unfold crossesPosXP
  rw [det2_swap a b]
  constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · right; exact ⟨h1, h2, by linarith⟩
  · left; exact ⟨h1, h2, by linarith⟩
  · right; exact ⟨h1, h2, by linarith⟩
  · left; exact ⟨h1, h2, by linarith⟩

lemma crossesPosX_symm (a b : ℝ × ℝ) : crossesPosX b a = crossesPosX a b :=
  ind2_congr (crossesPosXP_symm a b)

/-! ### D4 actions on `ℝ × (ℝ × ℝ)` and `ℝ × ℝ` -/

def g1_2 (v : ℝ × ℝ) : ℝ × ℝ := (-v.1, v.2)
def g2_2 (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

def g1_3 (v : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (v.1, g1_2 v.2)
def g2_3 (v : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (-v.1, g2_2 v.2)

lemma det2_g1 (a b : ℝ × ℝ) : det2 (g1_2 a) (g1_2 b) = -det2 a b := by
  unfold det2 g1_2; ring

lemma det2_g2 (a b : ℝ × ℝ) : det2 (g2_2 a) (g2_2 b) = det2 a b := by
  unfold det2 g2_2; ring

lemma det3_g1 (a b c : ℝ × (ℝ × ℝ)) : det3 (g1_3 a) (g1_3 b) (g1_3 c) = -det3 a b c := by
  unfold det3 g1_3 det2 g1_2; ring

lemma det3_g2 (a b c : ℝ × (ℝ × ℝ)) : det3 (g2_3 a) (g2_3 b) (g2_3 c) = -det3 a b c := by
  unfold det3 g2_3 det2 g2_2; ring

lemma hitsRay3_g1 (a b c : ℝ × (ℝ × ℝ)) :
    hitsRay3 (g1_3 a) (g1_3 b) (g1_3 c) = hitsRay3 a b c := by
  apply ind2_congr
  unfold hitsRay3P
  rw [det3_g1]
  simp only [g1_3, det2_g1]
  constructor <;> rintro (⟨h1, h2, h4, h5⟩ | ⟨h1, h2, h4, h5⟩)
  · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma hitsRay3_g2_g2 (a b c : ℝ × (ℝ × ℝ)) :
    hitsRay3 (g2_3 (g2_3 a)) (g2_3 (g2_3 b)) (g2_3 (g2_3 c)) = hitsRay3 a b c := by
  apply ind2_congr
  unfold hitsRay3P
  have h3 : det3 (g2_3 (g2_3 a)) (g2_3 (g2_3 b)) (g2_3 (g2_3 c)) = det3 a b c := by
    rw [det3_g2, det3_g2, neg_neg]
  rw [h3]
  simp only [g2_3, det2_g2]

lemma hitsRay3_g2_add (a b c : ℝ × (ℝ × ℝ)) (hd : det3 a b c ≠ 0) :
    hitsRay3 a b c + hitsRay3 (g2_3 a) (g2_3 b) (g2_3 c) = hitsOrigin2 a.2 b.2 c.2 := by
  have hg2 : hitsRay3P (g2_3 a) (g2_3 b) (g2_3 c) ↔
      (0 < det2 b.2 c.2 ∧ 0 < det2 c.2 a.2 ∧ 0 < det2 a.2 b.2 ∧ det3 a b c < 0) ∨
      (det2 b.2 c.2 < 0 ∧ det2 c.2 a.2 < 0 ∧ det2 a.2 b.2 < 0 ∧ 0 < det3 a b c) := by
    unfold hitsRay3P
    rw [det3_g2]
    simp only [g2_3, det2_g2]
    constructor <;> rintro (⟨h1, h2, h4, h5⟩ | ⟨h1, h2, h4, h5⟩)
    · left; exact ⟨h1, h2, h4, by linarith⟩
    · right; exact ⟨h1, h2, h4, by linarith⟩
    · left; exact ⟨h1, h2, h4, by linarith⟩
    · right; exact ⟨h1, h2, h4, by linarith⟩
  unfold hitsRay3 hitsOrigin2
  rw [ind2_congr hg2]
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · by_cases hpos : 0 < det2 b.2 c.2 ∧ 0 < det2 c.2 a.2 ∧ 0 < det2 a.2 b.2
    · rw [ind2_false (by unfold hitsRay3P; rintro (⟨_,_,_,h⟩|⟨h,_,_,_⟩) <;> linarith [hpos.1]),
          ind2_true (Or.inl ⟨hpos.1, hpos.2.1, hpos.2.2, hlt⟩),
          ind2_true (P := hitsOrigin2P a.2 b.2 c.2) (Or.inl hpos)]; decide
    · by_cases hneg : det2 b.2 c.2 < 0 ∧ det2 c.2 a.2 < 0 ∧ det2 a.2 b.2 < 0
      · rw [ind2_true (P := hitsRay3P a b c) (Or.inr ⟨hneg.1, hneg.2.1, hneg.2.2, hlt⟩),
            ind2_false (by rintro (⟨h,_,_,_⟩|⟨_,_,_,h⟩) <;> linarith [hneg.1]),
            ind2_true (P := hitsOrigin2P a.2 b.2 c.2) (Or.inr hneg)]; decide
      · rw [ind2_false (by unfold hitsRay3P; rintro (⟨x,y,z,_⟩|⟨x,y,z,_⟩); exact hpos ⟨x,y,z⟩; exact hneg ⟨x,y,z⟩),
            ind2_false (by rintro (⟨x,y,z,_⟩|⟨x,y,z,_⟩); exact hpos ⟨x,y,z⟩; exact hneg ⟨x,y,z⟩),
            ind2_false (by unfold hitsOrigin2P; tauto)]; decide
  · by_cases hpos : 0 < det2 b.2 c.2 ∧ 0 < det2 c.2 a.2 ∧ 0 < det2 a.2 b.2
    · rw [ind2_true (P := hitsRay3P a b c) (Or.inl ⟨hpos.1, hpos.2.1, hpos.2.2, hgt⟩),
          ind2_false (by rintro (⟨_,_,_,h⟩|⟨h,_,_,_⟩) <;> linarith [hpos.1]),
          ind2_true (P := hitsOrigin2P a.2 b.2 c.2) (Or.inl hpos)]; decide
    · by_cases hneg : det2 b.2 c.2 < 0 ∧ det2 c.2 a.2 < 0 ∧ det2 a.2 b.2 < 0
      · rw [ind2_false (by unfold hitsRay3P; rintro (⟨h,_,_,_⟩|⟨_,_,_,h⟩) <;> linarith [hneg.1]),
            ind2_true (Or.inr ⟨hneg.1, hneg.2.1, hneg.2.2, hgt⟩),
            ind2_true (P := hitsOrigin2P a.2 b.2 c.2) (Or.inr hneg)]; decide
      · rw [ind2_false (by unfold hitsRay3P; rintro (⟨x,y,z,_⟩|⟨x,y,z,_⟩); exact hpos ⟨x,y,z⟩; exact hneg ⟨x,y,z⟩),
            ind2_false (by rintro (⟨x,y,z,_⟩|⟨x,y,z,_⟩); exact hpos ⟨x,y,z⟩; exact hneg ⟨x,y,z⟩),
            ind2_false (by unfold hitsOrigin2P; tauto)]; decide

/-! ### Fast Boolean sign helper for 1D and 2D parity lemmas -/

/-- Sign of a nonzero real as a `Bool` (`true` iff `> 0`). -/
noncomputable def posB (x : ℝ) : Bool := by classical exact decide (0 < x)

lemma posB_eq_true {x : ℝ} : posB x = true ↔ 0 < x := by
  unfold posB; classical simp

lemma posB_eq_false {x : ℝ} (hx : x ≠ 0) : posB x = false ↔ x < 0 := by
  unfold posB; classical
  simp only [decide_eq_false_iff_not, not_lt]
  exact ⟨fun h => lt_of_le_of_ne h hx, fun h => h.le⟩

lemma ind2_of_bool (b : Bool) {P : Prop} (h : P ↔ b = true) :
    ind2 P = if b then 1 else 0 := by
  cases b
  · rw [ind2_false (by simp [h])]; rfl
  · rw [ind2_true (by simp [h])]; rfl

lemma crossesPosX_eq_bool (a b : ℝ × ℝ) (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b =
      if ((!posB a.2 && posB b.2 && posB (det2 a b)) ||
          (!posB b.2 && posB a.2 && !posB (det2 a b))) then 1 else 0 := by
  apply ind2_of_bool
  unfold crossesPosXP
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    posB_eq_true, posB_eq_false ha, posB_eq_false hb, posB_eq_false hd, and_assoc]

/-! ### Lemma 1D: Edge crossing identities under `D4` -/

lemma det2_sign_constraint (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    let sa1 := posB a.1; let sa2 := posB a.2
    let sb1 := posB b.1; let sb2 := posB b.2
    let sd := posB (det2 a b)
    (sa1 == sb2) = true ∧ (sa2 == sb1) = false → sd = true := by
  dsimp only
  rintro ⟨h1, h2⟩
  rw [posB_eq_true]
  by_contra hle
  have hlt : det2 a b < 0 := lt_of_le_of_ne (not_lt.mp hle) hd
  unfold det2 at hlt
  cases hsa1 : posB a.1 <;> cases hsa2 : posB a.2 <;>
  cases hsb1 : posB b.1 <;> cases hsb2 : posB b.2 <;>
  simp_all [posB_eq_true, posB_eq_false ha1, posB_eq_false ha2,
            posB_eq_false hb1, posB_eq_false hb2] <;> nlinarith

lemma det2_sign_constraint_neg (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    let sa1 := posB a.1; let sa2 := posB a.2
    let sb1 := posB b.1; let sb2 := posB b.2
    let sd := posB (det2 a b)
    (sa1 == sb2) = false ∧ (sa2 == sb1) = true → sd = false := by
  dsimp only
  rintro ⟨h1, h2⟩
  rw [posB_eq_false hd]
  by_contra hge
  have hgt : 0 < det2 a b := lt_of_le_of_ne (not_lt.mp hge) hd.symm
  unfold det2 at hgt
  cases hsa1 : posB a.1 <;> cases hsa2 : posB a.2 <;>
  cases hsb1 : posB b.1 <;> cases hsb2 : posB b.2 <;>
  simp_all [posB_eq_true, posB_eq_false ha1, posB_eq_false ha2,
            posB_eq_false hb1, posB_eq_false hb2] <;> nlinarith

private lemma edge_bool_g2_3 :
    ∀ sa1 sa2 sb1 sb2 sd : Bool,
      ((sa1 == sb2) = true ∧ (sa2 == sb1) = false → sd = true) →
      ((sa1 == sb2) = false ∧ (sa2 == sb1) = true → sd = false) →
      (if ((!sa2 && sb2 && sd) || (!sb2 && sa2 && !sd)) then (1 : ZMod 2) else 0) +
      (if ((sa1 && !sb1 && sd) || (sb1 && !sa1 && !sd)) then (1 : ZMod 2) else 0) =
      (if (sa1 && sa2) then 1 else 0) + (if (sb1 && sb2) then 1 else 0) := by
  decide

lemma edge_cross_g2_3 (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b + crossesPosX (g2_2 (g2_2 (g2_2 a))) (g2_2 (g2_2 (g2_2 b))) =
      inQ1 a + inQ1 b := by
  have h1 := crossesPosX_eq_bool a b ha2 hb2 hd
  have h2 : crossesPosX (g2_2 (g2_2 (g2_2 a))) (g2_2 (g2_2 (g2_2 b))) =
      if ((posB a.1 && !posB b.1 && posB (det2 a b)) ||
          (posB b.1 && !posB a.1 && !posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold crossesPosXP
    rw [det2_g2, det2_g2, det2_g2]
    simp only [g2_2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false ha1, posB_eq_false hb1, posB_eq_false hd, and_assoc]
    constructor <;> rintro (⟨x,y,z⟩|⟨x,y,z⟩)
    · left; exact ⟨by linarith, by linarith, z⟩
    · right; exact ⟨by linarith, by linarith, z⟩
    · left; exact ⟨by linarith, by linarith, z⟩
    · right; exact ⟨by linarith, by linarith, z⟩
  have h3 : inQ1 a = if (posB a.1 && posB a.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  have h4 : inQ1 b = if (posB b.1 && posB b.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  rw [h1, h2, h3, h4]
  exact edge_bool_g2_3 (posB a.1) (posB a.2) (posB b.1) (posB b.2) (posB (det2 a b))
    (det2_sign_constraint a b ha1 ha2 hb1 hb2 hd)
    (det2_sign_constraint_neg a b ha1 ha2 hb1 hb2 hd)

lemma edge_cross_g2_3_g1 (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b + crossesPosX (g2_2 (g2_2 (g2_2 (g1_2 a)))) (g2_2 (g2_2 (g2_2 (g1_2 b)))) =
      inQ1 a + inQ1 b := by
  have h1 := crossesPosX_eq_bool a b ha2 hb2 hd
  have h2 : crossesPosX (g2_2 (g2_2 (g2_2 (g1_2 a)))) (g2_2 (g2_2 (g2_2 (g1_2 b)))) =
      if ((posB a.1 && !posB b.1 && posB (det2 a b)) ||
          (posB b.1 && !posB a.1 && !posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold crossesPosXP
    rw [det2_g2, det2_g2, det2_g2, det2_g1]
    simp only [g2_2, g1_2, neg_neg, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false ha1, posB_eq_false hb1, posB_eq_false hd, and_assoc]
    constructor <;> rintro (⟨x,y,z⟩|⟨x,y,z⟩)
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
  have h3 : inQ1 a = if (posB a.1 && posB a.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  have h4 : inQ1 b = if (posB b.1 && posB b.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  rw [h1, h2, h3, h4]
  exact edge_bool_g2_3 (posB a.1) (posB a.2) (posB b.1) (posB b.2) (posB (det2 a b))
    (det2_sign_constraint a b ha1 ha2 hb1 hb2 hd)
    (det2_sign_constraint_neg a b ha1 ha2 hb1 hb2 hd)

lemma edge_cross_g2_2_g1 (a b : ℝ × ℝ) :
    crossesPosX a b + crossesPosX (g2_2 (g2_2 (g1_2 a))) (g2_2 (g2_2 (g1_2 b))) = 0 := by
  have h : crossesPosX (g2_2 (g2_2 (g1_2 a))) (g2_2 (g2_2 (g1_2 b))) = crossesPosX a b := by
    apply ind2_congr
    unfold crossesPosXP
    rw [det2_g2, det2_g2, det2_g1]
    simp only [g2_2, g1_2, neg_neg]
    constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
  rw [h, zmod2_add_self]

private lemma edge_bool_g2_g1 :
    ∀ sa1 sa2 sb1 sb2 sd : Bool,
      ((sa1 == sb2) = true ∧ (sa2 == sb1) = false → sd = true) →
      ((sa1 == sb2) = false ∧ (sa2 == sb1) = true → sd = false) →
      (if ((!sa2 && sb2 && sd) || (!sb2 && sa2 && !sd)) then (1 : ZMod 2) else 0) +
      (if ((sa1 && !sb1 && !sd) || (sb1 && !sa1 && sd)) then (1 : ZMod 2) else 0) =
      (if (sa1 && !sa2) then 1 else 0) + (if (sb1 && !sb2) then 1 else 0) := by
  decide

lemma edge_cross_g2_g1 (a b : ℝ × ℝ)
    (ha1 : a.1 ≠ 0) (ha2 : a.2 ≠ 0) (hb1 : b.1 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b + crossesPosX (g2_2 (g1_2 a)) (g2_2 (g1_2 b)) = inQ4 a + inQ4 b := by
  have h1 := crossesPosX_eq_bool a b ha2 hb2 hd
  have h2 : crossesPosX (g2_2 (g1_2 a)) (g2_2 (g1_2 b)) =
      if ((posB a.1 && !posB b.1 && !posB (det2 a b)) ||
          (posB b.1 && !posB a.1 && posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold crossesPosXP
    rw [det2_g2, det2_g1]
    simp only [g2_2, g1_2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false ha1, posB_eq_false hb1, posB_eq_false hd, and_assoc]
    constructor <;> rintro (⟨x,y,z⟩|⟨x,y,z⟩)
    · left; exact ⟨by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
    · left; exact ⟨by linarith, by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith, by linarith⟩
  have h3 : inQ4 a = if (posB a.1 && !posB a.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true, posB_eq_false ha2]
  have h4 : inQ4 b = if (posB b.1 && !posB b.2) then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true, posB_eq_false hb2]
  rw [h1, h2, h3, h4]
  exact edge_bool_g2_g1 (posB a.1) (posB a.2) (posB b.1) (posB b.2) (posB (det2 a b))
    (det2_sign_constraint a b ha1 ha2 hb1 hb2 hd)
    (det2_sign_constraint_neg a b ha1 ha2 hb1 hb2 hd)

private lemma edge_bool_g1 :
    ∀ sa2 sb2 sd : Bool,
      (if ((!sa2 && sb2 && sd) || (!sb2 && sa2 && !sd)) then (1 : ZMod 2) else 0) +
      (if ((!sa2 && sb2 && !sd) || (!sb2 && sa2 && sd)) then (1 : ZMod 2) else 0) =
      (if sa2 then 1 else 0) + (if sb2 then 1 else 0) := by
  decide

lemma edge_cross_g1 (a b : ℝ × ℝ)
    (ha2 : a.2 ≠ 0) (hb2 : b.2 ≠ 0) (hd : det2 a b ≠ 0) :
    crossesPosX a b + crossesPosX (g1_2 a) (g1_2 b) = inHPos a + inHPos b := by
  have h1 := crossesPosX_eq_bool a b ha2 hb2 hd
  have h2 : crossesPosX (g1_2 a) (g1_2 b) =
      if ((!posB a.2 && posB b.2 && !posB (det2 a b)) ||
          (!posB b.2 && posB a.2 && posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold crossesPosXP
    rw [det2_g1]
    simp only [g1_2, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false ha2, posB_eq_false hb2, posB_eq_false hd, and_assoc]
    constructor <;> rintro (⟨x,y,z⟩|⟨x,y,z⟩)
    · left; exact ⟨x, y, by linarith⟩
    · right; exact ⟨x, y, by linarith⟩
    · left; exact ⟨x, y, by linarith⟩
    · right; exact ⟨x, y, by linarith⟩
  have h3 : inHPos a = if posB a.2 then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  have h4 : inHPos b = if posB b.2 then 1 else 0 := by
    apply ind2_of_bool; simp [posB_eq_true]
  rw [h1, h2, h3, h4]
  exact edge_bool_g1 (posB a.2) (posB b.2) (posB (det2 a b))

/-! ### Lemma 2D: Triangle parity -/

private lemma tri_bool :
    ∀ sa sb sc dab dbc dca : Bool,
      ¬((dbc == sa) = true ∧ (dca == sb) = true ∧ (dab == sc) = true) →
      ¬((dbc == sa) = false ∧ (dca == sb) = false ∧ (dab == sc) = false) →
      (if ((dbc && dca && dab) || (!dbc && !dca && !dab)) then (1 : ZMod 2) else 0) =
      (if ((!sa && sb && dab) || (!sb && sa && !dab)) then 1 else 0) +
      (if ((!sb && sc && dbc) || (!sc && sb && !dbc)) then 1 else 0) +
      (if ((!sc && sa && dca) || (!sa && sc && !dca)) then 1 else 0) := by
  decide

lemma tri_hitsOrigin2_eq (a b c : ℝ × ℝ)
    (ha2 : a.2 ≠ 0) (hb2 : b.2 ≠ 0) (hc2 : c.2 ≠ 0)
    (hab : det2 a b ≠ 0) (hbc : det2 b c ≠ 0) (hca : det2 c a ≠ 0) :
    hitsOrigin2 a b c = crossesPosX a b + crossesPosX b c + crossesPosX c a := by
  have hl := det2_linear_comb_2 a b c
  have h0 : hitsOrigin2 a b c =
      if ((posB (det2 b c) && posB (det2 c a) && posB (det2 a b)) ||
          (!posB (det2 b c) && !posB (det2 c a) && !posB (det2 a b))) then 1 else 0 := by
    apply ind2_of_bool
    unfold hitsOrigin2P
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false hab, posB_eq_false hbc, posB_eq_false hca, and_assoc]
  rw [h0, crossesPosX_eq_bool a b ha2 hb2 hab,
          crossesPosX_eq_bool b c hb2 hc2 hbc,
          crossesPosX_eq_bool c a hc2 ha2 hca]
  apply tri_bool
  · rintro ⟨h1, h2, h3⟩
    have p1 : 0 < det2 b c * a.2 := by
      cases hx : posB (det2 b c) <;> cases hy : posB a.2 <;>
      simp_all [posB_eq_true, posB_eq_false hbc, posB_eq_false ha2] <;> nlinarith
    have p2 : 0 < det2 c a * b.2 := by
      cases hx : posB (det2 c a) <;> cases hy : posB b.2 <;>
      simp_all [posB_eq_true, posB_eq_false hca, posB_eq_false hb2] <;> nlinarith
    have p3 : 0 < det2 a b * c.2 := by
      cases hx : posB (det2 a b) <;> cases hy : posB c.2 <;>
      simp_all [posB_eq_true, posB_eq_false hab, posB_eq_false hc2] <;> nlinarith
    linarith
  · rintro ⟨h1, h2, h3⟩
    have p1 : det2 b c * a.2 < 0 := by
      cases hx : posB (det2 b c) <;> cases hy : posB a.2 <;>
      simp_all [posB_eq_true, posB_eq_false hbc, posB_eq_false ha2] <;> nlinarith
    have p2 : det2 c a * b.2 < 0 := by
      cases hx : posB (det2 c a) <;> cases hy : posB b.2 <;>
      simp_all [posB_eq_true, posB_eq_false hca, posB_eq_false hb2] <;> nlinarith
    have p3 : det2 a b * c.2 < 0 := by
      cases hx : posB (det2 a b) <;> cases hy : posB c.2 <;>
      simp_all [posB_eq_true, posB_eq_false hab, posB_eq_false hc2] <;> nlinarith
    linarith

/-! ### Lemma 3D: Tetrahedron parity -/

lemma hitsOrigin2P_witness {a b c : ℝ × (ℝ × ℝ)} (h : hitsOrigin2P a.2 b.2 c.2) :
    ∃ w1 w2 w3 : ℝ, 0 < w1 ∧ 0 < w2 ∧ 0 < w3 ∧ w1 + w2 + w3 = 1 ∧
      w1 * a.2.1 + w2 * b.2.1 + w3 * c.2.1 = 0 ∧
      w1 * a.2.2 + w2 * b.2.2 + w3 * c.2.2 = 0 ∧
      (hitsRay3P a b c ↔ 0 < w1 * a.1 + w2 * b.1 + w3 * c.1) ∧
      (det3 a b c ≠ 0 → w1 * a.1 + w2 * b.1 + w3 * c.1 ≠ 0) := by
  have lc1 := det2_linear_comb_1 a.2 b.2 c.2
  have lc2 := det2_linear_comb_2 a.2 b.2 c.2
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · set D := det2 b.2 c.2 + det2 c.2 a.2 + det2 a.2 b.2
    have hD : 0 < D := by linarith
    refine ⟨det2 b.2 c.2 / D, det2 c.2 a.2 / D, det2 a.2 b.2 / D,
      div_pos h1 hD, div_pos h2 hD, div_pos h3 hD, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hD.ne']; rfl
    · field_simp [hD.ne']; linarith
    · field_simp [hD.ne']; linarith
    · have hval : det2 b.2 c.2 / D * a.1 + det2 c.2 a.2 / D * b.1 + det2 a.2 b.2 / D * c.1 =
          det3 a b c / D := by unfold det3; field_simp [hD.ne']
      rw [hval, div_pos_iff_of_pos_right hD]
      unfold hitsRay3P
      constructor
      · rintro (⟨_, _, _, h4⟩ | ⟨h, _, _, _⟩)
        · exact h4
        · linarith
      · intro h4; exact Or.inl ⟨h1, h2, h3, h4⟩
    · intro hd
      have hval : det2 b.2 c.2 / D * a.1 + det2 c.2 a.2 / D * b.1 + det2 a.2 b.2 / D * c.1 =
          det3 a b c / D := by unfold det3; field_simp [hD.ne']
      rw [hval]; exact div_ne_zero hd hD.ne'
  · set D := -(det2 b.2 c.2 + det2 c.2 a.2 + det2 a.2 b.2)
    have hD : 0 < D := by linarith
    refine ⟨-det2 b.2 c.2 / D, -det2 c.2 a.2 / D, -det2 a.2 b.2 / D,
      div_pos (by linarith) hD, div_pos (by linarith) hD, div_pos (by linarith) hD,
      ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hD.ne']; ring
    · field_simp [hD.ne']; linarith
    · field_simp [hD.ne']; linarith
    · have hval : -det2 b.2 c.2 / D * a.1 + -det2 c.2 a.2 / D * b.1 + -det2 a.2 b.2 / D * c.1 =
          -det3 a b c / D := by unfold det3; field_simp [hD.ne']; ring
      rw [hval, div_pos_iff_of_pos_right hD]
      unfold hitsRay3P
      constructor
      · rintro (⟨h, _, _, _⟩ | ⟨_, _, _, h4⟩)
        · linarith
        · linarith
      · intro h4; exact Or.inr ⟨h1, h2, h3, by linarith⟩
    · intro hd
      have hval : -det2 b.2 c.2 / D * a.1 + -det2 c.2 a.2 / D * b.1 + -det2 a.2 b.2 / D * c.1 =
          -det3 a b c / D := by unfold det3; field_simp [hD.ne']; ring
      rw [hval]; exact div_ne_zero (neg_ne_zero.mpr hd) hD.ne'

lemma same_ray_sign_of_no_zero {p0 p1 p2 p3 : ℝ × (ℝ × ℝ)}
    (hno0 : ∀ w0 w1 w2 w3 : ℝ, 0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w0 + w1 + w2 + w3 = 1 →
      ¬ (w0 * p0.1 + w1 * p1.1 + w2 * p2.1 + w3 * p3.1 = 0 ∧
         w0 * p0.2.1 + w1 * p1.2.1 + w2 * p2.2.1 + w3 * p3.2.1 = 0 ∧
         w0 * p0.2.2 + w1 * p1.2.2 + w2 * p2.2.2 + w3 * p3.2.2 = 0))
    {u0 u1 u2 u3 v0 v1 v2 v3 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3) (hus : u0 + u1 + u2 + u3 = 1)
    (hux : u0 * p0.2.1 + u1 * p1.2.1 + u2 * p2.2.1 + u3 * p3.2.1 = 0)
    (huy : u0 * p0.2.2 + u1 * p1.2.2 + u2 * p2.2.2 + u3 * p3.2.2 = 0)
    (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hv3 : 0 ≤ v3) (hvs : v0 + v1 + v2 + v3 = 1)
    (hvx : v0 * p0.2.1 + v1 * p1.2.1 + v2 * p2.2.1 + v3 * p3.2.1 = 0)
    (hvy : v0 * p0.2.2 + v1 * p1.2.2 + v2 * p2.2.2 + v3 * p3.2.2 = 0)
    (hu_nz : u0 * p0.1 + u1 * p1.1 + u2 * p2.1 + u3 * p3.1 ≠ 0)
    (hv_nz : v0 * p0.1 + v1 * p1.1 + v2 * p2.1 + v3 * p3.1 ≠ 0) :
    (0 < u0 * p0.1 + u1 * p1.1 + u2 * p2.1 + u3 * p3.1) ↔
      (0 < v0 * p0.1 + v1 * p1.1 + v2 * p2.1 + v3 * p3.1) := by
  set U := u0 * p0.1 + u1 * p1.1 + u2 * p2.1 + u3 * p3.1
  set V := v0 * p0.1 + v1 * p1.1 + v2 * p2.1 + v3 * p3.1
  constructor <;> intro h
  · by_contra hle
    have hV : V < 0 := lt_of_le_of_ne (not_lt.mp hle) hv_nz
    set t := -V / (U - V)
    have hUV : 0 < U - V := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hUV.le
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = U / (U - V) := by unfold t; field_simp [hUV.ne']; ring
      rw [this]; exact div_nonneg h.le hUV.le
    apply hno0 (t * u0 + (1 - t) * v0) (t * u1 + (1 - t) * v1)
               (t * u2 + (1 - t) * v2) (t * u3 + (1 - t) * v3)
    · positivity
    · positivity
    · positivity
    · positivity
    · linear_combination t * hus + (1 - t) * hvs
    · refine ⟨?_, ?_, ?_⟩
      · have h1 : (t * u0 + (1 - t) * v0) * p0.1 + (t * u1 + (1 - t) * v1) * p1.1 +
                  (t * u2 + (1 - t) * v2) * p2.1 + (t * u3 + (1 - t) * v3) * p3.1 =
                  t * U + (1 - t) * V := by ring
        rw [h1]; unfold t; field_simp [hUV.ne']; ring
      · linear_combination t * hux + (1 - t) * hvx
      · linear_combination t * huy + (1 - t) * hvy
  · by_contra hle
    have hU : U < 0 := lt_of_le_of_ne (not_lt.mp hle) hu_nz
    set t := -U / (V - U)
    have hVU : 0 < V - U := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hVU.le
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = V / (V - U) := by unfold t; field_simp [hVU.ne']; ring
      rw [this]; exact div_nonneg h.le hVU.le
    apply hno0 (t * v0 + (1 - t) * u0) (t * v1 + (1 - t) * u1)
               (t * v2 + (1 - t) * u2) (t * v3 + (1 - t) * u3)
    · positivity
    · positivity
    · positivity
    · positivity
    · linear_combination t * hvs + (1 - t) * hus
    · refine ⟨?_, ?_, ?_⟩
      · have h1 : (t * v0 + (1 - t) * u0) * p0.1 + (t * v1 + (1 - t) * u1) * p1.1 +
                  (t * v2 + (1 - t) * u2) * p2.1 + (t * v3 + (1 - t) * u3) * p3.1 =
                  t * V + (1 - t) * U := by ring
        rw [h1]; unfold t; field_simp [hVU.ne']; ring
      · linear_combination t * hvx + (1 - t) * hux
      · linear_combination t * hvy + (1 - t) * huy

private lemma plucker_bool :
    ∀ d01 d02 d03 d12 d13 d23 : Bool,
      ¬((d01 == d23) = true ∧ (d03 == d12) = true ∧ (d02 == d13) = false) →
      ¬((d01 == d23) = false ∧ (d03 == d12) = false ∧ (d02 == d13) = true) →
      let f0 := (d23 && !d13 && d12) || (!d23 && d13 && !d12)
      let f1 := (d23 && !d03 && d02) || (!d23 && d03 && !d02)
      let f2 := (d13 && !d03 && d01) || (!d13 && d03 && !d01)
      let f3 := (d12 && !d02 && d01) || (!d12 && d02 && !d01)
      (f0 = false ∧ f1 = false ∧ f2 = false ∧ f3 = false) ∨
      (f0 = true ∧ f1 = true ∧ f2 = false ∧ f3 = false) ∨
      (f0 = true ∧ f1 = false ∧ f2 = true ∧ f3 = false) ∨
      (f0 = true ∧ f1 = false ∧ f2 = false ∧ f3 = true) ∨
      (f0 = false ∧ f1 = true ∧ f2 = true ∧ f3 = false) ∨
      (f0 = false ∧ f1 = true ∧ f2 = false ∧ f3 = true) ∨
      (f0 = false ∧ f1 = false ∧ f2 = true ∧ f3 = true) := by
  decide

lemma plucker_zero_or_two (q0 q1 q2 q3 : ℝ × ℝ)
    (h01 : det2 q0 q1 ≠ 0) (h02 : det2 q0 q2 ≠ 0) (h03 : det2 q0 q3 ≠ 0)
    (h12 : det2 q1 q2 ≠ 0) (h13 : det2 q1 q3 ≠ 0) (h23 : det2 q2 q3 ≠ 0) :
    let f0 := hitsOrigin2P q1 q2 q3
    let f1 := hitsOrigin2P q0 q2 q3
    let f2 := hitsOrigin2P q0 q1 q3
    let f3 := hitsOrigin2P q0 q1 q2
    (¬f0 ∧ ¬f1 ∧ ¬f2 ∧ ¬f3) ∨
    (f0 ∧ f1 ∧ ¬f2 ∧ ¬f3) ∨ (f0 ∧ ¬f1 ∧ f2 ∧ ¬f3) ∨ (f0 ∧ ¬f1 ∧ ¬f2 ∧ f3) ∨
    (¬f0 ∧ f1 ∧ f2 ∧ ¬f3) ∨ (¬f0 ∧ f1 ∧ ¬f2 ∧ f3) ∨ (¬f0 ∧ ¬f1 ∧ f2 ∧ f3) := by
  have hp := plucker q0 q1 q2 q3
  have hf0 : hitsOrigin2P q1 q2 q3 ↔
      ((posB (det2 q2 q3) && !posB (det2 q1 q3) && posB (det2 q1 q2)) ||
       (!posB (det2 q2 q3) && posB (det2 q1 q3) && !posB (det2 q1 q2))) = true := by
    unfold hitsOrigin2P; rw [det2_swap q1 q3]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false h23, posB_eq_false h13, posB_eq_false h12, and_assoc]
    constructor <;> rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
  have hf1 : hitsOrigin2P q0 q2 q3 ↔
      ((posB (det2 q2 q3) && !posB (det2 q0 q3) && posB (det2 q0 q2)) ||
       (!posB (det2 q2 q3) && posB (det2 q0 q3) && !posB (det2 q0 q2))) = true := by
    unfold hitsOrigin2P; rw [det2_swap q0 q3]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false h23, posB_eq_false h03, posB_eq_false h02, and_assoc]
    constructor <;> rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
  have hf2 : hitsOrigin2P q0 q1 q3 ↔
      ((posB (det2 q1 q3) && !posB (det2 q0 q3) && posB (det2 q0 q1)) ||
       (!posB (det2 q1 q3) && posB (det2 q0 q3) && !posB (det2 q0 q1))) = true := by
    unfold hitsOrigin2P; rw [det2_swap q0 q3]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false h13, posB_eq_false h03, posB_eq_false h01, and_assoc]
    constructor <;> rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
  have hf3 : hitsOrigin2P q0 q1 q2 ↔
      ((posB (det2 q1 q2) && !posB (det2 q0 q2) && posB (det2 q0 q1)) ||
       (!posB (det2 q1 q2) && posB (det2 q0 q2) && !posB (det2 q0 q1))) = true := by
    unfold hitsOrigin2P; rw [det2_swap q0 q2]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      posB_eq_true, posB_eq_false h12, posB_eq_false h02, posB_eq_false h01, and_assoc]
    constructor <;> rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
    · left; exact ⟨a, by linarith, c⟩
    · right; exact ⟨a, by linarith, c⟩
  have hb := plucker_bool (posB (det2 q0 q1)) (posB (det2 q0 q2)) (posB (det2 q0 q3))
                          (posB (det2 q1 q2)) (posB (det2 q1 q3)) (posB (det2 q2 q3))
    (by
      rintro ⟨c1, c2, c3⟩
      have p1 : 0 < det2 q0 q1 * det2 q2 q3 := by
        cases hx : posB (det2 q0 q1) <;> cases hy : posB (det2 q2 q3) <;>
        simp_all [posB_eq_true, posB_eq_false h01, posB_eq_false h23] <;> nlinarith
      have p2 : 0 < det2 q0 q3 * det2 q1 q2 := by
        cases hx : posB (det2 q0 q3) <;> cases hy : posB (det2 q1 q2) <;>
        simp_all [posB_eq_true, posB_eq_false h03, posB_eq_false h12] <;> nlinarith
      have p3 : det2 q0 q2 * det2 q1 q3 < 0 := by
        cases hx : posB (det2 q0 q2) <;> cases hy : posB (det2 q1 q3) <;>
        simp_all [posB_eq_true, posB_eq_false h02, posB_eq_false h13] <;> nlinarith
      linarith)
    (by
      rintro ⟨c1, c2, c3⟩
      have p1 : det2 q0 q1 * det2 q2 q3 < 0 := by
        cases hx : posB (det2 q0 q1) <;> cases hy : posB (det2 q2 q3) <;>
        simp_all [posB_eq_true, posB_eq_false h01, posB_eq_false h23] <;> nlinarith
      have p2 : det2 q0 q3 * det2 q1 q2 < 0 := by
        cases hx : posB (det2 q0 q3) <;> cases hy : posB (det2 q1 q2) <;>
        simp_all [posB_eq_true, posB_eq_false h03, posB_eq_false h12] <;> nlinarith
      have p3 : 0 < det2 q0 q2 * det2 q1 q3 := by
        cases hx : posB (det2 q0 q2) <;> cases hy : posB (det2 q1 q3) <;>
        simp_all [posB_eq_true, posB_eq_false h02, posB_eq_false h13] <;> nlinarith
      linarith)
  dsimp only at hb ⊢
  simp only [hf0, hf1, hf2, hf3]
  rcases hb with h | h | h | h | h | h | h <;> simp_all

lemma hitsRay3_of_not_hitsOrigin2 {a b c : ℝ × (ℝ × ℝ)} (h : ¬hitsOrigin2P a.2 b.2 c.2) :
    hitsRay3 a b c = 0 := by
  apply ind2_false
  unfold hitsRay3P
  rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩)
  · exact h (Or.inl ⟨h1, h2, h3⟩)
  · exact h (Or.inr ⟨h1, h2, h3⟩)

/-- **Lemma 3D**: On any generic tetrahedron whose convex hull avoids `0`,
    the sum of `hitsRay3` over its 4 faces is `0 : ZMod 2`. -/
lemma tetra_hitsRay3_sum_zero (p0 p1 p2 p3 : ℝ × (ℝ × ℝ))
    (hno0 : ∀ w0 w1 w2 w3 : ℝ, 0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w0 + w1 + w2 + w3 = 1 →
      ¬ (w0 * p0.1 + w1 * p1.1 + w2 * p2.1 + w3 * p3.1 = 0 ∧
         w0 * p0.2.1 + w1 * p1.2.1 + w2 * p2.2.1 + w3 * p3.2.1 = 0 ∧
         w0 * p0.2.2 + w1 * p1.2.2 + w2 * p2.2.2 + w3 * p3.2.2 = 0))
    (h01 : det2 p0.2 p1.2 ≠ 0) (h02 : det2 p0.2 p2.2 ≠ 0) (h03 : det2 p0.2 p3.2 ≠ 0)
    (h12 : det2 p1.2 p2.2 ≠ 0) (h13 : det2 p1.2 p3.2 ≠ 0) (h23 : det2 p2.2 p3.2 ≠ 0)
    (hd0 : det3 p1 p2 p3 ≠ 0) (hd1 : det3 p0 p2 p3 ≠ 0)
    (hd2 : det3 p0 p1 p3 ≠ 0) (hd3 : det3 p0 p1 p2 ≠ 0) :
    hitsRay3 p1 p2 p3 + hitsRay3 p0 p2 p3 + hitsRay3 p0 p1 p3 + hitsRay3 p0 p1 p2 = 0 := by
  have hcases := plucker_zero_or_two p0.2 p1.2 p2.2 p3.2 h01 h02 h03 h12 h13 h23
  rcases hcases with ⟨n0, n1, n2, n3⟩ | ⟨f0, f1, n2, n3⟩ | ⟨f0, n1, f2, n3⟩ | ⟨f0, n1, n2, f3⟩ |
                     ⟨n0, f1, f2, n3⟩ | ⟨n0, f1, n2, f3⟩ | ⟨n0, n1, f2, f3⟩
  · simp [hitsRay3_of_not_hitsOrigin2 n0, hitsRay3_of_not_hitsOrigin2 n1,
          hitsRay3_of_not_hitsOrigin2 n2, hitsRay3_of_not_hitsOrigin2 n3]
  · rw [hitsRay3_of_not_hitsOrigin2 n2, hitsRay3_of_not_hitsOrigin2 n3, add_zero, add_zero]
    obtain ⟨a1, a2, a3, ha1, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f0
    obtain ⟨b0, b2, b3, hb0, hb2, hb3, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f1
    have heq := same_ray_sign_of_no_zero hno0
      (le_refl 0) ha1.le ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le (le_refl 0) hb2.le hb3.le (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd0) (by simpa using hbnz hd1)
    simp only [zero_mul, zero_add, add_zero] at heq
    have hiff : hitsRay3P p1 p2 p3 ↔ hitsRay3P p0 p2 p3 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n1, hitsRay3_of_not_hitsOrigin2 n3, add_zero, add_zero]
    obtain ⟨a1, a2, a3, ha1, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f0
    obtain ⟨b0, b1, b3, hb0, hb1, hb3, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f2
    have heq := same_ray_sign_of_no_zero hno0
      (le_refl 0) ha1.le ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le (le_refl 0) hb3.le (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd0) (by simpa using hbnz hd2)
    simp only [zero_mul, zero_add, add_zero] at heq
    have hiff : hitsRay3P p1 p2 p3 ↔ hitsRay3P p0 p1 p3 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n1, hitsRay3_of_not_hitsOrigin2 n2, add_zero, add_zero]
    obtain ⟨a1, a2, a3, ha1, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f0
    obtain ⟨b0, b1, b2, hb0, hb1, hb2, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f3
    have heq := same_ray_sign_of_no_zero hno0
      (le_refl 0) ha1.le ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le hb2.le (le_refl 0) (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd0) (by simpa using hbnz hd3)
    simp only [zero_mul, zero_add, add_zero] at heq
    have hiff : hitsRay3P p1 p2 p3 ↔ hitsRay3P p0 p1 p2 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n0, hitsRay3_of_not_hitsOrigin2 n3, zero_add, add_zero]
    obtain ⟨a0, a2, a3, ha0, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f1
    obtain ⟨b0, b1, b3, hb0, hb1, hb3, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f2
    have heq := same_ray_sign_of_no_zero hno0
      ha0.le (le_refl 0) ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le (le_refl 0) hb3.le (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd1) (by simpa using hbnz hd2)
    simp only [zero_mul, add_zero] at heq
    have hiff : hitsRay3P p0 p2 p3 ↔ hitsRay3P p0 p1 p3 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n0, hitsRay3_of_not_hitsOrigin2 n2, zero_add, add_zero]
    obtain ⟨a0, a2, a3, ha0, ha2, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f1
    obtain ⟨b0, b1, b2, hb0, hb1, hb2, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f3
    have heq := same_ray_sign_of_no_zero hno0
      ha0.le (le_refl 0) ha2.le ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le hb2.le (le_refl 0) (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd1) (by simpa using hbnz hd3)
    simp only [zero_mul, add_zero] at heq
    have hiff : hitsRay3P p0 p2 p3 ↔ hitsRay3P p0 p1 p2 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]
  · rw [hitsRay3_of_not_hitsOrigin2 n0, hitsRay3_of_not_hitsOrigin2 n1, zero_add, zero_add]
    obtain ⟨a0, a1, a3, ha0, ha1, ha3, has, hax, hay, har, hanz⟩ := hitsOrigin2P_witness f2
    obtain ⟨b0, b1, b2, hb0, hb1, hb2, hbs, hbx, hby, hbr, hbnz⟩ := hitsOrigin2P_witness f3
    have heq := same_ray_sign_of_no_zero hno0
      ha0.le ha1.le (le_refl 0) ha3.le (by linarith) (by linarith) (by linarith)
      hb0.le hb1.le hb2.le (le_refl 0) (by linarith) (by linarith) (by linarith)
      (by simpa using hanz hd2) (by simpa using hbnz hd3)
    simp only [zero_mul, add_zero] at heq
    have hiff : hitsRay3P p0 p1 p3 ↔ hitsRay3P p0 p1 p2 := har.trans (heq.trans hbr.symm)
    rw [hitsRay3, hitsRay3, ind2_congr hiff, zmod2_add_self]

/-! ### Corner orbit algebraic identity (sum of the 4 corner orbits = 1 mod 2) -/

private lemma corner2_bool :
    ∀ s1 s2 : Bool,
      (if (s1 && s2) then (1 : ZMod 2) else 0) +
      (if (!s2 && s1) then (1 : ZMod 2) else 0) +
      (if !s1 then (1 : ZMod 2) else 0) = 1 := by
  decide

private lemma corner3_bool :
    ∀ s1 s2 : Bool,
      (if (s1 && s2) then (1 : ZMod 2) else 0) +
      (if (s2 && !s1) then (1 : ZMod 2) else 0) +
      (if s2 then (1 : ZMod 2) else 0) = 0 := by
  decide

lemma corner_orbit_sum (p0 p1 p2 p3 : ℝ × ℝ)
    (hp2_1 : p2.1 ≠ 0) (hp2_2 : p2.2 ≠ 0) (hp3_1 : p3.1 ≠ 0) :
    (inQ1 p0 + inQ1 (g2_2 (g2_2 (g2_2 (g1_2 p0))))) +
    (inQ1 p1 + inQ4 (g2_2 (g2_2 (g1_2 p1)))) +
    (inQ1 p2 + inQ4 (g2_2 (g1_2 p2)) + inHPos (g2_2 (g1_2 p2))) +
    (inQ1 p3 + inQ1 (g2_2 (g2_2 (g2_2 p3))) + inHPos (g1_2 p3)) = 1 := by
  have h0 : inQ1 p0 + inQ1 (g2_2 (g2_2 (g2_2 (g1_2 p0)))) = 0 := by
    have : inQ1 (g2_2 (g2_2 (g2_2 (g1_2 p0)))) = inQ1 p0 := by
      apply ind2_congr; unfold g2_2 g1_2; simp only [neg_neg, and_comm]
    rw [this, zmod2_add_self]
  have h1 : inQ1 p1 + inQ4 (g2_2 (g2_2 (g1_2 p1))) = 0 := by
    have : inQ4 (g2_2 (g2_2 (g1_2 p1))) = inQ1 p1 := by
      apply ind2_congr; unfold g2_2 g1_2; simp only [neg_neg, Left.neg_neg_iff]
    rw [this, zmod2_add_self]
  have h2 : inQ1 p2 + inQ4 (g2_2 (g1_2 p2)) + inHPos (g2_2 (g1_2 p2)) = 1 := by
    have a1 : inQ1 p2 = if (posB p2.1 && posB p2.2) then 1 else 0 := by
      apply ind2_of_bool; simp [posB_eq_true]
    have a2 : inQ4 (g2_2 (g1_2 p2)) = if (!posB p2.2 && posB p2.1) then 1 else 0 := by
      apply ind2_of_bool; unfold g2_2 g1_2
      simp only [Bool.and_eq_true, Bool.not_eq_true', posB_eq_true, posB_eq_false hp2_2]
      constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by linarith, by linarith⟩
    have a3 : inHPos (g2_2 (g1_2 p2)) = if !posB p2.1 then 1 else 0 := by
      apply ind2_of_bool; unfold g2_2 g1_2
      simp only [Bool.not_eq_true', posB_eq_false hp2_1]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    rw [a1, a2, a3]; exact corner2_bool (posB p2.1) (posB p2.2)
  have h3 : inQ1 p3 + inQ1 (g2_2 (g2_2 (g2_2 p3))) + inHPos (g1_2 p3) = 0 := by
    have a1 : inQ1 p3 = if (posB p3.1 && posB p3.2) then 1 else 0 := by
      apply ind2_of_bool; simp [posB_eq_true]
    have a2 : inQ1 (g2_2 (g2_2 (g2_2 p3))) = if (posB p3.2 && !posB p3.1) then 1 else 0 := by
      apply ind2_of_bool; unfold g2_2
      simp only [neg_neg, Bool.and_eq_true, Bool.not_eq_true', posB_eq_true, posB_eq_false hp3_1]
      constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by linarith, by linarith⟩
    have a3 : inHPos (g1_2 p3) = if posB p3.2 then 1 else 0 := by
      apply ind2_of_bool; unfold g1_2; simp [posB_eq_true]
    rw [a1, a2, a3]; exact corner3_bool (posB p3.1) (posB p3.2)
  rw [h0, h1, h2, h3]; decide

end MO271972

namespace MO271972

open Finset

/-! # Combinatorial `ZMod 2` Telescoping on the Octagonal Prism `P₀` -/

/-- 1D telescoping sum in `ZMod 2`. -/
lemma sum_range_add_zmod2 (f : ℕ → ZMod 2) (N : ℕ) :
    ∑ i ∈ range N, (f i + f (i + 1)) = f 0 + f N := by
  induction N with
  | zero => simp [zmod2_add_self]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have h : f 0 + f n + (f n + f (n + 1)) = f 0 + (f n + f n) + f (n + 1) := by ring
    rw [h, zmod2_add_self, add_zero]

/-- 2D rectangular grid telescoping in `ZMod 2`. -/
lemma rectGrid_sum_zmod2 (e : ℕ → ℕ → ℕ → ℕ → ZMod 2)
    (hsym : ∀ h1 t1 h2 t2, e h2 t2 h1 t1 = e h1 t1 h2 t2) (N : ℕ) :
    ∑ h ∈ range N, ∑ t ∈ range N,
      (e h t (h + 1) t + e (h + 1) t (h + 1) (t + 1) +
       e (h + 1) (t + 1) h (t + 1) + e h (t + 1) h t) =
    (∑ h ∈ range N, e h 0 (h + 1) 0) +
    (∑ h ∈ range N, e h N (h + 1) N) +
    (∑ t ∈ range N, e 0 t 0 (t + 1)) +
    (∑ t ∈ range N, e N t N (t + 1)) := by
  have hsplit : ∀ h t,
      e h t (h + 1) t + e (h + 1) t (h + 1) (t + 1) +
      e (h + 1) (t + 1) h (t + 1) + e h (t + 1) h t =
      (e h t (h + 1) t + e h (t + 1) (h + 1) (t + 1)) +
      (e h t h (t + 1) + e (h + 1) t (h + 1) (t + 1)) := by
    intro h t
    rw [hsym (h + 1) (t + 1) h (t + 1), hsym h (t + 1) h t]
    ring
  have h1 : ∑ h ∈ range N, ∑ t ∈ range N, (e h t (h + 1) t + e h (t + 1) (h + 1) (t + 1)) =
      (∑ h ∈ range N, e h 0 (h + 1) 0) + (∑ h ∈ range N, e h N (h + 1) N) := by
    simp_rw [sum_range_add_zmod2 (fun t => e _ t (_ + 1) t) N, sum_add_distrib]
  have h2 : ∑ h ∈ range N, ∑ t ∈ range N, (e h t h (t + 1) + e (h + 1) t (h + 1) (t + 1)) =
      (∑ t ∈ range N, e 0 t 0 (t + 1)) + (∑ t ∈ range N, e N t N (t + 1)) := by
    rw [sum_comm]
    simp_rw [sum_range_add_zmod2 (fun h => e h _ h (_ + 1)) N, sum_add_distrib]
  have hcomb :
      ∑ h ∈ range N, ∑ t ∈ range N,
        (e h t (h + 1) t + e (h + 1) t (h + 1) (t + 1) +
         e (h + 1) (t + 1) h (t + 1) + e h (t + 1) h t) =
      (∑ h ∈ range N, ∑ t ∈ range N, (e h t (h + 1) t + e h (t + 1) (h + 1) (t + 1))) +
      (∑ h ∈ range N, ∑ t ∈ range N, (e h t h (t + 1) + e (h + 1) t (h + 1) (t + 1))) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro h _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro t _
    exact hsplit h t
  rw [hcomb, h1, h2]; ring

/-- 2D triangular grid telescoping in `ZMod 2` on `{(i, j) | i + j ≤ N}`.
    Does NOT require symmetry of `e`! -/
lemma triGrid_sum_zmod2 (e : ℕ → ℕ → ℕ → ℕ → ZMod 2) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range (N - i),
      (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1))) +
    (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
      (e (i + 1) j i (j + 1) + e i (j + 1) (i + 1) (j + 1) + e (i + 1) j (i + 1) (j + 1))) =
    (∑ i ∈ range N, e i 0 (i + 1) 0) +
    (∑ j ∈ range N, e 0 j 0 (j + 1)) +
    (∑ t ∈ range N, e (N - t) t (N - t - 1) (t + 1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hup :
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - i),
          (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1)) =
        (∑ i ∈ range n, ∑ j ∈ range (n - i),
          (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1))) +
        ∑ i ∈ range (n + 1),
          (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
           e i (n - i) i (n - i + 1)) := by
      rw [sum_range_succ (f := fun i => ∑ j ∈ range (n + 1 - i), _)]
      have hlast : n + 1 - n = 1 := by omega
      rw [hlast, sum_range_one]
      have hinner : ∑ i ∈ range n, ∑ j ∈ range (n + 1 - i),
            (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1)) =
          (∑ i ∈ range n, ∑ j ∈ range (n - i),
            (e i j (i + 1) j + e (i + 1) j i (j + 1) + e i j i (j + 1))) +
          ∑ i ∈ range n,
            (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
             e i (n - i) i (n - i + 1)) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        have heq : n + 1 - i = (n - i) + 1 := by omega
        rw [heq, sum_range_succ]
      have htail :
          ∑ i ∈ range (n + 1),
            (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
             e i (n - i) i (n - i + 1)) =
          (∑ i ∈ range n,
            (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
             e i (n - i) i (n - i + 1))) +
          (e n 0 (n + 1) 0 + e (n + 1) 0 n (0 + 1) + e n 0 n (0 + 1)) := by
        rw [sum_range_succ, Nat.sub_self]
      rw [hinner, htail]; ring
    have hdn :
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - 1 - i),
          (e (i + 1) j i (j + 1) + e i (j + 1) (i + 1) (j + 1) + e (i + 1) j (i + 1) (j + 1)) =
        (∑ i ∈ range n, ∑ j ∈ range (n - 1 - i),
          (e (i + 1) j i (j + 1) + e i (j + 1) (i + 1) (j + 1) + e (i + 1) j (i + 1) (j + 1))) +
        ∑ i ∈ range n,
          (e (i + 1) (n - 1 - i) i (n - 1 - i + 1) +
           e i (n - 1 - i + 1) (i + 1) (n - 1 - i + 1) +
           e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)) := by
      rw [sum_range_succ (f := fun i => ∑ j ∈ range (n + 1 - 1 - i), _)]
      have hlast : n + 1 - 1 - n = 0 := by omega
      rw [hlast, range_zero, sum_empty, add_zero]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have heq : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [heq, sum_range_succ]
    rw [hup, hdn]
    have hcomb : ∀ a b c d : ZMod 2, (a + b) + (c + d) = (a + c) + (b + d) := by intros; ring
    rw [hcomb, ih]
    have hdiag_old :
        ∑ t ∈ range n, e (n - t) t (n - t - 1) (t + 1) =
        ∑ i ∈ range n, e (i + 1) (n - 1 - i) i (n - 1 - i + 1) := by
      rw [← sum_range_reflect (fun t => e (n - t) t (n - t - 1) (t + 1)) n]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have h2 : n - (n - 1 - i) - 1 = i := by omega
      have h1 : n - (n - 1 - i) = i + 1 := by omega
      rw [h2, h1]
    have hdiag_new :
        ∑ t ∈ range (n + 1), e (n + 1 - t) t (n + 1 - t - 1) (t + 1) =
        ∑ i ∈ range (n + 1), e (i + 1) (n - i) i (n - i + 1) := by
      rw [← sum_range_reflect (fun t => e (n + 1 - t) t (n + 1 - t - 1) (t + 1)) (n + 1)]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have h1 : n + 1 - 1 - i = n - i := by omega
      have h3 : n + 1 - (n - i) - 1 = i := by omega
      have h2 : n + 1 - (n - i) = i + 1 := by omega
      rw [h1, h3, h2]
    have hup_strip :
        ∑ i ∈ range (n + 1),
          (e i (n - i) (i + 1) (n - i) + e (i + 1) (n - i) i (n - i + 1) +
           e i (n - i) i (n - i + 1)) =
        (∑ i ∈ range n, e i (n - i) (i + 1) (n - i)) + e n 0 (n + 1) 0 +
        (∑ i ∈ range (n + 1), e (i + 1) (n - i) i (n - i + 1)) +
        e 0 n 0 (n + 1) + (∑ i ∈ range n, e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)) := by
      simp_rw [sum_add_distrib]
      have ha : ∑ i ∈ range (n + 1), e i (n - i) (i + 1) (n - i) =
          (∑ i ∈ range n, e i (n - i) (i + 1) (n - i)) + e n 0 (n + 1) 0 := by
        rw [sum_range_succ, Nat.sub_self]
      have hb : ∑ i ∈ range (n + 1), e i (n - i) i (n - i + 1) =
          e 0 n 0 (n + 1) + ∑ i ∈ range n, e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1) := by
        rw [sum_range_succ']
        have h0 : n - 0 = n := Nat.sub_zero n
        rw [h0, add_comm]
        congr 1
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        have hsub : n - (i + 1) = n - 1 - i := by omega
        rw [hsub]
      rw [ha, hb]; ring
    have hdn_strip :
        ∑ i ∈ range n,
          (e (i + 1) (n - 1 - i) i (n - 1 - i + 1) +
           e i (n - 1 - i + 1) (i + 1) (n - 1 - i + 1) +
           e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)) =
        (∑ i ∈ range n, e (i + 1) (n - 1 - i) i (n - 1 - i + 1)) +
        (∑ i ∈ range n, e i (n - i) (i + 1) (n - i)) +
        (∑ i ∈ range n, e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)) := by
      simp_rw [sum_add_distrib]
      congr 1; congr 1
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      have hsub : n - 1 - i + 1 = n - i := by omega
      rw [hsub]
    rw [hup_strip, hdn_strip, hdiag_old, hdiag_new,
        sum_range_succ (f := fun i => e i 0 (i + 1) 0),
        sum_range_succ (f := fun j => e 0 j 0 (j + 1))]
    set S1 := ∑ i ∈ range n, e i 0 (i + 1) 0
    set S2 := ∑ j ∈ range n, e 0 j 0 (j + 1)
    set D_old := ∑ i ∈ range n, e (i + 1) (n - 1 - i) i (n - 1 - i + 1)
    set D_new := ∑ i ∈ range (n + 1), e (i + 1) (n - i) i (n - i + 1)
    set H := ∑ i ∈ range n, e i (n - i) (i + 1) (n - i)
    set V := ∑ i ∈ range n, e (i + 1) (n - 1 - i) (i + 1) (n - 1 - i + 1)
    have hrearr :
        S1 + S2 + D_old + (H + e n 0 (n + 1) 0 + D_new + e 0 n 0 (n + 1) + V + (D_old + H + V)) =
        (S1 + e n 0 (n + 1) 0 + (S2 + e 0 n 0 (n + 1)) + D_new) +
        (D_old + D_old) + (H + H) + (V + V) := by ring
    rw [hrearr, zmod2_add_self, zmod2_add_self, zmod2_add_self]
    ring

/-! ### Single triangular prism cancellation -/

/-- Oriented side rectangle contribution of a prism edge `(X0, Y0)` to `(X1, Y1)`. -/
noncomputable def sideRect (X0 Y0 X1 Y1 : ℝ × (ℝ × ℝ)) : ZMod 2 :=
  hitsRay3 X0 Y0 Y1 + hitsRay3 X0 X1 Y1

lemma sideRect_rev (a b c d : ℝ × (ℝ × ℝ)) : sideRect d b c a = sideRect a b c d := by
  unfold sideRect
  rw [← hitsRay3_swap12 d b a, ← hitsRay3_swap23 b d a, ← hitsRay3_swap12 b a d,
      ← hitsRay3_swap12 d c a, ← hitsRay3_swap23 c d a, ← hitsRay3_swap12 c a d]

/-- The sum of the 4-face sums of the 3 Kuhn tetrahedra of a prism `(A0, B0, C0, A1, B1, C1)`
    equals `bottom + top + 3 side rectangles`. -/
lemma prism_boundary_eq (A0 B0 C0 A1 B1 C1 : ℝ × (ℝ × ℝ))
    (ht1 : hitsRay3 B0 C0 C1 + hitsRay3 A0 C0 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 C0 = 0)
    (ht2 : hitsRay3 B0 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 B1 = 0)
    (ht3 : hitsRay3 A1 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 A1 C1 + hitsRay3 A0 A1 B1 = 0) :
    (hitsRay3 A0 B0 C0 + hitsRay3 A1 B1 C1) +
    (sideRect A0 B0 A1 B1 + sideRect B0 C0 B1 C1 + sideRect A0 C0 A1 C1) = 0 := by
  unfold sideRect
  have hsum :
      (hitsRay3 B0 C0 C1 + hitsRay3 A0 C0 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 C0) +
      (hitsRay3 B0 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 B1) +
      (hitsRay3 A1 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 A1 C1 + hitsRay3 A0 A1 B1) = 0 := by
    rw [ht1, ht2, ht3]; ring
  have hrearr :
      ((hitsRay3 A0 B0 C0 + hitsRay3 A1 B1 C1) +
       ((hitsRay3 A0 B0 B1 + hitsRay3 A0 A1 B1) +
        (hitsRay3 B0 C0 C1 + hitsRay3 B0 B1 C1) +
        (hitsRay3 A0 C0 C1 + hitsRay3 A0 A1 C1))) +
      (hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 C1) +
      (hitsRay3 A0 B1 C1 + hitsRay3 A0 B1 C1) =
      (hitsRay3 B0 C0 C1 + hitsRay3 A0 C0 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 C0) +
      (hitsRay3 B0 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 B0 C1 + hitsRay3 A0 B0 B1) +
      (hitsRay3 A1 B1 C1 + hitsRay3 A0 B1 C1 + hitsRay3 A0 A1 C1 + hitsRay3 A0 A1 B1) := by ring
  rw [hsum, zmod2_add_self, zmod2_add_self, add_zero, add_zero] at hrearr
  exact hrearr

/-! ### `Fin 8` cyclic shift cancellation in `ZMod 2` -/

lemma fin8_sum_shift (f : Fin 8 → ZMod 2) :
    ∑ k : Fin 8, f (k + 1) = ∑ k : Fin 8, f k :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin 8)) f

/-! ### Lateral `D4` action helper -/

def gLat3 (k : Fin 4) (x : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  match k with
  | 0 => g2_3 (g2_3 (g2_3 (g1_3 x)))
  | 1 => g2_3 (g2_3 (g1_3 x))
  | 2 => g2_3 (g1_3 x)
  | 3 => g1_3 x

lemma hitsRay3_gLat3_cancel_1 (a b c : ℝ × (ℝ × ℝ)) :
    hitsRay3 (gLat3 1 a) (gLat3 1 b) (gLat3 1 c) = hitsRay3 a b c := by
  unfold gLat3; rw [hitsRay3_g2_g2, hitsRay3_g1]

lemma hitsRay3_gLat3_cancel_3 (a b c : ℝ × (ℝ × ℝ)) :
    hitsRay3 (gLat3 3 a) (gLat3 3 b) (gLat3 3 c) = hitsRay3 a b c := by
  unfold gLat3; rw [hitsRay3_g1]

lemma hitsRay3_gLat3_add_0 (a b c : ℝ × (ℝ × ℝ)) (hd : det3 a b c ≠ 0) :
    hitsRay3 a b c + hitsRay3 (gLat3 0 a) (gLat3 0 b) (gLat3 0 c) = hitsOrigin2 a.2 b.2 c.2 := by
  unfold gLat3
  have h1 : hitsRay3 (g2_3 (g2_3 (g2_3 (g1_3 a)))) (g2_3 (g2_3 (g2_3 (g1_3 b))))
      (g2_3 (g2_3 (g2_3 (g1_3 c)))) =
      hitsRay3 (g2_3 (g1_3 a)) (g2_3 (g1_3 b)) (g2_3 (g1_3 c)) := hitsRay3_g2_g2 _ _ _
  rw [h1]
  have h2 : hitsRay3 a b c = hitsRay3 (g1_3 a) (g1_3 b) (g1_3 c) := (hitsRay3_g1 a b c).symm
  rw [h2, hitsRay3_g2_add (g1_3 a) (g1_3 b) (g1_3 c) (by rw [det3_g1]; exact neg_ne_zero.mpr hd)]
  apply ind2_congr
  unfold hitsOrigin2P g1_3
  simp only [det2_g1]
  constructor <;> rintro (⟨x, y, z⟩ | ⟨x, y, z⟩)
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩

lemma hitsRay3_gLat3_add_2 (a b c : ℝ × (ℝ × ℝ)) (hd : det3 a b c ≠ 0) :
    hitsRay3 a b c + hitsRay3 (gLat3 2 a) (gLat3 2 b) (gLat3 2 c) = hitsOrigin2 a.2 b.2 c.2 := by
  unfold gLat3
  have h2 : hitsRay3 a b c = hitsRay3 (g1_3 a) (g1_3 b) (g1_3 c) := (hitsRay3_g1 a b c).symm
  rw [h2, hitsRay3_g2_add (g1_3 a) (g1_3 b) (g1_3 c) (by rw [det3_g1]; exact neg_ne_zero.mpr hd)]
  apply ind2_congr
  unfold hitsOrigin2P g1_3
  simp only [det2_g1]
  constructor <;> rintro (⟨x, y, z⟩ | ⟨x, y, z⟩)
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith, by linarith⟩

/-- Inverses of `g2_3` and `gLat3`. -/
lemma g2_3_inv (x : ℝ × (ℝ × ℝ)) : g2_3 (g2_3 (g2_3 (g2_3 x))) = x := by
  rcases x with ⟨x0, x1, x2⟩; unfold g2_3 g2_2; simp

lemma g2_2_inv (x : ℝ × ℝ) : g2_2 (g2_2 (g2_2 (g2_2 x))) = x := by
  rcases x with ⟨x1, x2⟩; unfold g2_2; simp

lemma g1_2_inv (x : ℝ × ℝ) : g1_2 (g1_2 x) = x := by
  rcases x with ⟨x1, x2⟩; unfold g1_2; simp

lemma gLat3_snd_0 (x : ℝ × (ℝ × ℝ)) : (gLat3 0 x).2 = g2_2 (g2_2 (g2_2 (g1_2 x.2))) := rfl
lemma gLat3_snd_1 (x : ℝ × (ℝ × ℝ)) : (gLat3 1 x).2 = g2_2 (g2_2 (g1_2 x.2)) := rfl
lemma gLat3_snd_2 (x : ℝ × (ℝ × ℝ)) : (gLat3 2 x).2 = g2_2 (g1_2 x.2) := rfl
lemma gLat3_snd_3 (x : ℝ × (ℝ × ℝ)) : (gLat3 3 x).2 = g1_2 x.2 := rfl

lemma gLat2_inv_0 (x : ℝ × ℝ) : g2_2 (g2_2 (g2_2 (g1_2 (g2_2 (g2_2 (g2_2 (g1_2 x))))))) = x := by
  rcases x with ⟨x1, x2⟩; unfold g2_2 g1_2; simp

lemma gLat2_inv_1 (x : ℝ × ℝ) : g2_2 (g2_2 (g1_2 (g2_2 (g2_2 (g1_2 x))))) = x := by
  rcases x with ⟨x1, x2⟩; unfold g2_2 g1_2; simp

lemma gLat2_inv_2 (x : ℝ × ℝ) : g2_2 (g1_2 (g2_2 (g1_2 x))) = x := by
  rcases x with ⟨x1, x2⟩; unfold g2_2 g1_2; simp

/-! ### Main Combinatorial Contradiction on the `N`-Subdivision of `P₀` -/

/-- Any generic `D4`-equivariant grid assignment `Y` on the `N`-subdivision of `P₀`
    whose tetrahedra all satisfy the 3D mod-2 parity condition leads to `False`. -/
theorem grid_contradiction (N : ℕ) (Y : Fin 8 → ℕ → ℕ → ℕ → ℝ × (ℝ × ℝ))
    (hray : ∀ k : Fin 8, ∀ h r, h ≤ N → r ≤ N → Y k h 0 r = Y (k + 1) h r 0)
    (hcap : ∀ k : Fin 8, ∀ i j, i + j ≤ N → Y k 0 i j = g2_3 (Y (k + 1) N i j))
    (hlat : ∀ k : Fin 4, ∀ h t, h ≤ N → t ≤ N →
      Y ⟨k.val + 4, by omega⟩ (N - t) h (N - h) =
      gLat3 k (Y ⟨k.val, by omega⟩ h (N - t) t))
    (hprism_up : ∀ k : Fin 8, ∀ h < N, ∀ i < N, ∀ j < N - i,
      let A0 := Y k h i j; let B0 := Y k h (i + 1) j; let C0 := Y k h i (j + 1)
      let A1 := Y k (h + 1) i j; let B1 := Y k (h + 1) (i + 1) j; let C1 := Y k (h + 1) i (j + 1)
      (hitsRay3 A0 B0 C0 + hitsRay3 A1 B1 C1) +
      (sideRect A0 B0 A1 B1 + sideRect B0 C0 B1 C1 + sideRect A0 C0 A1 C1) = 0)
    (hprism_dn : ∀ k : Fin 8, ∀ h < N, ∀ i < N, ∀ j < N - 1 - i,
      let A0 := Y k h (i + 1) j; let B0 := Y k h i (j + 1); let C0 := Y k h (i + 1) (j + 1)
      let A1 := Y k (h + 1) (i + 1) j; let B1 := Y k (h + 1) i (j + 1); let C1 := Y k (h + 1) (i + 1) (j + 1)
      (hitsRay3 A0 B0 C0 + hitsRay3 A1 B1 C1) +
      (sideRect A0 B0 A1 B1 + sideRect B0 C0 B1 C1 + sideRect A0 C0 A1 C1) = 0)
    (hd3_top_up : ∀ k : Fin 8, ∀ i < N, ∀ j < N - i,
      det3 (Y k N i j) (Y k N (i + 1) j) (Y k N i (j + 1)) ≠ 0)
    (hd3_top_dn : ∀ k : Fin 8, ∀ i < N, ∀ j < N - 1 - i,
      det3 (Y k N (i + 1) j) (Y k N i (j + 1)) (Y k N (i + 1) (j + 1)) ≠ 0)
    (hd3_lat : ∀ k : Fin 8, k = 0 ∨ k = 2 → ∀ h < N, ∀ t < N,
      det3 (Y k h (N - t) t) (Y k h (N - t - 1) (t + 1)) (Y k (h + 1) (N - t - 1) (t + 1)) ≠ 0 ∧
      det3 (Y k h (N - t) t) (Y k (h + 1) (N - t) t) (Y k (h + 1) (N - t - 1) (t + 1)) ≠ 0)
    (hv_nz : ∀ k : Fin 8, ∀ h ≤ N, ∀ i j, i + j ≤ N →
      (Y k h i j).2.1 ≠ 0 ∧ (Y k h i j).2.2 ≠ 0)
    (he_top_up : ∀ k : Fin 8, ∀ i < N, ∀ j < N - i,
      det2 (Y k N i j).2 (Y k N (i + 1) j).2 ≠ 0 ∧
      det2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 ≠ 0 ∧
      det2 (Y k N i (j + 1)).2 (Y k N i j).2 ≠ 0)
    (he_top_dn : ∀ k : Fin 8, ∀ i < N, ∀ j < N - 1 - i,
      det2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 ≠ 0 ∧
      det2 (Y k N i (j + 1)).2 (Y k N (i + 1) (j + 1)).2 ≠ 0 ∧
      det2 (Y k N (i + 1) (j + 1)).2 (Y k N (i + 1) j).2 ≠ 0)
    (he_lat : ∀ k : Fin 8, k = 0 ∨ k = 2 → ∀ h < N, ∀ t < N,
      let v00 := (Y k h (N - t) t).2
      let v01 := (Y k h (N - t - 1) (t + 1)).2
      let v10 := (Y k (h + 1) (N - t) t).2
      let v11 := (Y k (h + 1) (N - t - 1) (t + 1)).2
      det2 v00 v01 ≠ 0 ∧ det2 v01 v11 ≠ 0 ∧ det2 v11 v00 ≠ 0 ∧
      det2 v00 v10 ≠ 0 ∧ det2 v10 v11 ≠ 0) :
    False := by
  -- Step 1: 3D prism telescoping → `botCap + topCap + ∑ lat = 0`
  let capSum (h : ℕ) (k : Fin 8) : ZMod 2 :=
    (∑ i ∈ range N, ∑ j ∈ range (N - i),
      hitsRay3 (Y k h i j) (Y k h (i + 1) j) (Y k h i (j + 1))) +
    (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
      hitsRay3 (Y k h (i + 1) j) (Y k h i (j + 1)) (Y k h (i + 1) (j + 1)))
  let latSum (k : Fin 8) : ZMod 2 :=
    ∑ h ∈ range N, ∑ t ∈ range N,
      sideRect (Y k h (N - t) t) (Y k h (N - t - 1) (t + 1))
               (Y k (h + 1) (N - t) t) (Y k (h + 1) (N - t - 1) (t + 1))
  let raySum (k : Fin 8) : ZMod 2 :=
    ∑ h ∈ range N, ∑ i ∈ range N,
      sideRect (Y k h i 0) (Y k h (i + 1) 0) (Y k (h + 1) i 0) (Y k (h + 1) (i + 1) 0)
  have hsector : ∀ k : Fin 8, capSum 0 k + capSum N k + (raySum k + raySum (k + 1) + latSum k) = 0 := by
    intro k
    have hsum_h : ∀ h ∈ range N,
        (capSum h k + capSum (h + 1) k) +
        ((∑ i ∈ range N, sideRect (Y k h i 0) (Y k h (i + 1) 0) (Y k (h + 1) i 0) (Y k (h + 1) (i + 1) 0)) +
         (∑ j ∈ range N, sideRect (Y k h 0 j) (Y k h 0 (j + 1)) (Y k (h + 1) 0 j) (Y k (h + 1) 0 (j + 1))) +
         (∑ t ∈ range N, sideRect (Y k h (N - t) t) (Y k h (N - t - 1) (t + 1))
                                  (Y k (h + 1) (N - t) t) (Y k (h + 1) (N - t - 1) (t + 1)))) = 0 := by
      intro h hh; rw [mem_range] at hh
      have hup0 :
          ((∑ i ∈ range N, ∑ j ∈ range (N - i), hitsRay3 (Y k h i j) (Y k h (i + 1) j) (Y k h i (j + 1))) +
           (∑ i ∈ range N, ∑ j ∈ range (N - i), hitsRay3 (Y k (h + 1) i j) (Y k (h + 1) (i + 1) j) (Y k (h + 1) i (j + 1)))) +
          (∑ i ∈ range N, ∑ j ∈ range (N - i),
            (sideRect (Y k h i j) (Y k h (i + 1) j) (Y k (h + 1) i j) (Y k (h + 1) (i + 1) j) +
             sideRect (Y k h (i + 1) j) (Y k h i (j + 1)) (Y k (h + 1) (i + 1) j) (Y k (h + 1) i (j + 1)) +
             sideRect (Y k h i j) (Y k h i (j + 1)) (Y k (h + 1) i j) (Y k (h + 1) i (j + 1)))) = 0 := by
        simp only [← sum_add_distrib]
        apply sum_eq_zero; intro i hi; rw [mem_range] at hi
        apply sum_eq_zero; intro j hj; rw [mem_range] at hj
        exact hprism_up k h hh i hi j hj
      have hdn0 :
          ((∑ i ∈ range N, ∑ j ∈ range (N - 1 - i), hitsRay3 (Y k h (i + 1) j) (Y k h i (j + 1)) (Y k h (i + 1) (j + 1))) +
           (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i), hitsRay3 (Y k (h + 1) (i + 1) j) (Y k (h + 1) i (j + 1)) (Y k (h + 1) (i + 1) (j + 1)))) +
          (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
            (sideRect (Y k h (i + 1) j) (Y k h i (j + 1)) (Y k (h + 1) (i + 1) j) (Y k (h + 1) i (j + 1)) +
             sideRect (Y k h i (j + 1)) (Y k h (i + 1) (j + 1)) (Y k (h + 1) i (j + 1)) (Y k (h + 1) (i + 1) (j + 1)) +
             sideRect (Y k h (i + 1) j) (Y k h (i + 1) (j + 1)) (Y k (h + 1) (i + 1) j) (Y k (h + 1) (i + 1) (j + 1)))) = 0 := by
        simp only [← sum_add_distrib]
        apply sum_eq_zero; intro i hi; rw [mem_range] at hi
        apply sum_eq_zero; intro j hj; rw [mem_range] at hj
        exact hprism_dn k h hh i hi j hj
      have htri := triGrid_sum_zmod2
        (fun i1 j1 i2 j2 => sideRect (Y k h i1 j1) (Y k h i2 j2) (Y k (h + 1) i1 j1) (Y k (h + 1) i2 j2)) N
      rw [← htri]
      dsimp only [capSum]
      linear_combination hup0 + hdn0
    have hsum_all :
        (∑ h ∈ range N, (capSum h k + capSum (h + 1) k)) +
        (raySum k +
         (∑ h ∈ range N, ∑ j ∈ range N, sideRect (Y k h 0 j) (Y k h 0 (j + 1)) (Y k (h + 1) 0 j) (Y k (h + 1) 0 (j + 1))) +
         latSum k) = 0 := by
      dsimp only [raySum, latSum]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_eq_zero hsum_h
    rw [sum_range_add_zmod2 (fun h => capSum h k) N] at hsum_all
    have hray_eq :
        ∑ h ∈ range N, ∑ j ∈ range N,
          sideRect (Y k h 0 j) (Y k h 0 (j + 1)) (Y k (h + 1) 0 j) (Y k (h + 1) 0 (j + 1)) =
        raySum (k + 1) := by
      apply sum_congr rfl; intro h hh; rw [mem_range] at hh
      apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [hray k h j (by omega) (by omega), hray k h (j + 1) (by omega) (by omega),
          hray k (h + 1) j (by omega) (by omega), hray k (h + 1) (j + 1) (by omega) (by omega)]
    rw [hray_eq] at hsum_all
    exact hsum_all
  have hbdry_zero : (∑ k : Fin 8, capSum 0 k) + (∑ k : Fin 8, capSum N k) + (∑ k : Fin 8, latSum k) = 0 := by
    have h := sum_eq_zero (s := (univ : Finset (Fin 8))) (fun k _ => hsector k)
    simp_rw [sum_add_distrib] at h
    have hr : (∑ k : Fin 8, raySum k) + (∑ k : Fin 8, raySum (k + 1)) = 0 := by
      rw [fin8_sum_shift, zmod2_add_self]
    linear_combination h - hr
  -- Step 2: Pair up Top + Bottom caps and the 4 pairs of lateral faces
  let topOrigin2 (k : Fin 8) : ZMod 2 :=
    (∑ i ∈ range N, ∑ j ∈ range (N - i),
      hitsOrigin2 (Y k N i j).2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2) +
    (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
      hitsOrigin2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 (Y k N (i + 1) (j + 1)).2)
  have hcap_pair : (∑ k : Fin 8, capSum 0 k) + (∑ k : Fin 8, capSum N k) = ∑ k : Fin 8, topOrigin2 k := by
    rw [← fin8_sum_shift (fun k => capSum N k), ← sum_add_distrib, ← fin8_sum_shift topOrigin2]
    apply sum_congr rfl; intro k _
    dsimp only [capSum, topOrigin2]
    have hup :
        (∑ i ∈ range N, ∑ j ∈ range (N - i), hitsRay3 (Y k 0 i j) (Y k 0 (i + 1) j) (Y k 0 i (j + 1))) +
        (∑ i ∈ range N, ∑ j ∈ range (N - i), hitsRay3 (Y (k + 1) N i j) (Y (k + 1) N (i + 1) j) (Y (k + 1) N i (j + 1))) =
        ∑ i ∈ range N, ∑ j ∈ range (N - i),
          hitsOrigin2 (Y (k + 1) N i j).2 (Y (k + 1) N (i + 1) j).2 (Y (k + 1) N i (j + 1)).2 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i hi; rw [mem_range] at hi
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [hcap k i j (by omega), hcap k (i + 1) j (by omega), hcap k i (j + 1) (by omega),
          add_comm, hitsRay3_g2_add _ _ _ (hd3_top_up (k + 1) i hi j hj)]
    have hdn :
        (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i), hitsRay3 (Y k 0 (i + 1) j) (Y k 0 i (j + 1)) (Y k 0 (i + 1) (j + 1))) +
        (∑ i ∈ range N, ∑ j ∈ range (N - 1 - i), hitsRay3 (Y (k + 1) N (i + 1) j) (Y (k + 1) N i (j + 1)) (Y (k + 1) N (i + 1) (j + 1))) =
        ∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
          hitsOrigin2 (Y (k + 1) N (i + 1) j).2 (Y (k + 1) N i (j + 1)).2 (Y (k + 1) N (i + 1) (j + 1)).2 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i hi; rw [mem_range] at hi
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [hcap k (i + 1) j (by omega), hcap k i (j + 1) (by omega), hcap k (i + 1) (j + 1) (by omega),
          add_comm, hitsRay3_g2_add _ _ _ (hd3_top_dn (k + 1) i hi j hj)]
    linear_combination hup + hdn
  have hlat_reindex : ∀ k : Fin 4,
      latSum ⟨k.val + 4, by omega⟩ =
      ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 k (Y ⟨k.val, by omega⟩ h (N - t) t))
                 (gLat3 k (Y ⟨k.val, by omega⟩ h (N - t - 1) (t + 1)))
                 (gLat3 k (Y ⟨k.val, by omega⟩ (h + 1) (N - t) t))
                 (gLat3 k (Y ⟨k.val, by omega⟩ (h + 1) (N - t - 1) (t + 1))) := by
    intro k
    dsimp only [latSum]
    rw [← sum_range_reflect (fun h' => ∑ t' ∈ range N,
          sideRect (Y ⟨k.val + 4, by omega⟩ h' (N - t') t')
                   (Y ⟨k.val + 4, by omega⟩ h' (N - t' - 1) (t' + 1))
                   (Y ⟨k.val + 4, by omega⟩ (h' + 1) (N - t') t')
                   (Y ⟨k.val + 4, by omega⟩ (h' + 1) (N - t' - 1) (t' + 1))) N]
    have href : ∀ t ∈ range N,
        ∑ t' ∈ range N,
          sideRect (Y ⟨k.val + 4, by omega⟩ (N - 1 - t) (N - t') t')
                   (Y ⟨k.val + 4, by omega⟩ (N - 1 - t) (N - t' - 1) (t' + 1))
                   (Y ⟨k.val + 4, by omega⟩ (N - 1 - t + 1) (N - t') t')
                   (Y ⟨k.val + 4, by omega⟩ (N - 1 - t + 1) (N - t' - 1) (t' + 1)) =
        ∑ h ∈ range N,
          sideRect (gLat3 k (Y ⟨k.val, by omega⟩ h (N - t) t))
                   (gLat3 k (Y ⟨k.val, by omega⟩ h (N - t - 1) (t + 1)))
                   (gLat3 k (Y ⟨k.val, by omega⟩ (h + 1) (N - t) t))
                   (gLat3 k (Y ⟨k.val, by omega⟩ (h + 1) (N - t - 1) (t + 1))) := by
      intro t ht; rw [mem_range] at ht
      rw [← sum_range_reflect (fun t' =>
            sideRect (Y ⟨k.val + 4, by omega⟩ (N - 1 - t) (N - t') t')
                     (Y ⟨k.val + 4, by omega⟩ (N - 1 - t) (N - t' - 1) (t' + 1))
                     (Y ⟨k.val + 4, by omega⟩ (N - 1 - t + 1) (N - t') t')
                     (Y ⟨k.val + 4, by omega⟩ (N - 1 - t + 1) (N - t' - 1) (t' + 1))) N]
      apply sum_congr rfl; intro h hh; rw [mem_range] at hh
      have e2 : N - 1 - t + 1 = N - t := by omega
      have e1 : N - 1 - t = N - (t + 1) := by omega
      have e5 : N - (N - 1 - h) - 1 = h := by omega
      have e3 : N - (N - 1 - h) = h + 1 := by omega
      have e6 : N - 1 - h + 1 = N - h := by omega
      have e4 : N - 1 - h = N - (h + 1) := by omega
      rw [e2, e1, e5, e3, e6, e4]
      rw [hlat k (h + 1) (t + 1) (by omega) (by omega),
          hlat k h (t + 1) (by omega) (by omega),
          hlat k (h + 1) t (by omega) (by omega),
          hlat k h t (by omega) (by omega)]
      have e7 : N - (t + 1) = N - t - 1 := by omega
      rw [e7]
      exact sideRect_rev _ _ _ _
    rw [sum_congr rfl href, sum_comm]
  let latOrigin2 (k : Fin 8) : ZMod 2 :=
    ∑ h ∈ range N, ∑ t ∈ range N,
      (hitsOrigin2 (Y k h (N - t) t).2 (Y k h (N - t - 1) (t + 1)).2 (Y k (h + 1) (N - t - 1) (t + 1)).2 +
       hitsOrigin2 (Y k h (N - t) t).2 (Y k (h + 1) (N - t) t).2 (Y k (h + 1) (N - t - 1) (t + 1)).2)
  have hlat_15 : latSum 1 + latSum 5 = 0 := by
    have h5 : latSum 5 = ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 1 (Y 1 h (N - t) t)) (gLat3 1 (Y 1 h (N - t - 1) (t + 1)))
                 (gLat3 1 (Y 1 (h + 1) (N - t) t)) (gLat3 1 (Y 1 (h + 1) (N - t - 1) (t + 1))) :=
      hlat_reindex 1
    rw [h5]
    have heq : ∑ h ∈ range N, ∑ t ∈ range N,
          sideRect (gLat3 1 (Y 1 h (N - t) t)) (gLat3 1 (Y 1 h (N - t - 1) (t + 1)))
                   (gLat3 1 (Y 1 (h + 1) (N - t) t)) (gLat3 1 (Y 1 (h + 1) (N - t - 1) (t + 1))) =
        latSum 1 := by
      dsimp only [latSum, sideRect]
      apply sum_congr rfl; intro h _; apply sum_congr rfl; intro t _
      rw [hitsRay3_gLat3_cancel_1, hitsRay3_gLat3_cancel_1]
    rw [heq, zmod2_add_self]
  have hlat_37 : latSum 3 + latSum 7 = 0 := by
    have h7 : latSum 7 = ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 3 (Y 3 h (N - t) t)) (gLat3 3 (Y 3 h (N - t - 1) (t + 1)))
                 (gLat3 3 (Y 3 (h + 1) (N - t) t)) (gLat3 3 (Y 3 (h + 1) (N - t - 1) (t + 1))) :=
      hlat_reindex 3
    rw [h7]
    have heq : ∑ h ∈ range N, ∑ t ∈ range N,
          sideRect (gLat3 3 (Y 3 h (N - t) t)) (gLat3 3 (Y 3 h (N - t - 1) (t + 1)))
                   (gLat3 3 (Y 3 (h + 1) (N - t) t)) (gLat3 3 (Y 3 (h + 1) (N - t - 1) (t + 1))) =
        latSum 3 := by
      dsimp only [latSum, sideRect]
      apply sum_congr rfl; intro h _; apply sum_congr rfl; intro t _
      rw [hitsRay3_gLat3_cancel_3, hitsRay3_gLat3_cancel_3]
    rw [heq, zmod2_add_self]
  have hlat_04 : latSum 0 + latSum 4 = latOrigin2 0 := by
    have h4 : latSum 4 = ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 0 (Y 0 h (N - t) t)) (gLat3 0 (Y 0 h (N - t - 1) (t + 1)))
                 (gLat3 0 (Y 0 (h + 1) (N - t) t)) (gLat3 0 (Y 0 (h + 1) (N - t - 1) (t + 1))) :=
      hlat_reindex 0
    rw [h4]
    dsimp only [latSum, latOrigin2, sideRect]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro h hh; rw [mem_range] at hh
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro t ht; rw [mem_range] at ht
    obtain ⟨hd1, hd2⟩ := hd3_lat 0 (Or.inl rfl) h hh t ht
    have a1 := hitsRay3_gLat3_add_0 _ _ _ hd1
    have a2 := hitsRay3_gLat3_add_0 _ _ _ hd2
    linear_combination a1 + a2
  have hlat_26 : latSum 2 + latSum 6 = latOrigin2 2 := by
    have h6 : latSum 6 = ∑ h ∈ range N, ∑ t ∈ range N,
        sideRect (gLat3 2 (Y 2 h (N - t) t)) (gLat3 2 (Y 2 h (N - t - 1) (t + 1)))
                 (gLat3 2 (Y 2 (h + 1) (N - t) t)) (gLat3 2 (Y 2 (h + 1) (N - t - 1) (t + 1))) :=
      hlat_reindex 2
    rw [h6]
    dsimp only [latSum, latOrigin2, sideRect]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro h hh; rw [mem_range] at hh
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro t ht; rw [mem_range] at ht
    obtain ⟨hd1, hd2⟩ := hd3_lat 2 (Or.inr rfl) h hh t ht
    have a1 := hitsRay3_gLat3_add_2 _ _ _ hd1
    have a2 := hitsRay3_gLat3_add_2 _ _ _ hd2
    linear_combination a1 + a2
  have h2d_zero : (∑ k : Fin 8, topOrigin2 k) + latOrigin2 0 + latOrigin2 2 = 0 := by
    rw [hcap_pair, Fin.sum_univ_eight (f := latSum)] at hbdry_zero
    linear_combination hbdry_zero - hlat_04 - hlat_15 - hlat_26 - hlat_37
  -- Step 3: Reduce `topOrigin2` and `latOrigin2` to 1D boundary edges via Lemma 2D
  let botEdge (k : Fin 8) : ZMod 2 :=
    ∑ t ∈ range N, crossesPosX (Y k 0 (N - t) t).2 (Y k 0 (N - t - 1) (t + 1)).2
  let topEdge (k : Fin 8) : ZMod 2 :=
    ∑ t ∈ range N, crossesPosX (Y k N (N - t) t).2 (Y k N (N - t - 1) (t + 1)).2
  let vertEdge (k : Fin 8) : ZMod 2 :=
    ∑ h ∈ range N, crossesPosX (Y k h N 0).2 (Y k (h + 1) N 0).2
  have htop_1d : ∑ k : Fin 8, topOrigin2 k = ∑ k : Fin 8, topEdge k := by
    let rayTop (k : Fin 8) : ZMod 2 :=
      ∑ i ∈ range N, crossesPosX (Y k N i 0).2 (Y k N (i + 1) 0).2
    have hk : ∀ k : Fin 8, topOrigin2 k = rayTop k + rayTop (k + 1) + topEdge k := by
      intro k
      have htri := triGrid_sum_zmod2
        (fun i1 j1 i2 j2 => crossesPosX (Y k N i1 j1).2 (Y k N i2 j2).2) N
      have hup_eq :
          ∑ i ∈ range N, ∑ j ∈ range (N - i),
            hitsOrigin2 (Y k N i j).2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 =
          ∑ i ∈ range N, ∑ j ∈ range (N - i),
            (crossesPosX (Y k N i j).2 (Y k N (i + 1) j).2 +
             crossesPosX (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 +
             crossesPosX (Y k N i j).2 (Y k N i (j + 1)).2) := by
        apply sum_congr rfl; intro i hi; rw [mem_range] at hi
        apply sum_congr rfl; intro j hj; rw [mem_range] at hj
        obtain ⟨e1, e2, e3⟩ := he_top_up k i hi j hj
        rw [tri_hitsOrigin2_eq _ _ _ (hv_nz k N (le_refl N) i j (by omega)).2
              (hv_nz k N (le_refl N) (i + 1) j (by omega)).2
              (hv_nz k N (le_refl N) i (j + 1) (by omega)).2 e1 e2 e3,
            crossesPosX_symm (Y k N i (j + 1)).2 (Y k N i j).2]
      have hdn_eq :
          ∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
            hitsOrigin2 (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 (Y k N (i + 1) (j + 1)).2 =
          ∑ i ∈ range N, ∑ j ∈ range (N - 1 - i),
            (crossesPosX (Y k N (i + 1) j).2 (Y k N i (j + 1)).2 +
             crossesPosX (Y k N i (j + 1)).2 (Y k N (i + 1) (j + 1)).2 +
             crossesPosX (Y k N (i + 1) j).2 (Y k N (i + 1) (j + 1)).2) := by
        apply sum_congr rfl; intro i hi; rw [mem_range] at hi
        apply sum_congr rfl; intro j hj; rw [mem_range] at hj
        obtain ⟨e1, e2, e3⟩ := he_top_dn k i hi j hj
        rw [tri_hitsOrigin2_eq _ _ _ (hv_nz k N (le_refl N) (i + 1) j (by omega)).2
              (hv_nz k N (le_refl N) i (j + 1) (by omega)).2
              (hv_nz k N (le_refl N) (i + 1) (j + 1) (by omega)).2 e1 e2 e3,
            crossesPosX_symm (Y k N (i + 1) (j + 1)).2 (Y k N (i + 1) j).2]
      dsimp only [topOrigin2]
      rw [hup_eq, hdn_eq, htri]
      have hray_t : ∑ j ∈ range N, crossesPosX (Y k N 0 j).2 (Y k N 0 (j + 1)).2 = rayTop (k + 1) := by
        apply sum_congr rfl; intro j hj; rw [mem_range] at hj
        rw [hray k N j (le_refl N) (by omega), hray k N (j + 1) (le_refl N) (by omega)]
      rw [hray_t]
    simp_rw [hk, sum_add_distrib]
    have hc : (∑ k : Fin 8, rayTop k) + (∑ k : Fin 8, rayTop (k + 1)) = 0 := by
      rw [fin8_sum_shift, zmod2_add_self]
    rw [hc, zero_add]
  have hlat_1d : ∀ k : Fin 8, k = 0 ∨ k = 2 →
      latOrigin2 k = vertEdge k + vertEdge (k + 1) + botEdge k + topEdge k := by
    intro k hk
    have hrect := rectGrid_sum_zmod2
      (fun h1 t1 h2 t2 => crossesPosX (Y k h1 (N - t1) t1).2 (Y k h2 (N - t2) t2).2)
      (fun h1 t1 h2 t2 => crossesPosX_symm _ _) N
    have hcell : latOrigin2 k =
        ∑ h ∈ range N, ∑ t ∈ range N,
          (crossesPosX (Y k h (N - t) t).2 (Y k (h + 1) (N - t) t).2 +
           crossesPosX (Y k (h + 1) (N - t) t).2 (Y k (h + 1) (N - (t + 1)) (t + 1)).2 +
           crossesPosX (Y k (h + 1) (N - (t + 1)) (t + 1)).2 (Y k h (N - (t + 1)) (t + 1)).2 +
           crossesPosX (Y k h (N - (t + 1)) (t + 1)).2 (Y k h (N - t) t).2) := by
      dsimp only [latOrigin2]
      apply sum_congr rfl; intro h hh; rw [mem_range] at hh
      apply sum_congr rfl; intro t ht; rw [mem_range] at ht
      obtain ⟨e1, e2, e3, e4, e5⟩ := he_lat k hk h hh t ht
      have t1 := tri_hitsOrigin2_eq _ _ _
        (hv_nz k h (by omega) (N - t) t (by omega)).2
        (hv_nz k h (by omega) (N - t - 1) (t + 1) (by omega)).2
        (hv_nz k (h + 1) (by omega) (N - t - 1) (t + 1) (by omega)).2 e1 e2 e3
      have t2 := tri_hitsOrigin2_eq _ _ _
        (hv_nz k h (by omega) (N - t) t (by omega)).2
        (hv_nz k (h + 1) (by omega) (N - t) t (by omega)).2
        (hv_nz k (h + 1) (by omega) (N - t - 1) (t + 1) (by omega)).2 e4 e5 e3
      rw [t1, t2]
      have esub : N - (t + 1) = N - t - 1 := by omega
      rw [esub]
      rw [crossesPosX_symm (Y k h (N - t - 1) (t + 1)).2 (Y k h (N - t) t).2,
          crossesPosX_symm (Y k (h + 1) (N - t - 1) (t + 1)).2 (Y k h (N - t - 1) (t + 1)).2]
      set diag := crossesPosX (Y k (h + 1) (N - t - 1) (t + 1)).2 (Y k h (N - t) t).2
      have hd_cancel : diag + diag = 0 := zmod2_add_self diag
      linear_combination hd_cancel
    rw [hcell, hrect]
    have e0 : ∑ h ∈ range N, crossesPosX (Y k h (N - 0) 0).2 (Y k (h + 1) (N - 0) 0).2 = vertEdge k := by
      simp [vertEdge]
    have eN : ∑ h ∈ range N, crossesPosX (Y k h (N - N) N).2 (Y k (h + 1) (N - N) N).2 = vertEdge (k + 1) := by
      simp only [Nat.sub_self]
      apply sum_congr rfl; intro h hh; rw [mem_range] at hh
      rw [hray k h N (by omega) (le_refl N), hray k (h + 1) N (by omega) (le_refl N)]
    have eb : ∑ t ∈ range N, crossesPosX (Y k 0 (N - t) t).2 (Y k 0 (N - (t + 1)) (t + 1)).2 = botEdge k := by
      apply sum_congr rfl; intro t ht; rw [mem_range] at ht
      rw [show N - (t + 1) = N - t - 1 by omega]
    have et : ∑ t ∈ range N, crossesPosX (Y k N (N - t) t).2 (Y k N (N - (t + 1)) (t + 1)).2 = topEdge k := by
      apply sum_congr rfl; intro t ht; rw [mem_range] at ht
      rw [show N - (t + 1) = N - t - 1 by omega]
    rw [e0, eN, eb, et]
  have hlat_1d_0 : latOrigin2 0 = vertEdge 0 + vertEdge 1 + botEdge 0 + topEdge 0 :=
    hlat_1d 0 (Or.inl rfl)
  have hlat_1d_2 : latOrigin2 2 = vertEdge 2 + vertEdge 3 + botEdge 2 + topEdge 2 :=
    hlat_1d 2 (Or.inr rfl)
  rw [htop_1d, hlat_1d_0, hlat_1d_2, Fin.sum_univ_eight] at h2d_zero
  -- Cancel `topEdge 0` and `topEdge 2` to obtain the 12-edge sum `Γ = 0`!
  have hgamma_zero :
      (botEdge 0 + topEdge 1) + (botEdge 2 + topEdge 3) +
      (topEdge 4 + vertEdge 0) + (topEdge 5 + vertEdge 1) +
      (topEdge 6 + vertEdge 2) + (topEdge 7 + vertEdge 3) = 0 := by
    have c0 : topEdge 0 + topEdge 0 = 0 := zmod2_add_self _
    have c2 : topEdge 2 + topEdge 2 = 0 := zmod2_add_self _
    linear_combination h2d_zero - c0 - c2
  -- Step 4: Evaluate each of the 6 edge pairs via Lemma 1D + 1D telescoping!
  have hcap_inv : ∀ k : Fin 8, ∀ i j, i + j ≤ N →
      (Y (k + 1) N i j).2 = g2_2 (g2_2 (g2_2 (Y k 0 i j).2)) := by
    intro k i j hij
    rw [hcap k i j hij]; exact (g2_2_inv _).symm
  have hpair_cap : ∀ k : Fin 8, k = 0 ∨ k = 2 →
      botEdge k + topEdge (k + 1) = inQ1 (Y k 0 N 0).2 + inQ1 (Y k 0 0 N).2 := by
    intro k hk
    dsimp only [botEdge, topEdge]
    rw [← sum_add_distrib]
    have hstep : ∀ t ∈ range N,
        crossesPosX (Y k 0 (N - t) t).2 (Y k 0 (N - t - 1) (t + 1)).2 +
        crossesPosX (Y (k + 1) N (N - t) t).2 (Y (k + 1) N (N - t - 1) (t + 1)).2 =
        inQ1 (Y k 0 (N - t) t).2 + inQ1 (Y k 0 (N - (t + 1)) (t + 1)).2 := by
      intro t ht; rw [mem_range] at ht
      rw [hcap_inv k (N - t) t (by omega), hcap_inv k (N - t - 1) (t + 1) (by omega)]
      have hnz1 := hv_nz k 0 (Nat.zero_le N) (N - t) t (by omega)
      have hnz2 := hv_nz k 0 (Nat.zero_le N) (N - t - 1) (t + 1) (by omega)
      have hdet := (he_lat k hk 0 (by omega) t ht).1
      rw [edge_cross_g2_3 _ _ hnz1.1 hnz1.2 hnz2.1 hnz2.2 hdet]
      rw [show N - (t + 1) = N - t - 1 by omega]
    rw [sum_congr rfl hstep, sum_range_add_zmod2 (fun t => inQ1 (Y k 0 (N - t) t).2) N]
    simp
  have hpair1 : botEdge 0 + topEdge 1 = inQ1 (Y 0 0 N 0).2 + inQ1 (Y 0 0 0 N).2 :=
    hpair_cap 0 (Or.inl rfl)
  have hpair2 : botEdge 2 + topEdge 3 = inQ1 (Y 2 0 N 0).2 + inQ1 (Y 2 0 0 N).2 :=
    hpair_cap 2 (Or.inr rfl)
  have hvert_reflect : ∀ k : Fin 4,
      vertEdge ⟨k.val, by omega⟩ =
      ∑ t ∈ range N,
        crossesPosX (Y ⟨k.val, by omega⟩ (N - t) N 0).2
                    (Y ⟨k.val, by omega⟩ (N - t - 1) N 0).2 := by
    intro k
    dsimp only [vertEdge]
    rw [← sum_range_reflect (fun h => crossesPosX (Y ⟨k.val, by omega⟩ h N 0).2
                                                  (Y ⟨k.val, by omega⟩ (h + 1) N 0).2) N]
    apply sum_congr rfl; intro t ht; rw [mem_range] at ht
    rw [show N - 1 - t + 1 = N - t by omega, show N - 1 - t = N - t - 1 by omega, crossesPosX_symm]
  have htop_det : ∀ k : Fin 8, ∀ t < N,
      det2 (Y k N (N - t) t).2 (Y k N (N - t - 1) (t + 1)).2 ≠ 0 := by
    intro k t ht
    have := (he_top_up k (N - t - 1) (by omega) t (by omega)).2.1
    rw [show N - t - 1 + 1 = N - t by omega] at this
    exact this
  have hpair3 : topEdge 4 + vertEdge 0 = inQ1 (Y 4 N N 0).2 + inQ1 (Y 4 N 0 N).2 := by
    have hv0 : vertEdge 0 = ∑ t ∈ range N,
        crossesPosX (Y 0 (N - t) N 0).2 (Y 0 (N - t - 1) N 0).2 := hvert_reflect 0
    rw [hv0]; dsimp only [topEdge]; rw [← sum_add_distrib]
    have hstep : ∀ t ∈ range N,
        crossesPosX (Y 4 N (N - t) t).2 (Y 4 N (N - t - 1) (t + 1)).2 +
        crossesPosX (Y 0 (N - t) N 0).2 (Y 0 (N - t - 1) N 0).2 =
        inQ1 (Y 4 N (N - t) t).2 + inQ1 (Y 4 N (N - (t + 1)) (t + 1)).2 := by
      intro t ht; rw [mem_range] at ht
      have hl1 : (Y 4 N (N - t) t).2 = g2_2 (g2_2 (g2_2 (g1_2 (Y 0 (N - t) N 0).2))) := by
        have := congrArg Prod.snd (hlat 0 (N - t) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t) = t by omega, gLat3_snd_0] using this
      have hl2 : (Y 4 N (N - t - 1) (t + 1)).2 = g2_2 (g2_2 (g2_2 (g1_2 (Y 0 (N - t - 1) N 0).2))) := by
        have := congrArg Prod.snd (hlat 0 (N - t - 1) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t - 1) = t + 1 by omega, gLat3_snd_0] using this
      have hi1 : (Y 0 (N - t) N 0).2 = g2_2 (g2_2 (g2_2 (g1_2 (Y 4 N (N - t) t).2))) := by
        rw [hl1, gLat2_inv_0]
      have hi2 : (Y 0 (N - t - 1) N 0).2 = g2_2 (g2_2 (g2_2 (g1_2 (Y 4 N (N - t - 1) (t + 1)).2))) := by
        rw [hl2, gLat2_inv_0]
      rw [hi1, hi2]
      have hnz1 := hv_nz 4 N (le_refl N) (N - t) t (by omega)
      have hnz2 := hv_nz 4 N (le_refl N) (N - t - 1) (t + 1) (by omega)
      rw [edge_cross_g2_3_g1 _ _ hnz1.1 hnz1.2 hnz2.1 hnz2.2 (htop_det 4 t ht),
          show N - (t + 1) = N - t - 1 by omega]
    rw [sum_congr rfl hstep, sum_range_add_zmod2 (fun t => inQ1 (Y 4 N (N - t) t).2) N]
    simp
  have hpair4 : topEdge 5 + vertEdge 1 = 0 := by
    have hv1 : vertEdge 1 = ∑ t ∈ range N,
        crossesPosX (Y 1 (N - t) N 0).2 (Y 1 (N - t - 1) N 0).2 := hvert_reflect 1
    rw [hv1]; dsimp only [topEdge]; rw [← sum_add_distrib]
    apply sum_eq_zero; intro t ht; rw [mem_range] at ht
    have hl1 : (Y 5 N (N - t) t).2 = g2_2 (g2_2 (g1_2 (Y 1 (N - t) N 0).2)) := by
      have := congrArg Prod.snd (hlat 1 (N - t) 0 (by omega) (Nat.zero_le N))
      simpa [Nat.sub_zero, show N - (N - t) = t by omega, gLat3_snd_1] using this
    have hl2 : (Y 5 N (N - t - 1) (t + 1)).2 = g2_2 (g2_2 (g1_2 (Y 1 (N - t - 1) N 0).2)) := by
      have := congrArg Prod.snd (hlat 1 (N - t - 1) 0 (by omega) (Nat.zero_le N))
      simpa [Nat.sub_zero, show N - (N - t - 1) = t + 1 by omega, gLat3_snd_1] using this
    have hi1 : (Y 1 (N - t) N 0).2 = g2_2 (g2_2 (g1_2 (Y 5 N (N - t) t).2)) := by
      rw [hl1, gLat2_inv_1]
    have hi2 : (Y 1 (N - t - 1) N 0).2 = g2_2 (g2_2 (g1_2 (Y 5 N (N - t - 1) (t + 1)).2)) := by
      rw [hl2, gLat2_inv_1]
    rw [hi1, hi2]; exact edge_cross_g2_2_g1 _ _
  have hpair5 : topEdge 6 + vertEdge 2 = inQ4 (Y 6 N N 0).2 + inQ4 (Y 6 N 0 N).2 := by
    have hv2 : vertEdge 2 = ∑ t ∈ range N,
        crossesPosX (Y 2 (N - t) N 0).2 (Y 2 (N - t - 1) N 0).2 := hvert_reflect 2
    rw [hv2]; dsimp only [topEdge]; rw [← sum_add_distrib]
    have hstep : ∀ t ∈ range N,
        crossesPosX (Y 6 N (N - t) t).2 (Y 6 N (N - t - 1) (t + 1)).2 +
        crossesPosX (Y 2 (N - t) N 0).2 (Y 2 (N - t - 1) N 0).2 =
        inQ4 (Y 6 N (N - t) t).2 + inQ4 (Y 6 N (N - (t + 1)) (t + 1)).2 := by
      intro t ht; rw [mem_range] at ht
      have hl1 : (Y 6 N (N - t) t).2 = g2_2 (g1_2 (Y 2 (N - t) N 0).2) := by
        have := congrArg Prod.snd (hlat 2 (N - t) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t) = t by omega, gLat3_snd_2] using this
      have hl2 : (Y 6 N (N - t - 1) (t + 1)).2 = g2_2 (g1_2 (Y 2 (N - t - 1) N 0).2) := by
        have := congrArg Prod.snd (hlat 2 (N - t - 1) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t - 1) = t + 1 by omega, gLat3_snd_2] using this
      have hi1 : (Y 2 (N - t) N 0).2 = g2_2 (g1_2 (Y 6 N (N - t) t).2) := by
        rw [hl1, gLat2_inv_2]
      have hi2 : (Y 2 (N - t - 1) N 0).2 = g2_2 (g1_2 (Y 6 N (N - t - 1) (t + 1)).2) := by
        rw [hl2, gLat2_inv_2]
      rw [hi1, hi2]
      have hnz1 := hv_nz 6 N (le_refl N) (N - t) t (by omega)
      have hnz2 := hv_nz 6 N (le_refl N) (N - t - 1) (t + 1) (by omega)
      rw [edge_cross_g2_g1 _ _ hnz1.1 hnz1.2 hnz2.1 hnz2.2 (htop_det 6 t ht),
          show N - (t + 1) = N - t - 1 by omega]
    rw [sum_congr rfl hstep, sum_range_add_zmod2 (fun t => inQ4 (Y 6 N (N - t) t).2) N]
    simp
  have hpair6 : topEdge 7 + vertEdge 3 = inHPos (Y 7 N N 0).2 + inHPos (Y 7 N 0 N).2 := by
    have hv3 : vertEdge 3 = ∑ t ∈ range N,
        crossesPosX (Y 3 (N - t) N 0).2 (Y 3 (N - t - 1) N 0).2 := hvert_reflect 3
    rw [hv3]; dsimp only [topEdge]; rw [← sum_add_distrib]
    have hstep : ∀ t ∈ range N,
        crossesPosX (Y 7 N (N - t) t).2 (Y 7 N (N - t - 1) (t + 1)).2 +
        crossesPosX (Y 3 (N - t) N 0).2 (Y 3 (N - t - 1) N 0).2 =
        inHPos (Y 7 N (N - t) t).2 + inHPos (Y 7 N (N - (t + 1)) (t + 1)).2 := by
      intro t ht; rw [mem_range] at ht
      have hl1 : (Y 7 N (N - t) t).2 = g1_2 (Y 3 (N - t) N 0).2 := by
        have := congrArg Prod.snd (hlat 3 (N - t) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t) = t by omega, gLat3_snd_3] using this
      have hl2 : (Y 7 N (N - t - 1) (t + 1)).2 = g1_2 (Y 3 (N - t - 1) N 0).2 := by
        have := congrArg Prod.snd (hlat 3 (N - t - 1) 0 (by omega) (Nat.zero_le N))
        simpa [Nat.sub_zero, show N - (N - t - 1) = t + 1 by omega, gLat3_snd_3] using this
      have hi1 : (Y 3 (N - t) N 0).2 = g1_2 (Y 7 N (N - t) t).2 := by rw [hl1, g1_2_inv]
      have hi2 : (Y 3 (N - t - 1) N 0).2 = g1_2 (Y 7 N (N - t - 1) (t + 1)).2 := by rw [hl2, g1_2_inv]
      rw [hi1, hi2]
      have hnz1 := hv_nz 7 N (le_refl N) (N - t) t (by omega)
      have hnz2 := hv_nz 7 N (le_refl N) (N - t - 1) (t + 1) (by omega)
      rw [edge_cross_g1 _ _ hnz1.2 hnz2.2 (htop_det 7 t ht),
          show N - (t + 1) = N - t - 1 by omega]
    rw [sum_congr rfl hstep, sum_range_add_zmod2 (fun t => inHPos (Y 7 N (N - t) t).2) N]
    simp
  -- Step 5: Express all 10 corner endpoints in terms of the 4 base corners `p0, p1, p2, p3`!
  set p0 := (Y 0 0 N 0).2
  set p1 := (Y 1 0 N 0).2
  set p2 := (Y 2 0 N 0).2
  set p3 := (Y 3 0 N 0).2
  have hc_00N : (Y 0 0 0 N).2 = p1 := by
    have := congrArg Prod.snd (hray 0 0 N (Nat.zero_le N) (le_refl N))
    exact this
  have hc_20N : (Y 2 0 0 N).2 = p3 := by
    have := congrArg Prod.snd (hray 2 0 N (Nat.zero_le N) (le_refl N))
    exact this
  have hc_4NN0 : (Y 4 N N 0).2 = g2_2 (g2_2 (g2_2 p3)) := by
    exact hcap_inv 3 N 0 (by omega)
  have hc_4N0N : (Y 4 N 0 N).2 = g2_2 (g2_2 (g2_2 (g1_2 p0))) := by
    have := congrArg Prod.snd (hlat 0 0 0 (Nat.zero_le N) (Nat.zero_le N))
    simpa [gLat3_snd_0] using this
  have hc_6NN0 : (Y 6 N N 0).2 = g2_2 (g2_2 (g1_2 p1)) := by
    have h1 : (Y 5 N 0 N).2 = g2_2 (g2_2 (g1_2 p1)) := by
      have := congrArg Prod.snd (hlat 1 0 0 (Nat.zero_le N) (Nat.zero_le N))
      simpa [gLat3_snd_1] using this
    have h2 : (Y 5 N 0 N).2 = (Y 6 N N 0).2 :=
      congrArg Prod.snd (hray 5 N N (le_refl N) (le_refl N))
    exact h2.symm.trans h1
  have hc_6N0N : (Y 6 N 0 N).2 = g2_2 (g1_2 p2) := by
    have := congrArg Prod.snd (hlat 2 0 0 (Nat.zero_le N) (Nat.zero_le N))
    simpa [gLat3_snd_2] using this
  have hc_7NN0 : (Y 7 N N 0).2 = g2_2 (g1_2 p2) := by
    have h2 : (Y 6 N 0 N).2 = (Y 7 N N 0).2 :=
      congrArg Prod.snd (hray 6 N N (le_refl N) (le_refl N))
    exact h2.symm.trans hc_6N0N
  have hc_7N0N : (Y 7 N 0 N).2 = g1_2 p3 := by
    have := congrArg Prod.snd (hlat 3 0 0 (Nat.zero_le N) (Nat.zero_le N))
    simpa [gLat3_snd_3] using this
  rw [hpair1, hpair2, hpair3, hpair4, hpair5, hpair6,
      hc_00N, hc_20N, hc_4NN0, hc_4N0N, hc_6NN0, hc_6N0N, hc_7NN0, hc_7N0N] at hgamma_zero
  have h1 := corner_orbit_sum p0 p1 p2 p3
    (hv_nz 2 0 (Nat.zero_le N) N 0 (by omega)).1
    (hv_nz 2 0 (Nat.zero_le N) N 0 (by omega)).2
    (hv_nz 3 0 (Nat.zero_le N) N 0 (by omega)).1
  have h01 : (0 : ZMod 2) = 1 := by linear_combination -hgamma_zero + h1
  exact zero_ne_one h01

end MO271972

namespace MO271972

open Finset

/-! # Geometry of `P₀ ⊂ ℝ⁴`, `Q₁₆`-Action, Orbit Separation, and Equivariant Perturbation -/

abbrev R4 := (ℝ × ℝ) × (ℝ × ℝ)
abbrev R3 := ℝ × (ℝ × ℝ)

noncomputable def s2 : ℝ := Real.sqrt 2 / 2

lemma s2_sq : s2 * s2 = 1 / 2 := by
  unfold s2
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

lemma s2_pos : 0 < s2 := by
  unfold s2; positivity

lemma s2_lt_three_quarters : s2 < 3 / 4 := by
  have h1 := s2_sq
  have h2 := s2_pos
  nlinarith

def normSq4 (p : R4) : ℝ :=
  p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

def distSq4 (p q : R4) : ℝ :=
  (p.1.1 - q.1.1) ^ 2 + (p.1.2 - q.1.2) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

def distInf3 (a b : R3) : ℝ :=
  max |a.1 - b.1| (max |a.2.1 - b.2.1| |a.2.2 - b.2.2|)

lemma distInf3_self (a : R3) : distInf3 a a = 0 := by
  simp [distInf3]

lemma distInf3_nonneg (a b : R3) : 0 ≤ distInf3 a b := by
  unfold distInf3; exact le_trans (abs_nonneg _) (le_max_left _ _)

lemma distInf3_triangle (a b c : R3) : distInf3 a c ≤ distInf3 a b + distInf3 b c := by
  unfold distInf3
  have h1 : |a.1 - c.1| ≤ |a.1 - b.1| + |b.1 - c.1| := by
    simpa [sub_add_sub_cancel] using abs_add_le (a.1 - b.1) (b.1 - c.1)
  have h2 : |a.2.1 - c.2.1| ≤ |a.2.1 - b.2.1| + |b.2.1 - c.2.1| := by
    simpa [sub_add_sub_cancel] using abs_add_le (a.2.1 - b.2.1) (b.2.1 - c.2.1)
  have h3 : |a.2.2 - c.2.2| ≤ |a.2.2 - b.2.2| + |b.2.2 - c.2.2| := by
    simpa [sub_add_sub_cancel] using abs_add_le (a.2.2 - b.2.2) (b.2.2 - c.2.2)
  exact max_le (by linarith [le_max_left |a.1 - b.1| (max |a.2.1 - b.2.1| |a.2.2 - b.2.2|),
                             le_max_left |b.1 - c.1| (max |b.2.1 - c.2.1| |b.2.2 - c.2.2|)])
    (max_le (by linarith [le_trans (le_max_left _ _) (le_max_right |a.1 - b.1| (max |a.2.1 - b.2.1| |a.2.2 - b.2.2|)),
                          le_trans (le_max_left _ _) (le_max_right |b.1 - c.1| (max |b.2.1 - c.2.1| |b.2.2 - c.2.2|))])
            (by linarith [le_trans (le_max_right _ _) (le_max_right |a.1 - b.1| (max |a.2.1 - b.2.1| |a.2.2 - b.2.2|)),
                          le_trans (le_max_right _ _) (le_max_right |b.1 - c.1| (max |b.2.1 - c.2.1| |b.2.2 - c.2.2|))]))

/-! ### The `Q₁₆` group `Fin 8 × Bool` and its actions on `ℝ⁴` and `ℝ³` -/

abbrev Q16 := Fin 8 × Bool

def q1 (p : R4) : R4 := ((-p.2.1, p.2.2), (p.1.1, -p.1.2))

noncomputable def q2 (p : R4) : R4 :=
  ((s2 * (p.1.1 + p.1.2), s2 * (p.1.2 - p.1.1)),
   (s2 * (p.2.1 + p.2.2), s2 * (p.2.2 - p.2.1)))

noncomputable def q2Pow : Fin 8 → R4 → R4
  | 0, p => p
  | 1, p => q2 p
  | 2, ((a, b), (c, d)) => ((b, -a), (d, -c))
  | 3, ((a, b), (c, d)) => ((s2 * (b - a), s2 * (-a - b)), (s2 * (d - c), s2 * (-c - d)))
  | 4, ((a, b), (c, d)) => ((-a, -b), (-c, -d))
  | 5, ((a, b), (c, d)) => ((s2 * (-a - b), s2 * (a - b)), (s2 * (-c - d), s2 * (c - d)))
  | 6, ((a, b), (c, d)) => ((-b, a), (-d, c))
  | 7, ((a, b), (c, d)) => ((s2 * (a - b), s2 * (a + b)), (s2 * (c - d), s2 * (c + d)))

noncomputable def act4 (g : Q16) (p : R4) : R4 :=
  q2Pow g.1 (if g.2 then q1 p else p)

def g2Pow3 : Fin 8 → R3 → R3
  | 0, y => y
  | 1, y => g2_3 y
  | 2, (y0, (y1, y2)) => (y0, (-y1, -y2))
  | 3, (y0, (y1, y2)) => (-y0, (y2, -y1))
  | 4, y => y
  | 5, y => g2_3 y
  | 6, (y0, (y1, y2)) => (y0, (-y1, -y2))
  | 7, (y0, (y1, y2)) => (-y0, (y2, -y1))

def act3 (g : Q16) (y : R3) : R3 :=
  g2Pow3 g.1 (if g.2 then g1_3 y else y)

def qmul (g h : Q16) : Q16 :=
  match g.2, h.2 with
  | false, false => (g.1 + h.1, false)
  | false, true  => (g.1 + h.1, true)
  | true,  false => (g.1 - h.1, true)
  | true,  true  => (g.1 - h.1 + 4, false)

def qinv (g : Q16) : Q16 :=
  match g.2 with
  | false => (-g.1, false)
  | true  => (g.1 + 4, true)

lemma qmul_inv_left (g : Q16) : qmul (qinv g) g = (0, false) := by
  rcases g with ⟨a, b⟩; fin_cases a <;> cases b <;> decide

lemma qmul_inv_right (g : Q16) : qmul g (qinv g) = (0, false) := by
  rcases g with ⟨a, b⟩; fin_cases a <;> cases b <;> decide

lemma act4_id (p : R4) : act4 (0, false) p = p := rfl

lemma act3_id (y : R3) : act3 (0, false) y = y := rfl

lemma q2Pow_step (a : Fin 8) (p : R4) : q2 (q2Pow a p) = q2Pow (a + 1) p := by
  rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
  have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
  fin_cases a <;> simp [Fin.add_def, q2Pow, q2] <;> (repeat' constructor) <;> (try exact Or.inl trivial) <;> (try trivial) <;> (ring_nf; try rw [hs2]; ring)

lemma q2Pow_add (a b : Fin 8) (p : R4) : q2Pow a (q2Pow b p) = q2Pow (a + b) p := by
  revert b
  induction a using Fin.induction with
  | zero => intro b; simp [q2Pow]
  | succ k ih =>
    intro b
    have hk : k.succ = k.castSucc + 1 := by fin_cases k <;> decide
    rw [hk, ← q2Pow_step k.castSucc (q2Pow b p), ih b, q2Pow_step (k.castSucc + b) p]
    congr 1; abel

lemma q1_q2Pow (b : Fin 8) (p : R4) : q1 (q2Pow b p) = q2Pow (-b) (q1 p) := by
  rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
  fin_cases b <;> simp [Fin.neg_def, q2Pow, q2, q1] <;> (repeat' constructor) <;> (try exact Or.inl trivial) <;> (try trivial) <;> ring

lemma q1_q1 (p : R4) : q1 (q1 p) = q2Pow 4 p := by
  rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
  simp [q1, q2Pow]

lemma act4_mul (g h : Q16) (p : R4) : act4 (qmul g h) p = act4 g (act4 h p) := by
  rcases g with ⟨a, bg⟩; rcases h with ⟨b, bh⟩
  cases bg <;> cases bh
  · simp only [qmul, act4, Bool.false_eq_true, ↓reduceIte, q2Pow_add]
  · simp only [qmul, act4, Bool.false_eq_true, ↓reduceIte, q2Pow_add]
  · simp only [qmul, act4, Bool.false_eq_true, ↓reduceIte, q1_q2Pow, q2Pow_add, sub_eq_add_neg]
  · simp only [qmul, act4, Bool.false_eq_true, ↓reduceIte, q1_q2Pow, q1_q1, q2Pow_add]
    congr 1; abel

lemma g2Pow3_add (a b : Fin 8) (y : R3) : g2Pow3 a (g2Pow3 b y) = g2Pow3 (a + b) y := by
  rcases y with ⟨y0, y1, y2⟩
  fin_cases a <;> fin_cases b <;> simp [Fin.add_def, g2Pow3, g2_3, g2_2]

lemma g1_3_g2Pow3 (b : Fin 8) (y : R3) : g1_3 (g2Pow3 b y) = g2Pow3 (-b) (g1_3 y) := by
  rcases y with ⟨y0, y1, y2⟩
  fin_cases b <;> simp [Fin.neg_def, g2Pow3, g2_3, g2_2, g1_3, g1_2]

lemma g1_3_g1_3 (y : R3) : g1_3 (g1_3 y) = g2Pow3 4 y := by
  rcases y with ⟨y0, y1, y2⟩; simp [g1_3, g1_2, g2Pow3]

lemma act3_mul (g h : Q16) (y : R3) : act3 (qmul g h) y = act3 g (act3 h y) := by
  rcases g with ⟨a, bg⟩; rcases h with ⟨b, bh⟩
  cases bg <;> cases bh
  · simp only [qmul, act3, Bool.false_eq_true, ↓reduceIte, g2Pow3_add]
  · simp only [qmul, act3, Bool.false_eq_true, ↓reduceIte, g2Pow3_add]
  · simp only [qmul, act3, Bool.false_eq_true, ↓reduceIte, g1_3_g2Pow3, g2Pow3_add, sub_eq_add_neg]
  · simp only [qmul, act3, Bool.false_eq_true, ↓reduceIte, g1_3_g2Pow3, g1_3_g1_3, g2Pow3_add]
    congr 1; abel

lemma act4_inv_left (g : Q16) (p : R4) : act4 (qinv g) (act4 g p) = p := by
  rw [← act4_mul, qmul_inv_left, act4_id]

lemma act4_inv_right (g : Q16) (p : R4) : act4 g (act4 (qinv g) p) = p := by
  rw [← act4_mul, qmul_inv_right, act4_id]

lemma act3_inv_left (g : Q16) (y : R3) : act3 (qinv g) (act3 g y) = y := by
  rw [← act3_mul, qmul_inv_left, act3_id]

lemma act3_inv_right (g : Q16) (y : R3) : act3 g (act3 (qinv g) y) = y := by
  rw [← act3_mul, qmul_inv_right, act3_id]

lemma distInf3_act3 (g : Q16) (a b : R3) : distInf3 (act3 g a) (act3 g b) = distInf3 a b := by
  rcases g with ⟨k, bl⟩; rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  fin_cases k <;> cases bl <;>
    simp only [act3, g2Pow3, g2_3, g2_2, g1_3, g1_2, distInf3, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [neg_sub_neg, abs_sub_comm, max_comm]

lemma act3_nz_iff (g : Q16) (y : R3) :
    ((act3 g y).2.1 ≠ 0 ∧ (act3 g y).2.2 ≠ 0) ↔ (y.2.1 ≠ 0 ∧ y.2.2 ≠ 0) := by
  rcases g with ⟨k, bl⟩; rcases y with ⟨y0, y1, y2⟩
  fin_cases k <;> cases bl <;>
    simp only [act3, g2Pow3, g2_3, g2_2, g1_3, g1_2, Bool.false_eq_true, ↓reduceIte,
      neg_ne_zero, and_comm]

lemma det2_act3_ne_zero_iff (g : Q16) (a b : R3) :
    det2 (act3 g a).2 (act3 g b).2 ≠ 0 ↔ det2 a.2 b.2 ≠ 0 := by
  rcases g with ⟨k, bl⟩; rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  fin_cases k <;> cases bl <;>
    simp only [act3, g2Pow3, g2_3, g2_2, g1_3, g1_2, Bool.false_eq_true, ↓reduceIte, det2] <;>
    constructor <;> intro h h0 <;> apply h <;> linarith

lemma det3_act3_ne_zero_iff (g : Q16) (a b c : R3) :
    det3 (act3 g a) (act3 g b) (act3 g c) ≠ 0 ↔ det3 a b c ≠ 0 := by
  rcases g with ⟨k, bl⟩; rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩; rcases c with ⟨c0, c1, c2⟩
  fin_cases k <;> cases bl <;>
    simp only [act3, g2Pow3, g2_3, g2_2, g1_3, g1_2, Bool.false_eq_true, ↓reduceIte, det3, det2] <;>
    constructor <;> intro h h0 <;> apply h <;> linarith

/-! ### Orbit Separation for `Q₁₆` on `{p | normSq4 p ≥ 1/2}` -/

lemma distSq4_act4_ge (g : Q16) (hg : g ≠ (0, false)) (p : R4) (hp : 1 / 2 ≤ normSq4 p) :
    1 / 4 ≤ distSq4 (act4 g p) p := by
  rcases g with ⟨k, bl⟩
  rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
  have hs := s2_sq
  have hsp := s2_pos
  have hslt := s2_lt_three_quarters
  have hp' : 1 / 2 ≤ p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p4 ^ 2 := hp
  fin_cases k <;> cases bl
  · exact absurd rfl hg
  all_goals
    simp only [act4, q2Pow, q2, q1, distSq4, Bool.false_eq_true, ↓reduceIte]
    nlinarith [sq_nonneg p1, sq_nonneg p2, sq_nonneg p3, sq_nonneg p4]

lemma act4_injective_of_normSq (p : R4) (hp : 1 / 2 ≤ normSq4 p) {g h : Q16}
    (heq : act4 g p = act4 h p) : g = h := by
  by_contra hne
  have hgh : qmul (qinv h) g ≠ (0, false) := by
    intro h0
    apply hne
    have := congrArg (qmul h) h0
    have hl : qmul h (qmul (qinv h) g) = g := by
      rcases h with ⟨a, bh⟩; rcases g with ⟨b, bg⟩
      fin_cases a <;> fin_cases b <;> cases bh <;> cases bg <;> decide
    have hr : qmul h (0, false) = h := by
      rcases h with ⟨a, bh⟩; fin_cases a <;> cases bh <;> decide
    rw [hl, hr] at this; exact this
  have hfix : act4 (qmul (qinv h) g) p = p := by
    rw [act4_mul, heq, act4_inv_left]
  have hge := distSq4_act4_ge (qmul (qinv h) g) hgh p hp
  rw [hfix] at hge
  have h0 : distSq4 p p = 0 := by simp [distSq4]
  linarith

/-! ### Octagon Vertices and Fundamental Domain `P₀` -/

noncomputable def vOct : Fin 8 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (s2, s2)
  | 2 => (0, 1)
  | 3 => (-s2, s2)
  | 4 => (-1, 0)
  | 5 => (-s2, -s2)
  | 6 => (0, -1)
  | 7 => (s2, -s2)

noncomputable def ptC (k : Fin 8) (u v w : ℝ) : R4 :=
  (((1 - u) * (vOct 0).1 + u * (vOct 1).1,
    (1 - u) * (vOct 0).2 + u * (vOct 1).2),
   (v * (vOct k).1 + w * (vOct (k + 1)).1,
    v * (vOct k).2 + w * (vOct (k + 1)).2))

noncomputable def pt (N : ℕ) (k : Fin 8) (h i j : ℕ) : R4 :=
  ptC k ((h : ℝ) / N) ((i : ℝ) / N) ((j : ℝ) / N)

lemma ptC_normSq4_ge (k : Fin 8) {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 / 2 ≤ normSq4 (ptC k u v w) := by
  unfold normSq4 ptC vOct
  have hs := s2_sq
  have hsp := s2_pos
  have hprod : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  nlinarith [sq_nonneg (2 * u - 1),
             sq_nonneg (v * (vOct k).1 + w * (vOct (k + 1)).1),
             sq_nonneg (v * (vOct k).2 + w * (vOct (k + 1)).2)]

lemma ptC_injective (k : Fin 8) {u1 v1 w1 u2 v2 w2 : ℝ}
    (heq : ptC k u1 v1 w1 = ptC k u2 v2 w2) :
    u1 = u2 ∧ v1 = v2 ∧ w1 = w2 := by
  have hsp := s2_pos
  have hs := s2_sq
  unfold ptC at heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨⟨_, hz2⟩, ⟨hw1, hw2⟩⟩
  simp only [vOct, mul_zero, zero_add] at hz2
  have hu : u1 = u2 := by nlinarith
  refine ⟨hu, ?_, ?_⟩
  · fin_cases k <;> simp only [Fin.add_def, vOct] at hw1 hw2 <;> nlinarith
  · fin_cases k <;> simp only [Fin.add_def, vOct] at hw1 hw2 <;> nlinarith

lemma ptC_distSq4_bound (k : Fin 8) {u1 v1 w1 u2 v2 w2 d : ℝ} (hd : 0 ≤ d)
    (hu : |u1 - u2| ≤ d) (hv : |v1 - v2| ≤ d) (hw : |w1 - w2| ≤ d) :
    distSq4 (ptC k u1 v1 w1) (ptC k u2 v2 w2) ≤ 10 * d ^ 2 := by
  have hs := s2_sq
  have hsp := s2_pos
  have hslt := s2_lt_three_quarters
  have hu2 : (u1 - u2) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp hu]
  have hv2 : (v1 - v2) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp hv]
  have hw2 : (w1 - w2) ^ 2 ≤ d ^ 2 := by nlinarith [abs_le.mp hw]
  have hvw : |(v1 - v2) * (w1 - w2)| ≤ d ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (v1 - v2), abs_nonneg (w1 - w2)]
  have hvw_le := abs_le.mp hvw
  unfold distSq4 ptC
  fin_cases k <;> simp only [Fin.add_def, vOct] <;> nlinarith

lemma pt_not_same_orbit (N : ℕ) (hN : 10 ≤ N) (k : Fin 8)
    {h1 i1 j1 h2 i2 j2 : ℕ} (hh1 : h1 ≤ N) (hh2 : h2 ≤ N)
    (hdh : |(h1 : ℝ) - h2| ≤ 1) (hdi : |(i1 : ℝ) - i2| ≤ 1) (hdj : |(j1 : ℝ) - j2| ≤ 1)
    (hne : (h1, i1, j1) ≠ (h2, i2, j2)) :
    ∀ g : Q16, act4 g (pt N k h1 i1 j1) ≠ pt N k h2 i2 j2 := by
  intro g heq
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNge : (10 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hg : g = (0, false)
  · subst hg
    rw [act4_id] at heq
    obtain ⟨hu, hv, hw⟩ := ptC_injective k heq
    have hh : h1 = h2 := by
      have : (h1 : ℝ) = (h2 : ℝ) := by field_simp at hu; linarith
      exact_mod_cast this
    have hi : i1 = i2 := by
      have : (i1 : ℝ) = (i2 : ℝ) := by field_simp at hv; linarith
      exact_mod_cast this
    have hj : j1 = j2 := by
      have : (j1 : ℝ) = (j2 : ℝ) := by field_simp at hw; linarith
      exact_mod_cast this
    exact hne (by rw [hh, hi, hj])
  · have hnorm : 1 / 2 ≤ normSq4 (pt N k h1 i1 j1) :=
      ptC_normSq4_ge k (div_nonneg (Nat.cast_nonneg _) hNpos.le)
        ((div_le_one hNpos).mpr (by exact_mod_cast hh1))
    have hge := distSq4_act4_ge g hg (pt N k h1 i1 j1) hnorm
    rw [heq] at hge
    have hd_nonneg : (0 : ℝ) ≤ 1 / N := by positivity
    have hdu : |(h2 : ℝ) / N - (h1 : ℝ) / N| ≤ 1 / N := by
      rw [← sub_div, abs_div, abs_of_pos hNpos, abs_sub_comm]
      exact div_le_div_of_nonneg_right hdh hNpos.le
    have hdv : |(i2 : ℝ) / N - (i1 : ℝ) / N| ≤ 1 / N := by
      rw [← sub_div, abs_div, abs_of_pos hNpos, abs_sub_comm]
      exact div_le_div_of_nonneg_right hdi hNpos.le
    have hdw : |(j2 : ℝ) / N - (j1 : ℝ) / N| ≤ 1 / N := by
      rw [← sub_div, abs_div, abs_of_pos hNpos, abs_sub_comm]
      exact div_le_div_of_nonneg_right hdj hNpos.le
    have hle := ptC_distSq4_bound k hd_nonneg hdu hdv hdw
    have h10 : 10 * (1 / (N : ℝ)) ^ 2 < 1 / 4 := by
      rw [div_pow, one_pow, mul_one_div]
      rw [div_lt_div_iff₀ (sq_pos_of_pos hNpos) (by norm_num)]
      nlinarith
    unfold pt at hge; linarith

/-! ### Exact Boundary Gluing Equations for `pt N` -/

lemma pt_ray (N : ℕ) (k : Fin 8) (h r : ℕ) :
    pt N k h 0 r = pt N (k + 1) h r 0 := by
  simp [pt, ptC]

lemma pt_cap (N : ℕ) (hN : 0 < N) (k : Fin 8) (i j : ℕ) :
    pt N k 0 i j = act4 (1, false) (pt N (k + 1) N i j) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs := s2_sq
  unfold pt ptC act4 q2Pow q2
  simp only [Nat.cast_zero, zero_div, div_self hNpos, Bool.false_eq_true, ↓reduceIte]
  have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
  fin_cases k <;> simp [Fin.add_def, vOct] <;> (repeat' constructor) <;> (try trivial) <;> (ring_nf; try rw [hs2]; ring)

lemma pt_lat (N : ℕ) (hN : 0 < N) (k : Fin 4) (h t : ℕ) (hh : h ≤ N) (ht : t ≤ N) :
    pt N ⟨k.val + 4, by omega⟩ (N - t) h (N - h) =
    act4 (⟨3 - k.val, by omega⟩, true) (pt N ⟨k.val, by omega⟩ h (N - t) t) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs := s2_sq
  have hsub_t : ((N - t : ℕ) : ℝ) / N = 1 - (t : ℝ) / N := by
    rw [Nat.cast_sub ht, sub_div, div_self hNpos]
  have hsub_h : ((N - h : ℕ) : ℝ) / N = 1 - (h : ℝ) / N := by
    rw [Nat.cast_sub hh, sub_div, div_self hNpos]
  unfold pt
  rw [hsub_t, hsub_h]
  set u := (h : ℝ) / N
  set τ := (t : ℝ) / N
  have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
  fin_cases k <;> simp [ptC, act4, q2Pow, q2, q1, vOct, Fin.add_def] <;> (repeat' constructor) <;> (try trivial) <;> (ring_nf; try rw [hs2]; ring)

lemma act3_lat (k : Fin 4) (y : R3) :
    act3 (⟨3 - k.val, by omega⟩, true) y = gLat3 k y := by
  rcases y with ⟨y0, y1, y2⟩
  fin_cases k <;> simp [act3, g2Pow3, gLat3, g2_3, g2_2, g1_3, g1_2]

/-! ### Finite Hyperplane Avoidance on Open Boxes in `ℝ³` -/

def dot3 (n y : R3) : ℝ := n.1 * y.1 + n.2.1 * y.2.1 + n.2.2 * y.2.2

def cross3 (u v : R3) : R3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   (u.2.2 * v.1 - u.1 * v.2.2,
    u.1 * v.2.1 - u.2.1 * v.1))

lemma dot3_cross3_eq_det3 (y u v : R3) : dot3 (cross3 u v) y = det3 y u v := by
  unfold dot3 cross3 det3 det2; ring

lemma cross3_ne_zero_of_det2_ne_zero {u v : R3} (h : det2 u.2 v.2 ≠ 0) :
    cross3 u v ≠ (0, (0, 0)) := by
  intro h0
  apply h
  have := congrArg Prod.fst h0
  simpa [cross3, det2] using this

lemma exists_ball_avoid_finset (S : Finset R3) (y1 : R3) (hS : ∀ m ∈ S, dot3 m y1 ≠ 0) :
    ∃ δ1 > 0, ∀ y : R3, distInf3 y y1 < δ1 → ∀ m ∈ S, dot3 m y ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, fun _ _ _ hm => absurd hm (notMem_empty _)⟩
  | @insert m S hm ih =>
    have hS' : ∀ n ∈ S, dot3 n y1 ≠ 0 := fun n hn => hS n (mem_insert_of_mem hn)
    obtain ⟨δS, hδS_pos, hδS⟩ := ih hS'
    have hm_nz : dot3 m y1 ≠ 0 := hS m (mem_insert_self m S)
    set M := |m.1| + |m.2.1| + |m.2.2| + 1
    have hM_pos : 0 < M := by positivity
    set δm := |dot3 m y1| / M
    have hδm_pos : 0 < δm := div_pos (abs_pos.mpr hm_nz) hM_pos
    refine ⟨min δS δm, lt_min hδS_pos hδm_pos, fun y hy n hn => ?_⟩
    rcases mem_insert.mp hn with rfl | hnS
    · intro h0
      have hdiff : |dot3 n y1| ≤ (|n.1| + |n.2.1| + |n.2.2|) * distInf3 y y1 := by
        have heq : dot3 n y1 = n.1 * (y1.1 - y.1) + n.2.1 * (y1.2.1 - y.2.1) + n.2.2 * (y1.2.2 - y.2.2) := by
          unfold dot3 at h0 ⊢; linarith
        rw [heq]
        have h1 : |n.1 * (y1.1 - y.1)| ≤ |n.1| * distInf3 y y1 := by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
        have h2 : |n.2.1 * (y1.2.1 - y.2.1)| ≤ |n.2.1| * distInf3 y y1 := by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_right _ _)) (abs_nonneg _)
        have h3 : |n.2.2 * (y1.2.2 - y.2.2)| ≤ |n.2.2| * distInf3 y y1 := by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_right _ _)) (abs_nonneg _)
        calc |n.1 * (y1.1 - y.1) + n.2.1 * (y1.2.1 - y.2.1) + n.2.2 * (y1.2.2 - y.2.2)|
            ≤ |n.1 * (y1.1 - y.1) + n.2.1 * (y1.2.1 - y.2.1)| + |n.2.2 * (y1.2.2 - y.2.2)| := abs_add_le _ _
          _ ≤ |n.1 * (y1.1 - y.1)| + |n.2.1 * (y1.2.1 - y.2.1)| + |n.2.2 * (y1.2.2 - y.2.2)| := by
              linarith [abs_add_le (n.1 * (y1.1 - y.1)) (n.2.1 * (y1.2.1 - y.2.1))]
          _ ≤ (|n.1| + |n.2.1| + |n.2.2|) * distInf3 y y1 := by linarith
      have hy_lt : distInf3 y y1 < δm := lt_of_lt_of_le hy (min_le_right _ _)
      have hmul : (|n.1| + |n.2.1| + |n.2.2|) * distInf3 y y1 < |dot3 n y1| := by
        have hle1 : (|n.1| + |n.2.1| + |n.2.2|) * distInf3 y y1 ≤ M * distInf3 y y1 := by
          have : 0 ≤ distInf3 y y1 := distInf3_nonneg _ _
          nlinarith
        have hlt2 : M * distInf3 y y1 < M * δm := mul_lt_mul_of_pos_left hy_lt hM_pos
        have hMeq : M * δm = |dot3 n y1| := mul_div_cancel₀ _ hM_pos.ne'
        linarith
      linarith
    · exact hδS y (lt_of_lt_of_le hy (min_le_left _ _)) n hnS

lemma exists_avoid_planes (S : Finset R3) (hS : ∀ n ∈ S, n ≠ (0, (0, 0)))
    (y0 : R3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ y : R3, distInf3 y y0 < δ ∧ ∀ n ∈ S, dot3 n y ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨y0, by rw [distInf3_self]; exact hδ, fun _ hm => absurd hm (notMem_empty _)⟩
  | @insert n S hn ih =>
    obtain ⟨y1, hy1_dist, hy1_avoid⟩ := ih (fun m hm => hS m (mem_insert_of_mem hm))
    by_cases hny1 : dot3 n y1 ≠ 0
    · refine ⟨y1, hy1_dist, fun m hm => ?_⟩
      rcases mem_insert.mp hm with rfl | hmS
      · exact hny1
      · exact hy1_avoid m hmS
    · push_neg at hny1
      obtain ⟨δ1, hδ1_pos, hδ1⟩ := exists_ball_avoid_finset S y1 hy1_avoid
      let r := min (δ - distInf3 y1 y0) δ1 / 2
      have hr_pos : 0 < r := by
        have : 0 < min (δ - distInf3 y1 y0) δ1 := lt_min (by linarith) hδ1_pos
        dsimp only [r]; linarith
      have hr_lt_δ1 : r < δ1 := by dsimp only [r]; linarith [min_le_right (δ - distInf3 y1 y0) δ1]
      have hr_lt_rem : r < δ - distInf3 y1 y0 := by dsimp only [r]; linarith [min_le_left (δ - distInf3 y1 y0) δ1]
      have hn_nz : n ≠ (0, (0, 0)) := hS n (mem_insert_self n S)
      have hcoord : n.1 ≠ 0 ∨ n.2.1 ≠ 0 ∨ n.2.2 ≠ 0 := by
        by_contra hc; push_neg at hc
        apply hn_nz; rcases n with ⟨n1, n2, n3⟩; simp_all
      rcases hcoord with h1 | h2 | h3
      · let y : R3 := (y1.1 + r, (y1.2.1, y1.2.2))
        have hdy : distInf3 y y1 = r := by
          simp [y, distInf3, abs_of_pos hr_pos, hr_pos.le]
        refine ⟨y, lt_of_le_of_lt (distInf3_triangle y y1 y0) (by linarith), fun m hm => ?_⟩
        rcases mem_insert.mp hm with rfl | hmS
        · have : dot3 m y = dot3 m y1 + m.1 * r := by unfold dot3; simp [y]; ring
          rw [this, hny1, zero_add]; exact mul_ne_zero h1 hr_pos.ne'
        · exact hδ1 y (by rw [hdy]; exact hr_lt_δ1) m hmS
      · let y : R3 := (y1.1, (y1.2.1 + r, y1.2.2))
        have hdy : distInf3 y y1 = r := by
          simp [y, distInf3, abs_of_pos hr_pos, hr_pos.le]
        refine ⟨y, lt_of_le_of_lt (distInf3_triangle y y1 y0) (by linarith), fun m hm => ?_⟩
        rcases mem_insert.mp hm with rfl | hmS
        · have : dot3 m y = dot3 m y1 + m.2.1 * r := by unfold dot3; simp [y]; ring
          rw [this, hny1, zero_add]; exact mul_ne_zero h2 hr_pos.ne'
        · exact hδ1 y (by rw [hdy]; exact hr_lt_δ1) m hmS
      · let y : R3 := (y1.1, (y1.2.1, y1.2.2 + r))
        have hdy : distInf3 y y1 = r := by
          simp [y, distInf3, abs_of_pos hr_pos, hr_pos.le]
        refine ⟨y, lt_of_le_of_lt (distInf3_triangle y y1 y0) (by linarith), fun m hm => ?_⟩
        rcases mem_insert.mp hm with rfl | hmS
        · have : dot3 m y = dot3 m y1 + m.2.2 * r := by unfold dot3; simp [y]; ring
          rw [this, hny1, zero_add]; exact mul_ne_zero h3 hr_pos.ne'
        · exact hδ1 y (by rw [hdy]; exact hr_lt_δ1) m hmS

/-! ### Inductive `Q₁₆`-Equivariant Generic Perturbation on a Finite Set `V` -/

def SameOrbit (p q : R4) : Prop := ∃ g : Q16, act4 g p = q

lemma sameOrbit_refl (p : R4) : SameOrbit p p := ⟨(0, false), rfl⟩

lemma sameOrbit_symm {p q : R4} (h : SameOrbit p q) : SameOrbit q p := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨qinv g, act4_inv_left g p⟩

lemma sameOrbit_trans {p q r : R4} (h1 : SameOrbit p q) (h2 : SameOrbit q r) : SameOrbit p r := by
  obtain ⟨g, rfl⟩ := h1; obtain ⟨h, rfl⟩ := h2
  exact ⟨qmul h g, act4_mul h g p⟩

theorem exists_equivariant_perturbation (V : Finset R4)
    (hV_norm : ∀ p ∈ V, 1 / 2 ≤ normSq4 p)
    (Φ : R4 → R3)
    (hΦ_equiv : ∀ p ∈ V, ∀ g : Q16, Φ (act4 g p) = act3 g (Φ p))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : R4 → R3,
      (∀ p ∈ V, ∀ g : Q16, f (act4 g p) = act3 g (f p)) ∧
      (∀ p ∈ V, distInf3 (f p) (Φ p) < δ) ∧
      (∀ p ∈ V, (f p).2.1 ≠ 0 ∧ (f p).2.2 ≠ 0) ∧
      (∀ p ∈ V, ∀ q ∈ V, ¬SameOrbit p q → det2 (f p).2 (f q).2 ≠ 0) ∧
      (∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V,
        ¬SameOrbit p q → ¬SameOrbit p r → ¬SameOrbit q r →
        det3 (f p) (f q) (f r) ≠ 0) := by
  classical
  -- Induct on `V` maintaining a `Q16`-invariant closure `Done` containing `V`.
  suffices h : ∀ (W : Finset R4), (∀ p ∈ W, 1 / 2 ≤ normSq4 p) →
      (∀ p ∈ W, ∀ g : Q16, Φ (act4 g p) = act3 g (Φ p)) →
      ∃ (Done : Finset R4) (f : R4 → R3),
        (∀ p ∈ W, p ∈ Done) ∧
        (∀ p ∈ Done, 1 / 2 ≤ normSq4 p) ∧
        (∀ p ∈ Done, ∀ g : Q16, act4 g p ∈ Done) ∧
        (∀ p ∈ Done, ∀ g : Q16, f (act4 g p) = act3 g (f p)) ∧
        (∀ p ∈ Done, distInf3 (f p) (Φ p) < δ) ∧
        (∀ p ∈ Done, (f p).2.1 ≠ 0 ∧ (f p).2.2 ≠ 0) ∧
        (∀ p ∈ Done, ∀ q ∈ Done, ¬SameOrbit p q → det2 (f p).2 (f q).2 ≠ 0) ∧
        (∀ p ∈ Done, ∀ q ∈ Done, ∀ r ∈ Done,
          ¬SameOrbit p q → ¬SameOrbit p r → ¬SameOrbit q r →
          det3 (f p) (f q) (f r) ≠ 0) by
    obtain ⟨Done, f, hsub, _, _, heq, hdist, hnz, hd2, hd3⟩ := h V hV_norm hΦ_equiv
    exact ⟨f, fun p hp => heq p (hsub p hp), fun p hp => hdist p (hsub p hp),
      fun p hp => hnz p (hsub p hp),
      fun p hp q hq hne => hd2 p (hsub p hp) q (hsub q hq) hne,
      fun p hp q hq r hr h1 h2 h3 => hd3 p (hsub p hp) q (hsub q hq) r (hsub r hr) h1 h2 h3⟩
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨∅, Φ, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | @insert x W hxW ih =>
    intro hW_norm hW_equiv
    obtain ⟨Done, f, hsub, hD_norm, hD_inv, hf_eq, hf_dist, hf_nz, hf_d2, hf_d3⟩ :=
      ih (fun p hp => hW_norm p (mem_insert_of_mem hp))
         (fun p hp => hW_equiv p (mem_insert_of_mem hp))
    by_cases hxD : x ∈ Done
    · refine ⟨Done, f, fun p hp => ?_, hD_norm, hD_inv, hf_eq, hf_dist, hf_nz, hf_d2, hf_d3⟩
      rcases mem_insert.mp hp with rfl | hpW
      · exact hxD
      · exact hsub p hpW
    · -- `x ∉ Done`, so `orb x` is disjoint from `Done`!
      have hx_norm : 1 / 2 ≤ normSq4 x := hW_norm x (mem_insert_self x W)
      have horb_disj : ∀ g : Q16, act4 g x ∉ Done := by
        intro g hmem
        have := hD_inv (act4 g x) hmem (qinv g)
        rw [act4_inv_left] at this
        exact hxD this
      -- Collect all nonzero normal vectors to avoid for `y = f' x`:
      let S_axes : Finset R3 := {(0, (1, 0)), (0, (0, 1))}
      let S_d2 : Finset R3 := Done.image (fun p => (0, ((f p).2.2, -(f p).2.1)))
      let S_d3 : Finset R3 :=
        ((Done ×ˢ Done).filter (fun pq => ¬SameOrbit pq.1 pq.2)).image
          (fun pq => cross3 (f pq.1) (f pq.2))
      let S : Finset R3 := S_axes ∪ (S_d2 ∪ S_d3)
      have hS_nz : ∀ n ∈ S, n ≠ (0, (0, 0)) := by
        intro n hn
        simp only [S, S_axes, S_d2, S_d3, mem_union, mem_insert, mem_singleton, mem_image,
          mem_filter, mem_product] at hn
        rcases hn with (rfl | rfl) | ⟨p, hp, rfl⟩ | ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, hne⟩, rfl⟩
        · intro h0; norm_num at h0
        · intro h0; norm_num at h0
        · intro h0
          have h1 := congrArg (fun t : R3 => t.2.1) h0
          exact (hf_nz p hp).2 h1
        · exact cross3_ne_zero_of_det2_ne_zero (hf_d2 p hp q hq hne)
      obtain ⟨y, hy_dist, hy_avoid⟩ := exists_avoid_planes S hS_nz (Φ x) δ hδ
      have hy_nz : y.2.1 ≠ 0 ∧ y.2.2 ≠ 0 := by
        constructor
        · have := hy_avoid (0, (1, 0)) (by simp [S, S_axes])
          simpa [dot3] using this
        · have := hy_avoid (0, (0, 1)) (by simp [S, S_axes])
          simpa [dot3] using this
      have hy_d2 : ∀ p ∈ Done, det2 y.2 (f p).2 ≠ 0 := by
        intro p hp
        have := hy_avoid (0, ((f p).2.2, -(f p).2.1))
          (mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩)))
        have heq : dot3 (0, ((f p).2.2, -(f p).2.1)) y = det2 y.2 (f p).2 := by
          unfold dot3 det2; ring
        rwa [heq] at this
      have hy_d3 : ∀ p ∈ Done, ∀ q ∈ Done, ¬SameOrbit p q → det3 y (f p) (f q) ≠ 0 := by
        intro p hp q hq hne
        have := hy_avoid (cross3 (f p) (f q))
          (mem_union_right _ (mem_union_right _ (mem_image.mpr
            ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hne⟩, rfl⟩)))
        rwa [dot3_cross3_eq_det3] at this
      -- Define `Done' = Done ∪ orb x` and `f'` extending `f` on `orb x`.
      let orbX : Finset R4 := univ.image (fun g : Q16 => act4 g x)
      let Done' : Finset R4 := Done ∪ orbX
      let f' : R4 → R3 := fun z =>
        if h : ∃ g : Q16, act4 g x = z then act3 h.choose y else f z
      have hf'_orb : ∀ g : Q16, f' (act4 g x) = act3 g y := by
        intro g
        have hex : ∃ g' : Q16, act4 g' x = act4 g x := ⟨g, rfl⟩
        simp only [f', hex, ↓reduceDIte]
        have heq := act4_injective_of_normSq x hx_norm hex.choose_spec
        rw [heq]
      have hf'_old : ∀ p ∈ Done, f' p = f p := by
        intro p hp
        have hnot : ¬∃ g : Q16, act4 g x = p := by
          rintro ⟨g, rfl⟩; exact horb_disj g hp
        simp only [f', hnot, ↓reduceDIte]
      have hact4_norm : ∀ g : Q16, normSq4 (act4 g x) = normSq4 x := by
        intro g
        rcases g with ⟨k, bl⟩; rcases x with ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
        have hs := s2_sq
        fin_cases k <;> cases bl <;>
          simp only [act4, q2Pow, q2, q1, normSq4, Bool.false_eq_true, ↓reduceIte] <;> nlinarith
      refine ⟨Done', f', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl | hpW
        · exact mem_union_right _ (mem_image.mpr ⟨(0, false), mem_univ _, rfl⟩)
        · exact mem_union_left _ (hsub p hpW)
      · intro p hp
        rcases mem_union.mp hp with hpD | hpO
        · exact hD_norm p hpD
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hact4_norm g]; exact hx_norm
      · intro p hp g
        rcases mem_union.mp hp with hpD | hpO
        · exact mem_union_left _ (hD_inv p hpD g)
        · rcases mem_image.mp hpO with ⟨h, _, rfl⟩
          rw [← act4_mul]
          exact mem_union_right _ (mem_image.mpr ⟨qmul g h, mem_univ _, rfl⟩)
      · intro p hp g
        rcases mem_union.mp hp with hpD | hpO
        · rw [hf'_old (act4 g p) (hD_inv p hpD g), hf'_old p hpD, hf_eq p hpD g]
        · rcases mem_image.mp hpO with ⟨h, _, rfl⟩
          rw [← act4_mul, hf'_orb, hf'_orb, act3_mul]
      · intro p hp
        rcases mem_union.mp hp with hpD | hpO
        · rw [hf'_old p hpD]; exact hf_dist p hpD
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hf'_orb g, hW_equiv x (mem_insert_self x W) g, distInf3_act3]
          exact hy_dist
      · intro p hp
        rcases mem_union.mp hp with hpD | hpO
        · rw [hf'_old p hpD]; exact hf_nz p hpD
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hf'_orb g, act3_nz_iff]; exact hy_nz
      · intro p hp q hq hne
        rcases mem_union.mp hp with hpD | hpO <;> rcases mem_union.mp hq with hqD | hqO
        · rw [hf'_old p hpD, hf'_old q hqD]; exact hf_d2 p hpD q hqD hne
        · rcases mem_image.mp hqO with ⟨g, _, rfl⟩
          rw [hf'_old p hpD, hf'_orb g]
          have h1 : det2 (f p).2 (act3 g y).2 ≠ 0 ↔
              det2 (act3 (qinv g) (f p)).2 (act3 (qinv g) (act3 g y)).2 ≠ 0 :=
            (det2_act3_ne_zero_iff (qinv g) (f p) (act3 g y)).symm
          rw [h1, act3_inv_left, ← hf_eq p hpD (qinv g)]
          rw [det2_swap]
          exact neg_ne_zero.mpr (hy_d2 (act4 (qinv g) p) (hD_inv p hpD (qinv g)))
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hf'_orb g, hf'_old q hqD]
          have h1 : det2 (act3 g y).2 (f q).2 ≠ 0 ↔
              det2 (act3 (qinv g) (act3 g y)).2 (act3 (qinv g) (f q)).2 ≠ 0 :=
            (det2_act3_ne_zero_iff (qinv g) (act3 g y) (f q)).symm
          rw [h1, act3_inv_left, ← hf_eq q hqD (qinv g)]
          exact hy_d2 (act4 (qinv g) q) (hD_inv q hqD (qinv g))
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rcases mem_image.mp hqO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hne
      · intro p hp q hq r hr hpq hpr hqr
        rcases mem_union.mp hp with hpD | hpO <;>
        rcases mem_union.mp hq with hqD | hqO <;>
        rcases mem_union.mp hr with hrD | hrO
        · rw [hf'_old p hpD, hf'_old q hqD, hf'_old r hrD]
          exact hf_d3 p hpD q hqD r hrD hpq hpr hqr
        · rcases mem_image.mp hrO with ⟨g, _, rfl⟩
          rw [hf'_old p hpD, hf'_old q hqD, hf'_orb g]
          rw [← det3_act3_ne_zero_iff (qinv g), act3_inv_left,
              ← hf_eq p hpD (qinv g), ← hf_eq q hqD (qinv g)]
          have heq : det3 (f (act4 (qinv g) p)) (f (act4 (qinv g) q)) y =
              det3 y (f (act4 (qinv g) p)) (f (act4 (qinv g) q)) := by
            unfold det3 det2; ring
          rw [heq]
          exact hy_d3 _ (hD_inv p hpD (qinv g)) _ (hD_inv q hqD (qinv g))
            (fun hs => hpq (sameOrbit_trans ⟨qinv g, rfl⟩ (sameOrbit_trans hs (sameOrbit_symm ⟨qinv g, rfl⟩))))
        · rcases mem_image.mp hqO with ⟨g, _, rfl⟩
          rw [hf'_old p hpD, hf'_orb g, hf'_old r hrD]
          rw [← det3_act3_ne_zero_iff (qinv g), act3_inv_left,
              ← hf_eq p hpD (qinv g), ← hf_eq r hrD (qinv g)]
          have heq : det3 (f (act4 (qinv g) p)) y (f (act4 (qinv g) r)) =
              -det3 y (f (act4 (qinv g) p)) (f (act4 (qinv g) r)) := by
            unfold det3 det2; ring
          rw [heq]
          exact neg_ne_zero.mpr (hy_d3 _ (hD_inv p hpD (qinv g)) _ (hD_inv r hrD (qinv g))
            (fun hs => hpr (sameOrbit_trans ⟨qinv g, rfl⟩ (sameOrbit_trans hs (sameOrbit_symm ⟨qinv g, rfl⟩)))))
        · rcases mem_image.mp hqO with ⟨g, _, rfl⟩
          rcases mem_image.mp hrO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hqr
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rw [hf'_orb g, hf'_old q hqD, hf'_old r hrD]
          rw [← det3_act3_ne_zero_iff (qinv g), act3_inv_left,
              ← hf_eq q hqD (qinv g), ← hf_eq r hrD (qinv g)]
          exact hy_d3 _ (hD_inv q hqD (qinv g)) _ (hD_inv r hrD (qinv g))
            (fun hs => hqr (sameOrbit_trans ⟨qinv g, rfl⟩ (sameOrbit_trans hs (sameOrbit_symm ⟨qinv g, rfl⟩))))
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rcases mem_image.mp hrO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hpr
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rcases mem_image.mp hqO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hpq
        · rcases mem_image.mp hpO with ⟨g, _, rfl⟩
          rcases mem_image.mp hqO with ⟨h, _, rfl⟩
          exact absurd (sameOrbit_trans (sameOrbit_symm ⟨g, rfl⟩) ⟨h, rfl⟩) hpq

end MO271972

namespace MO271972

open Finset Matrix

/-! # Quaternion Cover `ℝ⁴ \ {0} → SO(3)`, Continuity/Compactness, and Proof of `H1` -/

/-- The quadratic quaternion-to-`SO(3)` covering map on `ℝ⁴ \ {0}`. -/
noncomputable def quatToSO3 (p : R4) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := p.1.1; let b := p.1.2; let c := p.2.1; let d := p.2.2
  let r := normSq4 p
  Matrix.of ![
    ![(a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / r, 2 * (b * c - a * d) / r, 2 * (b * d + a * c) / r],
    ![2 * (b * c + a * d) / r, (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / r, 2 * (c * d - a * b) / r],
    ![2 * (b * d - a * c) / r, 2 * (c * d + a * b) / r, (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / r]
  ]

lemma quatToSO3_mem_SO3 (p : R4) (hp : normSq4 p ≠ 0) :
    quatToSO3 p ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hr : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0 := hp
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quatToSO3, normSq4, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
      field_simp [hr] <;> ring
  · rw [Matrix.det_fin_three]
    simp [quatToSO3, normSq4]
    field_simp [hr]
    ring

lemma quatToSO3_q1 (p : R4) :
    quatToSO3 (q1 p) = Matrix.of ![-(quatToSO3 p) 0, (quatToSO3 p) 1, -(quatToSO3 p) 2] := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToSO3, q1, normSq4] <;> ring

lemma quatToSO3_q2 (p : R4) :
    quatToSO3 (q2 p) = Matrix.of ![(quatToSO3 p) 0, (quatToSO3 p) 2, -(quatToSO3 p) 1] := by
  rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
  have hnorm : normSq4 (q2 ((a, b), (c, d))) = normSq4 ((a, b), (c, d)) := by
    simp only [q2, normSq4]
    ring_nf; rw [hs2]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [quatToSO3]; rw [hnorm]; simp [q2]; ring_nf; rw [hs2]; ring)

lemma quatToSO3_continuousOn :
    ContinuousOn quatToSO3 {p : R4 | normSq4 p ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_matrix
  intro i j
  change Continuous ({p : R4 | normSq4 p ≠ 0}.domRestrict (fun p => quatToSO3 p i j))
  rw [← continuousOn_iff_continuous_domRestrict]
  have hnorm_cont : Continuous normSq4 := by unfold normSq4; fun_prop
  fin_cases i <;> fin_cases j <;>
    (simp only [quatToSO3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one];
     exact Continuous.continuousOn (by fun_prop) |>.div hnorm_cont.continuousOn (fun p hp => hp))

/-- Coordinate change `ℝ³ → ℝ × (ℝ × ℝ)` diagonalizing the `D₄`-action. -/
def coordY (v : Fin 3 → ℝ) : R3 := (v 0, (v 1 + v 2, v 1 - v 2))

lemma coordY_continuous : Continuous coordY := by
  unfold coordY; fun_prop

lemma coordY_eq_zero_iff (v : Fin 3 → ℝ) : coordY v = (0, (0, 0)) ↔ v = 0 := by
  constructor
  · intro h
    unfold coordY at h
    simp only [Prod.mk.injEq] at h
    funext i; fin_cases i <;> simp <;> linarith [h.1, h.2.1, h.2.2]
  · intro h; subst h; simp [coordY]

lemma coordY_g1 (v : Fin 3 → ℝ) :
    coordY ![v 0, -v 2, -v 1] = g1_3 (coordY v) := by
  simp [coordY, g1_3, g1_2]
  ring

lemma coordY_g2 (v : Fin 3 → ℝ) :
    coordY ![-v 0, v 2, -v 1] = g2_3 (coordY v) := by
  simp [coordY, g2_3, g2_2]
  constructor <;> ring

/-! ### Compact Parameter Domain `K3 ⊂ ℝ × (ℝ × ℝ)` for Each Sector of `P₀` -/

def K3 : Set R3 :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧ x.2.1 + x.2.2 ≤ 1}

lemma isCompact_K3 : IsCompact K3 := by
  let B : Set R3 :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : K3 ⊆ B := by
    intro x hx
    rcases hx with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩
  have hclosed : IsClosed K3 := by
    have h1 : IsClosed {x : R3 | 0 ≤ x.1} := isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {x : R3 | x.1 ≤ 1} := isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {x : R3 | 0 ≤ x.2.1} := isClosed_le continuous_const (by fun_prop)
    have h4 : IsClosed {x : R3 | 0 ≤ x.2.2} := isClosed_le continuous_const (by fun_prop)
    have h5 : IsClosed {x : R3 | x.2.1 + x.2.2 ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  exact hB.of_isClosed_subset hclosed hsub

lemma K3_nonempty : K3.Nonempty :=
  ⟨(0, (0, 0)), by norm_num [K3]⟩

lemma ptC_sector_continuous (k : Fin 8) :
    Continuous (fun x : R3 => ptC k x.1 x.2.1 x.2.2) := by
  unfold ptC; fun_prop

lemma dist_eq_distInf3 (a b : R3) : dist a b = distInf3 a b := by
  simp only [Prod.dist_eq, Real.dist_eq, distInf3]

/-! ### Helper: Strictly Signed Coordinate Prevents `0 ∈ conv(a, b, c, d)` -/

lemma conv4_pos_ne_zero {a b c d la lb lc ld : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hlc : 0 ≤ lc) (hld : 0 ≤ ld)
    (hsum : la + lb + lc + ld = 1) :
    la * a + lb * b + lc * c + ld * d ≠ 0 := by
  let m := min (min a b) (min c d)
  have hm_pos : 0 < m := lt_min (lt_min ha hb) (lt_min hc hd)
  have hma : m ≤ a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmb : m ≤ b := le_trans (min_le_left _ _) (min_le_right _ _)
  have hmc : m ≤ c := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmd : m ≤ d := le_trans (min_le_right _ _) (min_le_right _ _)
  have hge : m ≤ la * a + lb * b + lc * c + ld * d := by nlinarith
  linarith

lemma not_zero_in_conv4 {a b c d : R3} {y0 : R3} {ε : ℝ}
    (h0 : ε ≤ distInf3 y0 (0, (0, 0)))
    (ha : distInf3 a y0 < ε) (hb : distInf3 b y0 < ε)
    (hc : distInf3 c y0 < ε) (hd : distInf3 d y0 < ε) :
    ¬∃ la lb lc ld : ℝ, 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧ 0 ≤ ld ∧
      la + lb + lc + ld = 1 ∧
      la * a.1 + lb * b.1 + lc * c.1 + ld * d.1 = 0 ∧
      la * a.2.1 + lb * b.2.1 + lc * c.2.1 + ld * d.2.1 = 0 ∧
      la * a.2.2 + lb * b.2.2 + lc * c.2.2 + ld * d.2.2 = 0 := by
  rintro ⟨la, lb, lc, ld, hla, hlb, hlc, hld, hsum, hx1, hx2, hx3⟩
  have hmax : ε ≤ |y0.1| ∨ ε ≤ |y0.2.1| ∨ ε ≤ |y0.2.2| := by
    unfold distInf3 at h0; simp only [sub_zero] at h0
    rcases le_max_iff.mp h0 with h | h
    · exact Or.inl h
    · rcases le_max_iff.mp h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  have h1 : ∀ z : R3, distInf3 z y0 < ε → |z.1 - y0.1| < ε := fun z hz =>
    lt_of_le_of_lt (le_max_left _ _) hz
  have h2 : ∀ z : R3, distInf3 z y0 < ε → |z.2.1 - y0.2.1| < ε := fun z hz =>
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have h3 : ∀ z : R3, distInf3 z y0 < ε → |z.2.2 - y0.2.2| < ε := fun z hz =>
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  rcases hmax with hm | hm | hm
  · have ha1 := abs_lt.mp (h1 a ha); have hb1 := abs_lt.mp (h1 b hb)
    have hc1 := abs_lt.mp (h1 c hc); have hd1 := abs_lt.mp (h1 d hd)
    rcases le_or_gt 0 y0.1 with hy | hy
    · rw [abs_of_nonneg hy] at hm
      exact conv4_pos_ne_zero (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum hx1
    · rw [abs_of_neg hy] at hm
      exact conv4_pos_ne_zero (a := -a.1) (b := -b.1) (c := -c.1) (d := -d.1)
        (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum (by linarith)
  · have ha2 := abs_lt.mp (h2 a ha); have hb2 := abs_lt.mp (h2 b hb)
    have hc2 := abs_lt.mp (h2 c hc); have hd2 := abs_lt.mp (h2 d hd)
    rcases le_or_gt 0 y0.2.1 with hy | hy
    · rw [abs_of_nonneg hy] at hm
      exact conv4_pos_ne_zero (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum hx2
    · rw [abs_of_neg hy] at hm
      exact conv4_pos_ne_zero (a := -a.2.1) (b := -b.2.1) (c := -c.2.1) (d := -d.2.1)
        (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum (by linarith)
  · have ha3 := abs_lt.mp (h3 a ha); have hb3 := abs_lt.mp (h3 b hb)
    have hc3 := abs_lt.mp (h3 c hc); have hd3 := abs_lt.mp (h3 d hd)
    rcases le_or_gt 0 y0.2.2 with hy | hy
    · rw [abs_of_nonneg hy] at hm
      exact conv4_pos_ne_zero (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum hx3
    · rw [abs_of_neg hy] at hm
      exact conv4_pos_ne_zero (a := -a.2.2) (b := -b.2.2) (c := -c.2.2) (d := -d.2.2)
        (by linarith) (by linarith) (by linarith) (by linarith) hla hlb hlc hld hsum (by linarith)

/-! ### Main Theorem `H1` -/

set_option maxHeartbeats 1000000 in
theorem main_H1 :
    ∀ F : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ),
      ContinuousOn F (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) →
      (∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        F (Matrix.of ![-U 0, U 1, -U 2]) = ![F U 0, -F U 2, -F U 1]) →
      (∀ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        F (Matrix.of ![U 0, U 2, -U 1]) = ![-F U 0, F U 2, -F U 1]) →
      ∃ U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, F U = 0 := by
  intro F hF_cont hF_g1 hF_g2
  by_contra hno_zero
  push Not at hno_zero
  -- Define pulled-back map `Φ : R4 → R3` and per-sector `Ψ : Fin 8 → R3 → R3`.
  let Φ : R4 → R3 := fun p => coordY (F (quatToSO3 p))
  let Ψ : Fin 8 → R3 → R3 := fun k x => Φ (ptC k x.1 x.2.1 x.2.2)
  -- Equivariance of `Φ` under `Q16` on `{p | normSq4 p ≠ 0}`:
  have hΦ_q1 : ∀ p : R4, normSq4 p ≠ 0 → Φ (q1 p) = g1_3 (Φ p) := by
    intro p hp
    dsimp only [Φ]
    rw [quatToSO3_q1, hF_g1 _ (quatToSO3_mem_SO3 p hp), coordY_g1]
  have hΦ_q2 : ∀ p : R4, normSq4 p ≠ 0 → Φ (q2 p) = g2_3 (Φ p) := by
    intro p hp
    dsimp only [Φ]
    rw [quatToSO3_q2, hF_g2 _ (quatToSO3_mem_SO3 p hp), coordY_g2]
  have hnorm_q2Pow : ∀ (a : Fin 8) (p : R4), normSq4 (q2Pow a p) = normSq4 p := by
    intro a p
    rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩
    have hs2 : s2 ^ 2 = 1 / 2 := by rw [sq]; exact s2_sq
    fin_cases a <;> simp only [q2Pow, q2, normSq4] <;> ring_nf <;> (try rw [hs2]) <;> ring
  have hΦ_q2Pow : ∀ (a : Fin 8) (p : R4), normSq4 p ≠ 0 → Φ (q2Pow a p) = g2Pow3 a (Φ p) := by
    intro a
    induction a using Fin.induction with
    | zero => intro p _; rfl
    | succ k ih =>
      intro p hp
      have hk : k.succ = k.castSucc + 1 := by fin_cases k <;> decide
      rw [hk, ← q2Pow_step, hΦ_q2 _ (by rw [hnorm_q2Pow]; exact hp), ih p hp]
      have hstep : ∀ (m : Fin 8) (y : R3), g2_3 (g2Pow3 m y) = g2Pow3 (m + 1) y := by
        intro m y
        simpa [g2Pow3] using g2Pow3_add 1 m y |>.trans (by congr 1; abel)
      exact hstep k.castSucc (Φ p)
  have hΦ_equiv : ∀ p : R4, normSq4 p ≠ 0 → ∀ g : Q16, Φ (act4 g p) = act3 g (Φ p) := by
    intro p hp g
    rcases g with ⟨a, b⟩
    cases b
    · simp only [act4, act3, Bool.false_eq_true, ↓reduceIte]
      exact hΦ_q2Pow a p hp
    · simp only [act4, act3, ↓reduceIte]
      have hnorm_q1 : normSq4 (q1 p) = normSq4 p := by
        rcases p with ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩; simp [q1, normSq4]; ring
      rw [hΦ_q2Pow a (q1 p) (by rw [hnorm_q1]; exact hp), hΦ_q1 p hp]
  -- Continuity of `Ψ k` on compact `K3` for each `k : Fin 8`:
  have hK3_norm : ∀ (k : Fin 8), ∀ x ∈ K3, 1 / 2 ≤ normSq4 (ptC k x.1 x.2.1 x.2.2) :=
    fun k x hx => ptC_normSq4_ge k hx.1 hx.2.1
  have hΨ_cont : ∀ k : Fin 8, ContinuousOn (Ψ k) K3 := by
    intro k
    have hpt_maps : Set.MapsTo (fun x : R3 => ptC k x.1 x.2.1 x.2.2) K3
        {p : R4 | normSq4 p ≠ 0} := fun x hx => ne_of_gt (by linarith [hK3_norm k x hx])
    have hq_cont : ContinuousOn (fun x : R3 => quatToSO3 (ptC k x.1 x.2.1 x.2.2)) K3 :=
      quatToSO3_continuousOn.comp (ptC_sector_continuous k).continuousOn hpt_maps
    have hq_maps : Set.MapsTo (fun x : R3 => quatToSO3 (ptC k x.1 x.2.1 x.2.2)) K3
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) :=
      fun x hx => quatToSO3_mem_SO3 _ (hpt_maps hx)
    exact coordY_continuous.continuousOn.comp (hF_cont.comp hq_cont hq_maps) (Set.mapsTo_univ _ _)
  -- Minimum `ε > 0` of `dist (Ψ k x) 0` over all `k : Fin 8` and `x ∈ K3`:
  have hsec_min : ∀ k : Fin 8, ∃ εk > 0, ∀ x ∈ K3, εk ≤ distInf3 (Ψ k x) (0, (0, 0)) := by
    intro k
    have hnorm_cont : ContinuousOn (fun x : R3 => dist (Ψ k x) (0, (0, 0))) K3 :=
      (continuous_id.dist continuous_const).continuousOn.comp (hΨ_cont k) (Set.mapsTo_univ _ _)
    obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_K3.exists_isMinOn K3_nonempty hnorm_cont
    refine ⟨dist (Ψ k xmin) (0, (0, 0)), ?_, fun x hx => ?_⟩
    · rw [gt_iff_lt, dist_pos]
      intro h0
      have hF0 := (coordY_eq_zero_iff _).mp h0
      exact hno_zero _ (quatToSO3_mem_SO3 _ (ne_of_gt (by linarith [hK3_norm k xmin hxmin_mem]))) hF0
    · rw [← dist_eq_distInf3]; exact hxmin hx
  choose εk hεk_pos hεk_ge using hsec_min
  let ε : ℝ := (univ : Finset (Fin 8)).inf' ⟨0, mem_univ 0⟩ εk
  have hε_pos : 0 < ε := (lt_inf'_iff _).mpr (fun k _ => hεk_pos k)
  have hΨ_ge : ∀ (k : Fin 8), ∀ x ∈ K3, ε ≤ distInf3 (Ψ k x) (0, (0, 0)) :=
    fun k x hx => le_trans (inf'_le εk (mem_univ k)) (hεk_ge k x hx)
  -- Uniform continuity of `Ψ k` on `K3` for each `k : Fin 8` gives a common `δ > 0`:
  have hsec_uc : ∀ k : Fin 8, ∃ δk > 0,
      ∀ x ∈ K3, ∀ y ∈ K3, dist x y < δk → distInf3 (Ψ k x) (Ψ k y) < ε / 4 := by
    intro k
    have huc := isCompact_K3.uniformContinuousOn_of_continuous (hΨ_cont k)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δk, hδk_pos, hδk⟩ := huc (ε / 4) (by linarith)
    exact ⟨δk, hδk_pos, fun x hx y hy hxy => by rw [← dist_eq_distInf3]; exact hδk x hx y hy hxy⟩
  choose δk hδk_pos hδk using hsec_uc
  let δ : ℝ := (univ : Finset (Fin 8)).inf' ⟨0, mem_univ 0⟩ δk
  have hδ_pos : 0 < δ := (lt_inf'_iff _).mpr (fun k _ => hδk_pos k)
  have hδ : ∀ (k : Fin 8), ∀ x ∈ K3, ∀ y ∈ K3, dist x y < δ → distInf3 (Ψ k x) (Ψ k y) < ε / 4 :=
    fun k x hx y hy hxy => hδk k x hx y hy (lt_of_lt_of_le hxy (inf'_le δk (mem_univ k)))
  -- Pick `N ≥ 10` with `1 / N < δ`:
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 10 (1 / δ))
  have hN10 : 10 ≤ N := by
    have : (10 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast this.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinv_lt_δ : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [div_lt_iff₀ hNpos]
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  -- Collect all grid points into a `Finset R4`:
  let idxSet : Finset (Fin 8 × ℕ × ℕ × ℕ) :=
    (univ : Finset (Fin 8)) ×ˢ (range (N + 1) ×ˢ (range (N + 1) ×ˢ range (N + 1)))
  let V : Finset R4 := idxSet.image (fun idx => pt N idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
  have hpt_mem_V : ∀ k : Fin 8, ∀ h ≤ N, ∀ i ≤ N, ∀ j ≤ N, pt N k h i j ∈ V := by
    intro k h hh i hi j hj
    refine mem_image.mpr ⟨(k, h, i, j), ?_, rfl⟩
    simp only [idxSet, mem_product, mem_univ, mem_range, true_and]
    exact ⟨by omega, by omega, by omega⟩
  have hV_norm : ∀ p ∈ V, 1 / 2 ≤ normSq4 p := by
    intro p hp
    rcases mem_image.mp hp with ⟨⟨k, h, i, j⟩, hidx, rfl⟩
    simp only [idxSet, mem_product, mem_univ, mem_range, true_and] at hidx
    exact ptC_normSq4_ge k (div_nonneg (Nat.cast_nonneg _) hNpos.le)
      ((div_le_one hNpos).mpr (by exact_mod_cast (by omega : h ≤ N)))
  have hΦ_equiv_V : ∀ p ∈ V, ∀ g : Q16, Φ (act4 g p) = act3 g (Φ p) :=
    fun p hp g => hΦ_equiv p (ne_of_gt (by linarith [hV_norm p hp])) g
  -- Apply equivariant generic perturbation with bound `ε / 4`:
  obtain ⟨f, hf_eq, hf_dist, hf_nz, hf_d2, hf_d3⟩ :=
    exists_equivariant_perturbation V hV_norm Φ hΦ_equiv_V (ε / 4) (by linarith)
  let Y : Fin 8 → ℕ → ℕ → ℕ → R3 := fun k h i j => f (pt N k h i j)
  -- Helper: any grid point `(h, i, j)` with `h ≤ N, i + j ≤ N` lies in `K3`.
  have hgrid_K3 : ∀ h ≤ N, ∀ i j, i + j ≤ N →
      ((((h : ℝ) / N, ((i : ℝ) / N, (j : ℝ) / N))) : R3) ∈ K3 := by
    intro h hh i j hij
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
            (div_le_one hNpos).mpr (by exact_mod_cast hh),
            div_nonneg (Nat.cast_nonneg _) hNpos.le,
            div_nonneg (Nat.cast_nonneg _) hNpos.le, ?_⟩
    rw [← add_div, div_le_one hNpos]
    exact_mod_cast hij
  -- Helper: any two grid points in the same cell have `distInf3 (Φ p1) (Φ p2) < ε / 4`.
  have hcell_Φ : ∀ k : Fin 8, ∀ h1 i1 j1 h2 i2 j2 : ℕ,
      h1 ≤ N → i1 + j1 ≤ N → h2 ≤ N → i2 + j2 ≤ N →
      |(h1 : ℝ) - h2| ≤ 1 → |(i1 : ℝ) - i2| ≤ 1 → |(j1 : ℝ) - j2| ≤ 1 →
      distInf3 (Φ (pt N k h1 i1 j1)) (Φ (pt N k h2 i2 j2)) < ε / 4 := by
    intro k h1 i1 j1 h2 i2 j2 hh1 hij1 hh2 hij2 hdh hdi hdj
    let x1 : R3 := ((h1 : ℝ) / N, ((i1 : ℝ) / N, (j1 : ℝ) / N))
    let x2 : R3 := ((h2 : ℝ) / N, ((i2 : ℝ) / N, (j2 : ℝ) / N))
    have hdist_x : dist x1 x2 < δ := by
      have hd1 : |(h1 : ℝ) / N - (h2 : ℝ) / N| ≤ 1 / N := by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right hdh hNpos.le
      have hd2 : |(i1 : ℝ) / N - (i2 : ℝ) / N| ≤ 1 / N := by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right hdi hNpos.le
      have hd3 : |(j1 : ℝ) / N - (j2 : ℝ) / N| ≤ 1 / N := by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right hdj hNpos.le
      have hle : dist x1 x2 ≤ 1 / N := by
        simp only [x1, x2, Prod.dist_eq, Real.dist_eq]
        exact max_le hd1 (max_le hd2 hd3)
      exact lt_of_le_of_lt hle hinv_lt_δ
    exact hδ k x1 (hgrid_K3 h1 hh1 i1 j1 hij1) x2 (hgrid_K3 h2 hh2 i2 j2 hij2) hdist_x
  -- Helper: any 4 distinct vertices in the same cell satisfy the 3D mod-2 tetrahedron lemma!
  have htetra : ∀ k : Fin 8,
      ∀ h0 i0 j0 h1 i1 j1 h2 i2 j2 h3 i3 j3 : ℕ,
      h0 ≤ N → i0 + j0 ≤ N → h1 ≤ N → i1 + j1 ≤ N → h2 ≤ N → i2 + j2 ≤ N → h3 ≤ N → i3 + j3 ≤ N →
      |(h1 : ℝ) - h0| ≤ 1 → |(i1 : ℝ) - i0| ≤ 1 → |(j1 : ℝ) - j0| ≤ 1 →
      |(h2 : ℝ) - h0| ≤ 1 → |(i2 : ℝ) - i0| ≤ 1 → |(j2 : ℝ) - j0| ≤ 1 →
      |(h3 : ℝ) - h0| ≤ 1 → |(i3 : ℝ) - i0| ≤ 1 → |(j3 : ℝ) - j0| ≤ 1 →
      |(h2 : ℝ) - h1| ≤ 1 → |(i2 : ℝ) - i1| ≤ 1 → |(j2 : ℝ) - j1| ≤ 1 →
      |(h3 : ℝ) - h1| ≤ 1 → |(i3 : ℝ) - i1| ≤ 1 → |(j3 : ℝ) - j1| ≤ 1 →
      |(h3 : ℝ) - h2| ≤ 1 → |(i3 : ℝ) - i2| ≤ 1 → |(j3 : ℝ) - j2| ≤ 1 →
      (h0, i0, j0) ≠ (h1, i1, j1) → (h0, i0, j0) ≠ (h2, i2, j2) → (h0, i0, j0) ≠ (h3, i3, j3) →
      (h1, i1, j1) ≠ (h2, i2, j2) → (h1, i1, j1) ≠ (h3, i3, j3) → (h2, i2, j2) ≠ (h3, i3, j3) →
      hitsRay3 (Y k h1 i1 j1) (Y k h2 i2 j2) (Y k h3 i3 j3) +
      hitsRay3 (Y k h0 i0 j0) (Y k h2 i2 j2) (Y k h3 i3 j3) +
      hitsRay3 (Y k h0 i0 j0) (Y k h1 i1 j1) (Y k h3 i3 j3) +
      hitsRay3 (Y k h0 i0 j0) (Y k h1 i1 j1) (Y k h2 i2 j2) = 0 := by
    intro k h0 i0 j0 h1 i1 j1 h2 i2 j2 h3 i3 j3
      hh0 hij0 hh1 hij1 hh2 hij2 hh3 hij3
      dh10 di10 dj10 dh20 di20 dj20 dh30 di30 dj30
      dh21 di21 dj21 dh31 di31 dj31 dh32 di32 dj32
      n01 n02 n03 n12 n13 n23
    have m0 : pt N k h0 i0 j0 ∈ V := hpt_mem_V k h0 hh0 i0 (by omega) j0 (by omega)
    have m1 : pt N k h1 i1 j1 ∈ V := hpt_mem_V k h1 hh1 i1 (by omega) j1 (by omega)
    have m2 : pt N k h2 i2 j2 ∈ V := hpt_mem_V k h2 hh2 i2 (by omega) j2 (by omega)
    have m3 : pt N k h3 i3 j3 ∈ V := hpt_mem_V k h3 hh3 i3 (by omega) j3 (by omega)
    have o01 : ¬SameOrbit (pt N k h0 i0 j0) (pt N k h1 i1 j1) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh0 hh1 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n01 g hg
    have o02 : ¬SameOrbit (pt N k h0 i0 j0) (pt N k h2 i2 j2) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh0 hh2 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n02 g hg
    have o03 : ¬SameOrbit (pt N k h0 i0 j0) (pt N k h3 i3 j3) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh0 hh3 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n03 g hg
    have o12 : ¬SameOrbit (pt N k h1 i1 j1) (pt N k h2 i2 j2) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh1 hh2 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n12 g hg
    have o13 : ¬SameOrbit (pt N k h1 i1 j1) (pt N k h3 i3 j3) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh1 hh3 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n13 g hg
    have o23 : ¬SameOrbit (pt N k h2 i2 j2) (pt N k h3 i3 j3) := fun ⟨g, hg⟩ =>
      pt_not_same_orbit N hN10 k hh2 hh3 (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
        (by rwa [abs_sub_comm]) n23 g hg
    apply tetra_hitsRay3_sum_zero
    · intro w0 w1 w2 w3 hw0 hw1 hw2 hw3 hsum ⟨hx1, hx2, hx3⟩
      refine not_zero_in_conv4 (a := Y k h0 i0 j0) (b := Y k h1 i1 j1) (c := Y k h2 i2 j2)
        (d := Y k h3 i3 j3) (y0 := Φ (pt N k h0 i0 j0)) (ε := ε) ?_ ?_ ?_ ?_ ?_
        ⟨w0, w1, w2, w3, hw0, hw1, hw2, hw3, hsum, hx1, hx2, hx3⟩
      · exact hΨ_ge k ((h0 : ℝ) / N, ((i0 : ℝ) / N, (j0 : ℝ) / N)) (hgrid_K3 h0 hh0 i0 j0 hij0)
      · exact lt_trans (hf_dist _ m0) (by linarith)
      · exact lt_of_le_of_lt (distInf3_triangle _ (Φ (pt N k h1 i1 j1)) _)
          (by linarith [hf_dist _ m1, hcell_Φ k h1 i1 j1 h0 i0 j0 hh1 hij1 hh0 hij0 dh10 di10 dj10])
      · exact lt_of_le_of_lt (distInf3_triangle _ (Φ (pt N k h2 i2 j2)) _)
          (by linarith [hf_dist _ m2, hcell_Φ k h2 i2 j2 h0 i0 j0 hh2 hij2 hh0 hij0 dh20 di20 dj20])
      · exact lt_of_le_of_lt (distInf3_triangle _ (Φ (pt N k h3 i3 j3)) _)
          (by linarith [hf_dist _ m3, hcell_Φ k h3 i3 j3 h0 i0 j0 hh3 hij3 hh0 hij0 dh30 di30 dj30])
    · exact hf_d2 _ m0 _ m1 o01
    · exact hf_d2 _ m0 _ m2 o02
    · exact hf_d2 _ m0 _ m3 o03
    · exact hf_d2 _ m1 _ m2 o12
    · exact hf_d2 _ m1 _ m3 o13
    · exact hf_d2 _ m2 _ m3 o23
    · exact hf_d3 _ m1 _ m2 _ m3 o12 o13 o23
    · exact hf_d3 _ m0 _ m2 _ m3 o02 o03 o23
    · exact hf_d3 _ m0 _ m1 _ m3 o01 o03 o13
    · exact hf_d3 _ m0 _ m1 _ m2 o01 o02 o12
  -- Helper for `|(a : ℝ) - b| ≤ 1` from `Nat` bounds:
  have hnat_abs1 : ∀ a b : ℕ, a ≤ b + 1 → b ≤ a + 1 → |(a : ℝ) - b| ≤ 1 := by
    intro a b h1 h2
    rw [abs_le]
    have h1' : (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast h1
    have h2' : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast h2
    constructor <;> linarith
  -- Now invoke `grid_contradiction`!
  apply grid_contradiction N Y
  · -- hray
    intro k h r _ _
    dsimp only [Y]; rw [pt_ray]
  · -- hcap
    intro k i j hij
    dsimp only [Y]
    rw [pt_cap N (by omega) k i j,
        hf_eq _ (hpt_mem_V (k + 1) N (le_refl N) i (by omega) j (by omega)) (1, false)]
    rfl
  · -- hlat
    intro k h t hh ht
    dsimp only [Y]
    rw [pt_lat N (by omega) k h t hh ht,
        hf_eq _ (hpt_mem_V ⟨k.val, by omega⟩ h hh (N - t) (by omega) t ht) (⟨3 - k.val, by omega⟩, true),
        act3_lat]
  · -- hprism_up
    intro k h hh i hi j hj
    apply prism_boundary_eq
    · exact htetra k h i j h (i + 1) j h i (j + 1) (h + 1) i (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
    · exact htetra k h i j h (i + 1) j (h + 1) (i + 1) j (h + 1) i (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
    · exact htetra k h i j (h + 1) i j (h + 1) (i + 1) j (h + 1) i (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
  · -- hprism_dn
    intro k h hh i hi j hj
    apply prism_boundary_eq
    · exact htetra k h (i + 1) j h i (j + 1) h (i + 1) (j + 1) (h + 1) (i + 1) (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
    · exact htetra k h (i + 1) j h i (j + 1) (h + 1) i (j + 1) (h + 1) (i + 1) (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
    · exact htetra k h (i + 1) j (h + 1) (i + 1) j (h + 1) i (j + 1) (h + 1) (i + 1) (j + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
        (by intro e; simp at e) (by intro e; simp at e) (by intro e; simp at e)
  · -- hd3_top_up
    intro k i hi j hj
    exact hf_d3 _ (hpt_mem_V k N (le_refl N) i (by omega) j (by omega))
                _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
                _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- hd3_top_dn
    intro k i hi j hj
    exact hf_d3 _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
                _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
                _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) (j + 1) (by omega))
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
      (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
        (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
        (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- hd3_lat
    intro k _ h hh t ht
    constructor
    · exact hf_d3 _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k h (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d3 _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- hv_nz
    intro k h hh i j hij
    exact hf_nz _ (hpt_mem_V k h hh i (by omega) j (by omega))
  · -- he_top_up
    intro k i hi j hj
    refine ⟨?_, ?_, ?_⟩
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) i (by omega) j (by omega))
                  _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
                  _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
                  _ (hpt_mem_V k N (le_refl N) i (by omega) j (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- he_top_dn
    intro k i hi j hj
    refine ⟨?_, ?_, ?_⟩
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
                  _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) i (by omega) (j + 1) (by omega))
                  _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) (j + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) (j + 1) (by omega))
                  _ (hpt_mem_V k N (le_refl N) (i + 1) (by omega) j (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (le_refl N) (le_refl N)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
  · -- he_lat
    intro k _ h hh t ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hf_d2 _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k h (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k h (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
                  _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k h (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t) (by omega) t (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)
    · exact hf_d2 _ (hpt_mem_V k (h + 1) (by omega) (N - t) (by omega) t (by omega))
                  _ (hpt_mem_V k (h + 1) (by omega) (N - t - 1) (by omega) (t + 1) (by omega))
        (fun ⟨g, hg⟩ => pt_not_same_orbit N hN10 k (by omega) (by omega)
          (hnat_abs1 _ _ (by omega) (by omega)) (hnat_abs1 _ _ (by omega) (by omega))
          (hnat_abs1 _ _ (by omega) (by omega)) (by intro e; simp at e) g hg)


end MO271972
theorem OMA.solution : OMA.R_mo_271972_R1.H1 :=
  MO271972.main_H1
