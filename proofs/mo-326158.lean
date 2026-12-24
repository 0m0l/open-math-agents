import OMAStatements.S_mo_326158
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_326158

namespace OMA.X326

variable {K : Type} [Field K]

@[simp] theorem mul_a' (g h : GL2 K) : (g * h).a = g.a * h.a + g.b * h.c := rfl
@[simp] theorem mul_b' (g h : GL2 K) : (g * h).b = g.a * h.b + g.b * h.d := rfl
@[simp] theorem mul_c' (g h : GL2 K) : (g * h).c = g.c * h.a + g.d * h.c := rfl
@[simp] theorem mul_d' (g h : GL2 K) : (g * h).d = g.c * h.b + g.d * h.d := rfl
@[simp] theorem inv_a' (g : GL2 K) : (g⁻¹).a = g.d / (g.a * g.d - g.b * g.c) := rfl
@[simp] theorem inv_b' (g : GL2 K) : (g⁻¹).b = -g.b / (g.a * g.d - g.b * g.c) := rfl
@[simp] theorem inv_c' (g : GL2 K) : (g⁻¹).c = -g.c / (g.a * g.d - g.b * g.c) := rfl
@[simp] theorem inv_d' (g : GL2 K) : (g⁻¹).d = g.a / (g.a * g.d - g.b * g.c) := rfl

theorem gl_ext {g h : GL2 K} (h1 : g.a = h.a) (h2 : g.b = h.b) (h3 : g.c = h.c) (h4 : g.d = h.d) :
    g = h := by
  obtain ⟨a, b, c, d, _⟩ := g
  obtain ⟨a', b', c', d', _⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem det_ne (g : GL2 K) : g.a * g.d - g.b * g.c ≠ 0 := g.det_ne_zero

theorem isConj_of_mul {g₁ g₂ h : GL2 K} (e : h * g₁ = g₂ * h) : GL2.IsConj g₁ g₂ :=
  ⟨h, by rw [e, mul_inv_cancel_right]⟩

theorem isConj_symm {g₁ g₂ : GL2 K} (h : GL2.IsConj g₁ g₂) : GL2.IsConj g₂ g₁ :=
  (GL2.conjSetoid K).iseqv.symm h

theorem isConj_trans {g₁ g₂ g₃ : GL2 K} (h : GL2.IsConj g₁ g₂) (h' : GL2.IsConj g₂ g₃) :
    GL2.IsConj g₁ g₃ :=
  (GL2.conjSetoid K).iseqv.trans h h'

theorem conj_tr {g h : GL2 K} : (h * g * h⁻¹).tr = g.tr := by
  have := det_ne h
  simp only [GL2.tr, mul_a', mul_b', mul_c', mul_d', inv_a', inv_b', inv_c', inv_d']
  field_simp
  ring

theorem conj_det {g h : GL2 K} : (h * g * h⁻¹).det = g.det := by
  have := det_ne h
  simp only [GL2.det, mul_a', mul_b', mul_c', mul_d', inv_a', inv_b', inv_c', inv_d']
  field_simp
  ring

theorem scalar_comm {s : GL2 K} (hs : GL2.IsScalar s) (h : GL2 K) : h * s = s * h := by
  obtain ⟨hb, hc, ha⟩ := hs
  apply gl_ext <;> simp only [mul_a', mul_b', mul_c', mul_d', hb, hc, ha] <;> ring

theorem conj_scalar {s h : GL2 K} (hs : GL2.IsScalar s) : h * s * h⁻¹ = s := by
  rw [scalar_comm hs, mul_inv_cancel_right]

/-- companion matrix -/
def comp (g : GL2 K) : GL2 K :=
  ⟨0, -g.det, 1, g.tr, by
    have := det_ne g
    simp only [GL2.det]
    intro h; apply this; linear_combination h⟩

theorem comp_tr (g : GL2 K) : (comp g).tr = g.tr := by simp [comp, GL2.tr]
theorem comp_det (g : GL2 K) : (comp g).det = g.det := by simp [comp, GL2.det]

theorem comp_conj_aux (g : GL2 K) (p r : K)
    (hP : p * (g.c * p + g.d * r) - (g.a * p + g.b * r) * r ≠ 0) :
    GL2.IsConj (comp g) g := by
  let P : GL2 K := ⟨p, g.a * p + g.b * r, r, g.c * p + g.d * r, hP⟩
  apply isConj_of_mul (h := P)
  apply gl_ext <;> simp only [P, comp, mul_a', mul_b', mul_c', mul_d', GL2.det, GL2.tr] <;> ring

theorem comp_conj (g : GL2 K) (hg : ¬ GL2.IsScalar g) : GL2.IsConj (comp g) g := by
  by_cases hc : g.c = 0
  · by_cases hb : g.b = 0
    · have had : g.a ≠ g.d := fun h => hg ⟨hb, hc, h⟩
      apply comp_conj_aux g 1 1
      rw [hb, hc]
      intro h; apply had; linear_combination -h
    · apply comp_conj_aux g 0 1
      rw [hc]
      intro h; apply hb; linear_combination -h
  · apply comp_conj_aux g 1 0
    intro h; apply hc; linear_combination h

theorem comp_eq {g₁ g₂ : GL2 K} (ht : g₁.tr = g₂.tr) (hd : g₁.det = g₂.det) :
    comp g₁ = comp g₂ := by
  apply gl_ext <;> simp [comp, ht, hd]

theorem conj_crit (g₁ g₂ : GL2 K) :
    GL2.IsConj g₁ g₂ ↔
      g₁.tr = g₂.tr ∧ g₁.det = g₂.det ∧ (GL2.IsScalar g₁ ↔ GL2.IsScalar g₂) := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨conj_tr.symm, conj_det.symm, ?_, ?_⟩
    · intro hs; rw [conj_scalar hs]; exact hs
    · intro hs
      have e : g₁ = h⁻¹ * (h * g₁ * h⁻¹) * h⁻¹⁻¹ := by group
      rw [e, conj_scalar hs]; exact hs
  · rintro ⟨ht, hd, hs⟩
    by_cases h1 : GL2.IsScalar g₁
    · have h2 := hs.mp h1
      obtain ⟨b1, c1, a1⟩ := h1
      obtain ⟨b2, c2, a2⟩ := h2
      have e1 : g₁.a + g₁.a = g₂.a + g₂.a := by
        have := ht; simp only [GL2.tr] at this; rw [← a1, ← a2] at this; exact this
      have e2 : g₁.a * g₁.a = g₂.a * g₂.a := by
        have := hd; simp only [GL2.det] at this; rw [← a1, ← a2, b1, b2] at this
        linear_combination this
      have e3 : (g₁.a - g₂.a) ^ 2 = 0 := by linear_combination e2 - g₂.a * e1
      have e4 : g₁.a = g₂.a := sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3)
      have : g₁ = g₂ := gl_ext e4 (by rw [b1, b2]) (by rw [c1, c2]) (by rw [← a1, ← a2, e4])
      rw [this]; exact (GL2.conjSetoid K).iseqv.refl _
    · have h2 : ¬ GL2.IsScalar g₂ := fun h => h1 (hs.mpr h)
      have := comp_conj g₁ h1
      rw [comp_eq ht hd] at this
      exact isConj_trans (isConj_symm this) (comp_conj g₂ h2)

theorem sq_sub_eq_zero {x y : K} (h : (x - y) ^ 2 = 0) : x = y :=
  sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)

theorem charPoly_eq (g : GL2 K) (x : K) : g.charPoly x = x ^ 2 - g.tr * x + g.det := rfl

theorem partition (g : GL2 K) :
    (GL2.IsScalar g ∨ GL2.IsJordan g ∨ GL2.IsSplitReg g ∨ GL2.IsElliptic g) ∧
        ¬ (GL2.IsScalar g ∧ GL2.IsJordan g) ∧
        ¬ (GL2.IsScalar g ∧ GL2.IsSplitReg g) ∧
        ¬ (GL2.IsScalar g ∧ GL2.IsElliptic g) ∧
        ¬ (GL2.IsJordan g ∧ GL2.IsSplitReg g) ∧
        ¬ (GL2.IsJordan g ∧ GL2.IsElliptic g) ∧
        ¬ (GL2.IsSplitReg g ∧ GL2.IsElliptic g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hs : GL2.IsScalar g
    · exact Or.inl hs
    · right
      by_cases he : GL2.IsElliptic g
      · exact Or.inr (Or.inr he)
      · simp only [GL2.IsElliptic, not_forall, not_not] at he
        obtain ⟨r, hr⟩ := he
        rw [charPoly_eq] at hr
        by_cases hrr : r = g.tr - r
        · left
          refine ⟨hs, r, ?_, ?_⟩
          · linear_combination -hrr
          · simp only [GL2.det] at hr ⊢; linear_combination hr - r * hrr
        · right; left
          exact ⟨r, g.tr - r, hrr, by ring, by linear_combination hr⟩
  · rintro ⟨h1, h2, _⟩; exact h2 h1
  · rintro ⟨⟨hb, hc, ha⟩, r1, r2, hne, ht, hd⟩
    apply hne; apply sq_sub_eq_zero
    simp only [GL2.tr, GL2.det, hb, hc, ← ha] at ht hd
    linear_combination (-(r1 + r2 + 2 * g.a)) * ht + 4 * hd
  · rintro ⟨⟨hb, hc, ha⟩, he⟩
    apply he g.a
    rw [charPoly_eq]; simp only [GL2.tr, GL2.det, hb, hc, ← ha]; ring
  · rintro ⟨⟨_, r, ht, hd⟩, r1, r2, hne, ht', hd'⟩
    apply hne; apply sq_sub_eq_zero
    linear_combination (-(r1 + r2 + r + r)) * (ht.symm.trans ht') + 4 * (hd.symm.trans hd')
  · rintro ⟨⟨_, r, ht, hd⟩, he⟩
    apply he r
    rw [charPoly_eq, ht, hd]; ring
  · rintro ⟨⟨r1, r2, _, ht, hd⟩, he⟩
    apply he r1
    rw [charPoly_eq, ht, hd]; ring

noncomputable def toGL (K : Type) [Field K] : GL2 K ≃ GL (Fin 2) K where
  toFun g := Matrix.GeneralLinearGroup.mkOfDetNeZero !![g.a, g.b; g.c, g.d]
    (by rw [Matrix.det_fin_two_of]; exact g.det_ne_zero)
  invFun M := ⟨(M : Matrix (Fin 2) (Fin 2) K) 0 0, (M : Matrix (Fin 2) (Fin 2) K) 0 1,
    (M : Matrix (Fin 2) (Fin 2) K) 1 0, (M : Matrix (Fin 2) (Fin 2) K) 1 1, by
      rw [← Matrix.det_fin_two]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit).ne_zero⟩
  left_inv g := by apply gl_ext <;> rfl
  right_inv M := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

theorem card_GL2 [Fintype K] [DecidableEq K] :
    Fintype.card (GL2 K) = Fintype.card K * (Fintype.card K - 1) ^ 2 * (Fintype.card K + 1) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (toGL K), Matrix.card_GL_field]
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card K = m + 1 := ⟨Fintype.card K - 1, by
    have := Fintype.card_pos (α := K); omega⟩
  rw [hm]
  have e1 : (m + 1) ^ 2 - 1 = m * (m + 2) := by
    have : (m + 1) ^ 2 = m * (m + 2) + 1 := by ring
    omega
  have e2 : (m + 1) ^ 2 - (m + 1) = (m + 1) * m := by
    have : (m + 1) ^ 2 = (m + 1) * m + (m + 1) := by ring
    omega
  rw [e1, e2, Nat.add_sub_cancel]
  ring


theorem comm_eqs {h g : GL2 K} (e : h * g = g * h) :
    h.a * g.a + h.b * g.c = g.a * h.a + g.b * h.c ∧
    h.a * g.b + h.b * g.d = g.a * h.b + g.b * h.d ∧
    h.c * g.a + h.d * g.c = g.c * h.a + g.d * h.c ∧
    h.c * g.b + h.d * g.d = g.c * h.b + g.d * h.d :=
  ⟨congrArg GL2.a e, congrArg GL2.b e, congrArg GL2.c e, congrArg GL2.d e⟩

noncomputable def centConj (g k : GL2 K) :
    GL2.centralizer g ≃ GL2.centralizer (k * g * k⁻¹) where
  toFun h := ⟨k * h.1 * k⁻¹, by
    have := h.2
    calc k * h.1 * k⁻¹ * (k * g * k⁻¹) = k * (h.1 * g) * k⁻¹ := by group
      _ = k * (g * h.1) * k⁻¹ := by rw [this]
      _ = k * g * k⁻¹ * (k * h.1 * k⁻¹) := by group⟩
  invFun h := ⟨k⁻¹ * h.1 * k, by
    have := h.2
    calc k⁻¹ * h.1 * k * g = k⁻¹ * (h.1 * (k * g * k⁻¹)) * k := by group
      _ = k⁻¹ * ((k * g * k⁻¹) * h.1) * k := by rw [this]
      _ = g * (k⁻¹ * h.1 * k) := by group⟩
  left_inv h := by apply Subtype.ext; simp only; group
  right_inv h := by apply Subtype.ext; simp only; group

theorem card_cent_conj [Fintype K] [DecidableEq K] {g g' : GL2 K} (h : GL2.IsConj g g') :
    Fintype.card (GL2.centralizer g) = Fintype.card (GL2.centralizer g') := by
  obtain ⟨k, rfl⟩ := h
  exact Fintype.card_congr (centConj g k)

/-- Jordan block -/
def jord (r : K) (hr : r ≠ 0) : GL2 K := ⟨r, 1, 0, r, by simpa using hr⟩

noncomputable def centJord (r : K) (hr : r ≠ 0) : GL2.centralizer (jord r hr) ≃ Kˣ × K where
  toFun h := (Units.mk0 h.1.a (by
      obtain ⟨e1, e2, e3, e4⟩ := comm_eqs h.2
      simp only [jord] at e1 e2 e3 e4
      have hc : h.1.c = 0 := by linear_combination -e1
      have := det_ne h.1
      intro ha; apply this; rw [ha, hc]; ring), h.1.b)
  invFun p := ⟨⟨p.1, p.2, 0, p.1, by simp⟩, by
    apply gl_ext <;> simp [jord] <;> ring⟩
  left_inv h := by
    obtain ⟨e1, e2, e3, e4⟩ := comm_eqs h.2
    simp only [jord] at e1 e2 e3 e4
    apply Subtype.ext
    apply gl_ext <;> simp
    · linear_combination e1
    · linear_combination e2
  right_inv p := Prod.ext (Units.ext rfl) rfl

/-- diagonal -/
def diag (r₁ r₂ : K) (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) : GL2 K :=
  ⟨r₁, 0, 0, r₂, by simp [h₁, h₂]⟩

noncomputable def centDiag (r₁ r₂ : K) (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (hne : r₁ ≠ r₂) :
    GL2.centralizer (diag r₁ r₂ h₁ h₂) ≃ Kˣ × Kˣ where
  toFun h := by
    have hb : h.1.b = 0 := by
      obtain ⟨_, e2, _, _⟩ := comm_eqs h.2
      simp only [diag] at e2
      have : h.1.b * (r₂ - r₁) = 0 := by linear_combination e2
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hne))
    have hc : h.1.c = 0 := by
      obtain ⟨_, _, e3, _⟩ := comm_eqs h.2
      simp only [diag] at e3
      have : h.1.c * (r₁ - r₂) = 0 := by linear_combination e3
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    have hdet := det_ne h.1
    rw [hb, hc] at hdet
    exact (Units.mk0 h.1.a (fun ha => hdet (by rw [ha]; ring)),
      Units.mk0 h.1.d (fun hd => hdet (by rw [hd]; ring)))
  invFun p := ⟨⟨p.1, 0, 0, p.2, by simp⟩, by
    apply gl_ext <;> simp [diag] <;> ring⟩
  left_inv h := by
    obtain ⟨_, e2, e3, _⟩ := comm_eqs h.2
    simp only [diag] at e2 e3
    have hb : h.1.b = 0 := by
      have : h.1.b * (r₂ - r₁) = 0 := by linear_combination e2
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm hne))
    have hc : h.1.c = 0 := by
      have : h.1.c * (r₁ - r₂) = 0 := by linear_combination e3
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    apply Subtype.ext
    apply gl_ext <;> simp [hb, hc]
  right_inv p := Prod.ext (Units.ext rfl) (Units.ext rfl)

theorem ell_det_ne (g : GL2 K) (he : GL2.IsElliptic g) (x z : K) (hxz : (x, z) ≠ (0, 0)) :
    x * (x + g.tr * z) - (-g.det * z) * z ≠ 0 := by
  by_cases hz : z = 0
  · have hx : x ≠ 0 := by intro hx; apply hxz; rw [hx, hz]
    rw [hz]; simpa using hx
  · intro h
    apply he (-x / z)
    rw [charPoly_eq]
    field_simp
    linear_combination h

noncomputable def centComp (g : GL2 K) (he : GL2.IsElliptic g) :
    GL2.centralizer (comp g) ≃ { p : K × K // p ≠ (0, 0) } where
  toFun h := ⟨(h.1.a, h.1.c), by
    obtain ⟨e1, e2, e3, e4⟩ := comm_eqs h.2
    simp only [comp] at e1 e2 e3 e4
    intro hp
    simp only [Prod.mk.injEq] at hp
    apply det_ne h.1
    have hb : h.1.b = -g.det * h.1.c := by linear_combination e1
    have hd : h.1.d = h.1.a + g.tr * h.1.c := by linear_combination e3
    rw [hb, hd, hp.1, hp.2]; ring⟩
  invFun p := ⟨⟨p.1.1, -g.det * p.1.2, p.1.2, p.1.1 + g.tr * p.1.2,
    ell_det_ne g he p.1.1 p.1.2 p.2⟩, by
    apply gl_ext <;> simp [comp] <;> ring⟩
  left_inv h := by
    obtain ⟨e1, e2, e3, e4⟩ := comm_eqs h.2
    simp only [comp] at e1 e2 e3 e4
    apply Subtype.ext
    apply gl_ext <;> simp
    · linear_combination -e1
    · linear_combination -e3
  right_inv p := by rfl

theorem not_scalar_of_ell {g : GL2 K} (he : GL2.IsElliptic g) : ¬ GL2.IsScalar g :=
  fun hs => (partition g).2.2.2.1 ⟨hs, he⟩

theorem part2 [Fintype K] [DecidableEq K] (g : GL2 K) :
      let q := Fintype.card K
      (GL2.IsScalar g → Fintype.card (GL2.centralizer g) = q * (q - 1) ^ 2 * (q + 1)) ∧
      (GL2.IsJordan g → Fintype.card (GL2.centralizer g) = q * (q - 1)) ∧
      (GL2.IsSplitReg g → Fintype.card (GL2.centralizer g) = (q - 1) ^ 2) ∧
      (GL2.IsElliptic g → Fintype.card (GL2.centralizer g) = q ^ 2 - 1) := by
  intro q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [← card_GL2]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun h => scalar_comm hs h))
  · rintro ⟨hns, r, ht, hd⟩
    have hr : r ≠ 0 := by
      intro h0; apply det_ne g; have := hd; simp only [GL2.det] at this; rw [this, h0]; ring
    have hc : GL2.IsConj g (jord r hr) := by
      rw [conj_crit]
      refine ⟨by rw [ht]; rfl, by rw [hd]; simp [jord, GL2.det], ?_⟩
      exact ⟨fun h => absurd h hns, fun h => absurd h.1 (by simp [jord])⟩
    rw [card_cent_conj hc, Fintype.card_congr (centJord r hr), Fintype.card_prod,
      Fintype.card_units, mul_comm]
  · rintro ⟨r₁, r₂, hne, ht, hd⟩
    have hdn : r₁ * r₂ ≠ 0 := by rw [← hd]; exact det_ne g
    have h₁ : r₁ ≠ 0 := left_ne_zero_of_mul hdn
    have h₂ : r₂ ≠ 0 := right_ne_zero_of_mul hdn
    have hns : ¬ GL2.IsScalar g := fun hs => (partition g).2.2.1 ⟨hs, r₁, r₂, hne, ht, hd⟩
    have hc : GL2.IsConj g (diag r₁ r₂ h₁ h₂) := by
      rw [conj_crit]
      refine ⟨by rw [ht]; rfl, by rw [hd]; simp [diag, GL2.det], ?_⟩
      exact ⟨fun h => absurd h hns, fun h => absurd h.2.2 (by simpa [diag] using hne)⟩
    rw [card_cent_conj hc, Fintype.card_congr (centDiag r₁ r₂ h₁ h₂ hne), Fintype.card_prod,
      Fintype.card_units, sq]
  · intro he
    rw [← card_cent_conj (comp_conj g (not_scalar_of_ell he)),
      Fintype.card_congr (centComp g he), Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_prod, sq]


section P3
variable [Fintype K] [DecidableEq K]

def rootsU (t d : K) : Finset Kˣ := Finset.univ.filter (fun u : Kˣ => (u : K) ^ 2 - t * u + d = 0)

open Classical in
noncomputable def Faux (t d : K) (s : Prop) : IrrepParam K :=
  if hd : d = 0 then IrrepParam.oneDim 1 else
  if s then
    (if h1 : (rootsU t d).card = 1 then
      IrrepParam.oneDim (Classical.choose (Finset.card_eq_one.mp h1))
    else IrrepParam.oneDim 1)
  else if h2 : (rootsU t d).card = 2 then IrrepParam.principalSeries ⟨rootsU t d, h2⟩
  else if h1 : (rootsU t d).card = 1 then
    IrrepParam.steinberg (Classical.choose (Finset.card_eq_one.mp h1))
  else if hirr : ∀ r : K, r ^ 2 - t * r + d ≠ 0 then
    IrrepParam.cuspidal ⟨(t, Units.mk0 d hd), hirr⟩
  else IrrepParam.oneDim 1

noncomputable def fmap (g : GL2 K) : IrrepParam K := Faux g.tr g.det (GL2.IsScalar g)

theorem fmap_conj {g₁ g₂ : GL2 K} (h : GL2.IsConj g₁ g₂) : fmap g₁ = fmap g₂ := by
  obtain ⟨ht, hd, hs⟩ := (conj_crit g₁ g₂).mp h
  unfold fmap
  rw [ht, hd, propext hs]

theorem rootsU_pair (t d : K) (r₁ r₂ : Kˣ) (ht : t = r₁ + r₂) (hd : d = r₁ * r₂) :
    rootsU t d = {r₁, r₂} := by
  ext u
  simp only [rootsU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [ht, hd]
  have e : (u : K) ^ 2 - (r₁ + r₂) * u + r₁ * r₂ = (u - r₁) * (u - r₂) := by ring
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero, Units.val_inj, Units.val_inj]

theorem rootsU_empty (t d : K) (h : ∀ r : K, r ^ 2 - t * r + d ≠ 0) : rootsU t d = ∅ := by
  ext u
  simp only [rootsU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  exact h u

theorem choose_single {s : Finset Kˣ} (h1 : s.card = 1) (a : Kˣ) (ha : s = {a}) :
    Classical.choose (Finset.card_eq_one.mp h1) = a := by
  have := Classical.choose_spec (Finset.card_eq_one.mp h1)
  have h2 : ({Classical.choose (Finset.card_eq_one.mp h1)} : Finset Kˣ) = {a} := this.symm.trans ha
  exact Finset.singleton_inj.mp h2

theorem det_ne' (g : GL2 K) : g.det ≠ 0 := g.det_ne_zero

theorem fmap_scalar (g : GL2 K) (hs : GL2.IsScalar g) :
    fmap g = IrrepParam.oneDim (Units.mk0 g.a (by
      intro h; apply det_ne g; rw [hs.1, h]; ring)) := by
  have ha : g.a ≠ 0 := by intro h; apply det_ne g; rw [hs.1, h]; ring
  have hR : rootsU g.tr g.det = {Units.mk0 g.a ha} := by
    rw [rootsU_pair g.tr g.det (Units.mk0 g.a ha) (Units.mk0 g.a ha)]
    · simp
    · simp [GL2.tr, hs.2.2]
    · simp [GL2.det, hs.1, hs.2.1, hs.2.2]
  unfold fmap Faux
  rw [dif_neg (det_ne' g), if_pos hs]
  have h1 : (rootsU g.tr g.det).card = 1 := by rw [hR]; simp
  rw [dif_pos h1, choose_single h1 _ hR]

theorem fmap_jordan (g : GL2 K) (hns : ¬ GL2.IsScalar g) (r : Kˣ) (ht : g.tr = r + r)
    (hd : g.det = r * r) : fmap g = IrrepParam.steinberg r := by
  have hR : rootsU g.tr g.det = {r} := by
    rw [rootsU_pair g.tr g.det r r ht hd]; simp
  unfold fmap Faux
  rw [dif_neg (det_ne' g), if_neg hns]
  have h1 : (rootsU g.tr g.det).card = 1 := by rw [hR]; simp
  have h2 : ¬ (rootsU g.tr g.det).card = 2 := by rw [h1]; omega
  rw [dif_neg h2, dif_pos h1, choose_single h1 _ hR]

theorem fmap_split (g : GL2 K) (hns : ¬ GL2.IsScalar g) (r₁ r₂ : Kˣ) (hne : r₁ ≠ r₂)
    (ht : g.tr = r₁ + r₂) (hd : g.det = r₁ * r₂) :
    fmap g = IrrepParam.principalSeries ⟨{r₁, r₂}, Finset.card_pair hne⟩ := by
  have hR : rootsU g.tr g.det = {r₁, r₂} := rootsU_pair g.tr g.det r₁ r₂ ht hd
  unfold fmap Faux
  rw [dif_neg (det_ne' g), if_neg hns]
  have h2 : (rootsU g.tr g.det).card = 2 := by rw [hR]; exact Finset.card_pair hne
  rw [dif_pos h2]
  congr 1
  exact Subtype.ext hR

theorem fmap_ell (g : GL2 K) (he : GL2.IsElliptic g) :
    fmap g = IrrepParam.cuspidal ⟨(g.tr, Units.mk0 g.det (det_ne' g)), he⟩ := by
  have hR : rootsU g.tr g.det = ∅ := rootsU_empty _ _ he
  unfold fmap Faux
  rw [dif_neg (det_ne' g), if_neg (not_scalar_of_ell he)]
  have h0 : (rootsU g.tr g.det).card = 0 := by rw [hR]; rfl
  rw [dif_neg (by omega), dif_neg (by omega)]
  exact dif_pos (show ∀ r : K, r ^ 2 - g.tr * r + g.det ≠ 0 from he)

/-- decoding the invariants -/
def dec : IrrepParam K → K × K × Prop
  | IrrepParam.oneDim a => ((a : K) + a, (a : K) * a, True)
  | IrrepParam.steinberg a => ((a : K) + a, (a : K) * a, False)
  | IrrepParam.principalSeries S => (∑ u ∈ S.1, (u : K), ∏ u ∈ S.1, (u : K), False)
  | IrrepParam.cuspidal p => (p.1.1, (p.1.2 : K), False)

theorem jordan_unit (g : GL2 K) (r : K) (hd : g.det = r * r) : r ≠ 0 := by
  intro h; apply det_ne' g; rw [hd, h]; ring

theorem split_units (g : GL2 K) (r₁ r₂ : K) (hd : g.det = r₁ * r₂) : r₁ ≠ 0 ∧ r₂ ≠ 0 := by
  have : r₁ * r₂ ≠ 0 := by rw [← hd]; exact det_ne' g
  exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩

theorem dec_fmap (g : GL2 K) : dec (fmap g) = (g.tr, g.det, GL2.IsScalar g) := by
  obtain ⟨hcases, -⟩ := partition g
  rcases hcases with hs | ⟨hns, r, ht, hd⟩ | ⟨r₁, r₂, hne, ht, hd⟩ | he
  · rw [fmap_scalar g hs]
    simp only [dec, Units.val_mk0, Prod.mk.injEq]
    refine ⟨by simp [GL2.tr, hs.2.2], by simp [GL2.det, hs.1, hs.2.1, hs.2.2], ?_⟩
    simp [hs]
  · have hr := jordan_unit g r hd
    rw [fmap_jordan g hns (Units.mk0 r hr) (by simpa using ht) (by simpa using hd)]
    simp [dec, ht, hd, hns]
  · have hns : ¬ GL2.IsScalar g := fun hs => (partition g).2.2.1 ⟨hs, r₁, r₂, hne, ht, hd⟩
    obtain ⟨h₁, h₂⟩ := split_units g r₁ r₂ hd
    have hne' : Units.mk0 r₁ h₁ ≠ Units.mk0 r₂ h₂ := by
      intro h; apply hne; have := congrArg Units.val h; simpa using this
    rw [fmap_split g hns (Units.mk0 r₁ h₁) (Units.mk0 r₂ h₂) hne' (by simpa using ht)
      (by simpa using hd)]
    simp only [dec, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_pair hne', ht]; rfl
    · rw [Finset.prod_pair hne', hd]; rfl
    · simp [hns]
  · rw [fmap_ell g he]
    simp [dec, not_scalar_of_ell he]

theorem fam_eq (g : GL2 K) : irrepFamily (fmap g) = g.family := by
  obtain ⟨hcases, -⟩ := partition g
  rcases hcases with hs | ⟨hns, r, ht, hd⟩ | ⟨r₁, r₂, hne, ht, hd⟩ | he
  · rw [fmap_scalar g hs]
    unfold GL2.family
    rw [if_pos (show g.b = 0 ∧ g.c = 0 ∧ g.a = g.d from hs)]; rfl
  · have hr := jordan_unit g r hd
    rw [fmap_jordan g hns (Units.mk0 r hr) (by simpa using ht) (by simpa using hd)]
    have hR : Finset.univ.filter (fun x : K => g.charPoly x = 0) = {r} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        charPoly_eq, ht, hd]
      constructor
      · intro h; apply sq_sub_eq_zero; linear_combination h
      · intro h; rw [h]; ring
    unfold GL2.family
    rw [if_neg (show ¬ (g.b = 0 ∧ g.c = 0 ∧ g.a = g.d) from hns)]
    simp only [hR, Finset.card_singleton]
    rfl
  · have hns : ¬ GL2.IsScalar g := fun hs => (partition g).2.2.1 ⟨hs, r₁, r₂, hne, ht, hd⟩
    obtain ⟨h₁, h₂⟩ := split_units g r₁ r₂ hd
    have hne' : Units.mk0 r₁ h₁ ≠ Units.mk0 r₂ h₂ := by
      intro h; apply hne; have := congrArg Units.val h; simpa using this
    rw [fmap_split g hns (Units.mk0 r₁ h₁) (Units.mk0 r₂ h₂) hne' (by simpa using ht)
      (by simpa using hd)]
    have hR : Finset.univ.filter (fun x : K => g.charPoly x = 0) = {r₁, r₂} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, charPoly_eq, ht, hd]
      have e : x ^ 2 - (r₁ + r₂) * x + r₁ * r₂ = (x - r₁) * (x - r₂) := by ring
      rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    unfold GL2.family
    rw [if_neg (show ¬ (g.b = 0 ∧ g.c = 0 ∧ g.a = g.d) from hns)]
    simp only [hR, Finset.card_pair hne]
    rfl
  · rw [fmap_ell g he]
    have hR : Finset.univ.filter (fun x : K => g.charPoly x = 0) = ∅ := by
      ext x; simp [he x]
    unfold GL2.family
    rw [if_neg (show ¬ (g.b = 0 ∧ g.c = 0 ∧ g.a = g.d) from not_scalar_of_ell he)]
    simp only [hR, Finset.card_empty]
    rfl

noncomputable def qmap : GL2.ConjClass K → IrrepParam K :=
  Quotient.lift fmap (fun _ _ h => fmap_conj h)

theorem qmap_bij : Function.Bijective (qmap (K := K)) := by
  constructor
  · intro x y hxy
    induction x using Quotient.ind
    induction y using Quotient.ind
    rename_i g₁ g₂
    apply Quotient.sound
    have h := congrArg dec hxy
    simp only [qmap, Quotient.lift_mk, dec_fmap, Prod.mk.injEq] at h
    show GL2.IsConj g₁ g₂
    rw [conj_crit]
    exact ⟨h.1, h.2.1, by rw [h.2.2]⟩
  · intro ρ
    cases ρ with
    | oneDim a =>
      refine ⟨Quotient.mk _ ⟨a, 0, 0, a, by simp⟩, ?_⟩
      show fmap _ = _
      rw [fmap_scalar _ ⟨rfl, rfl, rfl⟩]
      congr 1
      exact Units.ext rfl
    | steinberg a =>
      refine ⟨Quotient.mk _ (jord (a : K) a.ne_zero), ?_⟩
      show fmap _ = _
      rw [fmap_jordan _ (fun h => one_ne_zero h.1) a (by simp [jord, GL2.tr])
        (by simp [jord, GL2.det])]
    | principalSeries S =>
      obtain ⟨S, hS⟩ := S
      obtain ⟨u₁, u₂, hne, rfl⟩ := Finset.card_eq_two.mp hS
      have hne' : (u₁ : K) ≠ u₂ := fun h => hne (Units.ext h)
      refine ⟨Quotient.mk _ (diag (u₁ : K) u₂ u₁.ne_zero u₂.ne_zero), ?_⟩
      show fmap _ = _
      rw [fmap_split _ (fun h => hne' (by simpa [diag] using h.2.2)) u₁ u₂ hne
        (by simp [diag, GL2.tr]) (by simp [diag, GL2.det])]
    | cuspidal p =>
      obtain ⟨⟨t, d⟩, hp⟩ := p
      let g : GL2 K := ⟨0, -(d : K), 1, t, by simp⟩
      have he : GL2.IsElliptic g := by
        intro r; rw [charPoly_eq]
        have := hp r
        simpa [g, GL2.tr, GL2.det] using this
      refine ⟨Quotient.mk _ g, ?_⟩
      show fmap _ = _
      rw [fmap_ell g he]
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · simp [g, GL2.tr]
      · apply Units.ext; simp [g, GL2.det]


noncomputable def eOne : {ρ : IrrepParam K // irrepFamily ρ = GL2Family.scalarOrOneDim} ≃ Kˣ where
  toFun x := match x with
    | ⟨IrrepParam.oneDim a, _⟩ => a
    | ⟨IrrepParam.steinberg _, h⟩ => absurd h (by simp [irrepFamily])
    | ⟨IrrepParam.principalSeries _, h⟩ => absurd h (by simp [irrepFamily])
    | ⟨IrrepParam.cuspidal _, h⟩ => absurd h (by simp [irrepFamily])
  invFun a := ⟨IrrepParam.oneDim a, rfl⟩
  left_inv x := by
    obtain ⟨ρ, h⟩ := x
    cases ρ <;> first | rfl | simp [irrepFamily] at h
  right_inv a := rfl

noncomputable def eSt : {ρ : IrrepParam K // irrepFamily ρ = GL2Family.jordanOrSteinberg} ≃ Kˣ where
  toFun x := match x with
    | ⟨IrrepParam.oneDim _, h⟩ => absurd h (by simp [irrepFamily])
    | ⟨IrrepParam.steinberg a, _⟩ => a
    | ⟨IrrepParam.principalSeries _, h⟩ => absurd h (by simp [irrepFamily])
    | ⟨IrrepParam.cuspidal _, h⟩ => absurd h (by simp [irrepFamily])
  invFun a := ⟨IrrepParam.steinberg a, rfl⟩
  left_inv x := by
    obtain ⟨ρ, h⟩ := x
    cases ρ <;> first | rfl | simp [irrepFamily] at h
  right_inv a := rfl

noncomputable def ePS : {ρ : IrrepParam K // irrepFamily ρ = GL2Family.splitOrPrincipal} ≃
    { S : Finset Kˣ // S.card = 2 } where
  toFun x := match x with
    | ⟨IrrepParam.oneDim _, h⟩ => absurd h (by simp [irrepFamily])
    | ⟨IrrepParam.steinberg _, h⟩ => absurd h (by simp [irrepFamily])
    | ⟨IrrepParam.principalSeries S, _⟩ => S
    | ⟨IrrepParam.cuspidal _, h⟩ => absurd h (by simp [irrepFamily])
  invFun S := ⟨IrrepParam.principalSeries S, rfl⟩
  left_inv x := by
    obtain ⟨ρ, h⟩ := x
    cases ρ <;> first | rfl | simp [irrepFamily] at h
  right_inv a := rfl

noncomputable def eCu : {ρ : IrrepParam K // irrepFamily ρ = GL2Family.ellipticOrCuspidal} ≃
    { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 } where
  toFun x := match x with
    | ⟨IrrepParam.oneDim _, h⟩ => absurd h (by simp [irrepFamily])
    | ⟨IrrepParam.steinberg _, h⟩ => absurd h (by simp [irrepFamily])
    | ⟨IrrepParam.principalSeries _, h⟩ => absurd h (by simp [irrepFamily])
    | ⟨IrrepParam.cuspidal p, _⟩ => p
  invFun p := ⟨IrrepParam.cuspidal p, rfl⟩
  left_inv x := by
    obtain ⟨ρ, h⟩ := x
    cases ρ <;> first | rfl | simp [irrepFamily] at h
  right_inv a := rfl

noncomputable def symMap : Sym2 Kˣ → {p : K × Kˣ // ∃ r : K, r ^ 2 - p.1 * r + (p.2 : K) = 0} :=
  Sym2.lift ⟨fun a b => ⟨((a : K) + b, a * b), ⟨a, by push_cast; ring⟩⟩, fun a b => by
    apply Subtype.ext; apply Prod.ext
    · simp [add_comm]
    · simp [mul_comm]⟩

theorem symMap_bij : Function.Bijective (symMap (K := K)) := by
  constructor
  · intro x y hxy
    induction x using Sym2.ind
    induction y using Sym2.ind
    rename_i a b c d
    simp only [symMap, Sym2.lift_mk] at hxy
    have hs : (a : K) + b = c + d := congrArg (fun z => z.1.1) hxy
    have hp : (a : K) * b = c * d := by
      have := congrArg (fun z => (z.1.2 : K)) hxy
      simpa using this
    have e : ((a : K) - c) * (a - d) = 0 := by linear_combination a * hs - hp
    rw [Sym2.eq_iff]
    rcases mul_eq_zero.mp e with h | h
    · left
      have h1 : (a : K) = c := sub_eq_zero.mp h
      exact ⟨Units.ext h1, Units.ext (by linear_combination hs - h1)⟩
    · right
      have h1 : (a : K) = d := sub_eq_zero.mp h
      exact ⟨Units.ext h1, Units.ext (by linear_combination hs - h1)⟩
  · rintro ⟨⟨t, d⟩, r, hr⟩
    have hr0 : r ≠ 0 := by
      intro h; rw [h] at hr; apply d.ne_zero; simpa using hr
    have hrb : r * (t - r) = d := by linear_combination -hr
    have hb0 : t - r ≠ 0 := by
      intro h; apply d.ne_zero; rw [← hrb, h, mul_zero]
    refine ⟨s(Units.mk0 r hr0, Units.mk0 (t - r) hb0), ?_⟩
    simp only [symMap, Sym2.lift_mk]
    apply Subtype.ext
    apply Prod.ext
    · simp
    · apply Units.ext; simp [hrb]

theorem card_irr : Fintype.card { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 } =
    Fintype.card K * (Fintype.card K - 1) / 2 := by
  have e1 : Fintype.card { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 } =
      Fintype.card { p : K × Kˣ // ¬ ∃ r : K, r ^ 2 - p.1 * r + (p.2 : K) = 0 } :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun p => by simp))
  rw [e1, Fintype.card_subtype_compl, ← Fintype.card_congr (Equiv.ofBijective _ symMap_bij),
    Sym2.card, Fintype.card_prod, Fintype.card_units]
  have hq := Fintype.card_pos (α := K)
  have h2 : Fintype.card K - 1 + 1 = Fintype.card K := by omega
  rw [h2, Nat.choose_two_right]
  have hev : 2 ∣ Fintype.card K * (Fintype.card K - 1) := (Nat.even_mul_pred_self _).two_dvd
  generalize Fintype.card K * (Fintype.card K - 1) = A at hev ⊢
  omega

theorem part3 :
      let q := Fintype.card K
      (∃ e : GL2.ConjClass K ≃ IrrepParam K,
        ∀ g : GL2 K, irrepFamily (e (Quotient.mk (GL2.conjSetoid K) g)) = g.family) ∧
      Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.scalarOrOneDim } = q - 1 ∧
      Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.jordanOrSteinberg } = q - 1 ∧
      Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.splitOrPrincipal } =
        (q - 1) * (q - 2) / 2 ∧
      Fintype.card { ρ : IrrepParam K // irrepFamily ρ = GL2Family.ellipticOrCuspidal } =
        q * (q - 1) / 2 ∧
      Fintype.card (IrrepParam K) = q ^ 2 - 1 ∧
      (∑ ρ : IrrepParam K, (irrepDim ρ) ^ 2) = Fintype.card (GL2 K) := by
  intro q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  have cS : Fintype.card { S : Finset Kˣ // S.card = 2 } = (q - 1) * (q - 2) / 2 := by
    rw [Fintype.card_finset_len, Fintype.card_units, Nat.choose_two_right]
    have : q - 1 - 1 = q - 2 := by omega
    rw [this]
  have cI := card_irr (K := K)
  refine ⟨⟨Equiv.ofBijective _ qmap_bij, fun g => fam_eq g⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_congr eOne, Fintype.card_units]
  · rw [Fintype.card_congr eSt, Fintype.card_units]
  · rw [Fintype.card_congr ePS, cS]
  · rw [Fintype.card_congr eCu, cI]
  · rw [Fintype.card_congr (irrepParamSumEquiv K), Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_units, cS, cI]
    change (q - 1 + (q - 1)) + ((q - 1) * (q - 2) / 2 + q * (q - 1) / 2) = q ^ 2 - 1
    rw [hm]
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 2 - 2 = m := by omega
    have e3 : (m + 2) ^ 2 - 1 = m * m + 4 * m + 3 := by ring_nf; omega
    rw [e1, e2, e3]
    have d1 : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
    have d2 : 2 ∣ (m + 2) * (m + 1) := (Nat.even_mul_pred_self (m + 2)).two_dvd
    have : (((m + 1 + (m + 1)) + ((m + 1) * m / 2 + (m + 2) * (m + 1) / 2) : ℕ) : ℚ) =
        ((m * m + 4 * m + 3 : ℕ) : ℚ) := by
      push_cast [Nat.cast_div d1 (by norm_num : (2 : ℚ) ≠ 0),
        Nat.cast_div d2 (by norm_num : (2 : ℚ) ≠ 0)]
      ring
    exact_mod_cast this
  · rw [card_GL2, ← (irrepParamSumEquiv K).symm.sum_comp]
    simp only [Fintype.sum_sum_type]
    change ∑ _a : Kˣ, 1 ^ 2 + ∑ _a : Kˣ, q ^ 2 +
      (∑ _S : { S : Finset Kˣ // S.card = 2 }, (q + 1) ^ 2 +
       ∑ _p : { p : K × Kˣ // ∀ r : K, r ^ 2 - p.1 * r + (p.2 : K) ≠ 0 }, (q - 1) ^ 2) =
      q * (q - 1) ^ 2 * (q + 1)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_units, cS, cI]
    change (q - 1) * 1 ^ 2 + (q - 1) * q ^ 2 +
      ((q - 1) * (q - 2) / 2 * (q + 1) ^ 2 + q * (q - 1) / 2 * (q - 1) ^ 2) =
      q * (q - 1) ^ 2 * (q + 1)
    rw [hm]
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 2 - 2 = m := by omega
    rw [e1, e2]
    have d1 : 2 ∣ (m + 1) * m := (Nat.even_mul_pred_self (m + 1)).two_dvd
    have d2 : 2 ∣ (m + 2) * (m + 1) := (Nat.even_mul_pred_self (m + 2)).two_dvd
    have : (((m + 1) * 1 ^ 2 + (m + 1) * (m + 2) ^ 2 +
        ((m + 1) * m / 2 * (m + 2 + 1) ^ 2 + (m + 2) * (m + 1) / 2 * (m + 1) ^ 2) : ℕ) : ℚ) =
        (((m + 2) * (m + 1) ^ 2 * (m + 2 + 1) : ℕ) : ℚ) := by
      push_cast [Nat.cast_div d1 (by norm_num : (2 : ℚ) ≠ 0),
        Nat.cast_div d2 (by norm_num : (2 : ℚ) ≠ 0)]
      ring
    exact_mod_cast this

end P3

end OMA.X326

theorem OMA.solution : type_of% @OMA.S_mo_326158.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _ q
    exact ⟨OMA.X326.card_GL2, OMA.X326.partition, OMA.X326.conj_crit⟩
  · intro K _ _ _ g
    exact OMA.X326.part2 g
  · intro K _ _ _
    exact OMA.X326.part3
  · refine ⟨?_, ?_, ?_⟩ <;> decide
