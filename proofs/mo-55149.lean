import OMAStatements.S_mo_55149
import Mathlib

open OMA.S_mo_55149

theorem OMA.solution : type_of% @OMA.S_mo_55149.main := by
  intro L _ _ _

  have mul_e1_left (x : A L) : mulA (e1 L) x = x := by
    rcases x with ⟨⟨a, b⟩, l⟩
    simp [mulA, e1]

  have mul_e1_right (x : A L) : mulA x (e1 L) = x := by
    rcases x with ⟨⟨a, b⟩, l⟩
    simp [mulA, e1]

  have fix_e1 (φ : AlgAut L) : φ.toLinEquiv (e1 L) = e1 L := by
    have hu : ∀ x : A L, mulA (φ.toLinEquiv (e1 L)) x = x := by
      intro x
      obtain ⟨y, rfl⟩ := φ.toLinEquiv.surjective x
      rw [← φ.map_mul', mul_e1_left]
    calc
      φ.toLinEquiv (e1 L) = mulA (φ.toLinEquiv (e1 L)) (e1 L) :=
        (mul_e1_right _).symm
      _ = e1 L := hu _

  have sq_zero_iff (x : A L) : mulA x x = 0 ↔ x.1 = (0, 0) := by
    rcases x with ⟨⟨a, b⟩, l⟩
    constructor
    · intro h
      have ha2 : a * a = 0 := congrArg (fun z : A L => z.1.1) h
      have hb2 : a * b + b * a + b * b = 0 :=
        congrArg (fun z : A L => z.1.2) h
      have ha : a = 0 := mul_self_eq_zero.mp ha2
      subst a
      have hb : b = 0 := by
        apply mul_self_eq_zero.mp
        simpa using hb2
      subst b
      rfl
    · intro h
      have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg (fun p : ℝ × ℝ => p.2) h
      subst a
      subst b
      simp [mulA]

  have e2_mul_of_fst_zero (y : A L) (hy : y.1 = (0, 0)) :
      mulA (e2 L) y = 0 := by
    rcases y with ⟨⟨a, b⟩, l⟩
    have ha : a = 0 := congrArg Prod.fst hy
    have hb : b = 0 := congrArg (fun p : ℝ × ℝ => p.2) hy
    subst a
    subst b
    simp [mulA, e2]

  have ann_sq (φ : AlgAut L) (x : A L) (hx : mulA x x = 0) :
      mulA (φ.toLinEquiv (e2 L)) x = 0 := by
    obtain ⟨y, rfl⟩ := φ.toLinEquiv.surjective x
    have hy : mulA y y = 0 := by
      apply φ.toLinEquiv.injective
      rw [φ.map_mul']
      simpa using hx
    rw [← φ.map_mul', e2_mul_of_fst_zero y ((sq_zero_iff y).1 hy), map_zero]

  have idem_cases (x : A L) (hx : mulA x x = x) :
      x = 0 ∨ x = e1 L ∨ x = e2 L ∨ x = e1 L - e2 L := by
    rcases x with ⟨⟨a, b⟩, l⟩
    have ha : a * a = a := congrArg (fun z : A L => z.1.1) hx
    have hb : a * b + b * a + b * b = b :=
      congrArg (fun z : A L => z.1.2) hx
    have hl : a • l + a • l + ⁅l, l⁆ = l := congrArg (fun z : A L => z.2) hx
    have ha' : a = 0 ∨ a = 1 := by
      have hfactor : a * (a - 1) = 0 := by
        linear_combination ha
      rcases mul_eq_zero.mp hfactor with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases ha' with rfl | rfl
    · have hl0 : l = 0 := by
        simpa using hl.symm
      subst l
      have hb' : b = 0 ∨ b = 1 := by
        have hb0 : b * b = b := by
          simpa using hb
        have hfactor : b * (b - 1) = 0 := by
          linear_combination hb0
        rcases mul_eq_zero.mp hfactor with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      rcases hb' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hl0 : l = 0 := by
        have hll : l + l = l + 0 := by
          simpa using hl
        exact add_left_cancel hll
      subst l
      have hfactor : b * (b + 1) = 0 := by
        linear_combination hb
      rcases mul_eq_zero.mp hfactor with hb0 | hb1
      · have hbval : b = 0 := hb0
        subst b
        exact Or.inr (Or.inl rfl)
      · have hbval : b = -1 := by
          linarith
        subst b
        exact Or.inr (Or.inr (Or.inr (by simp [e1, e2])))

  have fix_e2 (φ : AlgAut L) : φ.toLinEquiv (e2 L) = e2 L := by
    have he2sq : mulA (e2 L) (e2 L) = e2 L := by
      simp [mulA, e2]
    have hz : mulA (φ.toLinEquiv (e2 L)) (φ.toLinEquiv (e2 L)) =
        φ.toLinEquiv (e2 L) := by
      rw [← φ.map_mul', he2sq]
    rcases idem_cases _ hz with hz0 | hz1 | hz2 | hzm
    · exfalso
      have he : e2 L = (0 : A L) := by
        apply φ.toLinEquiv.injective
        simpa using hz0
      have hc := congrArg (fun x : A L => x.1.2) he
      norm_num [e2] at hc
    · exfalso
      have he : e2 L = e1 L := by
        apply φ.toLinEquiv.injective
        rw [fix_e1 φ]
        exact hz1
      have hc := congrArg (fun x : A L => x.1.2) he
      norm_num [e1, e2] at hc
    · exact hz2
    · exfalso
      obtain ⟨l, hl⟩ := exists_ne (0 : L)
      have hnil : mulA (inl l) (inl l) = 0 := (sq_zero_iff _).2 rfl
      have hzero := ann_sq φ (inl l) hnil
      rw [hzm] at hzero
      have hl0 : l = 0 := by
        have hc := congrArg (fun x : A L => x.2) hzero
        simpa [mulA, e1, e2, inl] using hc
      exact hl hl0

  have pair_zero (φ : AlgAut L) (l : L) :
      (φ.toLinEquiv (inl l)).1 = (0, 0) := by
    apply (sq_zero_iff _).1
    rw [← φ.map_mul']
    have h : mulA (inl l) (inl l) = 0 := (sq_zero_iff _).2 rfl
    rw [h, map_zero]

  let invAut : AlgAut L → AlgAut L := fun φ =>
    { toLinEquiv := φ.toLinEquiv.symm
      map_mul' := by
        intro x y
        apply φ.toLinEquiv.injective
        simp only [LinearEquiv.apply_symm_apply, φ.map_mul'] }

  let coord (φ : AlgAut L) (l : L) : L := (φ.toLinEquiv (inl l)).2

  have form0 (φ : AlgAut L) (l : L) :
      φ.toLinEquiv (inl l) = inl (coord φ l) := by
    apply Prod.ext
    · exact pair_zero φ l
    · rfl

  have inl_add (l m : L) : inl (l + m) = (inl l : A L) + inl m := by
    ext <;> simp [inl]

  have inl_smul (c : ℝ) (l : L) : inl (c • l) = c • (inl l : A L) := by
    ext <;> simp [inl]

  have coord_add (φ : AlgAut L) (l m : L) :
      coord φ (l + m) = coord φ l + coord φ m := by
    change (φ.toLinEquiv (inl (l + m))).2 =
      (φ.toLinEquiv (inl l)).2 + (φ.toLinEquiv (inl m)).2
    rw [inl_add, map_add]
    rfl

  have coord_smul (φ : AlgAut L) (c : ℝ) (l : L) :
      coord φ (c • l) = c • coord φ l := by
    change (φ.toLinEquiv (inl (c • l))).2 = c • (φ.toLinEquiv (inl l)).2
    rw [inl_smul, map_smul]
    rfl

  have coord_bij (φ : AlgAut L) : Function.Bijective (coord φ) := by
    constructor
    · intro l m h
      have he : φ.toLinEquiv (inl l) = φ.toLinEquiv (inl m) := by
        rw [form0 φ l, form0 φ m, h]
      have hi := φ.toLinEquiv.injective he
      exact congrArg (fun x : A L => x.2) hi
    · intro l
      refine ⟨coord (invAut φ) l, ?_⟩
      have hi : inl l = inl (coord φ (coord (invAut φ) l)) := by
        calc
          inl l = φ.toLinEquiv ((invAut φ).toLinEquiv (inl l)) := by
            simp [invAut]
          _ = φ.toLinEquiv (inl (coord (invAut φ) l)) := by
            rw [form0]
          _ = inl (coord φ (coord (invAut φ) l)) := form0 φ _
      exact (congrArg (fun x : A L => x.2) hi).symm

  have map_lie_coord (φ : AlgAut L) (l m : L) :
      coord φ ⁅l, m⁆ = ⁅coord φ l, coord φ m⁆ := by
    have h := φ.map_mul' (inl l) (inl m)
    have hmul : mulA (inl l) (inl m) = inl ⁅l, m⁆ := by
      simp [mulA, inl]
    rw [hmul] at h
    simp only [form0] at h
    have hc := congrArg (fun x : A L => x.2) h
    simpa [mulA, inl] using hc

  let ext : (L ≃ₗ⁅ℝ⁆ L) → AlgAut L := fun ψ =>
    { toLinEquiv :=
        { toFun := fun x : A L => (x.1, ψ x.2)
          invFun := fun x => (x.1, ψ.symm x.2)
          left_inv := by
            rintro ⟨⟨a, b⟩, l⟩
            simp
          right_inv := by
            rintro ⟨⟨a, b⟩, l⟩
            simp
          map_add' := by
            rintro ⟨⟨a, b⟩, l⟩ ⟨⟨c, d⟩, m⟩
            simp
          map_smul' := by
            rintro c ⟨⟨a, b⟩, l⟩
            simp }
      map_mul' := by
        rintro ⟨⟨a, b⟩, l⟩ ⟨⟨c, d⟩, m⟩
        simp [mulA, ψ.map_lie] }

  have ext_apply (ψ : L ≃ₗ⁅ℝ⁆ L) (x : A L) :
      (ext ψ).toLinEquiv x = (x.1, ψ x.2) := rfl

  have ext_inl (ψ : L ≃ₗ⁅ℝ⁆ L) (l : L) :
      (ext ψ).toLinEquiv (inl l) = inl (ψ l) := by
    rw [ext_apply]
    rfl

  have ext_e1 (ψ : L ≃ₗ⁅ℝ⁆ L) :
      (ext ψ).toLinEquiv (e1 L) = e1 L := by
    rw [ext_apply]
    simp [e1]

  have ext_e2 (ψ : L ≃ₗ⁅ℝ⁆ L) :
      (ext ψ).toLinEquiv (e2 L) = e2 L := by
    rw [ext_apply]
    simp [e2]

  let res : AlgAut L → (L ≃ₗ⁅ℝ⁆ L) := fun φ =>
    LieEquiv.ofBijective
      { toFun := coord φ
        map_add' := coord_add φ
        map_smul' := coord_smul φ
        map_lie' := by
          intro l m
          exact map_lie_coord φ l m }
      (coord_bij φ)

  have res_apply (φ : AlgAut L) (l : L) : res φ l = coord φ l := rfl

  have aut_ext {φ ψ : AlgAut L} (h : φ.toLinEquiv = ψ.toLinEquiv) : φ = ψ := by
    cases φ
    cases ψ
    cases h
    rfl

  have ext_res (φ : AlgAut L) : ext (res φ) = φ := by
    apply aut_ext
    apply LinearEquiv.ext
    intro x
    rcases x with ⟨⟨a, b⟩, l⟩
    have hx : (((a, b), l) : A L) = a • e1 L + b • e2 L + inl l := by
      ext <;> simp [e1, e2, inl]
    rw [hx]
    simp only [map_add, map_smul]
    rw [ext_e1, ext_e2, fix_e1, fix_e2]
    rw [form0 φ l, ext_inl, res_apply]

  have res_ext (ψ : L ≃ₗ⁅ℝ⁆ L) : res (ext ψ) = ψ := by
    apply LieEquiv.ext
    intro l
    rw [res_apply]
    change ((ext ψ).toLinEquiv (inl l)).2 = ψ l
    rw [ext_inl]
    rfl

  have res_comp (φ ψ : AlgAut L) :
      res (AlgAut.comp φ ψ) = (res φ).trans (res ψ) := by
    apply LieEquiv.ext
    intro l
    change (ψ.toLinEquiv (φ.toLinEquiv (inl l))).2 = coord ψ (coord φ l)
    rw [form0 φ l, form0 ψ (coord φ l)]
    rfl

  let E : AlgAut L ≃ (L ≃ₗ⁅ℝ⁆ L) :=
    { toFun := res
      invFun := ext
      left_inv := ext_res
      right_inv := res_ext }

  refine ⟨E, ?_, ?_, ?_⟩
  · intro φ ψ
    exact res_comp φ ψ
  · intro φ
    exact ⟨fix_e1 φ, fix_e2 φ⟩
  · intro ψ
    refine ⟨ext ψ, ⟨res_ext ψ, ext_inl ψ⟩, ?_⟩
    intro φ h
    have hE : res φ = ψ := h.1
    calc
      φ = ext (res φ) := (ext_res φ).symm
      _ = ext ψ := by rw [hE]
