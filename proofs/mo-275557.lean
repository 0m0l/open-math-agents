import OMAStatements.S_mo_275557
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_275557

/-! Part 1 -/

theorem cl_single_closed (C : ClosureSpace) (a : C.Carrier) :
    IsClosed C (C.cl (fun y => y = a)) := fun x hx => C.idempotent _ x hx

theorem ker_iff (C : ClosureSpace) (f : ClosureAut C) :
    InKerChi C f ↔
      ∀ a : C.Carrier, C.cl (fun y => y = a) (f.fn a) ∧ C.cl (fun y => y = a) (f.inv a) := by
  constructor
  · intro hk a
    have hS := hk _ (cl_single_closed C a)
    refine ⟨(hS a).2 (C.extensive _ a rfl), ?_⟩
    have := (hS (f.inv a)).1
    rw [f.right_inv] at this
    exact this (C.extensive _ a rfl)
  · intro h S hS x
    constructor
    · intro hfx
      have h1 := (h (f.fn x)).2
      rw [f.left_inv] at h1
      exact hS _ (C.monotone _ _ (fun y hy => hy ▸ hfx) _ h1)
    · intro hx
      exact hS _ (C.monotone _ _ (fun y hy => hy ▸ hx) _ (h x).1)

theorem part1 (C : ClosureSpace) (f g : ClosureAut C) :
      (InKerChi C f ↔
        ∀ a : C.Carrier, C.cl (fun y => y = a) (f.fn a) ∧ C.cl (fun y => y = a) (f.inv a)) ∧
      InKerChi C (ClosureAut.id C) ∧
      (InKerChi C f → InKerChi C g → InKerChi C (ClosureAut.comp g f)) ∧
      (InKerChi C f → InKerChi C (ClosureAut.symm f)) ∧
      (InKerChi C f → InKerChi C (ClosureAut.comp g (ClosureAut.comp f (ClosureAut.symm g)))) := by
  refine ⟨ker_iff C f, fun S _ x => Iff.rfl, ?_, ?_, ?_⟩
  · intro hf hg S hS x
    exact (hg S hS (f.fn x)).trans (hf S hS x)
  · intro hf S hS x
    have := hf S hS (f.inv x)
    rw [f.right_inv] at this
    exact this.symm
  · intro hf S hS x
    have hS' : IsClosed C (fun y => S (g.fn y)) := by
      intro y hy
      have h1 : img g.fn (C.cl (fun y => S (g.fn y))) (g.fn y) := ⟨y, hy, rfl⟩
      have h2 := (g.pres_cl _ (g.fn y)).2 h1
      apply hS
      refine C.monotone _ _ ?_ _ h2
      rintro z ⟨w, hw, rfl⟩
      exact hw
    have := hf _ hS' (g.inv x)
    show S (g.fn (f.fn (g.inv x))) ↔ S x
    rw [this, g.right_inv]

/-! Field structure -/

instance x98Zero (K : FieldData) : Zero K.Carrier := ⟨K.zero⟩
instance x98One (K : FieldData) : One K.Carrier := ⟨K.one⟩
instance x98Add (K : FieldData) : Add K.Carrier := ⟨K.add⟩
instance x98Mul (K : FieldData) : Mul K.Carrier := ⟨K.mul⟩
instance x98Neg (K : FieldData) : Neg K.Carrier := ⟨K.neg⟩
open Classical in
noncomputable instance x98Inv (K : FieldData) : Inv K.Carrier :=
  ⟨fun a => if a = K.zero then K.zero else K.inv a⟩

open Classical in
noncomputable instance x98Field (K : FieldData) : Field K.Carrier where
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_zero := K.add_zero
  neg_add_cancel := K.neg_add
  mul_assoc := K.mul_assoc
  mul_comm := K.mul_comm
  one_mul := K.one_mul
  mul_one := K.mul_one
  left_distrib := K.left_distrib
  right_distrib := K.right_distrib
  mul_zero := K.mul_zero
  zero_mul := K.zero_mul
  nsmul := nsmulRec
  zsmul := zsmulRec
  exists_pair_ne := ⟨K.one, K.zero, K.one_ne_zero⟩
  mul_inv_cancel a ha := by
    show K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
    have ha2 : a ≠ K.zero := ha
    rw [if_neg ha2]; exact K.mul_inv_cancel a ha2
  inv_zero := by
    show (if K.zero = K.zero then K.zero else K.inv K.zero) = K.zero
    rw [if_pos rfl]
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem fa (K : FieldData) (a b : K.Carrier) : K.add a b = a + b := rfl
theorem fm (K : FieldData) (a b : K.Carrier) : K.mul a b = a * b := rfl
theorem fz (K : FieldData) : K.zero = 0 := rfl
theorem fo (K : FieldData) : K.one = 1 := rfl
theorem fng (K : FieldData) (a : K.Carrier) : K.neg a = -a := rfl

theorem span_single (K : FieldData) (a v : K.Carrier × K.Carrier) :
    VecSpan K (fun y => y = a) v ↔ ∃ c : K.Carrier, v = (c * a.1, c * a.2) := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0, by simp only [fz]; ext <;> simp⟩
    | mem h => exact ⟨1, by subst h; ext <;> simp⟩
    | add _ _ ih1 ih2 =>
      obtain ⟨c1, rfl⟩ := ih1
      obtain ⟨c2, rfl⟩ := ih2
      exact ⟨c1 + c2, by simp only [fa]; ext <;> simp <;> ring⟩
    | smul c _ ih =>
      obtain ⟨c1, rfl⟩ := ih
      exact ⟨c * c1, by simp only [fm]; ext <;> simp <;> ring⟩
  · rintro ⟨c, rfl⟩
    exact VecSpan.smul c (VecSpan.mem rfl)

theorem lin (K : FieldData) (T : LinAut K) (v : K.Carrier × K.Carrier) :
    T.fn v = (v.1 * (T.fn (1, 0)).1 + v.2 * (T.fn (0, 1)).1,
      v.1 * (T.fn (1, 0)).2 + v.2 * (T.fn (0, 1)).2) := by
  have h1 := T.map_smul v.1 (1, 0)
  have h2 := T.map_smul v.2 (0, 1)
  have h3 := T.map_add (K.mul v.1 1, K.mul v.1 0) (K.mul v.2 0, K.mul v.2 1)
  dsimp only at h1 h2 h3
  rw [h1, h2] at h3
  have hv : (K.add (K.mul v.1 1) (K.mul v.2 0), K.add (K.mul v.1 0) (K.mul v.2 1)) = v := by
    simp only [fa, fm]; ext <;> simp
  rw [hv] at h3
  exact h3

theorem ne_zero_of (K : FieldData) (T : LinAut K) (c : K.Carrier)
    (h : ∀ v, T.fn v = (c * v.1, c * v.2)) : c ≠ 0 := by
  intro hc
  have e1 := h (1, 0)
  rw [hc] at e1
  have e2 : T.fn (1, 0) = T.fn (K.zero, K.zero) := by
    rw [e1, T.map_zero]; simp [fz]
  have := congrArg T.inv e2
  rw [T.left_inv, T.left_inv] at this
  exact K.one_ne_zero (congrArg Prod.fst this)

theorem nondeg (K : FieldData) : IsNonDegenerate (vecSpanCl K) := by
  intro X Y hU ⟨x, hx, hxY⟩ z hz
  have hs : VecSpan K (fun t => X t ∨ Y t) (K.add x.1 z.1, K.add x.2 z.2) :=
    VecSpan.add ((vecSpanCl K).monotone X _ (fun _ h => Or.inl h) x hx)
      ((vecSpanCl K).monotone Y _ (fun _ h => Or.inr h) z hz)
  rcases (hU _).1 hs with h | h
  · have := VecSpan.add h (VecSpan.smul (K.neg K.one) hx)
    have e : (K.add (K.add x.1 z.1, K.add x.2 z.2).1 (K.mul (K.neg K.one) x.1),
        K.add (K.add x.1 z.1, K.add x.2 z.2).2 (K.mul (K.neg K.one) x.2)) = z := by
      simp only [fa, fm, fng, fo]; ext <;> simp <;> ring
    rw [e] at this
    exact this
  · exfalso
    apply hxY
    have := VecSpan.add h (VecSpan.smul (K.neg K.one) hz)
    have e : (K.add (K.add x.1 z.1, K.add x.2 z.2).1 (K.mul (K.neg K.one) z.1),
        K.add (K.add x.1 z.1, K.add x.2 z.2).2 (K.mul (K.neg K.one) z.2)) = x := by
      simp only [fa, fm, fng, fo]; ext <;> simp <;> ring
    rw [e] at this
    exact this

theorem ker_scalar (K : FieldData) (T : LinAut K) :
    InKerChi (vecSpanCl K) (linAutToClosureAut K T) ↔
      ∃ c : K.Carrier, c ≠ K.zero ∧ ∀ v, T.fn v = (K.mul c v.1, K.mul c v.2) := by
  rw [ker_iff]
  constructor
  · intro h
    obtain ⟨c1, h1⟩ := (span_single K _ _).1 (h (1, 0)).1
    obtain ⟨c2, h2⟩ := (span_single K _ _).1 (h (0, 1)).1
    obtain ⟨c3, h3⟩ := (span_single K _ _).1 (h (1, 1)).1
    change T.fn (1, 0) = _ at h1
    change T.fn (0, 1) = _ at h2
    change T.fn (1, 1) = _ at h3
    have l3 := lin K T (1, 1)
    rw [h3, h1, h2] at l3
    simp only [Prod.mk.injEq, mul_one, mul_zero, one_mul, zero_add, add_zero] at l3
    obtain ⟨la, lb⟩ := l3
    have hall : ∀ v : K.Carrier × K.Carrier, T.fn v = (c1 * v.1, c1 * v.2) := by
      intro v
      rw [lin K T v, h1, h2]
      ext <;> simp <;> [ring; (rw [← lb, la]; ring)]
    exact ⟨c1, ne_zero_of K T c1 hall, hall⟩
  · rintro ⟨c, hc, hT⟩ a
    have hT' : ∀ v : K.Carrier × K.Carrier, T.fn v = (c * v.1, c * v.2) := hT
    have hc' : c ≠ 0 := hc
    refine ⟨(span_single K _ _).2 ⟨c, hT' a⟩, (span_single K _ _).2 ⟨c⁻¹, ?_⟩⟩
    change T.inv a = _
    have e := T.right_inv a
    rw [hT'] at e
    conv_rhs => rw [← e]
    ext <;> simp [hc']

def swapL (K : FieldData) : LinAut K where
  fn v := (v.2, v.1)
  inv v := (v.2, v.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_zero := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl

def shearL (K : FieldData) : LinAut K where
  fn v := (v.1, K.add v.1 v.2)
  inv v := (v.1, K.add (K.neg v.1) v.2)
  left_inv v := by simp only [fa, fng]; ext <;> simp
  right_inv v := by simp only [fa, fng]; ext <;> simp
  map_zero := by simp only [fa, fz]; ext <;> simp
  map_add u v := by simp only [fa]; ext <;> simp <;> ring
  map_smul c v := by simp only [fa, fm]; ext <;> simp <;> ring

theorem center_scalar (K : FieldData) (T : LinAut K) :
    (∃ c : K.Carrier, c ≠ K.zero ∧ ∀ v, T.fn v = (K.mul c v.1, K.mul c v.2)) ↔
      ∀ (G : LinAut K) (v : K.Carrier × K.Carrier), T.fn (G.fn v) = G.fn (T.fn v) := by
  constructor
  · rintro ⟨c, _, hT⟩ G v
    rw [hT, hT, G.map_smul]
  · intro h
    have hs := h (swapL K) (1, 0)
    have hh := h (shearL K) (1, 0)
    change T.fn (0, 1) = ((T.fn (1, 0)).2, (T.fn (1, 0)).1) at hs
    change T.fn (1, K.add 1 0) = ((T.fn (1, 0)).1, K.add (T.fn (1, 0)).1 (T.fn (1, 0)).2) at hh
    rw [lin K T (1, K.add 1 0), hs] at hh
    simp only [fa, Prod.mk.injEq, one_mul, add_zero] at hh
    obtain ⟨h1, h2⟩ := hh
    have hb : (T.fn (1, 0)).2 = 0 := by linear_combination h1
    have hall : ∀ v : K.Carrier × K.Carrier, T.fn v = ((T.fn (1, 0)).1 * v.1, (T.fn (1, 0)).1 * v.2) := by
      intro v
      rw [lin K T v, hs, hb]
      ext <;> simp <;> ring
    exact ⟨_, ne_zero_of K T _ hall, hall⟩

noncomputable def scal (K : FieldData) (c : K.Carrier) (hc : c ≠ 0) : LinAut K where
  fn v := (K.mul c v.1, K.mul c v.2)
  inv v := (c⁻¹ * v.1, c⁻¹ * v.2)
  left_inv v := by simp only [fm]; ext <;> field_simp
  right_inv v := by simp only [fm]; ext <;> field_simp
  map_zero := by simp only [fm, fz]; ext <;> simp
  map_add u v := by simp only [fa, fm]; ext <;> simp <;> ring
  map_smul c' v := by simp only [fm]; ext <;> simp <;> ring

/-! blockSpace -/

def bf : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun p => if p.1 = 0 then (p.1, p.2 + 1) else p

theorem bf_fst (p : Fin 2 × Fin 2) : (bf p).1 = p.1 := by
  unfold bf; split_ifs <;> rfl

theorem bf_bf (p : Fin 2 × Fin 2) : bf (bf p) = p := by
  revert p; decide

theorem presF (f : Fin 2 × Fin 2 → Fin 2 × Fin 2) (hff : ∀ p, f (f p) = p)
    (σ : Fin 2 → Fin 2) (hσ : ∀ p, (f p).1 = σ p.1) (hσσ : ∀ i, σ (σ i) = i)
    (S : Fin 2 × Fin 2 → Prop) (y : Fin 2 × Fin 2) :
    (∃ j, ∃ x, S x ∧ f x = (y.1, j)) ↔ ∃ x, (∃ j, S (x.1, j)) ∧ f x = y := by
  constructor
  · rintro ⟨j, x, hx, hxy⟩
    refine ⟨f y, ⟨x.2, ?_⟩, hff y⟩
    have h1 : y.1 = σ x.1 := by rw [← hσ x, hxy]
    have h2 : (f y).1 = x.1 := by rw [hσ y, h1, hσσ]
    rw [h2]
    exact hx
  · rintro ⟨x, ⟨j, hj⟩, rfl⟩
    refine ⟨(f (x.1, j)).2, (x.1, j), hj, ?_⟩
    refine Prod.ext ?_ rfl
    show (f (x.1, j)).1 = (f x).1
    rw [hσ, hσ]

def bAut : ClosureAut blockSpace where
  fn := bf
  inv := bf
  left_inv := bf_bf
  right_inv := bf_bf
  pres_cl S y := presF bf bf_bf id bf_fst (fun _ => rfl) S y

def rf : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun p => (p.1 + 1, p.2)

theorem rf_rf : ∀ p, rf (rf p) = p := by decide

def rAut : ClosureAut blockSpace where
  fn := rf
  inv := rf
  left_inv := rf_rf
  right_inv := rf_rf
  pres_cl S y := presF rf rf_rf (fun i => i + 1) (fun _ => rfl) (by decide) S y

theorem part3block :
     ¬ IsNonDegenerate blockSpace ∧
     (∀ x : blockSpace.Carrier, ¬ blockSpace.cl (fun _ => False) x) ∧
     (∃ f : ClosureAut blockSpace,
       f.fn (⟨0, by decide⟩, ⟨0, by decide⟩) ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) ∧
       InKerChi blockSpace f ∧
       ¬ InCenter blockSpace f) := by
  refine ⟨?_, ?_, bAut, (by decide : bf (0, 0) ≠ (0, 0)), ?_, ?_⟩
  · intro h
    have := h (fun p : Fin 2 × Fin 2 => p.1 = 0) (fun p : Fin 2 × Fin 2 => p.1 = 1) ?_
      ⟨(0, 0), ⟨0, rfl⟩, ?_⟩ (1, 0) ⟨0, rfl⟩
    · obtain ⟨j, hj⟩ := this
      simp at hj
    · intro z
      change (∃ j : Fin 2, (z.1 = 0 ∨ z.1 = 1)) ↔ (∃ j : Fin 2, z.1 = 0) ∨ (∃ j : Fin 2, z.1 = 1)
      constructor
      · rintro ⟨j, h | h⟩
        · exact Or.inl ⟨j, h⟩
        · exact Or.inr ⟨j, h⟩
      · rintro (⟨j, h⟩ | ⟨j, h⟩)
        · exact ⟨j, Or.inl h⟩
        · exact ⟨j, Or.inr h⟩
    · rintro ⟨j, hj⟩
      simp at hj
  · rintro x ⟨j, hj⟩
    exact hj
  · intro S hS x
    change S (bf x) ↔ S x
    have e : ((x : Fin 2 × Fin 2).1, (bf x).2) = bf x := Prod.ext (bf_fst x).symm rfl
    have e' : ((bf x).1, (x : Fin 2 × Fin 2).2) = x := Prod.ext (bf_fst x) rfl
    constructor
    · intro h
      exact hS x ⟨(bf x).2, e ▸ h⟩
    · intro h
      exact hS (bf x) ⟨x.2, e'.symm ▸ h⟩
  · intro h
    have := h rAut (1, 0)
    exact absurd this (by decide : ¬ (bf (rf (1, 0)) = rf (bf (1, 0))))

theorem part3F3 :
    IsNonDegenerate (vecSpanCl fieldF3) ∧
     (∃ T : LinAut fieldF3,
       T.fn (fieldF3.one, fieldF3.zero) ≠ (fieldF3.one, fieldF3.zero) ∧
       InKerChi (vecSpanCl fieldF3) (linAutToClosureAut fieldF3 T) ∧
       ∀ (G : LinAut fieldF3) (v : fieldF3.Carrier × fieldF3.Carrier),
         T.fn (G.fn v) = G.fn (T.fn v)) := by
  have hc : (⟨2, by decide⟩ : Fin 3) ≠ fieldF3.zero :=
    (by decide : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩)
  refine ⟨nondeg _, scal fieldF3 ⟨2, by decide⟩ hc, ?_, ?_, ?_⟩
  · intro h
    exact absurd (congrArg (fun p => (p.1 : Fin 3).val) h)
      (by decide : ¬ ((fieldF3.mul ⟨2, by decide⟩ fieldF3.one : Fin 3).val =
        (fieldF3.one : Fin 3).val))
  · exact (ker_scalar _ _).2 ⟨_, hc, fun _ => rfl⟩
  · exact (center_scalar _ _).1 ⟨_, hc, fun _ => rfl⟩

end OMA.S_mo_275557

theorem OMA.solution : type_of% @OMA.S_mo_275557.main :=
  ⟨OMA.S_mo_275557.part1,
   fun K => ⟨OMA.S_mo_275557.nondeg K, fun T =>
     ⟨OMA.S_mo_275557.ker_scalar K T, OMA.S_mo_275557.center_scalar K T⟩⟩,
   ⟨OMA.S_mo_275557.part3F3.1, OMA.S_mo_275557.part3F3.2, OMA.S_mo_275557.part3block⟩⟩
