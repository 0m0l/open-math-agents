import OMAStatements.S_mo_159973

namespace OMA.S_mo_159973
open SemidirectProduct

lemma conj_eq_one_test {X : Type*} [Group X] (x : X) :
    MulAut.conj x = 1 ↔ x ∈ Subgroup.center X := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h y
    have hh := DFunLike.congr_fun h y
    simpa [mul_assoc] using (congrArg (fun z => z * x) hh).symm
  · intro h
    apply MulEquiv.ext
    intro y
    simp [← h y, mul_assoc]

lemma complete_transport_forward {X Y : Type*} [Group X] [Group Y] (f : X ≃* Y)
    (h : IsCompleteGroup X) : IsCompleteGroup Y := by
  have hc (x : X) : MulAut.congr f (MulAut.conj x) = MulAut.conj (f x) := by
    ext y
    simp
  constructor
  · intro x y hxy
    apply f.symm.injective
    apply h.1
    apply (MulAut.congr f).injective
    simpa only [hc, f.apply_symm_apply] using hxy
  · intro a
    obtain ⟨x, hx⟩ := h.2 ((MulAut.congr f).symm a)
    exact ⟨f x, by rw [← hc, hx, MulEquiv.apply_symm_apply]⟩

lemma complete_transport {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) :
    IsCompleteGroup X ↔ IsCompleteGroup Y :=
  ⟨complete_transport_forward e, complete_transport_forward e.symm⟩

lemma characteristic_transport_forward {B X Y : Type*} [Group B] [Group X] [Group Y]
    (f : X ≃* Y) (k : B →* X) (l : B →* Y) (hf : ∀ b, f (k b) = l b)
    (hk : k.range.Characteristic) : l.range.Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap] at hk ⊢
  intro a y hy
  obtain ⟨b, rfl⟩ := hy
  have hb : k b ∈ k.range := ⟨b, rfl⟩
  obtain ⟨c, hc⟩ := hk ((MulAut.congr f).symm a) hb
  refine ⟨c, ?_⟩
  have hh := congrArg f hc
  simpa [hf] using hh

lemma characteristic_transport {B X Y : Type*} [Group B] [Group X] [Group Y]
    (e : X ≃* Y) (i : B →* X) (j : B →* Y) (h : ∀ b, e (i b) = j b) :
    i.range.Characteristic ↔ j.range.Characteristic := by
  refine ⟨characteristic_transport_forward e i j h,
    characteristic_transport_forward e.symm j i ?_⟩
  intro b
  rw [← h, e.symm_apply_apply]

section
variable {B Q : Type*} [Group B] [Group Q] {ρ : Q →* MulAut B}

lemma split_mem_range (x : B ⋊[ρ] Q) :
    x ∈ (inl (φ := ρ)).range ↔ x.right = 1 := by
  rw [range_inl_eq_ker_rightHom]
  rfl

lemma split_center_inl (b : B) : (inl b : B ⋊[ρ] Q) ∈ Subgroup.center (B ⋊[ρ] Q) ↔
    b ∈ Subgroup.center B ∧ ∀ q : Q, ρ q b = b := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro h
    constructor
    · intro c
      exact inl_injective (φ := ρ) (by simpa only [map_mul] using h (inl c))
    · intro q
      simpa using congrArg SemidirectProduct.left (h (inr q))
  · rintro ⟨hc, hf⟩ x
    apply SemidirectProduct.ext
    · simp [hf, hc]
    · simp

lemma split_conj_inl_left (b : B) (x : B ⋊[ρ] Q) :
    (MulAut.conj (inl b) x).left = b * x.left * ρ x.right b⁻¹ := by
  simp [← map_inv]

lemma split_conj_right (x y : B ⋊[ρ] Q) :
    (MulAut.conj x y).right = MulAut.conj x.right y.right := by
  simp

lemma split_centerless (hQ : IsCompleteGroup Q) :
    Function.Injective (MulAut.conj : (B ⋊[ρ] Q) →* MulAut (B ⋊[ρ] Q)) ↔
    (∀ b : B, b ∈ Subgroup.center B → (∀ q : Q, ρ q b = b) → b = 1) := by
  constructor
  · intro h b hb hf
    have e : (inl b : B ⋊[ρ] Q) = 1 := h (by
      rw [map_one, conj_eq_one_test, split_center_inl]
      exact ⟨hb, hf⟩)
    exact congrArg SemidirectProduct.left e
  · intro h x y hxy
    apply inv_mul_eq_one.mp
    let z := x⁻¹ * y
    have hz : z ∈ Subgroup.center (B ⋊[ρ] Q) := by
      rw [← conj_eq_one_test]
      simp [z, hxy]
    have hzQ : z.right ∈ Subgroup.center Q := by
      rw [Subgroup.mem_center_iff] at hz ⊢
      intro q
      simpa using congrArg SemidirectProduct.right (hz (inr q))
    have hz1 : z.right = 1 := hQ.1 (by rw [map_one, conj_eq_one_test]; exact hzQ)
    have hzinl : inl z.left = z := SemidirectProduct.ext rfl hz1.symm
    have hh := (split_center_inl (ρ := ρ) z.left).mp (hzinl ▸ hz)
    exact SemidirectProduct.ext (h _ hh.1 hh.2) hz1

abbrev SplitCompatible (ρ : Q →* MulAut B) (α : MulAut B) (d : Q → B) : Prop :=
    (∀ q r : Q, d (q * r) = d q * ρ q (d r)) ∧
    ∀ q : Q, α * ρ q = MulAut.conj (d q) * ρ q * α

def splitTwist (α : MulAut B) (d : Q → B) (h : SplitCompatible ρ α d) :
    MulAut (B ⋊[ρ] Q) where
  toFun x := ⟨α x.left * d x.right, x.right⟩
  invFun x := ⟨α.symm (x.left * (d x.right)⁻¹), x.right⟩
  left_inv x := SemidirectProduct.ext (by simp) rfl
  right_inv x := SemidirectProduct.ext (by simp) rfl
  map_mul' x y := by
    apply SemidirectProduct.ext
    · have hh := DFunLike.congr_fun (h.2 x.right) y.left
      change α (ρ x.right y.left) = d x.right * ρ x.right (α y.left) * (d x.right)⁻¹ at hh
      change α (x.left * ρ x.right y.left) * d (x.right * y.right) =
        α x.left * d x.right * ρ x.right (α y.left * d y.right)
      rw [h.1, map_mul, hh, map_mul]
      group
    · rfl

lemma splitTwist_one {α : MulAut B} {d : Q → B} (h : SplitCompatible ρ α d) : d 1 = 1 := by
  have hh := h.1 1 1
  simp only [one_mul, map_one, MulAut.one_apply] at hh
  exact mul_left_cancel (hh.symm.trans (mul_one _).symm)

lemma split_twist_inner (hQ : IsCompleteGroup Q) (hG : IsCompleteGroup (B ⋊[ρ] Q))
    (α : MulAut B) (d : Q → B) (h : SplitCompatible ρ α d) :
    ∃ b : B, α = MulAut.conj b ∧ ∀ q : Q, d q = b * ρ q (b⁻¹) := by
  obtain ⟨z, hz⟩ := hG.2 (splitTwist α d h)
  have hzQ : MulAut.conj z.right = 1 := by
    apply MulEquiv.ext
    intro q
    have hh := congrArg SemidirectProduct.right (DFunLike.congr_fun hz (inr q))
    change (MulAut.conj z (inr q)).right = q at hh
    simpa only [split_conj_right, right_inr, MulAut.one_apply] using hh
  have hz1 : z.right = 1 := hQ.1 (by simpa only [map_one] using hzQ)
  have hz' : inl z.left = z := SemidirectProduct.ext rfl hz1.symm
  rw [← hz'] at hz
  refine ⟨z.left, ?_, ?_⟩
  · apply MulEquiv.ext
    intro b
    have hh := congrArg SemidirectProduct.left (DFunLike.congr_fun hz (inl b))
    change (MulAut.conj (inl z.left) (inl b : B ⋊[ρ] Q)).left = α b * d 1 at hh
    simpa [split_conj_inl_left, splitTwist_one h] using hh.symm
  · intro q
    have hh := congrArg SemidirectProduct.left (DFunLike.congr_fun hz (inr q))
    change (MulAut.conj (inl z.left) (inr q : B ⋊[ρ] Q)).left = α 1 * d q at hh
    simpa [split_conj_inl_left] using hh.symm

lemma split_characteristic (hG : IsCompleteGroup (B ⋊[ρ] Q)) :
    (inl (φ := ρ)).range.Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro a x hx
  change a x ∈ (inl (φ := ρ)).range
  obtain ⟨z, rfl⟩ := hG.2 a
  rw [split_mem_range] at hx ⊢
  simp [hx]

def splitInduce (a : MulAut (B ⋊[ρ] Q)) : Q →* Q :=
  rightHom.comp (a.toMonoidHom.comp inr)

lemma split_induce_apply (hc : (inl (φ := ρ)).range.Characteristic)
    (a : MulAut (B ⋊[ρ] Q)) (x : B ⋊[ρ] Q) :
    splitInduce a x.right = (a x).right := by
  have hh : a (inl x.left) ∈ (inl (φ := ρ)).range := by
    exact Subgroup.characteristic_iff_le_comap.mp hc a ⟨x.left, rfl⟩
  rw [split_mem_range] at hh
  change (a (inr x.right)).right = (a x).right
  conv_rhs => rw [← inl_left_mul_inr_right x, map_mul, mul_right, hh, one_mul]

def splitInduceEquiv (hc : (inl (φ := ρ)).range.Characteristic)
    (a : MulAut (B ⋊[ρ] Q)) : MulAut Q where
  toFun := splitInduce a
  invFun := splitInduce a.symm
  left_inv q := by
    change splitInduce a.symm (splitInduce a ((inr q : B ⋊[ρ] Q).right)) = q
    rw [split_induce_apply hc, split_induce_apply hc, a.symm_apply_apply, right_inr]
  right_inv q := by
    change splitInduce a (splitInduce a.symm ((inr q : B ⋊[ρ] Q).right)) = q
    rw [split_induce_apply hc, split_induce_apply hc, a.apply_symm_apply, right_inr]
  map_mul' := (splitInduce a).map_mul

lemma split_induce_equiv_apply (hc : (inl (φ := ρ)).range.Characteristic)
    (a : MulAut (B ⋊[ρ] Q)) (x : B ⋊[ρ] Q) :
    splitInduceEquiv hc a x.right = (a x).right := split_induce_apply hc a x

lemma split_fiber_apply (a : MulAut (B ⋊[ρ] Q))
    (ha : ∀ x, (a x).right = x.right) (b : B) :
    (inl ((a (inl b)).left) : B ⋊[ρ] Q) = a (inl b) :=
  SemidirectProduct.ext rfl (ha (inl b)).symm

def splitFiber (a : MulAut (B ⋊[ρ] Q)) (ha : ∀ x, (a x).right = x.right) : MulAut B where
  toFun b := (a (inl b)).left
  invFun b := (a.symm (inl b)).left
  left_inv b := by
    dsimp only
    rw [split_fiber_apply a ha, a.symm_apply_apply, left_inl]
  right_inv b := by
    dsimp only
    have hs (x : B ⋊[ρ] Q) : (a.symm x).right = x.right := by
      simpa using (ha (a.symm x)).symm
    rw [split_fiber_apply a.symm hs, a.apply_symm_apply, left_inl]
  map_mul' b c := by
    rw [map_mul inl, map_mul a, mul_left, ha, right_inl, map_one, MulAut.one_apply]

lemma split_fiber_formula (a : MulAut (B ⋊[ρ] Q)) (ha : ∀ x, (a x).right = x.right)
    (x : B ⋊[ρ] Q) : (a x).left = splitFiber a ha x.left * (a (inr x.right)).left := by
  conv_lhs => rw [← inl_left_mul_inr_right x, map_mul, mul_left, ha, right_inl,
    map_one, MulAut.one_apply]
  rfl

lemma split_fiber_compatible (a : MulAut (B ⋊[ρ] Q)) (ha : ∀ x, (a x).right = x.right) :
    SplitCompatible ρ (splitFiber a ha) (fun q => (a (inr q)).left) := by
  constructor
  · intro q r
    dsimp only
    rw [map_mul inr, map_mul a, mul_left, ha, right_inr]
  · intro q
    apply MulEquiv.ext
    intro b
    have he : (inr q * inl b : B ⋊[ρ] Q) = inl (ρ q b) * inr q := by
      apply SemidirectProduct.ext <;> simp
    have hh := congrArg (fun x => (a x).left) he
    simp only [map_mul, mul_left, ha, right_inr, right_inl, map_one, MulAut.one_apply] at hh
    change (a (inl (ρ q b))).left =
      (a (inr q)).left * ρ q (a (inl b)).left * (a (inr q)).left⁻¹
    simpa [mul_assoc] using (congrArg (fun x : B => x * (a (inr q)).left⁻¹) hh).symm

lemma split_all_inner (hQ : IsCompleteGroup Q)
    (hc : (inl (φ := ρ)).range.Characteristic)
    (h : ∀ (α : MulAut B) (d : Q → B), SplitCompatible ρ α d →
      ∃ b : B, α = MulAut.conj b ∧ ∀ q : Q, d q = b * ρ q (b⁻¹)) :
    Function.Surjective (MulAut.conj : (B ⋊[ρ] Q) →* MulAut (B ⋊[ρ] Q)) := by
  intro a
  obtain ⟨q, hq⟩ := hQ.2 (splitInduceEquiv hc a)
  let a₀ : MulAut (B ⋊[ρ] Q) := MulAut.conj (inr q)⁻¹ * a
  have ha₀ (x : B ⋊[ρ] Q) : (a₀ x).right = x.right := by
    change (MulAut.conj (inr q)⁻¹ (a x)).right = x.right
    rw [split_conj_right, inv_right, right_inr, ← split_induce_equiv_apply hc a x, ← hq]
    simp [MulAut.conj_apply, mul_assoc]
  obtain ⟨b, hb, hd⟩ := h _ _ (split_fiber_compatible a₀ ha₀)
  have h₀ : a₀ = MulAut.conj (inl b) := by
    apply MulEquiv.ext
    intro x
    apply SemidirectProduct.ext
    · rw [split_fiber_formula a₀ ha₀, hb, hd, split_conj_inl_left, MulAut.conj_apply]
      group
    · rw [ha₀, split_conj_right, right_inl, map_one, MulAut.one_apply]
  refine ⟨inr q * inl b, ?_⟩
  rw [map_mul, ← h₀]
  simp [a₀]

lemma split_complete (hQ : IsCompleteGroup Q) :
    IsCompleteGroup (B ⋊[ρ] Q) ↔
    (∀ b : B, b ∈ Subgroup.center B → (∀ q : Q, ρ q b = b) → b = 1) ∧
    (inl (φ := ρ)).range.Characteristic ∧
    (∀ (α : MulAut B) (d : Q → B),
      (∀ q r : Q, d (q * r) = d q * ρ q (d r)) →
      (∀ q : Q, α * ρ q = MulAut.conj (d q) * ρ q * α) →
      ∃ b : B, α = MulAut.conj b ∧ ∀ q : Q, d q = b * ρ q (b⁻¹)) := by
  constructor
  · intro h
    refine ⟨(split_centerless hQ).mp h.1, split_characteristic h, ?_⟩
    intro α d hd ha
    exact split_twist_inner hQ h α d ⟨hd, ha⟩
  · rintro ⟨hz, hc, hi⟩
    refine ⟨(split_centerless hQ).mpr hz, split_all_inner hQ hc ?_⟩
    exact fun α d h => hi α d h.1 h.2

end

section
variable {A B H : Type*} [Group A] [Group B] [Group H]
variable (θ₁ : H →* MulAut A) (θ₂ : H →* MulAut B)

abbrev regroupAction : (A ⋊[θ₁] H) →* MulAut B :=
  θ₂.comp (rightHom (φ := θ₁))

def regroup : ((A × B) ⋊[diagonalAction θ₁ θ₂] H) ≃*
    (B ⋊[regroupAction θ₁ θ₂] (A ⋊[θ₁] H)) where
  toFun g := ⟨g.left.2, ⟨g.left.1, g.right⟩⟩
  invFun g := ⟨(g.right.left, g.left), g.right.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end
end OMA.S_mo_159973

open OMA.S_mo_159973 SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_159973.main := by
  intro A B H _ _ _ θ₁ θ₂ _ hQ
  dsimp only
  rw [complete_transport (regroup θ₁ θ₂), split_complete hQ]
  have hc := characteristic_transport (regroup θ₁ θ₂)
    ((inl (φ := diagonalAction θ₁ θ₂)).comp (MonoidHom.inr A B))
    (inl (φ := regroupAction θ₁ θ₂)) (fun _ => rfl)
  rw [← hc]
  have hf (b : B) : (∀ q : A ⋊[θ₁] H, θ₂ q.right b = b) ↔ ∀ h : H, θ₂ h b = b :=
    ⟨fun h x => h ⟨1, x⟩, fun h q => h q.right⟩
  change ((∀ b : B, b ∈ Subgroup.center B → (∀ q : A ⋊[θ₁] H, θ₂ q.right b = b) → b = 1) ∧ _) ↔ _
  simp only [hf] <;> rfl
