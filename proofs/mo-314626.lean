import OMAStatements.S_mo_314626

namespace OMA.X_mo_314626

open OMA.S_mo_314626
open scoped BigOperators

/- An affine coordinate change has an integer carry. Its cup product with the
rotation coordinate gives an ordinary cocycle after summing over the frames. -/
section Cocycle

variable {G X : Type} [Group G] {m : ℕ}
variable (act : G → Equiv.Perm X) (a s : G → X → ℤ)

def numerator (g h : G) (x : X) : ℤ :=
  a g (act h x) + s g (act h x) * a h x - a (g * h) x

def carry (g h : G) (x : X) : ℤ := numerator act a s g h x / m

def summand (g h k : G) (x : X) : ZMod m :=
  (a g (act (h * k) x) * s g (act (h * k) x) * carry (m := m) act a s h k x : ℤ)

def swept [Fintype X] (g h k : G) : ZMod m := ∑ x, summand act a s g h k x

lemma carry_mul
    (ha : ∀ g h x, (a (g * h) x : ZMod m) =
      (a g (act h x) : ZMod m) + (s g (act h x) : ZMod m) * (a h x : ZMod m))
    (g h : G) (x : X) :
    carry (m := m) act a s g h x * m = numerator act a s g h x := by
  apply Int.ediv_mul_cancel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp [numerator, ha]

lemma carry_id
    (hm : m ≠ 0) (hact : ∀ g h x, act (g * h) x = act g (act h x))
    (hs : ∀ g h x, s (g * h) x = s g (act h x) * s h x)
    (ha : ∀ g h x, (a (g * h) x : ZMod m) =
      (a g (act h x) : ZMod m) + (s g (act h x) : ZMod m) * (a h x : ZMod m))
    (g h k : G) (x : X) :
    s g (act (h * k) x) * carry (m := m) act a s h k x -
      carry (m := m) act a s (g * h) k x + carry (m := m) act a s g (h * k) x -
      carry (m := m) act a s g h (act k x) = 0 := by
  have eq : (s g (act (h * k) x) * carry (m := m) act a s h k x -
      carry (m := m) act a s (g * h) k x + carry (m := m) act a s g (h * k) x -
      carry (m := m) act a s g h (act k x)) * (m : ℤ) = 0 := by
    rw [sub_mul, add_mul, sub_mul, mul_assoc, carry_mul act a s ha, carry_mul act a s ha,
      carry_mul act a s ha, carry_mul act a s ha]
    simp only [numerator, hact, hs, mul_assoc]
    ring
  exact (mul_eq_zero.mp eq).resolve_right (by exact_mod_cast hm)

lemma summand_id
    (hm : m ≠ 0) (hact : ∀ g h x, act (g * h) x = act g (act h x))
    (hs : ∀ g h x, s (g * h) x = s g (act h x) * s h x)
    (hsq : ∀ g x, s g x * s g x = 1)
    (ha : ∀ g h x, (a (g * h) x : ZMod m) =
      (a g (act h x) : ZMod m) + (s g (act h x) : ZMod m) * (a h x : ZMod m))
    (g h k l : G) (x : X) :
    summand (m := m) act a s h k l x - summand act a s (g * h) k l x +
      summand act a s g (h * k) l x - summand act a s g h (k * l) x +
      summand act a s g h k (act l x) = 0 := by
  have hb := congrArg (fun v : ℤ => (v : ZMod m)) (carry_id act a s hm hact hs ha h k l x)
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_zero] at hb
  have hsign := congrArg (fun v : ℤ => (v : ZMod m)) (hsq g (act h (act k (act l x))))
  simp only [Int.cast_mul, Int.cast_one] at hsign
  simp only [summand, Int.cast_mul, ha, hs]
  simp only [hact] at hb hsign ⊢
  linear_combination -(a g (act h (act k (act l x))) : ZMod m) *
    (s g (act h (act k (act l x))) : ZMod m) * hb -
    (a h (act k (act l x)) : ZMod m) * (s h (act k (act l x)) : ZMod m) *
      (carry (m := m) act a s k l x : ZMod m) * hsign

lemma swept_isCocycle [Fintype X]
    (hm : m ≠ 0) (hact : ∀ g h x, act (g * h) x = act g (act h x))
    (hs : ∀ g h x, s (g * h) x = s g (act h x) * s h x)
    (hsq : ∀ g x, s g x * s g x = 1)
    (ha : ∀ g h x, (a (g * h) x : ZMod m) =
      (a g (act h x) : ZMod m) + (s g (act h x) : ZMod m) * (a h x : ZMod m))
    (g h k l : G) :
    swept (m := m) act a s h k l - swept act a s (g * h) k l +
      swept act a s g (h * k) l - swept act a s g h (k * l) +
      swept act a s g h k = 0 := by
  have shift : (∑ x, summand (m := m) act a s g h k x) =
      ∑ x, summand act a s g h k (act l x) :=
    Finset.sum_equiv (act l).symm (by simp) (by simp)
  unfold swept
  rw [shift, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun x _ => summand_id act a s hm hact hs hsq ha g h k l x

end Cocycle


section Affine

variable {m : ℕ}

def orient (p : Equiv.Perm (ZMod m)) : ℤ :=
  if p 1 = p 0 + 1 then 1 else -1

def Affine (p : Equiv.Perm (ZMod m)) : Prop :=
  ∀ j, p j = p 0 + (orient p : ZMod m) * j

lemma orient_sq (p : Equiv.Perm (ZMod m)) : orient p * orient p = 1 := by
  simp only [orient]
  split <;> decide

lemma orient_mul (hchar : (1 : ZMod m) ≠ -1) {p q : Equiv.Perm (ZMod m)}
    (hp : Affine p) (hq : Affine q) : orient (p * q) = orient p * orient q := by
  have hiff : ((p * q) 1 = (p * q) 0 + 1) ↔
      (orient p : ZMod m) * (orient q : ZMod m) = 1 := by
    change p (q 1) = p (q 0) + 1 ↔ _
    rw [hp (q 1), hp (q 0), hq 1]
    simp only [mul_one, mul_add, add_assoc]
    rw [add_right_inj, add_right_inj]
  change (if (p * q) 1 = (p * q) 0 + 1 then 1 else -1) = _
  simp only [hiff]
  by_cases h₁ : p 1 = p 0 + 1 <;> by_cases h₂ : q 1 = q 0 + 1 <;>
    simp [orient, h₁, h₂, Ne.symm hchar]

variable [NeZero m] {G X : Type} [Group G] [Fintype X]
variable (act : G → Equiv.Perm X) (localPerm : G → X → Equiv.Perm (ZMod m))

def affineC (g h k : G) : ZMod m :=
  swept act (fun p x => ((localPerm p x) 0).val) (fun p x => orient (localPerm p x)) g h k

lemma affineC_id (hchar : (1 : ZMod m) ≠ -1)
    (hact : ∀ g h x, act (g * h) x = act g (act h x))
    (hcomp : ∀ g h x, localPerm (g * h) x = localPerm g (act h x) * localPerm h x)
    (haf : ∀ g x, Affine (localPerm g x))
    (g h k l : G) :
    affineC act localPerm h k l - affineC act localPerm (g * h) k l +
      affineC act localPerm g (h * k) l - affineC act localPerm g h (k * l) +
      affineC act localPerm g h k = 0 := by
  apply swept_isCocycle
  · exact NeZero.ne m
  · exact hact
  · intro g h x
    rw [hcomp]
    exact orient_mul hchar (haf _ _) (haf _ _)
  · exact fun g x => orient_sq (localPerm g x)
  · intro g h x
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, hcomp, Equiv.Perm.mul_apply]
    exact haf g (act h x) _

lemma affineC_zero (g h k : G) (hf : ∀ x, localPerm g x 0 = 0) :
    affineC act localPerm g h k = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  simp [summand, hf]

end Affine

def root3 : Equiv.Perm (ZMod 3) := Equiv.addRight 2

def frame3 (p : Equiv.Perm (Fin 3)) (_ : Unit) : Equiv.Perm (ZMod 3) :=
  root3.trans (p.trans root3.symm)

def act3 (_ : Equiv.Perm (Fin 3)) : Equiv.Perm Unit := Equiv.refl _

lemma frame3_affine : ∀ p x, Affine (frame3 p x) := by
  unfold Affine
  decide +kernel

/- The three choices for the partner opposite vertex three parametrize the
square structures on four vertices. All frames use vertex three as origin. -/
def squareFrame (i : Fin 3) : Equiv.Perm (ZMod 4) :=
  (Equiv.addRight 3).trans (Equiv.swap 1 (Fin.castLE (by decide : 3 ≤ 4) i))

def opposite4 (i : Fin 3) : Equiv.Perm (ZMod 4) :=
  (squareFrame i).symm.trans ((Equiv.addRight 2).trans (squareFrame i))

def move4 (p : Equiv.Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  Fin.ofNat 3 (p (opposite4 i (p.symm 3))).val

lemma move4_one : ∀ i, move4 1 i = i := by decide +kernel

set_option maxHeartbeats 1500000 in
lemma move4_mul : ∀ p q i, move4 (p * q) i = move4 p (move4 q i) := by
  decide +kernel

def act4 (p : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 3) where
  toFun := move4 p
  invFun := move4 p.symm
  left_inv i := by
    rw [← move4_mul]
    change move4 (p⁻¹ * p) i = i
    rw [inv_mul_cancel, move4_one]
  right_inv i := by
    rw [← move4_mul]
    change move4 (p * p⁻¹) i = i
    rw [mul_inv_cancel, move4_one]

def frame4 (p : Equiv.Perm (Fin 4)) (i : Fin 3) : Equiv.Perm (ZMod 4) :=
  (squareFrame i).trans (p.trans (squareFrame (move4 p i)).symm)

lemma frame4_affine : ∀ p x, Affine (frame4 p x) := by
  unfold Affine
  decide +kernel

def c3 (g h k : Equiv.Perm (Fin 3)) : ZMod 3 := affineC act3 frame3 g h k

def c4 (g h k : Equiv.Perm (Fin 4)) : ZMod 4 := affineC act4 frame4 g h k

lemma c3_id (g h k l : Equiv.Perm (Fin 3)) :
    c3 h k l - c3 (g * h) k l + c3 g (h * k) l - c3 g h (k * l) + c3 g h k = 0 := by
  apply affineC_id act3 frame3 (by decide) (fun _ _ _ => rfl) _ frame3_affine
  intro g h x
  apply Equiv.ext
  intro i
  let g' : Equiv.Perm (ZMod 3) := g
  let h' : Equiv.Perm (ZMod 3) := h
  change root3.symm (g' (h' (root3 i))) =
    root3.symm (g' (root3 (root3.symm (h' (root3 i)))))
  rw [Equiv.apply_symm_apply]

lemma c4_id (g h k l : Equiv.Perm (Fin 4)) :
    c4 h k l - c4 (g * h) k l + c4 g (h * k) l - c4 g h (k * l) + c4 g h k = 0 := by
  apply affineC_id act4 frame4 (by decide) move4_mul _ frame4_affine
  intro g h x
  apply Equiv.ext
  intro i
  let g' : Equiv.Perm (ZMod 4) := g
  let h' : Equiv.Perm (ZMod 4) := h
  change (squareFrame (move4 (g * h) x)).symm (g' (h' (squareFrame x i))) =
    (squareFrame (move4 g (move4 h x))).symm
      (g' (squareFrame (move4 h x) ((squareFrame (move4 h x)).symm (h' (squareFrame x i)))))
  rw [move4_mul, Equiv.apply_symm_apply]

lemma frame3_zero : ∀ (g : Equiv.Perm (Fin 3)) x, g (Fin.last 2) = Fin.last 2 →
    frame3 g x 0 = 0 := by decide +kernel

lemma frame4_zero : ∀ (g : Equiv.Perm (Fin 4)) x, g (Fin.last 3) = Fin.last 3 →
    frame4 g x 0 = 0 := by decide +kernel

lemma c3_zero (g h k : Equiv.Perm (Fin 3)) (hf : g (Fin.last 2) = Fin.last 2) : c3 g h k = 0 :=
  affineC_zero act3 frame3 g h k (fun x => frame3_zero g x hf)

lemma c4_zero (g h k : Equiv.Perm (Fin 4)) (hf : g (Fin.last 3) = Fin.last 3) : c4 g h k = 0 :=
  affineC_zero act4 frame4 g h k (fun x => frame4_zero g x hf)

def rotation3 : Equiv.Perm (Fin 3) := Equiv.addRight (1 : ZMod 3)

def rotation4 : Equiv.Perm (Fin 4) := Equiv.addRight (1 : ZMod 4)

lemma rotation3_pow : rotation3 ^ 3 = 1 := by decide +kernel

lemma rotation4_pow : rotation4 ^ 4 = 1 := by decide +kernel

lemma c3_eval : ∑ i ∈ Finset.range 3, c3 rotation3 (rotation3 ^ i) rotation3 = 1 := by
  decide +kernel

lemma c4_eval : ∑ i ∈ Finset.range 4, c4 rotation4 (rotation4 ^ i) rotation4 = 1 := by
  decide +kernel

section Subsets

variable {m n : ℕ}

abbrev Subsets (m n : ℕ) := {s : Finset (Fin n) // s.card = m}

def subsetMove (p : Equiv.Perm (Fin n)) : Equiv.Perm (Subsets m n) where
  toFun x := ⟨x.val.map p.toEmbedding, (Finset.card_map _).trans x.property⟩
  invFun x := ⟨x.val.map p.symm.toEmbedding, (Finset.card_map _).trans x.property⟩
  left_inv x := Subtype.ext (Finset.ext fun z => by simp [Finset.mem_map_equiv])
  right_inv x := Subtype.ext (Finset.ext fun z => by simp [Finset.mem_map_equiv])

lemma subsetMove_mul (p q : Equiv.Perm (Fin n)) (x : Subsets m n) :
    subsetMove (p * q) x = subsetMove p (subsetMove q x) := by
  apply Subtype.ext
  apply Finset.ext
  intro i
  change i ∈ x.val.map (p * q).toEmbedding ↔ i ∈ (x.val.map q.toEmbedding).map p.toEmbedding
  simp only [Finset.mem_map_equiv]
  rfl

def label (x : Subsets m n) : Fin m ≃ {i : Fin n // i ∈ x.val} :=
  (x.val.orderIsoOfFin x.property).toEquiv

def mapMember (p : Equiv.Perm (Fin n)) (x : Subsets m n) :
    {i : Fin n // i ∈ x.val} ≃ {i : Fin n // i ∈ (subsetMove p x).val} where
  toFun i := ⟨p i.val, (Finset.mem_map' p.toEmbedding).2 i.property⟩
  invFun i := ⟨p.symm i.val, Finset.mem_map_equiv.mp i.property⟩
  left_inv i := Subtype.ext (p.symm_apply_apply i.val)
  right_inv i := Subtype.ext (p.apply_symm_apply i.val)

def localize (p : Equiv.Perm (Fin n)) (x : Subsets m n) : Equiv.Perm (Fin m) :=
  (label x).trans ((mapMember p x).trans (label (subsetMove p x)).symm)

lemma localize_label (p : Equiv.Perm (Fin n)) (x : Subsets m n) (i : Fin m) :
    (label (subsetMove p x) (localize p x i)).val = p (label x i).val := by
  change ((label (subsetMove p x)) ((label (subsetMove p x)).symm
    (mapMember p x (label x i)))).val = p (label x i).val
  rw [Equiv.apply_symm_apply]
  rfl

lemma localize_mul (p q : Equiv.Perm (Fin n)) (x : Subsets m n) :
    localize (p * q) x = localize p (subsetMove q x) * localize q x := by
  apply Equiv.ext
  intro i
  apply (label (subsetMove (p * q) x)).injective
  apply Subtype.ext
  rw [localize_label, subsetMove_mul]
  change p (q (label x i).val) =
    (label (subsetMove p (subsetMove q x)) (localize p (subsetMove q x) (localize q x i))).val
  rw [localize_label, localize_label]

variable {R : Type} [CommRing R]
variable (c : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → R)

/- Transport the local cocycle along the action on subsets of size m. -/
def liftC (g h k : Equiv.Perm (Fin n)) : R :=
  ∑ x : Subsets m n, c (localize g (subsetMove (h * k) x))
    (localize h (subsetMove k x)) (localize k x)

lemma liftC_id
    (hc : ∀ g h k l, c h k l - c (g * h) k l + c g (h * k) l - c g h (k * l) + c g h k = 0)
    (g h k l : Equiv.Perm (Fin n)) :
    liftC c h k l - liftC c (g * h) k l + liftC c g (h * k) l - liftC c g h (k * l) +
      liftC c g h k = 0 := by
  have shift : liftC c g h k = ∑ x : Subsets m n,
      c (localize g (subsetMove (h * k) (subsetMove l x)))
        (localize h (subsetMove k (subsetMove l x))) (localize k (subsetMove l x)) := by
    unfold liftC
    exact Finset.sum_equiv (subsetMove l).symm (by simp) (by simp)
  rw [shift]
  unfold liftC
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro x _
  simpa only [subsetMove_mul, localize_mul] using
    hc (localize g (subsetMove ((h * k) * l) x)) (localize h (subsetMove (k * l) x))
      (localize k (subsetMove l x)) (localize l x)

def firstBlock (hmn : m ≤ n) : Subsets m n :=
  ⟨Finset.univ.map (Fin.castLEEmb hmn), by simp⟩

lemma mem_firstBlock (hmn : m ≤ n) (i : Fin n) : i ∈ (firstBlock hmn).val ↔ i.val < m := by
  change i ∈ Finset.univ.map (Fin.castLEEmb hmn) ↔ i.val < m
  constructor
  · intro hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.isLt
  · intro hi
    exact Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

lemma label_firstBlock (hmn : m ≤ n) (i : Fin m) :
    (label (firstBlock hmn) i).val = Fin.castLE hmn i := by
  change (firstBlock hmn).val.orderEmbOfFin (firstBlock hmn).property i = _
  symm
  exact congrFun (Finset.orderEmbOfFin_unique (firstBlock hmn).property
    (fun j => (mem_firstBlock hmn _).mpr j.isLt) (fun _ _ h => h)) i

def extendBlock (hmn : m ≤ n) : Equiv.Perm (Fin m) →* Equiv.Perm (Fin n) :=
  Equiv.Perm.extendDomainHom (label (firstBlock hmn))

lemma extendBlock_inside (hmn : m ≤ n) (p : Equiv.Perm (Fin m)) (i : Fin m) :
    extendBlock hmn p (Fin.castLE hmn i) = Fin.castLE hmn (p i) := by
  rw [← label_firstBlock hmn i, ← label_firstBlock hmn (p i)]
  exact Equiv.Perm.extendDomain_apply_image _ _ _

lemma extendBlock_outside (hmn : m ≤ n) (p : Equiv.Perm (Fin m)) (i : Fin n)
    (hi : m ≤ i.val) : extendBlock hmn p i = i := by
  exact Equiv.Perm.extendDomain_apply_not_subtype (e := p) (f := label (firstBlock hmn))
    (fun h => (Nat.not_lt_of_ge hi) ((mem_firstBlock hmn i).mp h))

lemma subsetMove_firstBlock (hmn : m ≤ n) (p : Equiv.Perm (Fin m)) :
    subsetMove (extendBlock hmn p) (firstBlock hmn) = firstBlock hmn := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have h := (mem_firstBlock hmn j).mp hj
    let k : Fin m := ⟨j.val, h⟩
    change extendBlock hmn p (Fin.castLE hmn k) ∈ _
    rw [extendBlock_inside]
    exact (mem_firstBlock hmn _).mpr (p k).isLt
  · rw [(firstBlock hmn).property, (subsetMove (extendBlock hmn p) (firstBlock hmn)).property]

lemma localize_firstBlock (hmn : m ≤ n) (p : Equiv.Perm (Fin m)) :
    localize (extendBlock hmn p) (firstBlock hmn) = p := by
  apply Equiv.ext
  intro i
  apply (label (subsetMove (extendBlock hmn p) (firstBlock hmn))).injective
  apply Subtype.ext
  rw [localize_label, subsetMove_firstBlock, label_firstBlock, label_firstBlock, extendBlock_inside]

lemma subsetMove_max (hmn : m ≤ n) (p : Equiv.Perm (Fin m))
    (x : Subsets m n) (j : Fin m) (hj : ∀ i : Fin m, i ≤ j)
    (hlarge : m ≤ (label x j).val.val) :
    (label (subsetMove (extendBlock hmn p) x) j).val = (label x j).val := by
  let g := extendBlock hmn p
  let y := subsetMove g x
  let a := (label x j).val
  have ha : g a = a := extendBlock_outside hmn p a hlarge
  have hab : ∀ z ∈ x.val, z ≤ a := by
    intro z hz
    obtain ⟨i, hi⟩ := (label x).surjective ⟨z, hz⟩
    have h := (x.val.orderIsoOfFin x.property).monotone (hj i)
    change (label x i).val ≤ a at h
    rw [hi] at h
    exact h
  have hya : a ∈ y.val := by
    rw [← ha]
    exact Finset.mem_map_of_mem g.toEmbedding (label x j).property
  have hy : ∀ z ∈ y.val, z ≤ a := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    by_cases hi' : i.val < m
    · let k : Fin m := ⟨i.val, hi'⟩
      change g (Fin.castLE hmn k) ≤ a
      rw [extendBlock_inside]
      exact Fin.le_def.mpr (Nat.le_trans (p k).isLt.le hlarge)
    · change g i ≤ a
      rw [extendBlock_outside hmn p i (Nat.le_of_not_gt hi')]
      exact hab i hi
  apply le_antisymm (hy _ (label y j).property)
  obtain ⟨i, hi⟩ := (label y).surjective ⟨a, hya⟩
  have hh := (y.val.orderIsoOfFin y.property).monotone (hj i)
  change (label y i).val ≤ (label y j).val at hh
  rw [hi] at hh
  exact hh

lemma localize_other (hmn : m ≤ n) (p : Equiv.Perm (Fin m))
    (x : Subsets m n) (hx : x ≠ firstBlock hmn) (j : Fin m) (hj : ∀ i : Fin m, i ≤ j) :
    localize (extendBlock hmn p) x j = j := by
  have hlarge : m ≤ (label x j).val.val := by
    by_contra! h
    apply hx
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le _ (by rw [x.property, (firstBlock hmn).property])
    intro z hz
    apply (mem_firstBlock hmn _).mpr
    obtain ⟨i, hi⟩ := (label x).surjective ⟨z, hz⟩
    have hh := (x.val.orderIsoOfFin x.property).monotone (hj i)
    change (label x i).val.val ≤ (label x j).val.val at hh
    rw [hi] at hh
    exact hh.trans_lt h
  apply (label (subsetMove (extendBlock hmn p) x)).injective
  apply Subtype.ext
  rw [localize_label, extendBlock_outside hmn p _ hlarge, subsetMove_max hmn p x j hj hlarge]

lemma subsetMove_other (hmn : m ≤ n) (p : Equiv.Perm (Fin m))
    (x : Subsets m n) (hx : x ≠ firstBlock hmn) :
    subsetMove (extendBlock hmn p) x ≠ firstBlock hmn := by
  rw [← subsetMove_firstBlock hmn p]
  exact (subsetMove (extendBlock hmn p)).injective.ne hx

lemma liftC_extend (hmn : m ≤ n) (j : Fin m) (hj : ∀ i : Fin m, i ≤ j)
    (hc : ∀ g h k, g j = j → c g h k = 0) (g h k : Equiv.Perm (Fin m)) :
    liftC c (extendBlock hmn g) (extendBlock hmn h) (extendBlock hmn k) = c g h k := by
  unfold liftC
  simp only [← map_mul]
  rw [Finset.sum_eq_single_of_mem (firstBlock hmn) (Finset.mem_univ _)]
  · simp only [subsetMove_firstBlock, localize_firstBlock]
  · intro x _ hx
    exact hc _ _ _ (localize_other hmn g _ (subsetMove_other hmn (h * k) x hx) j hj)

end Subsets

lemma cycle_detect {G : Type} [Group G] {m : ℕ}
    (c : G → G → G → ZMod m) (t : G) (ht : t ^ m = 1)
    (heval : ∑ i ∈ Finset.range m, c t (t ^ i) t = 1) (a : ZMod m)
    (f : G → G → ZMod m)
    (hf : ∀ g h k, a * c g h k = f h k - f (g * h) k + f g (h * k) - f g h) : a = 0 := by
  calc
    a = ∑ i ∈ Finset.range m, a * c t (t ^ i) t := by rw [← Finset.mul_sum, heval, mul_one]
    _ = ∑ i ∈ Finset.range m,
        ((f (t ^ i) t - f (t ^ (i + 1)) t) + (f t (t ^ (i + 1)) - f t (t ^ i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hf, ← pow_succ', ← pow_succ]
      ring
    _ = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun i => f (t ^ i) t),
        Finset.sum_range_sub (fun i => f t (t ^ i))]
      simp [ht]

lemma lift_detect {m n : ℕ} (hmn : m ≤ n) (j : Fin m) (hj : ∀ i, i ≤ j)
    (c : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → Equiv.Perm (Fin m) → ZMod m)
    (hc : ∀ g h k, g j = j → c g h k = 0)
    (t : Equiv.Perm (Fin m)) (ht : t ^ m = 1)
    (heval : ∑ i ∈ Finset.range m, c t (t ^ i) t = 1) (a : ZMod m)
    (f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ZMod m)
    (hf : ∀ g h k, a * liftC c g h k = f h k - f (g * h) k + f g (h * k) - f g h) : a = 0 := by
  refine cycle_detect (liftC c) (extendBlock hmn t) ?_ ?_ a f hf
  · rw [← map_pow, ht, map_one]
  · simp only [← map_pow, liftC_extend c hmn j hj hc, heval]

end OMA.X_mo_314626

open OMA.S_mo_314626 OMA.X_mo_314626 in
theorem OMA.solution : type_of% @OMA.S_mo_314626.main := by
  intro n hn
  let e : ZMod 12 ≃+* ZMod 3 × ZMod 4 := ZMod.chineseRemainder (by decide : Nat.Coprime 3 4)
  refine ⟨fun g h k => e.symm (liftC c3 g h k, liftC c4 g h k), ?_, ?_⟩
  · intro g h k l
    apply e.injective
    simp only [map_sub, map_add, map_zero, RingEquiv.apply_symm_apply]
    exact Prod.ext (liftC_id c3 c3_id g h k l) (liftC_id c4 c4_id g h k l)
  · intro a ha hb
    obtain ⟨f, hf⟩ := hb
    apply ha
    apply e.injective
    rw [map_zero]
    apply Prod.ext
    · apply lift_detect (by omega : 3 ≤ n) (Fin.last 2) (fun i => Fin.le_last i)
        c3 c3_zero rotation3 rotation3_pow c3_eval (e a).1 (fun g h => (e (f g h)).1)
      intro g h k
      simpa only [map_mul, map_sub, map_add, RingEquiv.apply_symm_apply,
        Prod.fst_mul, Prod.fst_sub, Prod.fst_add] using congrArg (fun z => (e z).1) (hf g h k)
    · apply lift_detect hn (Fin.last 3) (fun i => Fin.le_last i)
        c4 c4_zero rotation4 rotation4_pow c4_eval (e a).2 (fun g h => (e (f g h)).2)
      intro g h k
      simpa only [map_mul, map_sub, map_add, RingEquiv.apply_symm_apply,
        Prod.snd_mul, Prod.snd_sub, Prod.snd_add] using congrArg (fun z => (e z).2) (hf g h k)
