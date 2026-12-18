import OMAStatements.S_mo_256117

open OMA.S_mo_256117

namespace OMA_mo_256117_Proof

universe u

-- ============================================================================
-- Section 1: Ring, sign, and FreeMod algebra (100% constructive)
-- ============================================================================

private theorem ring_mul_one (R : CommRingData.{u}) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_neg_zero (R : CommRingData.{u}) : R.neg R.zero = R.zero := by
  have h := R.add_neg R.zero
  rw [R.zero_add] at h
  exact h

private theorem ring_neg_neg (R : CommRingData.{u}) (a : R.Carrier) : R.neg (R.neg a) = a := by
  have h : R.add (R.neg (R.neg a)) (R.add (R.neg a) a) = R.neg (R.neg a) := by
    rw [ring_neg_add, ring_add_zero]
  rw [← R.add_assoc, ring_neg_add, R.zero_add] at h
  exact h.symm

private theorem ring_mul_neg (R : CommRingData.{u}) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h : R.add (R.mul a b) (R.mul a (R.neg b)) = R.zero := by
    rw [← R.left_distrib, R.add_neg, ring_mul_zero]
  have h2 : R.add (R.neg (R.mul a b)) (R.add (R.mul a b) (R.mul a (R.neg b))) =
      R.neg (R.mul a b) := by rw [h, ring_add_zero]
  rw [← R.add_assoc, ring_neg_add, R.zero_add] at h2
  exact h2

private theorem ring_neg_mul (R : CommRingData.{u}) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, ring_mul_neg, R.mul_comm]

private theorem ring_add_comm_four (R : CommRingData.{u}) (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c,
      R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

private theorem sumRing_append (R : CommRingData.{u}) (l₁ l₂ : List R.Carrier) :
    sumRing R (l₁ ++ l₂) = R.add (sumRing R l₁) (sumRing R l₂) := by
  induction l₁ with
  | nil => simp [sumRing, R.zero_add]
  | cons x rest ih => simp only [List.cons_append, sumRing, ih, R.add_assoc]

private theorem sumRing_map_mul_left {α : Type u} (R : CommRingData.{u})
    (r : R.Carrier) (l : List α) (f : α → R.Carrier) :
    sumRing R (l.map (fun a => R.mul r (f a))) = R.mul r (sumRing R (l.map f)) := by
  induction l with
  | nil => simp [sumRing, ring_mul_zero]
  | cons a rest ih => simp only [List.map_cons, sumRing, ih, R.left_distrib]

private theorem sumRing_map_add {α : Type u} (R : CommRingData.{u})
    (l : List α) (f g : α → R.Carrier) :
    sumRing R (l.map (fun a => R.add (f a) (g a))) =
    R.add (sumRing R (l.map f)) (sumRing R (l.map g)) := by
  induction l with
  | nil => simp [sumRing, R.zero_add]
  | cons a rest ih => simp only [List.map_cons, sumRing, ih, ring_add_comm_four]

private theorem sumRing_eq_zero {α : Type u} (R : CommRingData.{u})
    (l : List α) (f : α → R.Carrier) (h : ∀ a ∈ l, f a = R.zero) :
    sumRing R (l.map f) = R.zero := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumRing]
    rw [h a (List.mem_cons_self ..), R.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem signR_zero (R : CommRingData.{u}) : signR R 0 = R.one := by
  simp [signR]

private theorem signR_eq_of_mod (R : CommRingData.{u}) {a b : Int} (h : a % 2 = b % 2) :
    signR R a = signR R b := by
  simp only [signR, h]

private theorem signR_mul (R : CommRingData.{u}) (a b : Int) :
    R.mul (signR R a) (signR R b) = signR R (a + b) := by
  simp only [signR]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, R.one_mul]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab, R.one_mul]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab, ring_mul_one]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab, ring_mul_neg, ring_neg_mul, R.one_mul, ring_neg_neg]

private theorem signR_sq (R : CommRingData.{u}) (a : Int) :
    R.mul (signR R a) (signR R a) = R.one := by
  rw [signR_mul]
  have h : (a + a) % 2 = 0 := by omega
  simp [signR, h]

private theorem signR_add_one (R : CommRingData.{u}) (a : Int) :
    signR R (a + 1) = R.neg (signR R a) := by
  simp only [signR]
  by_cases ha : a % 2 = 0
  · have h1 : (a + 1) % 2 ≠ 0 := by omega
    simp [ha, h1]
  · have h1 : (a + 1) % 2 = 0 := by omega
    simp [ha, h1, ring_neg_neg]

private theorem signR_two_mul (R : CommRingData.{u}) (a : Int) :
    signR R (2 * a) = R.one := by
  have h : (2 * a) % 2 = 0 := by omega
  simp [signR, h]

-- FreeMod basic properties
private theorem coeff_zero {α : Type u} [DecidableEq α] (R : CommRingData.{u}) (a : α) :
    FreeMod.coeff R (FreeMod.zero R) a = R.zero := rfl

private theorem coeff_single {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (a b : α) (r : R.Carrier) :
    FreeMod.coeff R (FreeMod.single R a r) b = if a = b then r else R.zero := by
  change (if a = b then R.add r R.zero else R.zero) = _
  split
  · exact ring_add_zero R r
  · rfl

private theorem coeff_basis {α : Type u} [DecidableEq α] (R : CommRingData.{u}) (a b : α) :
    FreeMod.coeff R (FreeMod.basis R a) b = if a = b then R.one else R.zero :=
  coeff_single R a b R.one

private theorem coeff_sumList {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (l : List (FreeMod R α)) (a : α) :
    FreeMod.coeff R (FreeMod.sumList R l) a = sumRing R (l.map (fun x => FreeMod.coeff R x a)) := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [FreeMod.sumList, List.map_cons, sumRing]
    rw [FreeMod.coeff_add_def, ih]

private theorem fm_add_zero {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (x : FreeMod R α) : FreeMod.add R x (FreeMod.zero R) = x := by
  apply FreeMod.ext_def R; intro a
  rw [FreeMod.coeff_add_def, coeff_zero, ring_add_zero]

private theorem fm_zero_add {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (x : FreeMod R α) : FreeMod.add R (FreeMod.zero R) x = x := by
  apply FreeMod.ext_def R; intro a
  rw [FreeMod.coeff_add_def, coeff_zero, R.zero_add]

private theorem fm_add_assoc {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (x y z : FreeMod R α) :
    FreeMod.add R (FreeMod.add R x y) z = FreeMod.add R x (FreeMod.add R y z) := by
  apply FreeMod.ext_def R; intro a
  rw [FreeMod.coeff_add_def, FreeMod.coeff_add_def, FreeMod.coeff_add_def, FreeMod.coeff_add_def,
      R.add_assoc]

private theorem fm_smul_zero {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (r : R.Carrier) : FreeMod.smul R r (FreeMod.zero R : FreeMod R α) = FreeMod.zero R := by
  apply FreeMod.ext_def R; intro a
  rw [FreeMod.coeff_smul_def, coeff_zero, ring_mul_zero]

private theorem fm_one_smul {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (x : FreeMod R α) : FreeMod.smul R R.one x = x := by
  apply FreeMod.ext_def R; intro a
  rw [FreeMod.coeff_smul_def, R.one_mul]

private theorem fm_smul_smul {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (r s : R.Carrier) (x : FreeMod R α) :
    FreeMod.smul R r (FreeMod.smul R s x) = FreeMod.smul R (R.mul r s) x := by
  apply FreeMod.ext_def R; intro a
  rw [FreeMod.coeff_smul_def, FreeMod.coeff_smul_def, FreeMod.coeff_smul_def, R.mul_assoc]

private theorem fm_smul_add {α : Type u} [DecidableEq α] (R : CommRingData.{u})
    (r : R.Carrier) (x y : FreeMod R α) :
    FreeMod.smul R r (FreeMod.add R x y) = FreeMod.add R (FreeMod.smul R r x) (FreeMod.smul R r y) := by
  apply FreeMod.ext_def R; intro a
  rw [FreeMod.coeff_smul_def, FreeMod.coeff_add_def, FreeMod.coeff_add_def,
      FreeMod.coeff_smul_def, FreeMod.coeff_smul_def, R.left_distrib]

private theorem fm_extend_zero {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R β) :
    FreeMod.extend R f (FreeMod.zero R) = FreeMod.zero R := rfl

private theorem fm_extend_single {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R β) (a : α) (r : R.Carrier) :
    FreeMod.extend R f (FreeMod.single R a r) = FreeMod.smul R r (f a) := by
  change FreeMod.add R (FreeMod.smul R r (f a)) (FreeMod.zero R) = _
  exact fm_add_zero R _

private theorem fm_extend_basis {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R β) (a : α) :
    FreeMod.extend R f (FreeMod.basis R a) = f a := by
  rw [FreeMod.basis, fm_extend_single, fm_one_smul]

private theorem fm_extend_add {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R β) (x y : FreeMod R α) :
    FreeMod.extend R f (FreeMod.add R x y) =
    FreeMod.add R (FreeMod.extend R f x) (FreeMod.extend R f y) := by
  refine Quot.inductionOn x (fun l₁ => Quot.inductionOn y (fun l₂ => ?_))
  apply FreeMod.ext_def R; intro b
  change FreeMod.coeff R (FreeMod.extendList R f (l₁ ++ l₂)) b = FreeMod.coeff R (FreeMod.add R (FreeMod.extendList R f l₁) (FreeMod.extendList R f l₂)) b
  rw [FreeMod.coeff_extendList, List.map_append, sumRing_append,
      FreeMod.coeff_add_def, FreeMod.coeff_extendList, FreeMod.coeff_extendList]

private theorem fm_extend_smul {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R β) (r : R.Carrier) (x : FreeMod R α) :
    FreeMod.extend R f (FreeMod.smul R r x) = FreeMod.smul R r (FreeMod.extend R f x) := by
  refine Quot.inductionOn x (fun l => ?_)
  apply FreeMod.ext_def R; intro b
  change FreeMod.coeff R (FreeMod.extendList R f (l.map (fun p => (p.1, R.mul r p.2)))) b = FreeMod.coeff R (FreeMod.smul R r (FreeMod.extendList R f l)) b
  rw [FreeMod.coeff_extendList, FreeMod.coeff_smul_def, FreeMod.coeff_extendList, List.map_map]
  have hmap : List.map ((fun p : α × R.Carrier => R.mul p.2 (FreeMod.coeff R (f p.1) b)) ∘
      fun p => (p.1, R.mul r p.2)) l =
      List.map (fun p : α × R.Carrier => R.mul r (R.mul p.2 (FreeMod.coeff R (f p.1) b))) l := by
    apply List.map_congr_left; intro p _; simp only [Function.comp_apply, R.mul_assoc]
  rw [hmap, sumRing_map_mul_left]

private theorem fm_extend_sumList {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R β) (l : List (FreeMod R α)) :
    FreeMod.extend R f (FreeMod.sumList R l) =
    FreeMod.sumList R (l.map (FreeMod.extend R f)) := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [FreeMod.sumList, List.map_cons]
    rw [fm_extend_add, ih]

private theorem fm_extend_comp {α β γ : Type u} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (R : CommRingData.{u}) (g : β → FreeMod R γ) (f : α → FreeMod R β) (x : FreeMod R α) :
    FreeMod.extend R g (FreeMod.extend R f x) =
    FreeMod.extend R (fun a => FreeMod.extend R g (f a)) x := by
  refine Quot.inductionOn x (fun l => ?_)
  change FreeMod.extend R g (FreeMod.extendList R f l) = FreeMod.extendList R _ l
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [FreeMod.extendList]
    rw [fm_extend_add, fm_extend_smul, ih]

private theorem fm_extend_congr {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) {f g : α → FreeMod R β} (h : ∀ a, f a = g a) (x : FreeMod R α) :
    FreeMod.extend R f x = FreeMod.extend R g x := by
  have hfg : f = g := funext h
  rw [hfg]

private theorem fm_extend_congr_supp {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) {f g : α → FreeMod R β} (x : FreeMod R α)
    (h : ∀ a, FreeMod.coeff R x a ≠ R.zero → f a = g a) :
    FreeMod.extend R f x = FreeMod.extend R g x := by
  refine Quot.inductionOn x (fun l h' => ?_) h
  apply FreeMod.ext_def R; intro b
  change FreeMod.coeff R (FreeMod.extendList R f l) b = FreeMod.coeff R (FreeMod.extendList R g l) b
  rw [FreeMod.coeff_extendList, FreeMod.coeff_extendList]
  let U := FreeMod.dedup (l.map Prod.fst)
  have hU : U.Nodup := FreeMod.nodup_dedup _
  have hsub : ∀ p ∈ l, p.1 ∈ U := fun p hp =>
    (FreeMod.mem_dedup _ _).mpr (List.mem_map_of_mem hp)
  rw [FreeMod.sumRing_evalList R U hU l hsub (fun a => FreeMod.coeff R (f a) b),
      FreeMod.sumRing_evalList R U hU l hsub (fun a => FreeMod.coeff R (g a) b)]
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases hz : evalList R l a = R.zero
  · rw [hz, ring_zero_mul, ring_zero_mul]
  · rw [h' a hz]

private theorem fm_extend_add_fun {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f g : α → FreeMod R β) (x : FreeMod R α) :
    FreeMod.extend R (fun a => FreeMod.add R (f a) (g a)) x =
    FreeMod.add R (FreeMod.extend R f x) (FreeMod.extend R g x) := by
  refine Quot.inductionOn x (fun l => ?_)
  apply FreeMod.ext_def R; intro b
  change FreeMod.coeff R (FreeMod.extendList R _ l) b = FreeMod.coeff R (FreeMod.add R (FreeMod.extendList R f l) (FreeMod.extendList R g l)) b
  rw [FreeMod.coeff_extendList, FreeMod.coeff_add_def, FreeMod.coeff_extendList,
      FreeMod.coeff_extendList]
  have hmap : List.map (fun p : α × R.Carrier => R.mul p.2 (FreeMod.coeff R (FreeMod.add R (f p.1) (g p.1)) b)) l =
      List.map (fun p : α × R.Carrier => R.add (R.mul p.2 (FreeMod.coeff R (f p.1) b))
        (R.mul p.2 (FreeMod.coeff R (g p.1) b))) l := by
    apply List.map_congr_left; intro p _
    rw [FreeMod.coeff_add_def, R.left_distrib]
  rw [hmap, sumRing_map_add]

private theorem fm_extend_smul_fun {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (r : R.Carrier) (f : α → FreeMod R β) (x : FreeMod R α) :
    FreeMod.extend R (fun a => FreeMod.smul R r (f a)) x =
    FreeMod.smul R r (FreeMod.extend R f x) := by
  refine Quot.inductionOn x (fun l => ?_)
  apply FreeMod.ext_def R; intro b
  change FreeMod.coeff R (FreeMod.extendList R _ l) b = FreeMod.coeff R (FreeMod.smul R r (FreeMod.extendList R f l)) b
  rw [FreeMod.coeff_extendList, FreeMod.coeff_smul_def, FreeMod.coeff_extendList]
  have hmap : List.map (fun p : α × R.Carrier => R.mul p.2 (FreeMod.coeff R (FreeMod.smul R r (f p.1)) b)) l =
      List.map (fun p : α × R.Carrier => R.mul r (R.mul p.2 (FreeMod.coeff R (f p.1) b))) l := by
    apply List.map_congr_left; intro p _
    rw [FreeMod.coeff_smul_def, ← R.mul_assoc, R.mul_comm p.2 r, R.mul_assoc]
  rw [hmap, sumRing_map_mul_left]

private theorem coeff_extend_delta {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R β) (x : FreeMod R α)
    (b : β) (a₀ : α) (r : R.Carrier)
    (h : ∀ a, FreeMod.coeff R (f a) b = if a = a₀ then r else R.zero) :
    FreeMod.coeff R (FreeMod.extend R f x) b = R.mul (FreeMod.coeff R x a₀) r := by
  refine Quot.inductionOn x (fun l => ?_)
  change FreeMod.coeff R (FreeMod.extendList R f l) b = R.mul (evalList R l a₀) r
  rw [FreeMod.coeff_extendList]
  induction l with
  | nil => simp [sumRing, evalList, ring_zero_mul]
  | cons p rest ih =>
    simp only [List.map_cons, sumRing, evalList, h p.1]
    split
    · rw [ih, ring_right_distrib]
    · rw [ring_mul_zero, R.zero_add, ih]

private theorem coeff_extend_zero_at {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R β) (x : FreeMod R α) (b : β)
    (h : ∀ a, FreeMod.coeff R (f a) b = R.zero) :
    FreeMod.coeff R (FreeMod.extend R f x) b = R.zero := by
  refine Quot.inductionOn x (fun l => ?_)
  change FreeMod.coeff R (FreeMod.extendList R f l) b = R.zero
  rw [FreeMod.coeff_extendList]
  apply sumRing_eq_zero
  intro p _
  rw [h p.1, ring_mul_zero]

private theorem coeff_extend_nonzero {α β : Type u} [DecidableEq α] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R β) (x : FreeMod R α) (b : β)
    (h : ∀ a, FreeMod.coeff R x a ≠ R.zero → FreeMod.coeff R (f a) b = R.zero) :
    FreeMod.coeff R (FreeMod.extend R f x) b = R.zero := by
  classical
  have heq : FreeMod.extend R f x =
      FreeMod.extend R (fun a => if FreeMod.coeff R x a = R.zero then FreeMod.zero R else f a) x := by
    apply fm_extend_congr_supp
    intro a ha
    simp [ha]
  rw [heq]
  apply coeff_extend_zero_at
  intro a
  by_cases ha : FreeMod.coeff R x a = R.zero
  · rw [if_pos ha]; rfl
  · rw [if_neg ha]; exact h a ha

private theorem coeff_tensorLeft {α α' β : Type u} [DecidableEq α] [DecidableEq α'] [DecidableEq β]
    (R : CommRingData.{u}) (f : α → FreeMod R α') (p : α × β) (a' : α') (b' : β) :
    FreeMod.coeff R (tensorLeft R f p) (a', b') =
    if p.2 = b' then FreeMod.coeff R (f p.1) a' else R.zero := by
  unfold tensorLeft
  by_cases hb : p.2 = b'
  · subst hb
    simp only [ite_true]
    rw [coeff_extend_delta R _ (f p.1) (a', p.2) a' R.one (fun x => by
      rw [coeff_basis]; simp), ring_mul_one]
  · simp only [hb, ite_false]
    apply coeff_extend_zero_at
    intro x
    rw [coeff_basis]
    have hne : (x, p.2) ≠ (a', b') := fun heq => hb (Prod.mk.inj heq).2
    simp [hne]

private theorem coeff_tensorRight {α β β' : Type u} [DecidableEq α] [DecidableEq β] [DecidableEq β']
    (R : CommRingData.{u}) (degA : α → Int) (d : Int) (g : β → FreeMod R β')
    (p : α × β) (a' : α) (b' : β') :
    FreeMod.coeff R (tensorRight R degA d g p) (a', b') =
    if p.1 = a' then R.mul (signR R (d * degA p.1)) (FreeMod.coeff R (g p.2) b') else R.zero := by
  unfold tensorRight
  rw [FreeMod.coeff_smul_def]
  by_cases ha : p.1 = a'
  · subst ha
    simp only [ite_true]
    rw [coeff_extend_delta R _ (g p.2) (p.1, b') b' R.one (fun y => by
      rw [coeff_basis]; simp), ring_mul_one]
  · simp only [ha, ite_false]
    rw [coeff_extend_zero_at R _ (g p.2) (a', b') (fun y => by
      rw [coeff_basis]
      have hne : (p.1, y) ≠ (a', b') := fun heq => ha (Prod.mk.inj heq).1
      simp [hne]), ring_mul_zero]

-- ============================================================================
-- Section 2: Words, splits, deconcatenation, and Coassociativity (Part 1)
-- ============================================================================

private theorem word_append_ne_nil {I : Type u} (u v : Word I) : u.1 ++ v.1 ≠ [] := by
  cases hu : u.1 with
  | nil => exact absurd hu u.2
  | cons _ _ => simp

private theorem degList_append {I : Type u} (deg : I → Int) (u v : List I) :
    degList deg (u ++ v) = degList deg u + degList deg v := by
  induction u with
  | nil => simp [degList]
  | cons x rest ih => simp [degList, ih, Int.add_assoc]

private theorem degList_singleton {I : Type u} (deg : I → Int) (x : I) :
    degList deg [x] = deg x := by
  simp [degList]

private theorem degList_sDeg {I : Type u} (deg : I → Int) (l : List I) :
    degList (sDeg deg) l = degList deg l - (l.length : Int) := by
  induction l with
  | nil => simp [degList]
  | cons x rest ih =>
    simp only [degList, sDeg, List.length_cons, ih]
    omega

private theorem coeff_deconcat_list {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (l : List I) (u v : Word I) :
    FreeMod.coeff R (FreeMod.sumList R ((splits l).map (fun p => FreeMod.basis R p))) (u, v) =
    if u.1 ++ v.1 = l then R.one else R.zero := by
  induction l generalizing u with
  | nil =>
    simp only [splits, List.map_nil, FreeMod.sumList, coeff_zero]
    have hne : u.1 ++ v.1 ≠ [] := word_append_ne_nil u v
    simp [hne]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [splits, List.map_nil, FreeMod.sumList, coeff_zero]
      have hne : u.1 ++ v.1 ≠ [x] := by
        intro heq
        have hlen := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at hlen
        have hu : u.1.length ≥ 1 := by
          cases hu' : u.1 with
          | nil => exact absurd hu' u.2
          | cons _ _ => simp
        have hv : v.1.length ≥ 1 := by
          cases hv' : v.1 with
          | nil => exact absurd hv' v.2
          | cons _ _ => simp
        omega
      simp [hne]
    | cons y tl =>
      simp only [splits, List.map_cons, FreeMod.sumList, FreeMod.coeff_add_def, coeff_basis]
      have hmap : ((splits (y :: tl)).map (fun p : Word I × Word I => ((⟨x :: p.1.1, List.cons_ne_nil _ _⟩ : Word I), p.2))).map
          (fun p => FreeMod.basis R p) =
          (splits (y :: tl)).map (fun p : Word I × Word I => FreeMod.basis R ((⟨x :: p.1.1, List.cons_ne_nil _ _⟩ : Word I), p.2)) := by
        rw [List.map_map]; rfl
      rw [hmap, coeff_sumList, List.map_map]
      cases hu : u.1 with
      | nil => exact absurd hu u.2
      | cons u0 urest =>
        cases urest with
        | nil =>
          have hrest0 : sumRing R (List.map ((fun x_1 => FreeMod.coeff R x_1 (u, v)) ∘
              fun p => FreeMod.basis R (⟨x :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) (splits (y :: tl))) =
              R.zero := by
            apply sumRing_eq_zero
            intro p _
            simp only [Function.comp_apply, coeff_basis]
            have hne : (⟨x :: p.1.1, List.cons_ne_nil _ _⟩, p.2) ≠ (u, v) := by
              intro heq
              have h1 := congrArg Subtype.val (Prod.mk.inj heq).1
              rw [hu] at h1
              exact p.1.2 (List.cons.inj h1).2
            simp [hne]
          rw [hrest0, ring_add_zero]
          by_cases hcond : (⟨[x], List.cons_ne_nil _ _⟩, ⟨y :: tl, List.cons_ne_nil _ _⟩) = (u, v)
          · have hu0 : x = u0 := by
              have h1 := congrArg Subtype.val (Prod.mk.inj hcond).1
              rw [hu] at h1; exact (List.cons.inj h1).1
            have hv0 : y :: tl = v.1 := congrArg Subtype.val (Prod.mk.inj hcond).2
            simp [hcond, ← hu0, ← hv0]
          · have hne2 : u0 :: v.1 ≠ x :: y :: tl := by
              intro heq
              apply hcond
              have h1 := List.cons.inj heq
              exact Prod.ext (Subtype.ext (by rw [hu, h1.1])) (Subtype.ext h1.2.symm)
            simp [hcond, hne2]
        | cons u1 urest2 =>
          have hfirst0 : (⟨[x], List.cons_ne_nil _ _⟩, ⟨y :: tl, List.cons_ne_nil _ _⟩) ≠ (u, v) := by
            intro heq
            have h1 := congrArg Subtype.val (Prod.mk.inj heq).1
            rw [hu] at h1
            exact List.cons_ne_nil _ _ (List.cons.inj h1).2.symm
          simp only [hfirst0, ite_false, R.zero_add]
          by_cases hx : x = u0
          · subst hx
            let u' : Word I := ⟨u1 :: urest2, List.cons_ne_nil _ _⟩
            have hstep : sumRing R (List.map ((fun x_1 => FreeMod.coeff R x_1 (u, v)) ∘
                fun p => FreeMod.basis R (⟨x :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) (splits (y :: tl))) =
                FreeMod.coeff R (FreeMod.sumList R ((splits (y :: tl)).map (fun p => FreeMod.basis R p))) (u', v) := by
              rw [coeff_sumList, List.map_map]
              congr 1
              apply List.map_congr_left
              intro p _
              simp only [Function.comp_apply, coeff_basis]
              have hiff : ((⟨x :: p.1.1, List.cons_ne_nil _ _⟩, p.2) = (u, v)) ↔ (p = (u', v)) := by
                constructor
                · intro heq
                  have h1 := congrArg Subtype.val (Prod.mk.inj heq).1
                  rw [hu] at h1
                  exact Prod.ext (Subtype.ext (List.cons.inj h1).2) (Prod.mk.inj heq).2
                · intro heq
                  have h1 := congrArg Subtype.val (Prod.mk.inj heq).1
                  exact Prod.ext (Subtype.ext (by simp [hu, h1, u'])) (Prod.mk.inj heq).2
              by_cases hp : p = (u', v)
              · rw [if_pos hp, if_pos (hiff.mpr hp)]
              · have hp' : (⟨x :: p.1.1, List.cons_ne_nil _ _⟩, p.2) ≠ (u, v) := fun h => hp (hiff.mp h)
                simp [hp, hp']
            rw [hstep, ih u']
            simp only [u', List.cons_append, List.cons.injEq, true_and]
          · have h0 : sumRing R (List.map ((fun x_1 => FreeMod.coeff R x_1 (u, v)) ∘
                fun p => FreeMod.basis R (⟨x :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) (splits (y :: tl))) = R.zero := by
              apply sumRing_eq_zero
              intro p _
              simp only [Function.comp_apply, coeff_basis]
              have hne : (⟨x :: p.1.1, List.cons_ne_nil _ _⟩, p.2) ≠ (u, v) := by
                intro heq
                have h1 := congrArg Subtype.val (Prod.mk.inj heq).1
                rw [hu] at h1
                exact hx (List.cons.inj h1).1
              simp [hne]
            rw [h0]
            have hne2 : u0 :: u1 :: (urest2 ++ v.1) ≠ x :: y :: tl := by
              intro heq; exact hx (List.cons.inj heq).1.symm
            simp [hne2]

private theorem coeff_deconcat {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (w u v : Word I) :
    FreeMod.coeff R (deconcat R w) (u, v) = if u.1 ++ v.1 = w.1 then R.one else R.zero :=
  coeff_deconcat_list R w.1 u v

private theorem coeff_extend_deconcat {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (x : FreeMod R (Word I)) (u v : Word I) :
    FreeMod.coeff R (FreeMod.extend R (deconcat R) x) (u, v) =
    FreeMod.coeff R x ⟨u.1 ++ v.1, word_append_ne_nil u v⟩ := by
  rw [coeff_extend_delta R (deconcat R) x (u, v) ⟨u.1 ++ v.1, word_append_ne_nil u v⟩ R.one
    (fun w => by
      rw [coeff_deconcat]
      have hiff : (u.1 ++ v.1 = w.1) ↔ (w = ⟨u.1 ++ v.1, word_append_ne_nil u v⟩) := by
        constructor
        · intro h; exact Subtype.ext h.symm
        · intro h; exact (congrArg Subtype.val h).symm
      by_cases hw : w = ⟨u.1 ++ v.1, word_append_ne_nil u v⟩
      · rw [if_pos hw, if_pos (hiff.mpr hw)]
      · have hw' : u.1 ++ v.1 ≠ w.1 := fun h => hw (hiff.mp h)
        simp [hw, hw']), ring_mul_one]

/-- Part 1: Coassociativity of the reduced tensor coalgebra `(Tbar^c(V), Delta)`. -/
private theorem part1_coassoc {I : Type u} [DecidableEq I] (R : CommRingData.{u}) :
    IsCoassociative R (I := I) := by
  intro w
  apply FreeMod.ext_def R
  intro ⟨⟨u, v⟩, z⟩
  have hlhs : FreeMod.coeff R (FreeMod.extend R (fun p =>
      FreeMod.extend R (fun q => FreeMod.basis R ((q.1, q.2), p.2)) (deconcat R p.1))
      (deconcat R w)) ((u, v), z) =
      if (u.1 ++ v.1) ++ z.1 = w.1 then R.one else R.zero := by
    let uv : Word I := ⟨u.1 ++ v.1, word_append_ne_nil u v⟩
    rw [coeff_extend_delta R _ (deconcat R w) ((u, v), z) (uv, z) R.one (fun p => by
      by_cases hz : p.2 = z
      · subst hz
        rw [coeff_extend_delta R _ (deconcat R p.1) ((u, v), p.2) (u, v) R.one (fun q => by
          cases q; rw [coeff_basis]; simp), ring_mul_one, coeff_deconcat]
        have hiff : (u.1 ++ v.1 = p.1.1) ↔ (p = (uv, p.2)) := by
          constructor
          · intro h; exact Prod.ext (Subtype.ext h.symm) rfl
          · intro h; exact (congrArg Subtype.val (Prod.mk.inj h).1).symm
        by_cases hp : p = (uv, p.2)
        · rw [if_pos hp, if_pos (hiff.mpr hp)]
        · have hp' : u.1 ++ v.1 ≠ p.1.1 := fun h => hp (hiff.mp h)
          simp [hp, hp']
      · have hne : p ≠ (uv, z) := fun h => hz (Prod.mk.inj h).2
        simp only [hne, ite_false]
        apply coeff_extend_zero_at
        intro q; rw [coeff_basis]
        have hne2 : ((q.1, q.2), p.2) ≠ ((u, v), z) := fun h => hz (Prod.mk.inj h).2
        simp [hne2]), ring_mul_one, coeff_deconcat]
  have hrhs : FreeMod.coeff R (FreeMod.extend R (fun p =>
      FreeMod.extend R (fun q => FreeMod.basis R ((p.1, q.1), q.2)) (deconcat R p.2))
      (deconcat R w)) ((u, v), z) =
      if u.1 ++ (v.1 ++ z.1) = w.1 then R.one else R.zero := by
    let vz : Word I := ⟨v.1 ++ z.1, word_append_ne_nil v z⟩
    rw [coeff_extend_delta R _ (deconcat R w) ((u, v), z) (u, vz) R.one (fun p => by
      by_cases hu : p.1 = u
      · subst hu
        rw [coeff_extend_delta R _ (deconcat R p.2) ((p.1, v), z) (v, z) R.one (fun q => by
          cases q; rw [coeff_basis]; simp), ring_mul_one, coeff_deconcat]
        have hiff : (v.1 ++ z.1 = p.2.1) ↔ (p = (p.1, vz)) := by
          constructor
          · intro h; exact Prod.ext rfl (Subtype.ext h.symm)
          · intro h; exact (congrArg Subtype.val (Prod.mk.inj h).2).symm
        by_cases hp : p = (p.1, vz)
        · rw [if_pos hp, if_pos (hiff.mpr hp)]
        · have hp' : v.1 ++ z.1 ≠ p.2.1 := fun h => hp (hiff.mp h)
          simp [hp, hp']
      · have hne : p ≠ (u, vz) := fun h => hu (Prod.mk.inj h).1
        simp only [hne, ite_false]
        apply coeff_extend_zero_at
        intro q; rw [coeff_basis]
        have hne2 : ((p.1, q.1), q.2) ≠ ((u, v), z) := fun h =>
          hu (Prod.mk.inj (Prod.mk.inj h).1).1
        simp [hne2]), ring_mul_one, coeff_deconcat]
  rw [hlhs, hrhs, List.append_assoc]

-- ============================================================================
-- Section 3: Universal Property of Coderivations on Tbar^c(V) (Part 2)
-- ============================================================================

private def proj1Map {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) {d : Int} (D : Coderiv R I deg d) :
    MultilinearFamily R I deg d where
  map := fun w => FreeMod.extend R (fun u =>
    match u.1 with
    | [y] => FreeMod.basis R y
    | _ => FreeMod.zero R) (D.endo.fn w)
  isDeg := fun w y hy => by
    have hcoeff : FreeMod.coeff R (FreeMod.extend R (fun u : Word I =>
        match u.1 with
        | [y'] => FreeMod.basis R y'
        | _ => FreeMod.zero R) (D.endo.fn w)) y =
        FreeMod.coeff R (D.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ := by
      rw [coeff_extend_delta R _ (D.endo.fn w) y ⟨[y], List.cons_ne_nil _ _⟩ R.one (fun u => by
        cases hu : u.1 with
        | nil => exact absurd hu u.2
        | cons a rest =>
          cases rest with
          | nil =>
            rw [coeff_basis]
            have hiff : (a = y) ↔ (u = ⟨[y], List.cons_ne_nil _ _⟩) := by
              constructor
              · intro h; exact Subtype.ext (by rw [hu, h])
              · intro h; have h1 := congrArg Subtype.val h; rw [hu] at h1; exact (List.cons.inj h1).1
            by_cases ha : a = y
            · simp [ha, hiff.mp ha]
            · have ha' : u ≠ ⟨[y], List.cons_ne_nil _ _⟩ := fun h => ha (hiff.mpr h)
              simp [ha, ha']
          | cons b tl =>
            have hne : u ≠ ⟨[y], List.cons_ne_nil _ _⟩ := by
              intro h; have h1 := congrArg Subtype.val h; rw [hu] at h1
              exact List.cons_ne_nil _ _ (List.cons.inj h1).2
            simp [hne, coeff_zero]), ring_mul_one]
    rw [hcoeff] at hy
    have hd := D.endo.isDeg w ⟨[y], List.cons_ne_nil _ _⟩ hy
    simpa [degWord, degList] using hd

private theorem coeff_proj1Map {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) {d : Int} (D : Coderiv R I deg d) (w : Word I) (y : I) :
    FreeMod.coeff R ((proj1Map R deg D).map w) y =
    FreeMod.coeff R (D.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ := by
  unfold proj1Map
  dsimp only
  rw [coeff_extend_delta R _ (D.endo.fn w) y ⟨[y], List.cons_ne_nil _ _⟩ R.one (fun u => by
    cases hu : u.1 with
    | nil => exact absurd hu u.2
    | cons a rest =>
      cases rest with
      | nil =>
        rw [coeff_basis]
        have hiff : (a = y) ↔ (u = ⟨[y], List.cons_ne_nil _ _⟩) := by
          constructor
          · intro h; exact Subtype.ext (by rw [hu, h])
          · intro h; have h1 := congrArg Subtype.val h; rw [hu] at h1; exact (List.cons.inj h1).1
        by_cases ha : a = y
        · simp [ha, hiff.mp ha]
        · have ha' : u ≠ ⟨[y], List.cons_ne_nil _ _⟩ := fun h => ha (hiff.mpr h)
          simp [ha, ha']
      | cons b tl =>
        have hne : u ≠ ⟨[y], List.cons_ne_nil _ _⟩ := by
          intro h; have h1 := congrArg Subtype.val h; rw [hu] at h1
          exact List.cons_ne_nil _ _ (List.cons.inj h1).2
        simp [hne, coeff_zero]), ring_mul_one]

private theorem coderiv_coeff_append {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) {d : Int} (D : Coderiv R I deg d) (w u v : Word I) :
    FreeMod.coeff R (D.endo.fn w) ⟨u.1 ++ v.1, word_append_ne_nil u v⟩ =
    FreeMod.coeff R (FreeMod.extend R (fun p => FreeMod.add R
      (tensorLeft R D.endo.fn p)
      (tensorRight R (degWord deg) d D.endo.fn p)) (deconcat R w)) (u, v) := by
  rw [← coeff_extend_deconcat R (D.endo.fn w) u v, D.isCoder w]

private theorem coderiv_eq_of_proj1 {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) {d : Int} (D₁ D₂ : Coderiv R I deg d)
    (hproj : ∀ w y, FreeMod.coeff R (D₁.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ =
                    FreeMod.coeff R (D₂.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩) :
    D₁ = D₂ := by
  have hfn : ∀ n (u : Word I), u.1.length = n → ∀ w : Word I,
      FreeMod.coeff R (D₁.endo.fn w) u = FreeMod.coeff R (D₂.endo.fn w) u := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hu w
      cases hu1 : u.1 with
      | nil => exact absurd hu1 u.2
      | cons a rest =>
        cases rest with
        | nil =>
          have hu' : u = ⟨[a], List.cons_ne_nil _ _⟩ := Subtype.ext hu1
          rw [hu']; exact hproj w a
        | cons b tl =>
          let u₁ : Word I := ⟨[a], List.cons_ne_nil _ _⟩
          let u₂ : Word I := ⟨b :: tl, List.cons_ne_nil _ _⟩
          have hu_eq : u = ⟨u₁.1 ++ u₂.1, word_append_ne_nil u₁ u₂⟩ := Subtype.ext hu1
          rw [hu_eq, coderiv_coeff_append R deg D₁ w u₁ u₂,
              coderiv_coeff_append R deg D₂ w u₁ u₂]
          have hlen1 : u₁.1.length < n := by simp [u₁, ← hu, hu1]
          have hlen2 : u₂.1.length < n := by simp [u₂, ← hu, hu1]
          have heq_rhs : ∀ p : Word I × Word I,
              FreeMod.coeff R (FreeMod.add R (tensorLeft R D₁.endo.fn p)
                (tensorRight R (degWord deg) d D₁.endo.fn p)) (u₁, u₂) =
              FreeMod.coeff R (FreeMod.add R (tensorLeft R D₂.endo.fn p)
                (tensorRight R (degWord deg) d D₂.endo.fn p)) (u₁, u₂) := by
            intro p
            rw [FreeMod.coeff_add_def, FreeMod.coeff_add_def,
                coeff_tensorLeft, coeff_tensorLeft,
                coeff_tensorRight, coeff_tensorRight,
                ih u₁.1.length hlen1 u₁ rfl p.1,
                ih u₂.1.length hlen2 u₂ rfl p.2]
          generalize deconcat R w = dw
          refine Quot.inductionOn dw (fun l => ?_)
          change FreeMod.coeff R (FreeMod.extendList R _ l) (u₁, u₂) =
                 FreeMod.coeff R (FreeMod.extendList R _ l) (u₁, u₂)
          rw [FreeMod.coeff_extendList, FreeMod.coeff_extendList]
          congr 1
          apply List.map_congr_left
          intro p _
          rw [heq_rhs p.1]
  cases D₁ with
  | mk e₁ hc₁ =>
    cases D₂ with
    | mk e₂ hc₂ =>
      cases e₁ with
      | mk f₁ hd₁ =>
        cases e₂ with
        | mk f₂ hd₂ =>
          have hfeq : f₁ = f₂ := funext (fun w => FreeMod.ext_def R (fun u => hfn u.1.length u rfl w))
          subst hfeq
          rfl

private theorem mem_prefixesNonempty_append {I : Type u} (l : List I) (p : Word I × List I)
    (hp : p ∈ prefixesNonempty l) : p.1.1 ++ p.2 = l := by
  induction l generalizing p with
  | nil => cases hp
  | cons x rest ih =>
    simp only [prefixesNonempty, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rfl
    · simp only [List.cons_append]; rw [ih q hq]

private theorem mem_triples_append {I : Type u} (l : List I) (tr : List I × Word I × List I)
    (htr : tr ∈ triples l) : tr.1 ++ tr.2.1.1 ++ tr.2.2 = l := by
  induction l generalizing tr with
  | nil => cases htr
  | cons x rest ih =>
    simp only [triples, List.mem_append, List.mem_map] at htr
    rcases htr with ⟨p, hp, rfl⟩ | ⟨t, ht, rfl⟩
    · simp only [List.nil_append]; exact mem_prefixesNonempty_append (x :: rest) p hp
    · simp only [List.cons_append]; rw [ih t ht]

/-- Constructive lift of a degree-`d` multilinear family `b` to an endomorphism of `Tbar^c(V)`. -/
private def liftFn {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (d : Int) (b : Word I → FreeMod R I) (w : Word I) :
    FreeMod R (Word I) :=
  FreeMod.sumList R ((triples w.1).map (fun tr =>
    let u := tr.1
    let v := tr.2.1
    let z := tr.2.2
    FreeMod.smul R (signR R (d * degList deg u))
      (FreeMod.extend R (fun y => FreeMod.basis R ⟨u ++ [y] ++ z, middle_ne_nil u z y⟩) (b v))))

private theorem liftFn_isDeg {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) {d : Int} (b : MultilinearFamily R I deg d)
    (w u : Word I) (h : FreeMod.coeff R (liftFn R deg d b.map w) u ≠ R.zero) :
    degWord deg u = degWord deg w + d := by
  unfold liftFn at h
  rw [coeff_sumList, List.map_map] at h
  have hex : ∀ (trs : List (List I × Word I × List I)),
      (∀ tr ∈ trs, tr.1 ++ tr.2.1.1 ++ tr.2.2 = w.1) →
      sumRing R (trs.map (fun tr => FreeMod.coeff R
        (FreeMod.smul R (signR R (d * degList deg tr.1))
          (FreeMod.extend R (fun y => FreeMod.basis R ⟨tr.1 ++ [y] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y⟩)
            (b.map tr.2.1))) u)) ≠ R.zero →
      degWord deg u = degWord deg w + d := by
    intro trs
    induction trs with
    | nil => intro _ hne; exact absurd rfl hne
    | cons tr rest ih =>
      intro hsub hne
      simp only [List.map_cons, sumRing] at hne
      by_cases hhead : FreeMod.coeff R
          (FreeMod.smul R (signR R (d * degList deg tr.1))
            (FreeMod.extend R (fun y => FreeMod.basis R ⟨tr.1 ++ [y] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y⟩)
              (b.map tr.2.1))) u = R.zero
      · rw [hhead, R.zero_add] at hne
        exact ih (fun t ht => hsub t (List.mem_cons_of_mem tr ht)) hne
      · rw [FreeMod.coeff_smul_def] at hhead
        have hext : FreeMod.coeff R
            (FreeMod.extend R (fun y => FreeMod.basis R ⟨tr.1 ++ [y] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y⟩)
              (b.map tr.2.1)) u ≠ R.zero := by
          intro hz; rw [hz, ring_mul_zero] at hhead; exact hhead rfl
        by_cases hdeg : degWord deg u = degWord deg w + d
        · exact hdeg
        · exfalso; apply hext
          apply coeff_extend_nonzero
          intro y hy
          rw [coeff_basis]
          have hne_u : (⟨tr.1 ++ [y] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y⟩ : Word I) ≠ u := by
            intro heq
            apply hdeg
            have hval : tr.1 ++ [y] ++ tr.2.2 = u.1 := congrArg Subtype.val heq
            have happ : tr.1 ++ tr.2.1.1 ++ tr.2.2 = w.1 := hsub tr (List.mem_cons_self ..)
            have hdy := b.isDeg tr.2.1 y hy
            unfold degWord at hdy ⊢
            rw [← hval, ← happ, degList_append, degList_append, degList_singleton,
                degList_append, degList_append, hdy]
            omega
          exact if_neg hne_u
  exact hex (triples w.1) (mem_triples_append w.1) h

-- Key helper lemmas on `prefixesNonempty` and `splits`
private theorem sumRing_prefixesNonempty_nil {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (l : List I) (hl : l ≠ []) (f : Word I → R.Carrier) :
    sumRing R ((prefixesNonempty l).map (fun p => if p.2 = [] then f p.1 else R.zero)) =
    f ⟨l, hl⟩ := by
  induction l generalizing f with
  | nil => exact absurd rfl hl
  | cons a tl ih =>
    cases tl with
    | nil => simp [prefixesNonempty, sumRing, ring_add_zero]
    | cons b tl2 =>
      have hsplit : prefixesNonempty (a :: b :: tl2) =
          (⟨[a], List.cons_ne_nil _ _⟩, b :: tl2) ::
            (prefixesNonempty (b :: tl2)).map (fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) := rfl
      rw [hsplit, List.map_cons, sumRing, List.map_map]
      simp only [List.cons_ne_nil, ite_false, R.zero_add]
      have hstep : List.map ((fun p : Word I × List I => if p.2 = [] then f p.1 else R.zero) ∘
          fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) (prefixesNonempty (b :: tl2)) =
          List.map (fun p : Word I × List I => if p.2 = [] then f ⟨a :: p.1.1, List.cons_ne_nil _ _⟩ else R.zero)
            (prefixesNonempty (b :: tl2)) := by
        apply List.map_congr_left; intro p _; rfl
      rw [hstep]
      exact ih (List.cons_ne_nil b tl2) (fun v => f ⟨a :: v.1, List.cons_ne_nil _ _⟩)

private theorem sumRing_prefixesNonempty_eq_splits {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (l : List I) (q : Word I) (f : Word I → R.Carrier) :
    sumRing R ((prefixesNonempty l).map (fun p => if p.2 = q.1 then f p.1 else R.zero)) =
    sumRing R ((splits l).map (fun s => if s.2 = q then f s.1 else R.zero)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [prefixesNonempty, splits, List.map_cons, List.map_nil, sumRing, ring_add_zero]
      have hne : [] ≠ q.1 := q.2.symm
      simp [hne]
    | cons b tl2 =>
      have hsplit_lhs : prefixesNonempty (a :: b :: tl2) =
          (⟨[a], List.cons_ne_nil _ _⟩, b :: tl2) ::
            (prefixesNonempty (b :: tl2)).map (fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) := rfl
      have hsplit_rhs : splits (a :: b :: tl2) =
          (⟨[a], List.cons_ne_nil _ _⟩, ⟨b :: tl2, List.cons_ne_nil _ _⟩) ::
            (splits (b :: tl2)).map (fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) := rfl
      rw [hsplit_lhs, hsplit_rhs, List.map_cons, List.map_cons, sumRing, sumRing, List.map_map, List.map_map]
      have hhead : (if b :: tl2 = q.1 then f ⟨[a], List.cons_ne_nil _ _⟩ else R.zero) =
          (if (⟨b :: tl2, List.cons_ne_nil _ _⟩ : Word I) = q then f ⟨[a], List.cons_ne_nil _ _⟩ else R.zero) := by
        by_cases h : b :: tl2 = q.1
        · have h' : (⟨b :: tl2, List.cons_ne_nil _ _⟩ : Word I) = q := Subtype.ext h
          simp [h, h']
        · have h' : (⟨b :: tl2, List.cons_ne_nil _ _⟩ : Word I) ≠ q := fun heq => h (congrArg Subtype.val heq)
          simp [h, h']
      rw [hhead]
      congr 1
      exact ih (fun v => f ⟨a :: v.1, List.cons_ne_nil _ _⟩)

private theorem sumRing_prefixes_append {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (l : List I) (p' : List I) (q : Word I) (f : Word I → R.Carrier) :
    sumRing R ((prefixesNonempty l).map (fun s => if s.2 = p' ++ q.1 then f s.1 else R.zero)) =
    sumRing R ((splits l).map (fun s => if s.2 = q then
      sumRing R ((prefixesNonempty s.1.1).map (fun t => if t.2 = p' then f t.1 else R.zero))
      else R.zero)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [prefixesNonempty, splits, List.map_cons, List.map_nil, sumRing, ring_add_zero]
      have hne : [] ≠ p' ++ q.1 := by
        intro h
        cases p' with
        | nil => exact q.2 h.symm
        | cons _ _ => exact List.cons_ne_nil _ _ h.symm
      simp [hne]
    | cons b tl2 =>
      have hsplit_lhs : prefixesNonempty (a :: b :: tl2) =
          (⟨[a], List.cons_ne_nil _ _⟩, b :: tl2) ::
            (prefixesNonempty (b :: tl2)).map (fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) := rfl
      have hsplit_rhs : splits (a :: b :: tl2) =
          (⟨[a], List.cons_ne_nil _ _⟩, ⟨b :: tl2, List.cons_ne_nil _ _⟩) ::
            (splits (b :: tl2)).map (fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) := rfl
      rw [hsplit_lhs, hsplit_rhs, List.map_cons, List.map_cons, sumRing, sumRing, List.map_map, List.map_map]
      -- Handle head of RHS: s = ([a], b :: tl2)
      -- In `prefixesNonempty [a] = [([a], [])]`, `[] = p'` holds iff `p' = []`!
      cases hp' : p' with
      | nil =>
        simp only [List.nil_append]
        have hhead_r : (if (⟨b :: tl2, List.cons_ne_nil _ _⟩ : Word I) = q then
            sumRing R (List.map (fun t => if t.2 = [] then f t.1 else R.zero) (prefixesNonempty [a]))
            else R.zero) =
            (if b :: tl2 = q.1 then f ⟨[a], List.cons_ne_nil _ _⟩ else R.zero) := by
          simp only [prefixesNonempty, List.map_cons, List.map_nil, sumRing, ite_true, ring_add_zero]
          by_cases h : b :: tl2 = q.1
          · have h' : (⟨b :: tl2, List.cons_ne_nil _ _⟩ : Word I) = q := Subtype.ext h
            simp [h, h']
          · have h' : (⟨b :: tl2, List.cons_ne_nil _ _⟩ : Word I) ≠ q := fun heq => h (congrArg Subtype.val heq)
            simp [h, h']
        rw [hhead_r]
        congr 1
        have htail_r : sumRing R (List.map ((fun s : Word I × Word I => if s.2 = q then
            sumRing R (List.map (fun t => if t.2 = [] then f t.1 else R.zero) (prefixesNonempty s.1.1))
            else R.zero) ∘ fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) (splits (b :: tl2))) =
            sumRing R (List.map (fun s : Word I × Word I => if s.2 = q then
              sumRing R (List.map (fun t => if t.2 = [] then f ⟨a :: t.1.1, List.cons_ne_nil _ _⟩ else R.zero)
                (prefixesNonempty s.1.1))
              else R.zero) (splits (b :: tl2))) := by
          congr 1
          apply List.map_congr_left
          intro s _
          simp only [Function.comp_apply]
          by_cases hs : s.2 = q
          · simp only [hs, ite_true]
            rw [sumRing_prefixesNonempty_nil R (a :: s.1.1) (List.cons_ne_nil _ _) f,
                sumRing_prefixesNonempty_nil R s.1.1 s.1.2 (fun v => f ⟨a :: v.1, List.cons_ne_nil _ _⟩)]
          · simp [hs]
        rw [htail_r]
        have hlhs : List.map ((fun s : Word I × List I => if s.2 = q.1 then f s.1 else R.zero) ∘
            fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) (prefixesNonempty (b :: tl2)) =
            List.map (fun s => if s.2 = q.1 then f ⟨a :: s.1.1, List.cons_ne_nil _ _⟩ else R.zero)
              (prefixesNonempty (b :: tl2)) := by
          apply List.map_congr_left; intro p _; rfl
        rw [hlhs]
        simpa [hp'] using ih (fun v => f ⟨a :: v.1, List.cons_ne_nil _ _⟩)
      | cons p1 ps =>
        -- Head of RHS has `prefixesNonempty [a]`, where `t.2 = [] ≠ p1 :: ps`, so head of RHS is 0!
        have hhead_r : (if (⟨b :: tl2, List.cons_ne_nil _ _⟩ : Word I) = q then
            sumRing R (List.map (fun t => if t.2 = p1 :: ps then f t.1 else R.zero) (prefixesNonempty [a]))
            else R.zero) = R.zero := by
          have hne_nil : ([] : List I) ≠ p1 :: ps := (List.cons_ne_nil p1 ps).symm
          simp only [prefixesNonempty, List.map_cons, List.map_nil, sumRing, hne_nil, ite_false, ring_add_zero, ite_self]
        rw [hhead_r, R.zero_add]
        -- In tail of RHS, for each `s ∈ splits (b :: tl2)`, `prefixesNonempty (a :: s.1.1)` splits into
        -- head `([a], s.1.1)` and tail `(a :: t.1, t.2)`!
        have htail_r : sumRing R (List.map ((fun s : Word I × Word I => if s.2 = q then
            sumRing R (List.map (fun t => if t.2 = p1 :: ps then f t.1 else R.zero) (prefixesNonempty s.1.1))
            else R.zero) ∘ fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) (splits (b :: tl2))) =
            R.add
              (sumRing R (List.map (fun s : Word I × Word I =>
                if s.2 = q then (if s.1.1 = p1 :: ps then f ⟨[a], List.cons_ne_nil _ _⟩ else R.zero)
                else R.zero) (splits (b :: tl2))))
              (sumRing R (List.map (fun s : Word I × Word I =>
                if s.2 = q then
                  sumRing R (List.map (fun t => if t.2 = p1 :: ps then f ⟨a :: t.1.1, List.cons_ne_nil _ _⟩ else R.zero)
                    (prefixesNonempty s.1.1))
                else R.zero) (splits (b :: tl2)))) := by
          rw [← sumRing_map_add]
          congr 1
          apply List.map_congr_left
          intro s _
          simp only [Function.comp_apply]
          by_cases hs : s.2 = q
          · simp only [hs, ite_true, prefixesNonempty, List.map_cons, sumRing, List.map_map]
            rfl
          · simp [hs, R.zero_add]
        rw [htail_r]
        -- The first sum on RHS equals `if b :: tl2 = (p1 :: ps) ++ q.1 then f [a] else 0`!
        have hfirst : sumRing R (List.map (fun s : Word I × Word I =>
            if s.2 = q then (if s.1.1 = p1 :: ps then f ⟨[a], List.cons_ne_nil _ _⟩ else R.zero)
            else R.zero) (splits (b :: tl2))) =
            if b :: tl2 = (p1 :: ps) ++ q.1 then f ⟨[a], List.cons_ne_nil _ _⟩ else R.zero := by
          let pword : Word I := ⟨p1 :: ps, List.cons_ne_nil _ _⟩
          have hcoef := coeff_deconcat_list R (b :: tl2) pword q
          rw [coeff_sumList, List.map_map] at hcoef
          have hmul : sumRing R (List.map (fun s : Word I × Word I =>
              if s.2 = q then (if s.1.1 = p1 :: ps then f ⟨[a], List.cons_ne_nil _ _⟩ else R.zero)
              else R.zero) (splits (b :: tl2))) =
              R.mul (f ⟨[a], List.cons_ne_nil _ _⟩)
                (sumRing R (List.map ((fun x_1 => FreeMod.coeff R x_1 (pword, q)) ∘
                  fun p => FreeMod.basis R p) (splits (b :: tl2)))) := by
            rw [← sumRing_map_mul_left]
            congr 1
            apply List.map_congr_left
            intro s _
            simp only [Function.comp_apply, coeff_basis]
            by_cases h2 : s.2 = q
            · by_cases h1 : s.1.1 = p1 :: ps
              · have hs : s = (pword, q) := Prod.ext (Subtype.ext h1) h2
                rw [if_pos h2, if_pos h1, if_pos hs, ring_mul_one]
              · have hs : s ≠ (pword, q) := fun heq => h1 (congrArg Subtype.val (Prod.mk.inj heq).1)
                simp [h2, h1, hs, ring_mul_zero]
            · have hs : s ≠ (pword, q) := fun heq => h2 (Prod.mk.inj heq).2
              simp [h2, hs, ring_mul_zero]
          rw [hmul, hcoef]
          by_cases heq : pword.1 ++ q.1 = b :: tl2
          · rw [if_pos heq, ring_mul_one, if_pos heq.symm]
          · have heq' : b :: tl2 ≠ (p1 :: ps) ++ q.1 := fun h => heq h.symm
            rw [if_neg heq, ring_mul_zero, if_neg heq']
        rw [hfirst]
        congr 1
        have hlhs : List.map ((fun s : Word I × List I => if s.2 = (p1 :: ps) ++ q.1 then f s.1 else R.zero) ∘
            fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) (prefixesNonempty (b :: tl2)) =
            List.map (fun s => if s.2 = (p1 :: ps) ++ q.1 then f ⟨a :: s.1.1, List.cons_ne_nil _ _⟩ else R.zero)
              (prefixesNonempty (b :: tl2)) := by
          apply List.map_congr_left; intro p _; rfl
        rw [hlhs]
        simpa [hp'] using ih (fun v => f ⟨a :: v.1, List.cons_ne_nil _ _⟩)

/-- Decomposition of `coeff (liftFn b w) u` for `w.1 = a :: rest` into `u_prefix = []` and `u_prefix = a :: ...`. -/
private theorem coeff_liftFn_cons {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (d : Int) (b : Word I → FreeMod R I)
    (a : I) (rest : List I) (u : Word I) :
    FreeMod.coeff R (liftFn R deg d b ⟨a :: rest, List.cons_ne_nil _ _⟩) u =
    R.add
      (match u.1 with
       | y :: z' => sumRing R ((prefixesNonempty (a :: rest)).map (fun p =>
           if p.2 = z' then FreeMod.coeff R (b p.1) y else R.zero))
       | [] => R.zero)
      (match rest, u.1 with
       | b0 :: tl, u0 :: u1 :: us =>
         if a = u0 then
           R.mul (signR R (d * deg a))
             (FreeMod.coeff R (liftFn R deg d b ⟨b0 :: tl, List.cons_ne_nil _ _⟩) ⟨u1 :: us, List.cons_ne_nil _ _⟩)
         else R.zero
       | _, _ => R.zero) := by
  change FreeMod.coeff R (FreeMod.sumList R ((triples (a :: rest)).map (fun tr =>
    FreeMod.smul R (signR R (d * degList deg tr.1))
      (FreeMod.extend R (fun y => FreeMod.basis R ⟨tr.1 ++ [y] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y⟩)
        (b tr.2.1))))) u = _
  simp only [triples, List.map_append, coeff_sumList, sumRing_append, List.map_map]
  congr 1
  · -- First part: `prefixesNonempty (a :: rest)` with `tr.1 = []`
    cases hu : u.1 with
    | nil => exact absurd hu u.2
    | cons y z' =>
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, FreeMod.coeff_smul_def, degList, Int.mul_zero, signR_zero,
                 R.one_mul, List.nil_append]
      by_cases hz : p.2 = z'
      · subst hz
        simp only [ite_true]
        rw [coeff_extend_delta R _ (b p.1) u y R.one (fun y' => by
          rw [coeff_basis]
          have hiff : ((⟨[y'] ++ p.2, List.cons_ne_nil _ _⟩ : Word I) = u) ↔ (y' = y) := by
            constructor
            · intro h; have hv := congrArg Subtype.val h; simp only [List.singleton_append, hu] at hv
              exact (List.cons.inj hv).1
            · intro h; subst h; exact Subtype.ext (by simp [hu])
          by_cases hy' : y' = y
          · rw [if_pos (hiff.mpr hy'), if_pos hy']
          · have hy'' : (⟨[y'] ++ p.2, List.cons_ne_nil _ _⟩ : Word I) ≠ u := fun h => hy' (hiff.mp h)
            rw [if_neg hy'', if_neg hy']), ring_mul_one]
      · simp only [hz, ite_false]
        apply coeff_extend_zero_at
        intro y'; rw [coeff_basis]
        have hne : (⟨[] ++ [y'] ++ p.2, middle_ne_nil [] p.2 y'⟩ : Word I) ≠ u := by
          intro h; have hv := congrArg Subtype.val h; simp only [List.nil_append, List.singleton_append, hu] at hv
          exact hz (List.cons.inj hv).2
        exact if_neg hne
  · -- Second part: `triples rest` with `tr.1 = a :: t.1`
    cases rest with
    | nil => simp [triples, sumRing]
    | cons b0 tl =>
      cases hu : u.1 with
      | nil => exact absurd hu u.2
      | cons u0 urest =>
        cases urest with
        | nil =>
          apply sumRing_eq_zero
          intro t _
          simp only [Function.comp_apply, FreeMod.coeff_smul_def]
          rw [coeff_extend_zero_at R _ (b t.2.1) u (fun y' => by
            rw [coeff_basis]
            have hne : (⟨(a :: t.1) ++ [y'] ++ t.2.2, middle_ne_nil (a :: t.1) t.2.2 y'⟩ : Word I) ≠ u := by
              intro h
              have hv : a :: (t.1 ++ [y'] ++ t.2.2) = [u0] := by
                simpa [hu] using congrArg Subtype.val h
              exact middle_ne_nil t.1 t.2.2 y' (List.cons.inj hv).2
            exact if_neg hne), ring_mul_zero]
        | cons u1 us =>
          by_cases ha : a = u0
          · subst ha
            simp only [ite_true, liftFn, coeff_sumList, List.map_map]
            rw [← sumRing_map_mul_left]
            congr 1
            apply List.map_congr_left
            intro t _
            simp only [Function.comp_apply, FreeMod.coeff_smul_def, degList, Int.mul_add,
                       ← signR_mul, R.mul_assoc]
            congr 2
            -- Compare `coeff (extend (a :: t.1 ++ [y] ++ t.2.2)) (a :: u1 :: us)` with `coeff (extend (t.1 ++ [y] ++ t.2.2)) (u1 :: us)`
            generalize b t.2.1 = bv
            refine Quot.inductionOn bv (fun l => ?_)
            change FreeMod.coeff R (FreeMod.extendList R _ l) u =
                   FreeMod.coeff R (FreeMod.extendList R _ l) (⟨u1 :: us, List.cons_ne_nil _ _⟩ : Word I)
            rw [FreeMod.coeff_extendList, FreeMod.coeff_extendList]
            congr 1
            apply List.map_congr_left
            intro q _
            congr 1
            rw [coeff_basis, coeff_basis]
            have hiff : ((⟨(a :: t.1) ++ [q.1] ++ t.2.2, middle_ne_nil (a :: t.1) t.2.2 q.1⟩ : Word I) = u) ↔
                ((⟨t.1 ++ [q.1] ++ t.2.2, middle_ne_nil t.1 t.2.2 q.1⟩ : Word I) = ⟨u1 :: us, List.cons_ne_nil _ _⟩) := by
              constructor
              · intro h
                have hv : a :: (t.1 ++ [q.1] ++ t.2.2) = a :: u1 :: us := by
                  simpa [hu] using congrArg Subtype.val h
                exact Subtype.ext (List.cons.inj hv).2
              · intro h
                have hv : t.1 ++ [q.1] ++ t.2.2 = u1 :: us := congrArg Subtype.val h
                exact Subtype.ext (by simpa [hu] using congrArg (List.cons a) hv)
            by_cases hq : (⟨t.1 ++ [q.1] ++ t.2.2, middle_ne_nil t.1 t.2.2 q.1⟩ : Word I) = ⟨u1 :: us, List.cons_ne_nil _ _⟩
            · rw [if_pos (hiff.mpr hq), if_pos hq]
            · have hq' : (⟨(a :: t.1) ++ [q.1] ++ t.2.2, middle_ne_nil (a :: t.1) t.2.2 q.1⟩ : Word I) ≠ u :=
                fun h => hq (hiff.mp h)
              rw [if_neg hq', if_neg hq]
          · simp only [ha, ite_false]
            apply sumRing_eq_zero
            intro t _
            simp only [Function.comp_apply, FreeMod.coeff_smul_def]
            rw [coeff_extend_zero_at R _ (b t.2.1) u (fun y' => by
              rw [coeff_basis]
              have hne : (⟨(a :: t.1) ++ [y'] ++ t.2.2, middle_ne_nil (a :: t.1) t.2.2 y'⟩ : Word I) ≠ u := by
                intro h
                have hv : a :: (t.1 ++ [y'] ++ t.2.2) = u0 :: u1 :: us := by
                  simpa [hu] using congrArg Subtype.val h
                exact ha (List.cons.inj hv).1
              exact if_neg hne), ring_mul_zero]

/-- On length-1 outputs `[y]`, `liftFn b w` recovers `b w`. -/
private theorem coeff_liftFn_single {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (d : Int) (b : Word I → FreeMod R I) (w : Word I) (y : I) :
    FreeMod.coeff R (liftFn R deg d b w) ⟨[y], List.cons_ne_nil _ _⟩ =
    FreeMod.coeff R (b w) y := by
  cases hw : w.1 with
  | nil => exact absurd hw w.2
  | cons a rest =>
    have hw_eq : w = ⟨a :: rest, List.cons_ne_nil _ _⟩ := Subtype.ext hw
    rw [hw_eq, coeff_liftFn_cons]
    dsimp only
    cases rest with
    | nil =>
      rw [ring_add_zero]
      exact sumRing_prefixesNonempty_nil R [a] (List.cons_ne_nil _ _) (fun v => FreeMod.coeff R (b v) y)
    | cons b0 tl =>
      rw [ring_add_zero]
      exact sumRing_prefixesNonempty_nil R (a :: b0 :: tl) (List.cons_ne_nil _ _) (fun v => FreeMod.coeff R (b v) y)

/-- Explicit formula for the RHS of the coderivation equation evaluated at `(p, q)`. -/
private theorem coeff_coderiv_rhs {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (d : Int) (f : Word I → FreeMod R (Word I)) (w p q : Word I) :
    FreeMod.coeff R (FreeMod.extend R (fun s => FreeMod.add R
      (tensorLeft R f s) (tensorRight R (degWord deg) d f s)) (deconcat R w)) (p, q) =
    R.add
      (sumRing R ((splits w.1).map (fun s => if s.2 = q then FreeMod.coeff R (f s.1) p else R.zero)))
      (sumRing R ((splits w.1).map (fun s =>
        if s.1 = p then R.mul (signR R (d * degWord deg p)) (FreeMod.coeff R (f s.2) q) else R.zero))) := by
  unfold deconcat
  rw [fm_extend_sumList, List.map_map, coeff_sumList, List.map_map, ← sumRing_map_add]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, fm_extend_basis, FreeMod.coeff_add_def,
             coeff_tensorLeft, coeff_tensorRight]
  congr 1
  by_cases hs : s.1 = p
  · subst hs; simp
  · simp [hs]

/-- Main induction: `liftFn b` satisfies the graded co-Leibniz coderivation equation! -/
private theorem liftFn_isCoder_aux {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (d : Int) (b : Word I → FreeMod R I) :
    ∀ (l : List I) (hl : l ≠ []) (p q : Word I),
      FreeMod.coeff R (liftFn R deg d b ⟨l, hl⟩) ⟨p.1 ++ q.1, word_append_ne_nil p q⟩ =
      R.add
        (sumRing R ((splits l).map (fun s =>
          if s.2 = q then FreeMod.coeff R (liftFn R deg d b s.1) p else R.zero)))
        (sumRing R ((splits l).map (fun s =>
          if s.1 = p then R.mul (signR R (d * degWord deg p)) (FreeMod.coeff R (liftFn R deg d b s.2) q)
          else R.zero))) := by
  intro l
  induction l with
  | nil => intro hl; exact absurd rfl hl
  | cons a rest ih =>
    intro _ p q
    cases rest with
    | nil =>
      -- Base case `l = [a]`: splits = [], and `liftFn b [a]` has only length-1 words
      simp only [splits, List.map_nil, sumRing, R.zero_add]
      rcases p with ⟨pl, hpl⟩
      cases pl with
      | nil => exact absurd rfl hpl
      | cons p0 ps =>
        rw [coeff_liftFn_cons]
        simp only [List.cons_append, prefixesNonempty, List.map_cons, List.map_nil, sumRing, ring_add_zero]
        have hne : ([] : List I) ≠ ps ++ q.1 := by
          cases ps with
          | nil => exact q.2.symm
          | cons _ _ => exact (List.cons_ne_nil _ _).symm
        simp [hne]
    | cons b0 tl =>
      -- Inductive step `l = a :: b0 :: tl`
      rcases p with ⟨pl, hpl⟩
      cases pl with
      | nil => exact absurd rfl hpl
      | cons p0 ps =>
        cases ps with
        | nil =>
          -- Subcase 1: `p.1 = [p0]`
          rcases q with ⟨ql, hql⟩
          cases ql with
          | nil => exact absurd rfl hql
          | cons q0 qs =>
            rw [coeff_liftFn_cons]
            simp only [List.singleton_append]
            -- Head part matches L(liftFn b, a :: b0 :: tl, [p0], q)
            have hL : sumRing R ((prefixesNonempty (a :: b0 :: tl)).map (fun s =>
                if s.2 = q0 :: qs then FreeMod.coeff R (b s.1) p0 else R.zero)) =
                sumRing R ((splits (a :: b0 :: tl)).map (fun s =>
                  if s.2 = ⟨q0 :: qs, List.cons_ne_nil _ _⟩ then
                    FreeMod.coeff R (liftFn R deg d b s.1) ⟨[p0], List.cons_ne_nil _ _⟩
                  else R.zero)) := by
              rw [sumRing_prefixesNonempty_eq_splits R (a :: b0 :: tl) ⟨q0 :: qs, List.cons_ne_nil _ _⟩
                (fun v => FreeMod.coeff R (b v) p0)]
              congr 1
              apply List.map_congr_left
              intro s _
              by_cases hs : s.2 = ⟨q0 :: qs, List.cons_ne_nil _ _⟩
              · simp [hs, coeff_liftFn_single]
              · simp [hs]
            -- Tail part matches R(liftFn b, a :: b0 :: tl, [p0], q)
            have hR : (if a = p0 then
                R.mul (signR R (d * deg a))
                  (FreeMod.coeff R (liftFn R deg d b ⟨b0 :: tl, List.cons_ne_nil _ _⟩)
                    ⟨q0 :: qs, List.cons_ne_nil _ _⟩)
                else R.zero) =
                sumRing R ((splits (a :: b0 :: tl)).map (fun s =>
                  if s.1 = ⟨[p0], List.cons_ne_nil _ _⟩ then
                    R.mul (signR R (d * degWord deg ⟨[p0], List.cons_ne_nil _ _⟩))
                      (FreeMod.coeff R (liftFn R deg d b s.2) ⟨q0 :: qs, List.cons_ne_nil _ _⟩)
                  else R.zero)) := by
              simp only [splits, List.map_cons, sumRing, List.map_map]
              have htail0 : sumRing R (List.map ((fun s : Word I × Word I =>
                  if s.1 = ⟨[p0], List.cons_ne_nil _ _⟩ then
                    R.mul (signR R (d * degWord deg ⟨[p0], List.cons_ne_nil _ _⟩))
                      (FreeMod.coeff R (liftFn R deg d b s.2) ⟨q0 :: qs, List.cons_ne_nil _ _⟩)
                  else R.zero) ∘ fun p => (⟨a :: p.1.1, List.cons_ne_nil _ _⟩, p.2)) (splits (b0 :: tl))) = R.zero := by
                apply sumRing_eq_zero
                intro s _
                simp only [Function.comp_apply]
                have hne : (⟨a :: s.1.1, List.cons_ne_nil _ _⟩ : Word I) ≠ ⟨[p0], List.cons_ne_nil _ _⟩ := by
                  intro heq; exact s.1.2 (List.cons.inj (congrArg Subtype.val heq)).2
                simp [hne]
              rw [htail0, ring_add_zero]
              by_cases ha : a = p0
              · subst ha
                simp [degWord, degList]
              · have hne : (⟨[a], List.cons_ne_nil _ _⟩ : Word I) ≠ ⟨[p0], List.cons_ne_nil _ _⟩ := by
                  intro heq; exact ha (List.cons.inj (congrArg Subtype.val heq)).1
                simp [ha, hne]
            rw [hL, hR]
        | cons p1 ps2 =>
          -- Subcase 2: `p.1 = p0 :: p1 :: ps2`
          rw [coeff_liftFn_cons]
          let p' : Word I := ⟨p1 :: ps2, List.cons_ne_nil _ _⟩
          have happ_val : (p0 :: p1 :: ps2) ++ q.1 = p0 :: (p'.1 ++ q.1) := rfl
          -- Apply IH on `b0 :: tl` with `p'` and `q`
          have hIH := ih (List.cons_ne_nil b0 tl) p' q
          change R.add
            (sumRing R ((prefixesNonempty (a :: b0 :: tl)).map (fun s =>
              if s.2 = p'.1 ++ q.1 then FreeMod.coeff R (b s.1) p0 else R.zero)))
            (if a = p0 then
              R.mul (signR R (d * deg a))
                (FreeMod.coeff R (liftFn R deg d b ⟨b0 :: tl, List.cons_ne_nil _ _⟩)
                  ⟨p'.1 ++ q.1, word_append_ne_nil p' q⟩)
             else R.zero) = _
          rw [hIH]
          -- Split the `if a = p0` over the sum `L_rest + R_rest`
          have hsplit_if : (if a = p0 then
              R.mul (signR R (d * deg a))
                (R.add
                  (sumRing R ((splits (b0 :: tl)).map (fun s =>
                    if s.2 = q then FreeMod.coeff R (liftFn R deg d b s.1) p' else R.zero)))
                  (sumRing R ((splits (b0 :: tl)).map (fun s =>
                    if s.1 = p' then R.mul (signR R (d * degWord deg p'))
                      (FreeMod.coeff R (liftFn R deg d b s.2) q) else R.zero))))
              else R.zero) =
              R.add
                (if a = p0 then R.mul (signR R (d * deg a))
                  (sumRing R ((splits (b0 :: tl)).map (fun s =>
                    if s.2 = q then FreeMod.coeff R (liftFn R deg d b s.1) p' else R.zero)))
                 else R.zero)
                (if a = p0 then R.mul (signR R (d * deg a))
                  (sumRing R ((splits (b0 :: tl)).map (fun s =>
                    if s.1 = p' then R.mul (signR R (d * degWord deg p'))
                      (FreeMod.coeff R (liftFn R deg d b s.2) q) else R.zero)))
                 else R.zero) := by
            by_cases ha : a = p0
            · simp [ha, R.left_distrib]
            · simp [ha, R.zero_add]
          rw [hsplit_if, ← R.add_assoc]
          congr 1
          · -- First summand equals `L(liftFn b, a :: b0 :: tl, p0 :: p', q)`
            rw [sumRing_prefixes_append R (a :: b0 :: tl) p'.1 q (fun v => FreeMod.coeff R (b v) p0)]
            simp only [splits, List.map_cons, sumRing, List.map_map]
            -- Head of `splits (a :: b0 :: tl)` is `([a], b0 :: tl)`:
            -- Both LHS head (prefixesNonempty [a] with p' = p1 :: ps2 ≠ []) and RHS head (`coeff (liftFn b [a]) (p0 :: p1 :: ps2)`) are 0!
            have hheadL : (if (⟨b0 :: tl, List.cons_ne_nil _ _⟩ : Word I) = q then
                sumRing R (List.map (fun t => if t.2 = p'.1 then FreeMod.coeff R (b t.1) p0 else R.zero)
                  (prefixesNonempty [a])) else R.zero) = R.zero := by
              simp only [prefixesNonempty, List.map_cons, List.map_nil, sumRing, ring_add_zero]
              have hne : ([] : List I) ≠ p'.1 := (List.cons_ne_nil p1 ps2).symm
              simp [hne]
            have hheadR : (if (⟨b0 :: tl, List.cons_ne_nil _ _⟩ : Word I) = q then
                FreeMod.coeff R (liftFn R deg d b ⟨[a], List.cons_ne_nil _ _⟩)
                  ⟨p0 :: p1 :: ps2, List.cons_ne_nil _ _⟩ else R.zero) = R.zero := by
              rw [coeff_liftFn_cons]
              simp only [prefixesNonempty, List.map_cons, List.map_nil, sumRing, ring_add_zero]
              have hne : ([] : List I) ≠ p1 :: ps2 := (List.cons_ne_nil p1 ps2).symm
              simp [hne]
            rw [hheadL, hheadR, R.zero_add, R.zero_add]
            -- Combine the two sums over `splits (b0 :: tl)`!
            have hpush : (if a = p0 then R.mul (signR R (d * deg a))
                (sumRing R ((splits (b0 :: tl)).map (fun s =>
                  if s.2 = q then FreeMod.coeff R (liftFn R deg d b s.1) p' else R.zero)))
                else R.zero) =
                sumRing R ((splits (b0 :: tl)).map (fun s =>
                  if s.2 = q then
                    (if a = p0 then R.mul (signR R (d * deg a)) (FreeMod.coeff R (liftFn R deg d b s.1) p') else R.zero)
                  else R.zero)) := by
              by_cases ha : a = p0
              · simp only [ha, ite_true, ← sumRing_map_mul_left]
                congr 1; apply List.map_congr_left; intro s _
                by_cases hs : s.2 = q <;> simp [hs, ring_mul_zero]
              · simp only [ha, ite_false]
                symm; apply sumRing_eq_zero; intro s _
                by_cases hs : s.2 = q <;> simp [hs]
            rw [hpush, ← sumRing_map_add]
            congr 1
            apply List.map_congr_left
            intro s _
            simp only [Function.comp_apply]
            by_cases hs : s.2 = q
            · simp only [hs, ite_true]
              rw [coeff_liftFn_cons]
              cases hs1 : s.1.1 with
              | nil => exact absurd hs1 s.1.2
              | cons s0 ss =>
                have hs1_eq : s.1 = ⟨s0 :: ss, List.cons_ne_nil _ _⟩ := Subtype.ext hs1
                rw [hs1_eq]
            · simp [hs, R.zero_add]
          · -- Second summand equals `R(liftFn b, a :: b0 :: tl, p0 :: p', q)`
            simp only [splits, List.map_cons, sumRing, List.map_map]
            have hheadR : (if (⟨[a], List.cons_ne_nil _ _⟩ : Word I) = ⟨p0 :: p1 :: ps2, List.cons_ne_nil _ _⟩ then
                R.mul (signR R (d * degWord deg ⟨p0 :: p1 :: ps2, List.cons_ne_nil _ _⟩))
                  (FreeMod.coeff R (liftFn R deg d b ⟨b0 :: tl, List.cons_ne_nil _ _⟩) q) else R.zero) = R.zero := by
              have hne : (⟨[a], List.cons_ne_nil _ _⟩ : Word I) ≠ ⟨p0 :: p1 :: ps2, List.cons_ne_nil _ _⟩ := by
                intro heq; exact List.cons_ne_nil p1 ps2 (List.cons.inj (congrArg Subtype.val heq)).2.symm
              simp [hne]
            rw [hheadR, R.zero_add]
            by_cases ha : a = p0
            · subst ha
              simp only [ite_true, ← sumRing_map_mul_left]
              congr 1
              apply List.map_congr_left
              intro s _
              simp only [Function.comp_apply]
              have hiff : ((⟨a :: s.1.1, List.cons_ne_nil _ _⟩ : Word I) = ⟨a :: p1 :: ps2, hpl⟩) ↔
                  (s.1 = p') := by
                constructor
                · intro h; exact Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2
                · intro h; exact Subtype.ext (by rw [congrArg Subtype.val h])
              by_cases hs : s.1 = p'
              · rw [hiff.mpr hs]; simp only [hs, ite_true, ← R.mul_assoc, signR_mul]
                have hdeg : d * deg a + d * degWord deg p' =
                    d * degWord deg ⟨a :: p1 :: ps2, hpl⟩ := by
                  change d * deg a + d * degList deg (p1 :: ps2) = d * (deg a + degList deg (p1 :: ps2))
                  exact (Int.mul_add d (deg a) (degList deg (p1 :: ps2))).symm
                rw [hdeg]
              · have hs' : (⟨a :: s.1.1, List.cons_ne_nil _ _⟩ : Word I) ≠ ⟨a :: p1 :: ps2, List.cons_ne_nil _ _⟩ :=
                  fun h => hs (hiff.mp h)
                simp [hs, hs', ring_mul_zero]
            · simp only [ha, ite_false]
              symm
              apply sumRing_eq_zero
              intro s _
              simp only [Function.comp_apply]
              have hne : (⟨a :: s.1.1, List.cons_ne_nil _ _⟩ : Word I) ≠ ⟨p0 :: p1 :: ps2, List.cons_ne_nil _ _⟩ := by
                intro h; exact ha (List.cons.inj (congrArg Subtype.val h)).1
              simp [hne]

private def coderivOfFamily {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) {d : Int} (b : MultilinearFamily R I deg d) :
    Coderiv R I deg d where
  endo := {
    fn := liftFn R deg d b.map
    isDeg := liftFn_isDeg R deg b
  }
  isCoder := fun w => by
    apply FreeMod.ext_def R
    intro ⟨p, q⟩
    rw [coeff_extend_deconcat, coeff_coderiv_rhs]
    exact liftFn_isCoder_aux R deg d b.map w.1 w.2 p q

/-- Part 2: Universal property of degree-`d` coderivations on `Tbar^c(V)`. -/
private def coderivEquiv {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (d : Int) :
    Coderiv R I deg d ≃ MultilinearFamily R I deg d where
  toFun := proj1Map R deg
  invFun := coderivOfFamily R deg
  left_inv := fun D => by
    apply coderiv_eq_of_proj1 R deg
    intro w y
    change FreeMod.coeff R (liftFn R deg d (proj1Map R deg D).map w) ⟨[y], List.cons_ne_nil _ _⟩ = _
    rw [coeff_liftFn_single, coeff_proj1Map]
  right_inv := fun b => by
    cases b with
    | mk bm bdeg =>
      have hmap : (proj1Map R deg (coderivOfFamily R deg ⟨bm, bdeg⟩)).map = bm := by
        funext w
        apply FreeMod.ext_def R; intro y
        rw [coeff_proj1Map]
        exact coeff_liftFn_single R deg d bm w y
      cases h : proj1Map R deg (coderivOfFamily R deg ⟨bm, bdeg⟩) with
      | mk pm pdeg =>
        have hpm : pm = bm := by simpa [h] using hmap
        subst hpm
        rfl

private theorem part2_universal {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (d : Int) :
    ∃ e : Coderiv R I deg d ≃ MultilinearFamily R I deg d,
      ∀ (D : Coderiv R I deg d) (w : Word I) (y : I),
        FreeMod.coeff R ((e D).map w) y =
          FreeMod.coeff R (D.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ :=
  ⟨coderivEquiv R deg d, fun D w y => coeff_proj1Map R deg D w y⟩

-- ============================================================================
-- Section 4: Square-Zero Degree-1 Coderivations ≃ A_infinity Structures (Part 3)
-- ============================================================================

/-- If `D` is a degree-1 coderivation on `Tbar^c(V)`, then `D ∘ D` is a degree-2 coderivation! -/
private def compCoderivDeg1 {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (D : Coderiv R I deg 1) :
    Coderiv R I deg 2 where
  endo := {
    fn := compEndo R deg D.endo D.endo
    isDeg := fun w u hu => by
      unfold compEndo at hu
      by_cases hdeg : degWord deg u = degWord deg w + 2
      · exact hdeg
      · exfalso; apply hu
        apply coeff_extend_nonzero
        intro v hv
        by_cases hdv : FreeMod.coeff R (D.endo.fn v) u = R.zero
        · exact hdv
        · exfalso; apply hdeg
          have h1 := D.endo.isDeg w v hv
          have h2 := D.endo.isDeg v u hdv
          omega
  }
  isCoder := fun w => by
    let L : Word I × Word I → FreeMod R (Word I × Word I) := tensorLeft R D.endo.fn
    let T : Word I × Word I → FreeMod R (Word I × Word I) := tensorRight R (degWord deg) 1 D.endo.fn
    have hstep1 : FreeMod.extend R (deconcat R) (compEndo R deg D.endo D.endo w) =
        FreeMod.extend R (fun p => FreeMod.extend R (fun q => FreeMod.add R (L q) (T q))
          (FreeMod.add R (L p) (T p))) (deconcat R w) := by
      unfold compEndo
      rw [fm_extend_comp]
      rw [fm_extend_congr R (fun v => D.isCoder v)]
      rw [← fm_extend_comp, D.isCoder w, fm_extend_comp]
    rw [hstep1]
    apply fm_extend_congr R
    intro p
    apply FreeMod.ext_def R
    intro ⟨u, v⟩
    rw [fm_extend_add, fm_extend_add_fun, fm_extend_add_fun,
        FreeMod.coeff_add_def, FreeMod.coeff_add_def, FreeMod.coeff_add_def,
        FreeMod.coeff_add_def]
    -- Compute the 4 terms at (u, v):
    -- 1. L(L p) = tensorLeft (D²) p
    have hLL : FreeMod.coeff R (FreeMod.extend R L (L p)) (u, v) =
        FreeMod.coeff R (tensorLeft R (compEndo R deg D.endo D.endo) p) (u, v) := by
      have h1 : FreeMod.extend R L (L p) = tensorLeft R (compEndo R deg D.endo D.endo) p := by
        unfold L tensorLeft compEndo
        rw [fm_extend_comp, fm_extend_comp]
        apply fm_extend_congr R
        intro a'
        rw [fm_extend_basis]
      rw [h1]
    -- 2. T(T p) = tensorRight deg 2 (D²) p
    have hTT : FreeMod.coeff R (FreeMod.extend R T (T p)) (u, v) =
        FreeMod.coeff R (tensorRight R (degWord deg) 2 (compEndo R deg D.endo D.endo) p) (u, v) := by
      have h1 : FreeMod.extend R T (T p) =
          tensorRight R (degWord deg) 2 (compEndo R deg D.endo D.endo) p := by
        unfold T tensorRight compEndo
        rw [fm_extend_smul]
        have hinner : FreeMod.extend R (fun q => FreeMod.smul R (signR R (1 * degWord deg q.1))
            (FreeMod.extend R (fun b' => FreeMod.basis R (q.1, b')) (D.endo.fn q.2)))
            (FreeMod.extend R (fun b' => FreeMod.basis R (p.1, b')) (D.endo.fn p.2)) =
            FreeMod.smul R (signR R (1 * degWord deg p.1))
              (FreeMod.extend R (fun b' => FreeMod.basis R (p.1, b'))
                (FreeMod.extend R D.endo.fn (D.endo.fn p.2))) := by
          rw [fm_extend_comp, fm_extend_comp]
          rw [fm_extend_congr R (fun b' => by rw [fm_extend_basis])]
          exact fm_extend_smul_fun R (signR R (1 * degWord deg p.1)) (fun b' => FreeMod.extend R (fun b'' => FreeMod.basis R (p.1, b'')) (D.endo.fn b')) (D.endo.fn p.2)
        rw [hinner, fm_smul_smul, signR_mul]
        have h2 : 1 * degWord deg p.1 + 1 * degWord deg p.1 = 2 * degWord deg p.1 := by omega
        rw [h2]
      rw [h1]
    -- 3. L(T p) + T(L p) = 0 by Koszul sign cancellation!
    have hLT : FreeMod.coeff R (FreeMod.extend R L (T p)) (u, v) =
        R.mul (signR R (degWord deg p.1))
          (R.mul (FreeMod.coeff R (D.endo.fn p.1) u) (FreeMod.coeff R (D.endo.fn p.2) v)) := by
      unfold L T tensorLeft tensorRight
      rw [fm_extend_smul, FreeMod.coeff_smul_def, fm_extend_comp]
      have h1 : FreeMod.extend R (fun b' => FreeMod.extend R (fun a' => FreeMod.basis R (a', b')) (D.endo.fn p.1))
          (D.endo.fn p.2) =
          FreeMod.extend R (fun b' => FreeMod.extend R (fun a' => FreeMod.basis R (a', b')) (D.endo.fn p.1))
            (D.endo.fn p.2) := rfl
      rw [fm_extend_congr R (fun b' => by rw [fm_extend_basis])]
      rw [coeff_extend_delta R _ (D.endo.fn p.2) (u, v) v (FreeMod.coeff R (D.endo.fn p.1) u) (fun b' => by
        by_cases hb : b' = v
        · subst hb
          simp only [ite_true]
          rw [coeff_extend_delta R _ (D.endo.fn p.1) (u, b') u R.one (fun a' => by
            rw [coeff_basis]; simp), ring_mul_one]
        · simp only [hb, ite_false]
          apply coeff_extend_zero_at
          intro a'; rw [coeff_basis]
          have hne : (a', b') ≠ (u, v) := fun h => hb (Prod.mk.inj h).2
          simp [hne])]
      rw [Int.one_mul, R.mul_comm (FreeMod.coeff R (D.endo.fn p.2) v)]
    have hTL : FreeMod.coeff R (FreeMod.extend R T (L p)) (u, v) =
        R.neg (R.mul (signR R (degWord deg p.1))
          (R.mul (FreeMod.coeff R (D.endo.fn p.1) u) (FreeMod.coeff R (D.endo.fn p.2) v))) := by
      unfold L T tensorLeft tensorRight
      rw [fm_extend_comp, fm_extend_congr R (fun a' => by rw [fm_extend_basis])]
      rw [coeff_extend_delta R _ (D.endo.fn p.1) (u, v) u
        (R.mul (signR R (1 * degWord deg u)) (FreeMod.coeff R (D.endo.fn p.2) v)) (fun a' => by
        rw [FreeMod.coeff_smul_def]
        by_cases ha : a' = u
        · subst ha
          simp only [ite_true]
          rw [coeff_extend_delta R _ (D.endo.fn p.2) (a', v) v R.one (fun b' => by
            rw [coeff_basis]; simp), ring_mul_one]
        · simp only [ha, ite_false]
          rw [coeff_extend_zero_at R _ (D.endo.fn p.2) (u, v) (fun b' => by
            rw [coeff_basis]
            have hne : (a', b') ≠ (u, v) := fun h => ha (Prod.mk.inj h).1
            simp [hne]), ring_mul_zero])]
      by_cases hdu : FreeMod.coeff R (D.endo.fn p.1) u = R.zero
      · rw [hdu, ring_zero_mul, ring_zero_mul, ring_mul_zero, ring_neg_zero]
      · have hdeg := D.endo.isDeg p.1 u hdu
        rw [Int.one_mul, hdeg, signR_add_one, ring_neg_mul, ring_mul_neg,
            ← R.mul_assoc, R.mul_comm (FreeMod.coeff R (D.endo.fn p.1) u), R.mul_assoc]
    rw [hLL, hTT, hLT, hTL]
    -- (A + (-X)) + (X + B) = A + B
    rw [R.add_comm (R.mul (signR R (degWord deg p.1)) _),
        ring_add_comm_four, ring_neg_add, ring_add_zero]

/-- Zero coderivation of any degree `d`. -/
private def zeroCoderiv {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (d : Int) : Coderiv R I deg d where
  endo := {
    fn := fun _ => FreeMod.zero R
    isDeg := fun _ _ h => absurd rfl h
  }
  isCoder := fun w => by
    apply FreeMod.ext_def R; intro ⟨u, v⟩
    rw [coeff_extend_deconcat, coeff_zero, coeff_coderiv_rhs]
    have h1 : sumRing R ((splits w.1).map (fun s => if s.2 = v then FreeMod.coeff R (FreeMod.zero R) u else R.zero)) = R.zero := by
      apply sumRing_eq_zero; intro s _; by_cases hs : s.2 = v <;> simp [hs, coeff_zero]
    have h2 : sumRing R ((splits w.1).map (fun s =>
        if s.1 = u then R.mul (signR R (d * degWord deg u)) (FreeMod.coeff R (FreeMod.zero R) v) else R.zero)) = R.zero := by
      apply sumRing_eq_zero; intro s _; by_cases hs : s.1 = u <;> simp [hs, coeff_zero, ring_mul_zero]
    rw [h1, h2, R.zero_add]

/-- A degree-1 coderivation `D` squares to zero iff its length-1 projection `pi_1 ∘ D²` vanishes! -/
private theorem sq_zero_iff_proj1 {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (D : Coderiv R I deg 1) :
    (∀ w, compEndo R deg D.endo D.endo w = FreeMod.zero R) ↔
    (∀ w y, FreeMod.coeff R (compEndo R deg D.endo D.endo w) ⟨[y], List.cons_ne_nil _ _⟩ = R.zero) := by
  constructor
  · intro h w y; rw [h w]; rfl
  · intro h w
    have heq : compCoderivDeg1 R deg D = zeroCoderiv R deg 2 := by
      apply coderiv_eq_of_proj1 R deg
      intro w' y'
      exact h w' y'
    exact congrFun (congrArg (fun C => C.endo.fn) heq) w

/-- Explicit formula for `pi_1 ∘ (liftFn b)²` in terms of `triples w.1`. -/
private theorem coeff_comp_liftFn_single {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (b : Word I → FreeMod R I) (w : Word I) (y : I) :
    FreeMod.coeff R (FreeMod.extend R (liftFn R deg 1 b) (liftFn R deg 1 b w)) ⟨[y], List.cons_ne_nil _ _⟩ =
    sumRing R ((triples w.1).map (fun tr =>
      R.mul (signR R (degList deg tr.1))
        (FreeMod.coeff R (FreeMod.extend R (fun y' => b ⟨tr.1 ++ [y'] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y'⟩)
          (b tr.2.1)) y))) := by
  change FreeMod.coeff R (FreeMod.extend R (liftFn R deg 1 b)
    (FreeMod.sumList R ((triples w.1).map (fun tr =>
      FreeMod.smul R (signR R (1 * degList deg tr.1))
        (FreeMod.extend R (fun y' => FreeMod.basis R (⟨tr.1 ++ [y'] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y'⟩ : Word I))
          (b tr.2.1)))))) ⟨[y], List.cons_ne_nil _ _⟩ = _
  rw [fm_extend_sumList, List.map_map, coeff_sumList, List.map_map]
  congr 1
  apply List.map_congr_left
  intro tr _
  simp only [Function.comp_apply, Int.one_mul, fm_extend_smul, FreeMod.coeff_smul_def]
  congr 1
  rw [fm_extend_comp]
  rw [fm_extend_congr R (fun y' => by rw [fm_extend_basis])]
  -- Now compare `coeff (extend (fun y' => liftFn b ⟨u ++ [y'] ++ z⟩) (b v)) [y]` with `coeff (extend (fun y' => b ⟨u ++ [y'] ++ z⟩) (b v)) y`
  generalize b tr.2.1 = bv
  refine Quot.inductionOn bv (fun l => ?_)
  change FreeMod.coeff R (FreeMod.extendList R _ l) (⟨[y], List.cons_ne_nil _ _⟩ : Word I) =
         FreeMod.coeff R (FreeMod.extendList R _ l) y
  rw [FreeMod.coeff_extendList, FreeMod.coeff_extendList]
  congr 1
  apply List.map_congr_left
  intro q _
  rw [coeff_liftFn_single]

-- Décalage exponent algebra (4-line parity identity!)
private theorem decalageExp_append {I : Type u} (deg : I → Int) (u v : List I) :
    decalageExp deg (u ++ v) =
    decalageExp deg u + (v.length : Int) * degList deg u + decalageExp deg v := by
  induction u with
  | nil => simp [decalageExp, degList]
  | cons x rest ih =>
    simp only [List.cons_append, decalageExp, List.length_append, degList, ih]
    have hmul : ((rest.length + v.length : Nat) : Int) * deg x =
        (rest.length : Int) * deg x + (v.length : Int) * deg x := by
      have hcast : ((rest.length + v.length : Nat) : Int) = (rest.length : Int) + (v.length : Int) := by omega
      rw [hcast, Int.add_mul]
    have hmul2 : (v.length : Int) * (deg x + degList deg rest) =
        (v.length : Int) * deg x + (v.length : Int) * degList deg rest := Int.mul_add _ _ _
    omega

private theorem decalageExp_singleton {I : Type u} (deg : I → Int) (y : I) :
    decalageExp deg [y] = 0 := by
  simp [decalageExp]

private theorem decalage_sign_parity {I : Type u} (deg : I → Int)
    (u v z : List I) (y : I) (hy : deg y = degList deg v + (2 - (v.length : Int))) :
    (degList (sDeg deg) u + decalageExp deg v + decalageExp deg (u ++ [y] ++ z)) % 2 =
    (decalageExp deg (u ++ v ++ z) +
      ((u.length : Int) + (v.length : Int) * (z.length : Int) +
        (2 - (v.length : Int)) * degList deg u)) % 2 := by
  rw [degList_sDeg, decalageExp_append, decalageExp_append, decalageExp_singleton,
      decalageExp_append, decalageExp_append, degList_append, degList_append, degList_singleton, hy]
  simp only [List.length_singleton, List.length_append, Int.ofNat_one]
  have h1 : ((u.length + 1 : Nat) : Int) = (u.length : Int) + 1 := by omega
  have h2 : ((u.length + v.length : Nat) : Int) = (u.length : Int) + (v.length : Int) := by omega
  have ha : (z.length : Int) * (degList deg u + (degList deg v + (2 - (v.length : Int)))) =
      (z.length : Int) * degList deg u + (z.length : Int) * degList deg v +
      2 * (z.length : Int) - (z.length : Int) * (v.length : Int) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_sub]; omega
  have hb : (z.length : Int) * (degList deg u + degList deg v) =
      (z.length : Int) * degList deg u + (z.length : Int) * degList deg v := Int.mul_add _ _ _
  have hc : (2 - (v.length : Int)) * degList deg u =
      2 * degList deg u - (v.length : Int) * degList deg u := Int.sub_mul _ _ _
  have hd : (z.length : Int) * (v.length : Int) = (v.length : Int) * (z.length : Int) := Int.mul_comm _ _
  have he : (1 : Int) * degList deg u = degList deg u := Int.one_mul _
  rw [ha, hb, hc, hd, he]
  omega

/-- Forward décalage: `AInfStruct → SquareZeroCoderiv`. -/
private def ainfToFamily {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (A : AInfStruct R I deg) : MultilinearFamily R I (sDeg deg) 1 where
  map := fun w => FreeMod.smul R (signR R (decalageExp deg w.1)) (A.m w)
  isDeg := fun w y hy => by
    rw [FreeMod.coeff_smul_def] at hy
    have hmy : FreeMod.coeff R (A.m w) y ≠ R.zero := by
      intro hz; rw [hz, ring_mul_zero] at hy; exact hy rfl
    have hdeg := A.isDeg w y hmy
    unfold degWord at hdeg ⊢
    rw [degList_sDeg]
    unfold sDeg
    omega

private def ainfToCoderiv {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (A : AInfStruct R I deg) : SquareZeroCoderiv R I deg where
  coder := coderivOfFamily R (sDeg deg) (ainfToFamily R deg A)
  sq_zero := by
    rw [sq_zero_iff_proj1]
    intro w y
    change FreeMod.coeff R (FreeMod.extend R (liftFn R (sDeg deg) 1 (ainfToFamily R deg A).map)
      (liftFn R (sDeg deg) 1 (ainfToFamily R deg A).map w)) ⟨[y], List.cons_ne_nil _ _⟩ = R.zero
    rw [coeff_comp_liftFn_single]
    -- Show this equals `signR (decalageExp deg w.1) * coeff (stasheff_sum w) y`!
    have hst := congrArg (fun x => FreeMod.coeff R x y) (A.stasheff w)
    rw [coeff_sumList, List.map_map, coeff_zero] at hst
    have hrel : sumRing R ((triples w.1).map (fun tr =>
        R.mul (signR R (degList (sDeg deg) tr.1))
          (FreeMod.coeff R (FreeMod.extend R (fun y' => (ainfToFamily R deg A).map ⟨tr.1 ++ [y'] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y'⟩)
            ((ainfToFamily R deg A).map tr.2.1)) y))) =
        R.mul (signR R (decalageExp deg w.1))
          (sumRing R (List.map ((fun x => FreeMod.coeff R x y) ∘ fun tr =>
            FreeMod.smul R (signR R ((tr.1.length : Int) + (tr.2.1.1.length : Int) * (tr.2.2.length : Int) +
              (2 - (tr.2.1.1.length : Int)) * degList deg tr.1))
              (FreeMod.extend R (fun y' => A.m ⟨tr.1 ++ [y'] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y'⟩) (A.m tr.2.1)))
            (triples w.1))) := by
      rw [← sumRing_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro tr htr
      have happ : tr.1 ++ tr.2.1.1 ++ tr.2.2 = w.1 := mem_triples_append w.1 tr htr
      simp only [Function.comp_apply, ainfToFamily, FreeMod.coeff_smul_def, fm_extend_smul]
      rw [← R.mul_assoc, signR_mul]
      -- Pull both scalar factors inside `extend` and use `fm_extend_congr_supp` + `decalage_sign_parity`!
      rw [← FreeMod.coeff_smul_def, ← fm_extend_smul_fun,
          ← R.mul_assoc, signR_mul, ← FreeMod.coeff_smul_def, ← fm_extend_smul_fun]
      congr 1
      apply fm_extend_congr_supp
      intro y' hy'
      rw [fm_smul_smul, signR_mul]
      have hdy' := A.isDeg tr.2.1 y' hy'
      unfold degWord at hdy'
      have hpar := decalage_sign_parity deg tr.1 tr.2.1.1 tr.2.2 y' hdy'
      rw [happ] at hpar
      rw [signR_eq_of_mod R hpar]
    rw [hrel, hst, ring_mul_zero]

/-- Inverse décalage: `SquareZeroCoderiv → AInfStruct`. -/
private def coderivToAInf {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) (D : SquareZeroCoderiv R I deg) : AInfStruct R I deg where
  m := fun w => FreeMod.smul R (signR R (decalageExp deg w.1)) ((proj1Map R (sDeg deg) D.coder).map w)
  isDeg := fun w y hy => by
    rw [FreeMod.coeff_smul_def] at hy
    have hpy : FreeMod.coeff R ((proj1Map R (sDeg deg) D.coder).map w) y ≠ R.zero := by
      intro hz; rw [hz, ring_mul_zero] at hy; exact hy rfl
    have hdeg := (proj1Map R (sDeg deg) D.coder).isDeg w y hpy
    unfold degWord at hdeg ⊢
    rw [degList_sDeg] at hdeg
    unfold sDeg at hdeg
    omega
  stasheff := fun w => by
    apply FreeMod.ext_def R; intro y
    rw [coeff_sumList, List.map_map, coeff_zero]
    let b := (proj1Map R (sDeg deg) D.coder)
    have hD_eq : D.coder = coderivOfFamily R (sDeg deg) b :=
      ((coderivEquiv R (sDeg deg) 1).left_inv D.coder).symm
    have hsq0 : FreeMod.coeff R (FreeMod.extend R (liftFn R (sDeg deg) 1 b.map)
        (liftFn R (sDeg deg) 1 b.map w)) ⟨[y], List.cons_ne_nil _ _⟩ = R.zero := by
      have h1 := congrArg (fun x => FreeMod.coeff R x ⟨[y], List.cons_ne_nil _ _⟩) (D.sq_zero w)
      rw [hD_eq] at h1
      exact h1
    rw [coeff_comp_liftFn_single] at hsq0
    -- Multiply `hsq0` by `signR (decalageExp deg w.1)`!
    have hmul0 : R.mul (signR R (decalageExp deg w.1))
        (sumRing R ((triples w.1).map (fun tr =>
          R.mul (signR R (degList (sDeg deg) tr.1))
            (FreeMod.coeff R (FreeMod.extend R (fun y' => b.map ⟨tr.1 ++ [y'] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y'⟩)
              (b.map tr.2.1)) y)))) = R.zero := by
      rw [hsq0, ring_mul_zero]
    rw [← sumRing_map_mul_left] at hmul0
    rw [← hmul0]
    congr 1
    apply List.map_congr_left
    intro tr htr
    have happ : tr.1 ++ tr.2.1.1 ++ tr.2.2 = w.1 := mem_triples_append w.1 tr htr
    simp only [Function.comp_apply, FreeMod.coeff_smul_def, fm_extend_smul]
    rw [← R.mul_assoc, signR_mul, ← FreeMod.coeff_smul_def, ← fm_extend_smul_fun,
        ← R.mul_assoc, signR_mul, ← FreeMod.coeff_smul_def, ← fm_extend_smul_fun]
    congr 1
    apply fm_extend_congr_supp
    intro y' hy'
    rw [fm_smul_smul, signR_mul]
    have hdy' := b.isDeg tr.2.1 y' hy'
    unfold degWord at hdy'
    rw [degList_sDeg] at hdy'
    unfold sDeg at hdy'
    have hdy'' : deg y' = degList deg tr.2.1.1 + (2 - (tr.2.1.1.length : Int)) := by omega
    have hpar := decalage_sign_parity deg tr.1 tr.2.1.1 tr.2.2 y' hdy''
    rw [happ] at hpar
    congr 1; apply signR_eq_of_mod R; omega

/-- Part 3: Stasheff / Bar-Construction Equivalence `AInfStruct ≃ SquareZeroCoderiv`. -/
private def ainfEquiv {I : Type u} [DecidableEq I] (R : CommRingData.{u}) (deg : I → Int) :
    AInfStruct R I deg ≃ SquareZeroCoderiv R I deg where
  toFun := ainfToCoderiv R deg
  invFun := coderivToAInf R deg
  left_inv := fun A => by
    cases A with
    | mk Am Adeg Ast =>
      have hm : (coderivToAInf R deg (ainfToCoderiv R deg ⟨Am, Adeg, Ast⟩)).m = Am := by
        funext w
        apply FreeMod.ext_def R; intro y
        unfold coderivToAInf ainfToCoderiv ainfToFamily
        dsimp only
        rw [FreeMod.coeff_smul_def, coeff_proj1Map]
        change R.mul (signR R (decalageExp deg w.1))
          (FreeMod.coeff R (liftFn R (sDeg deg) 1 _ w) ⟨[y], List.cons_ne_nil _ _⟩) = _
        rw [coeff_liftFn_single, FreeMod.coeff_smul_def, ← R.mul_assoc, signR_sq, R.one_mul]
      cases h : coderivToAInf R deg (ainfToCoderiv R deg ⟨Am, Adeg, Ast⟩) with
      | mk Bm Bdeg Bst =>
        have hbm : Bm = Am := by simpa [h] using hm
        subst hbm
        rfl
  right_inv := fun D => by
    cases D with
    | mk Dc Dsq =>
      have hc : (ainfToCoderiv R deg (coderivToAInf R deg ⟨Dc, Dsq⟩)).coder = Dc := by
        apply coderiv_eq_of_proj1 R (sDeg deg)
        intro w y
        unfold ainfToCoderiv coderivToAInf ainfToFamily
        dsimp only
        change FreeMod.coeff R (liftFn R (sDeg deg) 1 _ w) ⟨[y], List.cons_ne_nil _ _⟩ = _
        rw [coeff_liftFn_single, FreeMod.coeff_smul_def, FreeMod.coeff_smul_def,
            ← R.mul_assoc, signR_sq, R.one_mul, coeff_proj1Map]
      cases h : ainfToCoderiv R deg (coderivToAInf R deg ⟨Dc, Dsq⟩) with
      | mk Ec Esq =>
        have hec : Ec = Dc := by simpa [h] using hc
        subst hec
        rfl

private theorem part3_stasheff_equiv {I : Type u} [DecidableEq I] (R : CommRingData.{u})
    (deg : I → Int) :
    ∃ e : AInfStruct R I deg ≃ SquareZeroCoderiv R I deg,
      ∀ (A : AInfStruct R I deg) (w : Word I) (y : I),
        FreeMod.coeff R ((e A).coder.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ =
          R.mul (signR R (decalageExp deg w.1)) (FreeMod.coeff R (A.m w) y) := by
  refine ⟨ainfEquiv R deg, fun A w y => ?_⟩
  unfold ainfEquiv ainfToCoderiv ainfToFamily
  change FreeMod.coeff R (liftFn R (sDeg deg) 1 _ w) ⟨[y], List.cons_ne_nil _ _⟩ = _
  rw [coeff_liftFn_single, FreeMod.coeff_smul_def]

-- ============================================================================
-- Section 5: Non-degeneracy Witnesses over Z (Part 4a & Part 4b)
-- ============================================================================

-- Witness A: Non-trivial DGA over Z with basis {e, x, y} (deg 0, 1, 2),
-- m_1(x) = y, m_2 unital with unit e and x*x = x*y = y*x = y*y = 0, m_{>=3} = 0.
private inductive DGABasis : Type
  | e | x | y
  deriving DecidableEq

private def dgaDeg : DGABasis → Int
  | .e => 0
  | .x => 1
  | .y => 2

private def dgaM (w : Word DGABasis) : FreeMod ZRing DGABasis :=
  match w.1 with
  | [.x] => FreeMod.basis ZRing .y
  | [.e, a] => FreeMod.basis ZRing a
  | [a, .e] => FreeMod.basis ZRing a
  | _ => FreeMod.zero ZRing

private theorem dgaM_zero_of_len_ge3 (w : Word DGABasis) (h : w.1.length ≥ 3) :
    dgaM w = FreeMod.zero ZRing := by
  unfold dgaM
  cases hw : w.1 with
  | nil => exact absurd hw w.2
  | cons a rest =>
    cases rest with
    | nil => simp [hw] at h
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hw] at h
      | cons c rest3 =>
        cases a <;> cases b <;> rfl

private theorem dgaM_isDeg (w : Word DGABasis) (z : DGABasis)
    (h : FreeMod.coeff ZRing (dgaM w) z ≠ ZRing.zero) :
    dgaDeg z = degWord dgaDeg w + (2 - (w.1.length : Int)) := by
  cases hw : w.1 with
  | nil => exact absurd hw w.2
  | cons a rest =>
    cases rest with
    | nil =>
      have hw_eq : w = ⟨[a], List.cons_ne_nil _ _⟩ := Subtype.ext hw
      rw [hw_eq] at h ⊢
      cases a <;> cases z <;> simp [dgaM, coeff_zero, coeff_basis, ZRing] at h <;> rfl
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        have hw_eq : w = ⟨[a, b], List.cons_ne_nil _ _⟩ := Subtype.ext hw
        rw [hw_eq] at h ⊢
        cases a <;> cases b <;> cases z <;> simp [dgaM, coeff_zero, coeff_basis, ZRing] at h <;> rfl
      | cons c rest3 =>
        have hlen : w.1.length ≥ 3 := by simp [hw]
        rw [dgaM_zero_of_len_ge3 w hlen, coeff_zero] at h
        exact absurd rfl h

private def dgaAInf : AInfStruct ZRing DGABasis dgaDeg where
  m := dgaM
  isDeg := dgaM_isDeg
  stasheff := fun w => by
    apply FreeMod.ext_def ZRing; intro z
    rw [coeff_sumList, List.map_map, coeff_zero]
    cases hw : w.1 with
    | nil => exact absurd hw w.2
    | cons a rest =>
      cases rest with
      | nil =>
        cases a <;> cases z <;> rfl
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          cases a <;> cases b <;> cases z <;> rfl
        | cons c rest3 =>
          cases rest3 with
          | nil =>
            cases a <;> cases b <;> cases c <;> cases z <;> rfl
          | cons d rest4 =>
            apply sumRing_eq_zero
            intro tr htr
            have happ := mem_triples_append (a :: b :: c :: d :: rest4) tr htr
            have hlen := congrArg List.length happ
            simp only [List.length_append, List.length_cons] at hlen
            simp only [Function.comp_apply, FreeMod.coeff_smul_def]
            by_cases hv : tr.2.1.1.length ≥ 3
            · rw [dgaM_zero_of_len_ge3 tr.2.1 hv, fm_extend_zero, coeff_zero, ring_mul_zero]
            · have h0 : ∀ y' : DGABasis,
                  dgaM ⟨tr.1 ++ [y'] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y'⟩ = FreeMod.zero ZRing := by
                intro y'
                apply dgaM_zero_of_len_ge3
                simp only [List.length_append, List.length_singleton]; omega
              rw [coeff_extend_zero_at ZRing _ (dgaM tr.2.1) z (fun y' => by rw [h0 y']; rfl),
                  ring_mul_zero]

private theorem part4a_dga_witness :
    ∃ (I : Type) (_ : DecidableEq I) (deg : I → Int) (A : AInfStruct ZRing I deg),
      (∃ x y, FreeMod.coeff ZRing (A.m ⟨[x], List.cons_ne_nil _ _⟩) y ≠ ZRing.zero) ∧
      (∃ x₁ x₂ y, FreeMod.coeff ZRing (A.m ⟨[x₁, x₂], List.cons_ne_nil _ _⟩) y ≠ ZRing.zero) ∧
      (∀ w, w.1.length ≥ 3 → A.m w = FreeMod.zero ZRing) := by
  refine ⟨DGABasis, inferInstance, dgaDeg, dgaAInf, ?_, ?_, dgaM_zero_of_len_ge3⟩
  · refine ⟨.x, .y, ?_⟩
    change (1 : Int) ≠ 0; decide
  · refine ⟨.e, .x, .x, ?_⟩
    change (1 : Int) ≠ 0; decide

-- Witness B: Strict higher A_infinity algebra over Z with basis {x, y} (deg 1, 2),
-- m_3(x, x, x) = y and all other m_n = 0.
private inductive M3Basis : Type
  | x | y
  deriving DecidableEq

private def m3Deg : M3Basis → Int
  | .x => 1
  | .y => 2

private def m3M (w : Word M3Basis) : FreeMod ZRing M3Basis :=
  if w.1 = [.x, .x, .x] then FreeMod.basis ZRing .y else FreeMod.zero ZRing

private theorem m3M_ne_xxx (w : Word M3Basis) (h : w.1 ≠ [.x, .x, .x]) :
    m3M w = FreeMod.zero ZRing := by
  simp [m3M, h]

private theorem mem_y_ne_xxx (u z : List M3Basis) : u ++ [.y] ++ z ≠ [.x, .x, .x] := by
  intro heq
  have hm : M3Basis.y ∈ [.x, .x, .x] := by
    rw [← heq]
    exact List.mem_append_left z (List.mem_append_right u (List.mem_cons_self ..))
  simp at hm

private def m3AInf : AInfStruct ZRing M3Basis m3Deg where
  m := m3M
  isDeg := fun w z hz => by
    by_cases hw : w.1 = [.x, .x, .x]
    · have hw_eq : w = ⟨[.x, .x, .x], List.cons_ne_nil _ _⟩ := Subtype.ext hw
      rw [hw_eq] at hz ⊢
      cases z <;> simp [m3M, coeff_basis, ZRing] at hz ⊢
      rfl
    · rw [m3M_ne_xxx w hw, coeff_zero] at hz
      exact absurd rfl hz
  stasheff := fun w => by
    apply FreeMod.ext_def ZRing; intro z
    rw [coeff_sumList, List.map_map, coeff_zero]
    apply sumRing_eq_zero
    intro tr _
    simp only [Function.comp_apply, FreeMod.coeff_smul_def]
    by_cases hv : tr.2.1.1 = [.x, .x, .x]
    · have hv_eq : tr.2.1 = ⟨[.x, .x, .x], List.cons_ne_nil _ _⟩ := Subtype.ext hv
      rw [hv_eq]
      change ZRing.mul _ (FreeMod.coeff ZRing (FreeMod.extend ZRing
        (fun y' => m3M ⟨tr.1 ++ [y'] ++ tr.2.2, middle_ne_nil tr.1 tr.2.2 y'⟩)
        (FreeMod.basis ZRing .y)) z) = ZRing.zero
      rw [fm_extend_basis, m3M_ne_xxx _ (mem_y_ne_xxx tr.1 tr.2.2), coeff_zero, ring_mul_zero]
    · rw [m3M_ne_xxx tr.2.1 hv, fm_extend_zero, coeff_zero, ring_mul_zero]

private theorem part4b_m3_witness :
    ∃ (I : Type) (_ : DecidableEq I) (deg : I → Int)
      (A : AInfStruct ZRing I deg) (D : SquareZeroCoderiv ZRing I deg),
      (∃ x₁ x₂ x₃ y, FreeMod.coeff ZRing (A.m ⟨[x₁, x₂, x₃], List.cons_ne_nil _ _⟩) y ≠ ZRing.zero) ∧
      (∀ w y, FreeMod.coeff ZRing (D.coder.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ =
        ZRing.mul (signR ZRing (decalageExp deg w.1)) (FreeMod.coeff ZRing (A.m w) y)) ∧
      (∃ w u, w.1.length = 4 ∧ u.1.length = 2 ∧ FreeMod.coeff ZRing (D.coder.endo.fn w) u ≠ ZRing.zero) := by
  let D := ainfToCoderiv ZRing m3Deg m3AInf
  refine ⟨M3Basis, inferInstance, m3Deg, m3AInf, D, ?_, ?_, ?_⟩
  · refine ⟨.x, .x, .x, .y, ?_⟩
    change (1 : Int) ≠ 0; decide
  · intro w y
    unfold D ainfToCoderiv ainfToFamily
    dsimp only
    change FreeMod.coeff ZRing (liftFn ZRing (sDeg m3Deg) 1 _ w) ⟨[y], List.cons_ne_nil _ _⟩ = _
    rw [coeff_liftFn_single, FreeMod.coeff_smul_def]
  · refine ⟨⟨[.x, .x, .x, .x], List.cons_ne_nil _ _⟩, ⟨[.y, .x], List.cons_ne_nil _ _⟩, rfl, rfl, ?_⟩
    have hval : FreeMod.coeff ZRing (D.coder.endo.fn ⟨[.x, .x, .x, .x], List.cons_ne_nil _ _⟩)
        ⟨[.y, .x], List.cons_ne_nil _ _⟩ = (-1 : Int) := rfl
    rw [hval]
    change (-1 : Int) ≠ 0; decide

end OMA_mo_256117_Proof

theorem OMA.solution : type_of% @OMA.S_mo_256117.main :=
  ⟨fun R I _ => OMA_mo_256117_Proof.part1_coassoc R (I := I),
   fun R I _ deg d => OMA_mo_256117_Proof.part2_universal R deg d,
   fun R I _ deg => OMA_mo_256117_Proof.part3_stasheff_equiv R deg,
   OMA_mo_256117_Proof.part4a_dga_witness,
   OMA_mo_256117_Proof.part4b_m3_witness⟩
