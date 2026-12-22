import OMAStatements.S_mo_239671


namespace OMA.S_mo_239671.D176Q

open OMA.S_mo_239671

section basic
variable (M : StarAlg)

theorem add_zero' (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem cancel_left {x a b : M.Carrier} (h : M.add x a = M.add x b) : a = b := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [<- M.add_assoc, <- M.add_assoc, M.neg_add_cancel, M.zero_add, M.zero_add] at h1
  exact h1

theorem eq_zero_of_add_self {x : M.Carrier} (h : M.add x x = x) : x = M.zero :=
  cancel_left M (h.trans (add_zero' M x).symm)

theorem mul_zero' (a : M.Carrier) : M.mul a M.zero = M.zero :=
  eq_zero_of_add_self M (by rw [<- M.left_distrib, M.zero_add])

theorem zero_mul' (a : M.Carrier) : M.mul M.zero a = M.zero :=
  eq_zero_of_add_self M (by rw [<- M.right_distrib, M.zero_add])

theorem star_zero' : M.star M.zero = M.zero :=
  eq_zero_of_add_self M (by rw [<- M.star_add, M.zero_add])

theorem add_neg' (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.neg_add_cancel]

theorem neg_unique {x y : M.Carrier} (h : M.add y x = M.zero) : y = M.neg x := by
  apply cancel_left M (x := x)
  rw [M.add_comm, h, add_neg']

theorem add4 (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, M.add_assoc]
  congr 1
  rw [<- M.add_assoc, <- M.add_assoc, M.add_comm b c]

theorem sumList_eq_zero {α : Type} (f : α -> M.Carrier) :
    ∀ l : List α, (∀ k, k ∈ l -> f k = M.zero) -> sumList M (l.map f) = M.zero
  | [], _ => rfl
  | x :: xs, h => by
    show M.add (f x) (sumList M (xs.map f)) = M.zero
    rw [h x List.mem_cons_self, sumList_eq_zero f xs (fun k hk => h k (List.mem_cons_of_mem _ hk)),
      M.zero_add]

theorem sumList_map_add {α : Type} (f g : α -> M.Carrier) : ∀ l : List α,
    sumList M (l.map (fun x => M.add (f x) (g x))) =
      M.add (sumList M (l.map f)) (sumList M (l.map g))
  | [] => (M.zero_add M.zero).symm
  | x :: xs => by
    show M.add (M.add (f x) (g x)) (sumList M (xs.map (fun x => M.add (f x) (g x)))) =
      M.add (M.add (f x) (sumList M (xs.map f))) (M.add (g x) (sumList M (xs.map g)))
    rw [sumList_map_add f g xs, add4]

theorem sumList_append : ∀ l1 l2 : List M.Carrier,
    sumList M (l1 ++ l2) = M.add (sumList M l1) (sumList M l2)
  | [], l2 => (M.zero_add _).symm
  | x :: xs, l2 => by
    show M.add x (sumList M (xs ++ l2)) = M.add (M.add x (sumList M xs)) (sumList M l2)
    rw [sumList_append xs l2, M.add_assoc]

theorem sumList_delta {α : Type} (f : α -> M.Carrier) (a : α) : ∀ l : List α, l.Nodup -> a ∈ l ->
    (∀ k, k ∈ l -> k ≠ a -> f k = M.zero) -> sumList M (l.map f) = f a
  | [], _, ha, _ => absurd ha List.not_mem_nil
  | x :: xs, hnd, ha, hz => by
    rw [List.nodup_cons] at hnd
    show M.add (f x) (sumList M (xs.map f)) = f a
    by_cases hxa : x = a
    · subst hxa
      rw [sumList_eq_zero M f xs (fun k hk => hz k (List.mem_cons_of_mem _ hk)
        (fun e => hnd.1 (e ▸ hk))), add_zero']
    · have ha' : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      rw [hz x List.mem_cons_self hxa, M.zero_add]
      exact sumList_delta f a xs hnd.2 ha' (fun k hk => hz k (List.mem_cons_of_mem _ hk))

theorem sumList_comm {α β : Type} (F : α -> β -> M.Carrier) (l2 : List β) : ∀ l1 : List α,
    sumList M (l1.map fun i => sumList M (l2.map fun j => F i j)) =
      sumList M (l2.map fun j => sumList M (l1.map fun i => F i j))
  | [] => (sumList_eq_zero M _ l2 (fun _ _ => rfl)).symm
  | i :: is => by
    show M.add (sumList M (l2.map fun j => F i j))
        (sumList M (is.map fun i => sumList M (l2.map fun j => F i j))) = _
    rw [sumList_comm F l2 is]
    exact (sumList_map_add M (fun j => F i j) (fun j => sumList M (is.map fun i => F i j)) l2).symm

theorem sumList_mem (A : StarSubalg M) : ∀ l : List M.Carrier, (∀ x, x ∈ l -> A.mem x) ->
    A.mem (sumList M l)
  | [], _ => A.zero_mem
  | x :: xs, h => A.add_mem (h x List.mem_cons_self)
      (sumList_mem A xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumList_map_map {α β : Type} (f : α -> β) (g : β -> M.Carrier) : ∀ l : List α,
    sumList M ((l.map f).map g) = sumList M (l.map fun x => g (f x))
  | [] => rfl
  | x :: xs => congrArg (M.add (g (f x))) (sumList_map_map f g xs)

theorem sumList_map_flatMap {α β : Type} (Φ : β -> M.Carrier) (F : α -> List β) :
    ∀ l : List α, sumList M ((l.flatMap F).map Φ) = sumList M (l.map fun y => sumList M ((F y).map Φ))
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.map_append, sumList_append, sumList_map_flatMap Φ F xs]
    rfl

end basic

theorem map_sumList (M N : StarAlg) (φ : M.Carrier -> N.Carrier) (h0 : φ M.zero = N.zero)
    (hadd : ∀ x y, φ (M.add x y) = N.add (φ x) (φ y)) :
    ∀ l : List M.Carrier, φ (sumList M l) = sumList N (l.map φ)
  | [] => h0
  | x :: xs => by
    show φ (M.add x (sumList M xs)) = N.add (φ x) (sumList N (xs.map φ))
    rw [hadd, map_sumList M N φ h0 hadd xs]

theorem map_sumList_map {α : Type} (M N : StarAlg) (φ : M.Carrier -> N.Carrier)
    (h0 : φ M.zero = N.zero) (hadd : ∀ x y, φ (M.add x y) = N.add (φ x) (φ y))
    (l : List α) (F : α -> M.Carrier) :
    φ (sumList M (l.map F)) = sumList N (l.map fun j => φ (F j)) := by
  rw [map_sumList M N φ h0 hadd, List.map_map]
  rfl

theorem map_neg (M N : StarAlg) (φ : M.Carrier -> N.Carrier)
    (hadd : ∀ x y, φ (M.add x y) = N.add (φ x) (φ y)) (h0 : φ M.zero = N.zero) (x : M.Carrier) :
    φ (M.neg x) = N.neg (φ x) :=
  neg_unique N (by rw [<- hadd, M.neg_add_cancel, h0])

section basic2
variable (M : StarAlg)

theorem mul_sumList {α : Type} (c : M.Carrier) (l : List α) (F : α -> M.Carrier) :
    M.mul c (sumList M (l.map F)) = sumList M (l.map fun j => M.mul c (F j)) :=
  map_sumList_map M M (M.mul c) (mul_zero' M c) (M.left_distrib c) l F

theorem sumList_mul {α : Type} (c : M.Carrier) (l : List α) (F : α -> M.Carrier) :
    M.mul (sumList M (l.map F)) c = sumList M (l.map fun j => M.mul (F j) c) :=
  map_sumList_map M M (fun x => M.mul x c) (zero_mul' M c) (fun x y => M.right_distrib x y c) l F

theorem star_sumList {α : Type} (l : List α) (F : α -> M.Carrier) :
    M.star (sumList M (l.map F)) = sumList M (l.map fun j => M.star (F j)) :=
  map_sumList_map M M M.star (star_zero' M) M.star_add l F

end basic2

section grp
variable (G : FinAbGrp)

theorem gadd_zero (a : G.G) : G.add a G.zero = a := by rw [G.add_comm, G.zero_add]

theorem gadd_neg (a : G.G) : G.add a (G.neg a) = G.zero := by rw [G.add_comm, G.neg_add_cancel]

theorem gneg_add_cancel_left (a b : G.G) : G.add (G.neg a) (G.add a b) = b := by
  rw [<- G.add_assoc, G.neg_add_cancel, G.zero_add]

theorem gadd_neg_cancel_left (a b : G.G) : G.add a (G.add (G.neg a) b) = b := by
  rw [<- G.add_assoc, gadd_neg, G.zero_add]

theorem gcancel {a b c : G.G} (h : G.add a b = G.add a c) : b = c := by
  have := congrArg (G.add (G.neg a)) h
  rwa [gneg_add_cancel_left, gneg_add_cancel_left] at this

theorem gneg_neg (a : G.G) : G.neg (G.neg a) = a :=
  gcancel G (a := G.neg a) (by rw [gadd_neg, G.neg_add_cancel])

theorem gneg_zero : G.neg G.zero = G.zero :=
  gcancel G (a := G.zero) (by rw [gadd_neg, gadd_zero])

theorem gneg_add (a b : G.G) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply gcancel G (a := G.add a b)
  rw [gadd_neg, G.add_assoc, G.add_comm (G.neg a), gadd_neg_cancel_left, gadd_neg]

theorem eq_of_neg_add_eq_zero {a b : G.G} (h : G.add (G.neg a) b = G.zero) : a = b := by
  have := congrArg (G.add a) h
  rwa [gadd_neg_cancel_left, gadd_zero, eq_comm] at this

theorem gs_delta (M : StarAlg) (f : G.G -> M.Carrier) (a : G.G)
    (h : ∀ k, k ≠ a -> f k = M.zero) : sumList M (G.elems.map f) = f a :=
  sumList_delta M f a G.elems G.elems_nodup (G.elems_complete a) (fun k _ hk => h k hk)

theorem gs_reindex (M : StarAlg) (φ ψ : G.G -> G.G) (h1 : ∀ x, ψ (φ x) = x)
    (h2 : ∀ x, φ (ψ x) = x) (f : G.G -> M.Carrier) :
    sumList M (G.elems.map fun k => f (φ k)) = sumList M (G.elems.map f) := by
  letI := G.decEq
  have e1 : ∀ k, f (φ k) =
      sumList M (G.elems.map fun j => if j = φ k then f j else M.zero) := by
    intro k
    rw [gs_delta G M _ (φ k) (fun j hj => if_neg hj), if_pos rfl]
  rw [List.map_congr_left (fun k _ => e1 k), sumList_comm]
  apply congrArg
  apply List.map_congr_left
  intro j _
  rw [gs_delta G M _ (ψ j), h2, if_pos rfl]
  intro k hk
  apply if_neg
  intro e
  exact hk (by rw [e, h1])

theorem gs_translate (M : StarAlg) (c : G.G) (f : G.G -> M.Carrier) :
    sumList M (G.elems.map fun k => f (G.add c k)) = sumList M (G.elems.map f) :=
  gs_reindex G M (fun k => G.add c k) (fun k => G.add (G.neg c) k)
    (gneg_add_cancel_left G c) (gadd_neg_cancel_left G c) f

end grp

section corner
variable (M : StarAlg) (C : CartanData M) (p : M.Carrier) (hp : IsProjection M p)

theorem corner_val_sum_map {α : Type} (F : α -> (cornerAlg M p hp).Carrier) : ∀ l : List α,
    (sumList (cornerAlg M p hp) (l.map F)).1 = sumList M (l.map fun x => (F x).1)
  | [] => rfl
  | x :: xs => congrArg (M.add (F x).1) (corner_val_sum_map F xs)

def cornerSub (hpA : C.sub.mem p) : StarSubalg (cornerAlg M p hp) where
  mem x := C.sub.mem x.1
  zero_mem := C.sub.zero_mem
  one_mem := hpA
  add_mem ha hb := C.sub.add_mem ha hb
  neg_mem ha := C.sub.neg_mem ha
  mul_mem ha hb := C.sub.mul_mem ha hb
  star_mem ha := C.sub.star_mem ha

theorem E_p (hpA : C.sub.mem p) : C.exp.fn p = p := by
  have h := C.exp.bimod_left p M.one hpA
  rw [M.mul_one, C.exp.map_one, M.mul_one] at h
  exact h

def cornerExp (hpA : C.sub.mem p) : CondExp (cornerAlg M p hp) (cornerSub M C p hp hpA) where
  fn x := ⟨C.exp.fn x.1,
    by rw [<- C.exp.bimod_left p x.1 hpA, x.2.1],
    by rw [<- C.exp.bimod_right x.1 p hpA, x.2.2]⟩
  mem_range x := C.exp.mem_range x.1
  map_one := Subtype.ext (E_p M C p hpA)
  map_add x y := Subtype.ext (C.exp.map_add x.1 y.1)
  map_star x := Subtype.ext (C.exp.map_star x.1)
  bimod_left a x ha := Subtype.ext (C.exp.bimod_left a.1 x.1 ha)
  bimod_right x b hb := Subtype.ext (C.exp.bimod_right x.1 b.1 hb)
  faithful_sum xs h x hx := by
    have h1 := congrArg Subtype.val h
    have h2 : sumList M ((xs.map Subtype.val).map
        (fun y => C.exp.fn (M.mul (M.star y) y))) = M.zero :=
      (sumList_map_map M _ _ xs).trans ((corner_val_sum_map M p hp _ xs).symm.trans h1)
    exact Subtype.ext (C.exp.faithful_sum _ h2 x.1 (List.mem_map_of_mem hx))

theorem star_pvp (hp' : IsProjection M p) (v : M.Carrier) :
    M.star (M.mul p (M.mul v p)) = M.mul p (M.mul (M.star v) p) := by
  rw [M.star_mul, M.star_mul, hp'.2, M.mul_assoc]

def cut (v : M.Carrier) : (cornerAlg M p hp).Carrier :=
  ⟨M.mul p (M.mul v p), by rw [<- M.mul_assoc, hp.1],
    by rw [M.mul_assoc, M.mul_assoc, hp.1]⟩

theorem cornerCartan (hpA : C.sub.mem p) : HasCartanSubalgebra (cornerAlg M p hp) := by
  have pp : ∀ X, M.mul p (M.mul p X) = M.mul p X := fun X => by rw [<- M.mul_assoc, hp.1]
  refine ⟨⟨cornerSub M C p hp hpA, ⟨fun a b ha hb => Subtype.ext (C.masa.1 _ _ ha hb), ?_⟩,
    cornerExp M C p hp hpA, ?_⟩⟩
  · intro x hx
    show C.sub.mem x.1
    apply C.masa.2 x.1
    intro a ha
    have hcomm : M.mul p a = M.mul a p := C.masa.1 p a hpA ha
    let a' : (cornerAlg M p hp).Carrier := ⟨M.mul p a, by rw [<- M.mul_assoc, hp.1],
      by rw [M.mul_assoc, <- hcomm, <- M.mul_assoc, hp.1]⟩
    have h : M.mul x.1 (M.mul p a) = M.mul (M.mul p a) x.1 :=
      congrArg Subtype.val (hx a' (C.sub.mul_mem hpA ha))
    calc M.mul x.1 a = M.mul (M.mul x.1 p) a := by rw [x.2.2]
      _ = M.mul x.1 (M.mul p a) := M.mul_assoc _ _ _
      _ = M.mul (M.mul p a) x.1 := h
      _ = M.mul (M.mul a p) x.1 := by rw [hcomm]
      _ = M.mul a (M.mul p x.1) := M.mul_assoc _ _ _
      _ = M.mul a x.1 := by rw [x.2.1]
  · intro x
    obtain ⟨vs, hvs, hsum⟩ := C.regular x.1
    refine ⟨vs.map (cut M p hp), ?_, ?_⟩
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hv := hvs v hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · show C.sub.mem (M.mul (M.star (M.mul p (M.mul v p))) (M.mul p (M.mul v p)))
        have := C.sub.mul_mem hpA (C.sub.mul_mem (hv.2.2.2 p hpA) hpA)
        rw [star_pvp M p hp]
        simpa only [M.mul_assoc, pp] using this
      · show C.sub.mem (M.mul (M.mul p (M.mul v p)) (M.star (M.mul p (M.mul v p))))
        have := C.sub.mul_mem hpA (C.sub.mul_mem (hv.2.2.1 p hpA) hpA)
        rw [star_pvp M p hp]
        simpa only [M.mul_assoc, pp] using this
      · intro a ha
        show C.sub.mem (M.mul (M.mul (M.mul p (M.mul v p)) a.1) (M.star (M.mul p (M.mul v p))))
        have := C.sub.mul_mem hpA (C.sub.mul_mem
          (hv.2.2.1 (M.mul p (M.mul a.1 p)) (C.sub.mul_mem hpA (C.sub.mul_mem ha hpA))) hpA)
        rw [star_pvp M p hp]
        simpa only [M.mul_assoc, pp] using this
      · intro a ha
        show C.sub.mem (M.mul (M.mul (M.star (M.mul p (M.mul v p))) a.1) (M.mul p (M.mul v p)))
        have := C.sub.mul_mem hpA (C.sub.mul_mem
          (hv.2.2.2 (M.mul p (M.mul a.1 p)) (C.sub.mul_mem hpA (C.sub.mul_mem ha hpA))) hpA)
        rw [star_pvp M p hp]
        simpa only [M.mul_assoc, pp] using this
    · apply Subtype.ext
      rw [corner_val_sum_map]
      calc sumList M (vs.map fun v => (cut M p hp v).1)
          = sumList M (vs.map fun v => M.mul p (M.mul v p)) := rfl
        _ = M.mul p (sumList M (vs.map fun v => M.mul v p)) := (mul_sumList M p vs _).symm
        _ = M.mul p (M.mul (sumList M (vs.map fun v => v)) p) := by rw [sumList_mul]
        _ = M.mul p (M.mul x.1 p) := by rw [List.map_id', hsum]
        _ = x.1 := by rw [x.2.2, x.2.1]

end corner

section iso
variable {M N : StarAlg} (e : StarIso M N)

theorem inv_add (x y : N.Carrier) :
    e.invFun (N.add x y) = M.add (e.invFun x) (e.invFun y) := by
  calc e.invFun (N.add x y) = e.invFun (N.add (e.toFun (e.invFun x)) (e.toFun (e.invFun y))) := by
        rw [e.right_inv, e.right_inv]
    _ = M.add (e.invFun x) (e.invFun y) := by rw [<- e.map_add, e.left_inv]

theorem inv_mul (x y : N.Carrier) :
    e.invFun (N.mul x y) = M.mul (e.invFun x) (e.invFun y) := by
  calc e.invFun (N.mul x y) = e.invFun (N.mul (e.toFun (e.invFun x)) (e.toFun (e.invFun y))) := by
        rw [e.right_inv, e.right_inv]
    _ = M.mul (e.invFun x) (e.invFun y) := by rw [<- e.map_mul, e.left_inv]

theorem inv_star (x : N.Carrier) : e.invFun (N.star x) = M.star (e.invFun x) := by
  calc e.invFun (N.star x) = e.invFun (N.star (e.toFun (e.invFun x))) := by rw [e.right_inv]
    _ = M.star (e.invFun x) := by rw [<- e.map_star, e.left_inv]

theorem inv_zero : e.invFun N.zero = M.zero := by rw [<- e.map_zero, e.left_inv]

theorem inv_one : e.invFun N.one = M.one := by rw [<- e.map_one, e.left_inv]

def isoSymm : StarIso N M where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_zero := inv_zero e
  map_one := inv_one e
  map_add := inv_add e
  map_mul := inv_mul e
  map_star := inv_star e

def transSub (C : CartanData M) : StarSubalg N where
  mem y := C.sub.mem (e.invFun y)
  zero_mem := by rw [inv_zero]; exact C.sub.zero_mem
  one_mem := by rw [inv_one]; exact C.sub.one_mem
  add_mem ha hb := by rw [inv_add]; exact C.sub.add_mem ha hb
  neg_mem ha := by
    show C.sub.mem (e.invFun (N.neg _))
    rw [map_neg N M e.invFun (inv_add e) (inv_zero e)]; exact C.sub.neg_mem ha
  mul_mem ha hb := by rw [inv_mul]; exact C.sub.mul_mem ha hb
  star_mem ha := by rw [inv_star]; exact C.sub.star_mem ha

def transExp (C : CartanData M) : CondExp N (transSub e C) where
  fn y := e.toFun (C.exp.fn (e.invFun y))
  mem_range y := by
    show C.sub.mem (e.invFun (e.toFun _))
    rw [e.left_inv]; exact C.exp.mem_range _
  map_one := by rw [inv_one, C.exp.map_one, e.map_one]
  map_add x y := by rw [inv_add, C.exp.map_add, e.map_add]
  map_star x := by rw [inv_star, C.exp.map_star, e.map_star]
  bimod_left a y ha := by rw [inv_mul, C.exp.bimod_left _ _ ha, e.map_mul, e.right_inv]
  bimod_right y b hb := by rw [inv_mul, C.exp.bimod_right _ _ hb, e.map_mul, e.right_inv]
  faithful_sum ys h y hy := by
    have h1 := congrArg e.invFun h
    rw [map_sumList N M e.invFun (inv_zero e) (inv_add e), inv_zero, List.map_map] at h1
    have h2 : sumList M ((ys.map e.invFun).map
        (fun x => C.exp.fn (M.mul (M.star x) x))) = M.zero := by
      rw [List.map_map, <- h1]
      congr 1
      apply List.map_congr_left
      intro z _
      show C.exp.fn (M.mul (M.star (e.invFun z)) (e.invFun z)) =
        e.invFun (e.toFun (C.exp.fn (e.invFun (N.mul (N.star z) z))))
      rw [e.left_inv, inv_mul, inv_star]
    have h3 := C.exp.faithful_sum _ h2 (e.invFun y) (List.mem_map_of_mem hy)
    rw [<- e.right_inv y, h3, e.map_zero]

def transCartan (C : CartanData M) : CartanData N where
  sub := transSub e C
  masa := by
    refine ⟨fun a b ha hb => ?_, fun y hy => ?_⟩
    · have h : e.invFun (N.mul a b) = e.invFun (N.mul b a) := by
        rw [inv_mul, inv_mul, C.masa.1 _ _ ha hb]
      have h2 := congrArg e.toFun h
      rwa [e.right_inv, e.right_inv] at h2
    · apply C.masa.2 (e.invFun y)
      intro a ha
      have h := hy (e.toFun a) (by show C.sub.mem (e.invFun (e.toFun a)); rw [e.left_inv]; exact ha)
      have h2 := congrArg e.invFun h
      rwa [inv_mul, inv_mul, e.left_inv] at h2
  exp := transExp e C
  regular := by
    intro y
    obtain ⟨vs, hvs, hs⟩ := C.regular (e.invFun y)
    refine ⟨vs.map e.toFun, ?_, ?_⟩
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hv := hvs v hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · show C.sub.mem (e.invFun (N.mul (N.star (e.toFun v)) (e.toFun v)))
        rw [<- e.map_star, <- e.map_mul, e.left_inv]; exact hv.1
      · show C.sub.mem (e.invFun (N.mul (e.toFun v) (N.star (e.toFun v))))
        rw [<- e.map_star, <- e.map_mul, e.left_inv]; exact hv.2.1
      · intro b hb
        show C.sub.mem (e.invFun (N.mul (N.mul (e.toFun v) b) (N.star (e.toFun v))))
        rw [inv_mul, inv_mul, inv_star, e.left_inv]; exact hv.2.2.1 _ hb
      · intro b hb
        show C.sub.mem (e.invFun (N.mul (N.mul (N.star (e.toFun v)) b) (e.toFun v)))
        rw [inv_mul, inv_mul, inv_star, e.left_inv]; exact hv.2.2.2 _ hb
    · rw [<- map_sumList M N e.toFun e.map_zero e.map_add, hs, e.right_inv]

theorem hasCartan_iff (h : Nonempty (StarIso M N)) :
    HasCartanSubalgebra M ↔ HasCartanSubalgebra N := by
  obtain ⟨e⟩ := h
  exact ⟨fun ⟨C⟩ => ⟨transCartan e C⟩, fun ⟨C⟩ => ⟨transCartan (isoSymm e) C⟩⟩

end iso

def sgl (G : FinAbGrp) (M : StarAlg) (g0 : G.G) (a : M.Carrier) : G.G -> M.Carrier :=
  fun h => @ite _ (h = g0) (G.decEq h g0) a M.zero

section cp
variable {G : FinAbGrp} {M : StarAlg} {C : CartanData M} (s : ModularAction G M C)

theorem act_zero' (g : G.G) : s.act g M.zero = M.zero :=
  eq_zero_of_add_self M (by rw [<- s.act_add_alg, M.zero_add])

theorem act_sumList {α : Type} (g : G.G) (l : List α) (F : α -> M.Carrier) :
    s.act g (sumList M (l.map F)) = sumList M (l.map fun j => s.act g (F j)) :=
  map_sumList_map M M (s.act g) (act_zero' s g) (s.act_add_alg g) l F

theorem act_act_neg (g : G.G) (x : M.Carrier) : s.act g (s.act (G.neg g) x) = x := by
  rw [<- s.act_add, gadd_neg, s.act_zero]

theorem sgl_mul (g0 : G.G) (a : M.Carrier) (x : G.G -> M.Carrier) (g : G.G) :
    cpMul s (sgl G M g0 a) x g = M.mul a (s.act g0 (x (G.add (G.neg g0) g))) := by
  unfold cpMul
  rw [gs_delta G M _ g0]
  · show M.mul (@ite _ (g0 = g0) (G.decEq g0 g0) a M.zero) _ = _
    rw [if_pos rfl]
  · intro k hk
    show M.mul (@ite _ (k = g0) (G.decEq k g0) a M.zero) _ = M.zero
    rw [if_neg hk, zero_mul']

theorem mul_sgl0 (x : G.G -> M.Carrier) (a : M.Carrier) (hfix : ∀ g, s.act g a = a) (g : G.G) :
    cpMul s x (sgl G M G.zero a) g = M.mul (x g) a := by
  unfold cpMul
  rw [gs_delta G M _ g]
  · show M.mul (x g) (s.act g (@ite _ (G.add (G.neg g) g = G.zero)
      (G.decEq (G.add (G.neg g) g) G.zero) a M.zero)) = _
    rw [if_pos (G.neg_add_cancel g), hfix]
  · intro k hk
    have hk' : G.add (G.neg k) g ≠ G.zero := fun e => hk (eq_of_neg_add_eq_zero G e)
    show M.mul (x k) (s.act k (@ite _ (G.add (G.neg k) g = G.zero)
      (G.decEq (G.add (G.neg k) g) G.zero) a M.zero)) = M.zero
    rw [if_neg hk', act_zero', mul_zero']

theorem cp_one_mul (f : G.G -> M.Carrier) : cpMul s (cpOne G M) f = f := by
  funext g
  show cpMul s (sgl G M G.zero M.one) f g = f g
  rw [sgl_mul, M.one_mul, s.act_zero, gneg_zero, G.zero_add]

theorem cp_mul_one (f : G.G -> M.Carrier) : cpMul s f (cpOne G M) = f := by
  funext g
  show cpMul s f (sgl G M G.zero M.one) g = f g
  rw [mul_sgl0 s f M.one s.act_one, M.mul_one]

theorem cp_assoc (f h l : G.G -> M.Carrier) :
    cpMul s (cpMul s f h) l = cpMul s f (cpMul s h l) := by
  funext g
  unfold cpMul
  simp only [sumList_mul, mul_sumList, act_sumList, s.act_mul]
  refine (sumList_comm M _ _ _).trans ?_
  apply congrArg
  apply List.map_congr_left
  intro j _
  refine (gs_translate G M j _).symm.trans ?_
  apply congrArg
  apply List.map_congr_left
  intro m _
  have e : G.add (G.neg (G.add j m)) g = G.add (G.neg m) (G.add (G.neg j) g) := by
    rw [gneg_add, G.add_comm (G.neg j), G.add_assoc]
  rw [gneg_add_cancel_left, s.act_add, e, M.mul_assoc]

theorem cp_left_distrib (f h l : G.G -> M.Carrier) :
    cpMul s f (fun g => M.add (h g) (l g)) = fun g => M.add (cpMul s f h g) (cpMul s f l g) := by
  funext g
  unfold cpMul
  simp only [s.act_add_alg, M.left_distrib]
  exact sumList_map_add M _ _ _

theorem cp_right_distrib (f h l : G.G -> M.Carrier) :
    cpMul s (fun g => M.add (f g) (h g)) l = fun g => M.add (cpMul s f l g) (cpMul s h l g) := by
  funext g
  unfold cpMul
  simp only [M.right_distrib]
  exact sumList_map_add M _ _ _

theorem cp_star_invol (f : G.G -> M.Carrier) : cpStar s (cpStar s f) = f := by
  funext g
  unfold cpStar
  rw [<- s.act_star, M.star_invol, act_act_neg, gneg_neg]

theorem cp_star_add (f h : G.G -> M.Carrier) :
    cpStar s (fun g => M.add (f g) (h g)) = fun g => M.add (cpStar s f g) (cpStar s h g) := by
  funext g
  unfold cpStar
  rw [M.star_add, s.act_add_alg]

theorem cp_star_one : cpStar s (cpOne G M) = cpOne G M := by
  funext g
  unfold cpStar cpOne
  by_cases hg : g = G.zero
  · subst hg
    rw [gneg_zero, if_pos rfl, M.star_one, s.act_one]
  · have hn : G.neg g ≠ G.zero := fun e => hg (by rw [<- gneg_neg G g, e, gneg_zero])
    rw [if_neg hn, if_neg hg, star_zero', act_zero']

theorem cp_star_mul (f h : G.G -> M.Carrier) :
    cpStar s (cpMul s f h) = cpMul s (cpStar s h) (cpStar s f) := by
  funext g
  unfold cpStar cpMul
  simp only [star_sumList, act_sumList, M.star_mul, s.act_mul]
  refine (gs_reindex G M (fun k => G.add (G.neg g) k) (fun k => G.add g k)
    (gadd_neg_cancel_left G g) (gneg_add_cancel_left G g) _).symm.trans ?_
  apply congrArg
  apply List.map_congr_left
  intro k _
  have e1 : G.add (G.neg (G.add (G.neg g) k)) (G.neg g) = G.neg k := by
    rw [gneg_add, gneg_neg, G.add_comm g, G.add_assoc, gadd_neg, gadd_zero]
  have e2 : G.neg (G.add (G.neg k) g) = G.add (G.neg g) k := by
    rw [gneg_add, gneg_neg, G.add_comm]
  rw [e1, e2, <- s.act_star, <- s.act_add, gadd_neg_cancel_left, <- s.act_add, gadd_neg_cancel_left]

abbrev core : StarAlg where
  Carrier := G.G -> M.Carrier
  zero := fun _ => M.zero
  one := cpOne G M
  add f h := fun g => M.add (f g) (h g)
  neg f := fun g => M.neg (f g)
  mul := cpMul s
  star := cpStar s
  add_assoc _ _ _ := funext fun _ => M.add_assoc _ _ _
  add_comm _ _ := funext fun _ => M.add_comm _ _
  zero_add _ := funext fun _ => M.zero_add _
  neg_add_cancel _ := funext fun _ => M.neg_add_cancel _
  mul_assoc := cp_assoc s
  one_mul := cp_one_mul s
  mul_one := cp_mul_one s
  left_distrib := cp_left_distrib s
  right_distrib := cp_right_distrib s
  star_invol := cp_star_invol s
  star_add := cp_star_add s
  star_mul := cp_star_mul s
  star_one := cp_star_one s

theorem core_sum_apply (g : G.G) : ∀ L : List (G.G -> M.Carrier),
    sumList (core s) L g = sumList M (L.map fun x => x g)
  | [] => rfl
  | x :: xs => congrArg (M.add (x g)) (core_sum_apply g xs)

end cp

section cpc
variable {G : FinAbGrp} {M : StarAlg} {C : CartanData M} (s : ModularAction G M C)

theorem sum_mem_of_terms {α : Type} (l : List α) (F : α -> M.Carrier)
    (h : ∀ k, C.sub.mem (F k)) : C.sub.mem (sumList M (l.map F)) :=
  sumList_mem M C.sub _ (fun y hy => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact h k)

theorem E_zero : C.exp.fn M.zero = M.zero :=
  eq_zero_of_add_self M (by rw [<- C.exp.map_add, M.zero_add])

theorem E_sumList {α : Type} (l : List α) (F : α -> M.Carrier) :
    C.exp.fn (sumList M (l.map F)) = sumList M (l.map fun j => C.exp.fn (F j)) :=
  map_sumList_map M M C.exp.fn E_zero C.exp.map_add l F

def coreSub : StarSubalg (core s) where
  mem x := ∀ g, C.sub.mem (x g)
  zero_mem := fun _ => C.sub.zero_mem
  one_mem := fun g => by
    show C.sub.mem (cpOne G M g)
    unfold cpOne
    split
    · exact C.sub.one_mem
    · exact C.sub.zero_mem
  add_mem ha hb := fun g => C.sub.add_mem (ha g) (hb g)
  neg_mem ha := fun g => C.sub.neg_mem (ha g)
  mul_mem := by
    intro a b ha hb g
    apply sum_mem_of_terms
    intro k
    rw [s.act_fix_sub _ _ (hb _)]
    exact C.sub.mul_mem (ha k) (hb _)
  star_mem := by
    intro a ha g
    show C.sub.mem (s.act g (M.star (a (G.neg g))))
    rw [s.act_fix_sub _ _ (C.sub.star_mem (ha _))]
    exact C.sub.star_mem (ha _)

theorem negadd_invol (g x : G.G) : G.add (G.neg (G.add (G.neg x) g)) g = x := by
  rw [gneg_add, gneg_neg, G.add_assoc, G.neg_add_cancel, gadd_zero]

theorem coreMasa : IsMASA (core s) (coreSub s) := by
  refine ⟨fun a b ha hb => ?_, fun x hx => ?_⟩
  · funext g
    show sumList M (G.elems.map _) = sumList M (G.elems.map _)
    refine (gs_reindex G M (fun k => G.add (G.neg k) g) (fun k => G.add (G.neg k) g)
      (negadd_invol g) (negadd_invol g) _).symm.trans ?_
    apply congrArg
    apply List.map_congr_left
    intro k _
    rw [s.act_fix_sub _ _ (hb _), s.act_fix_sub _ _ (ha _), negadd_invol,
      C.masa.1 _ _ (ha _) (hb _)]
  · intro g
    apply C.masa.2
    intro a ha
    have hm : (coreSub s).mem (sgl G M G.zero a) := by
      intro h
      show C.sub.mem (sgl G M G.zero a h)
      unfold sgl
      split
      · exact ha
      · exact C.sub.zero_mem
    have h1 := congrFun (hx _ hm) g
    have h2 : cpMul s x (sgl G M G.zero a) g = cpMul s (sgl G M G.zero a) x g := h1
    rw [mul_sgl0 s x a (fun k => s.act_fix_sub k a ha), sgl_mul, s.act_zero, gneg_zero,
      G.zero_add] at h2
    exact h2

def coreExp : CondExp (core s) (coreSub s) where
  fn x := fun g => C.exp.fn (x g)
  mem_range x := fun g => C.exp.mem_range _
  map_one := by
    funext g
    show C.exp.fn (cpOne G M g) = cpOne G M g
    unfold cpOne
    split
    · exact C.exp.map_one
    · exact E_zero
  map_add x y := funext fun g => C.exp.map_add _ _
  map_star x := by
    funext g
    show C.exp.fn (s.act g (M.star (x (G.neg g)))) = s.act g (M.star (C.exp.fn (x (G.neg g))))
    rw [s.act_comm_exp, C.exp.map_star, s.act_fix_sub _ _ (C.sub.star_mem (C.exp.mem_range _))]
  bimod_left a x ha := by
    funext g
    show C.exp.fn (sumList M (G.elems.map _)) = sumList M (G.elems.map _)
    rw [E_sumList]
    apply congrArg
    apply List.map_congr_left
    intro k _
    rw [C.exp.bimod_left _ _ (ha k), s.act_comm_exp, s.act_fix_sub _ _ (C.exp.mem_range _)]
  bimod_right x b hb := by
    funext g
    show C.exp.fn (sumList M (G.elems.map _)) = sumList M (G.elems.map _)
    rw [E_sumList]
    apply congrArg
    apply List.map_congr_left
    intro k _
    rw [s.act_fix_sub _ _ (hb _), C.exp.bimod_right _ _ (hb _)]
  faithful_sum xs h x hx := by
    have h0 := congrFun h G.zero
    rw [core_sum_apply] at h0
    have key : ∀ y : G.G -> M.Carrier,
        C.exp.fn (cpMul s (cpStar s y) y G.zero) =
          sumList M ((G.elems.map fun k => y (G.neg k)).map
            (fun z => C.exp.fn (M.mul (M.star z) z))) := by
      intro y
      unfold cpMul cpStar
      rw [E_sumList, sumList_map_map]
      apply congrArg
      apply List.map_congr_left
      intro k _
      rw [gadd_zero, <- s.act_mul, s.act_comm_exp]
    let L := xs.flatMap (fun y => G.elems.map fun k => y (G.neg k))
    have hL : sumList M (L.map (fun z => C.exp.fn (M.mul (M.star z) z))) = M.zero := by
      refine Eq.trans ?_ h0
      show sumList M ((xs.flatMap _).map _) = _
      rw [sumList_map_flatMap, sumList_map_map]
      apply congrArg
      apply List.map_congr_left
      intro y _
      exact (key y).symm
    funext g
    have hm : x g ∈ L := List.mem_flatMap.mpr ⟨x, hx, by
      rw [<- gneg_neg G g]
      exact List.mem_map_of_mem (f := fun k => x (G.neg k)) (G.elems_complete (G.neg g))⟩
    exact C.exp.faithful_sum L hL (x g) hm

theorem act_star_cov (v : M.Carrier)
    (hc : ∀ g, ∃ w, C.sub.mem w ∧ s.act g v = M.mul v w) (h : G.G) :
    ∃ w, C.sub.mem w ∧ s.act h (M.star v) = M.mul (M.star w) (M.star v) := by
  obtain ⟨w, hw, e⟩ := hc h
  exact ⟨w, hw, by rw [s.act_star, e, M.star_mul]⟩

theorem sgl_normalizer (g0 : G.G) (v : M.Carrier) (hv : IsGroupoidNormalizer M C.sub v)
    (hc : ∀ g, ∃ w, C.sub.mem w ∧ s.act g v = M.mul v w) :
    IsGroupoidNormalizer (core s) (coreSub s) (sgl G M g0 v) := by
  have su : ∀ j, sgl G M g0 v j = M.zero ∨ (j = g0 ∧ sgl G M g0 v j = v) := by
    intro j
    show @ite _ (j = g0) (G.decEq j g0) v M.zero = M.zero ∨
      (j = g0 ∧ @ite _ (j = g0) (G.decEq j g0) v M.zero = v)
    by_cases hj : j = g0
    · exact Or.inr ⟨hj, if_pos hj⟩
    · exact Or.inl (if_neg hj)
  have sst : ∀ j, (core s).star (sgl G M g0 v) j = M.zero ∨
      (core s).star (sgl G M g0 v) j = s.act j (M.star v) := by
    intro j
    show cpStar s _ j = _ ∨ cpStar s _ j = _
    unfold cpStar
    rcases su (G.neg j) with h | ⟨_, h⟩
    · left; rw [h, star_zero', act_zero']
    · right; rw [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply sum_mem_of_terms
    intro k
    rcases sst k with h1 | h1
    · rw [h1, zero_mul']; exact C.sub.zero_mem
    · rcases su (G.add (G.neg k) h) with h2 | ⟨_, h2⟩
      · rw [h2, act_zero', mul_zero']; exact C.sub.zero_mem
      · rw [h1, h2, <- s.act_mul, s.act_fix_sub _ _ hv.1]; exact hv.1
  · intro h
    apply sum_mem_of_terms
    intro k
    rcases su k with h1 | ⟨_, h1⟩
    · rw [h1, zero_mul']; exact C.sub.zero_mem
    · rcases sst (G.add (G.neg k) h) with h2 | h2
      · rw [h2, act_zero', mul_zero']; exact C.sub.zero_mem
      · obtain ⟨w, hw, e⟩ := act_star_cov s v hc h
        rw [h1, h2, <- s.act_add, gadd_neg_cancel_left, e, <- M.mul_assoc]
        exact hv.2.2.1 _ (C.sub.star_mem hw)
  · intro a ha h
    apply sum_mem_of_terms
    intro k
    show C.sub.mem (M.mul (sumList M (G.elems.map _)) _)
    rw [sumList_mul]
    apply sum_mem_of_terms
    intro j
    rcases su j with h1 | ⟨_, h1⟩
    · rw [h1, zero_mul', zero_mul']; exact C.sub.zero_mem
    · rcases sst (G.add (G.neg k) h) with h2 | h2
      · rw [h2, act_zero', mul_zero']; exact C.sub.zero_mem
      · obtain ⟨w, hw, e⟩ := act_star_cov s v hc h
        rw [h1, h2, <- s.act_add, gadd_neg_cancel_left, e, s.act_fix_sub _ _ (ha _),
          <- M.mul_assoc, M.mul_assoc v]
        exact hv.2.2.1 _ (C.sub.mul_mem (ha _) (C.sub.star_mem hw))
  · intro a ha h
    apply sum_mem_of_terms
    intro k
    show C.sub.mem (M.mul (sumList M (G.elems.map _)) _)
    rw [sumList_mul]
    apply sum_mem_of_terms
    intro j
    rcases sst j with h1 | h1
    · rw [h1, zero_mul', zero_mul']; exact C.sub.zero_mem
    · rcases su (G.add (G.neg k) h) with h2 | ⟨_, h2⟩
      · rw [h2, act_zero', mul_zero']; exact C.sub.zero_mem
      · obtain ⟨w, hw, e⟩ := hc (G.add (G.neg j) k)
        have e2 : s.act k v = s.act j (s.act (G.add (G.neg j) k) v) := by
          rw [<- s.act_add, gadd_neg_cancel_left]
        have hmem : C.sub.mem (M.mul (M.mul (M.star v) (a (G.add (G.neg j) k))) (M.mul v w)) := by
          rw [<- M.mul_assoc]
          exact C.sub.mul_mem (hv.2.2.2 _ (ha _)) hw
        rw [h1, h2, e2, e, <- s.act_mul, <- s.act_mul, s.act_fix_sub _ _ hmem]
        exact hmem

def coreCartan : CartanData (core s) where
  sub := coreSub s
  masa := coreMasa s
  exp := coreExp s
  regular := by
    intro x
    have hc := fun g => s.cov_regular (x g)
    let vs : G.G -> List M.Carrier := fun g => Classical.choose (hc g)
    have hvs : ∀ g, (∀ v, v ∈ vs g -> IsGroupoidNormalizer M C.sub v ∧
        ∀ h, ∃ w, C.sub.mem w ∧ s.act h v = M.mul v w) ∧ sumList M (vs g) = x g :=
      fun g => Classical.choose_spec (hc g)
    refine ⟨G.elems.flatMap (fun g => (vs g).map (sgl G M g)), ?_, ?_⟩
    · intro u hu
      obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
      exact sgl_normalizer s g v ((hvs g).1 v hv).1 ((hvs g).1 v hv).2
    · funext h
      rw [core_sum_apply, sumList_map_flatMap]
      rw [gs_delta G M _ h]
      · rw [sumList_map_map]
        show sumList M ((vs h).map fun v => @ite _ (h = h) (G.decEq h h) v M.zero) = x h
        rw [List.map_congr_left (fun v _ => if_pos rfl), List.map_id', (hvs h).2]
      · intro g hg
        rw [sumList_map_map]
        apply sumList_eq_zero
        intro v _
        show @ite _ (h = g) (G.decEq h g) v M.zero = M.zero
        exact if_neg (fun e => hg e.symm)

theorem isCore : IsCrossedProductCore s (core s) :=
  ⟨rfl, ⟨⟨id, id, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl⟩, rfl⟩, fun _ => ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩⟩

end cpc

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

theorem Mat2.ext' {x y : Mat2} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c)
    (h4 : x.d = y.d) : x = y := by
  cases x
  cases y
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

def m2mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

theorem sq_nn (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have h2 : 0 ≤ (-z) * (-z) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.neg_mul_neg] at h2
    exact h2

abbrev mat2 : StarAlg where
  Carrier := Mat2
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 1⟩
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
  neg x := ⟨-x.a, -x.b, -x.c, -x.d⟩
  mul := m2mul
  star x := ⟨x.a, x.c, x.b, x.d⟩
  add_assoc x y z := Mat2.ext' (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
    (Int.add_assoc _ _ _)
  add_comm x y := Mat2.ext' (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _)
    (Int.add_comm _ _)
  zero_add x := Mat2.ext' (Int.zero_add _) (Int.zero_add _) (Int.zero_add _) (Int.zero_add _)
  neg_add_cancel x := Mat2.ext' (by simp only; omega) (by simp only; omega) (by simp only; omega)
    (by simp only; omega)
  mul_assoc x y z := by
    apply Mat2.ext' <;> simp only [m2mul, Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega
  one_mul x := by apply Mat2.ext' <;> simp [m2mul]
  mul_one x := by apply Mat2.ext' <;> simp [m2mul]
  left_distrib x y z := by
    apply Mat2.ext' <;> simp only [m2mul, Int.mul_add] <;> omega
  right_distrib x y z := by
    apply Mat2.ext' <;> simp only [m2mul, Int.add_mul] <;> omega
  star_invol x := rfl
  star_add x y := rfl
  star_mul x y := by
    apply Mat2.ext' <;> simp only [m2mul, Int.mul_comm] <;> omega
  star_one := rfl

def C2sub : StarSubalg mat2 where
  mem x := x.b = 0 ∧ x.c = 0
  zero_mem := ⟨rfl, rfl⟩
  one_mem := ⟨rfl, rfl⟩
  add_mem ha hb := by
    refine ⟨?_, ?_⟩ <;> simp only <;> omega
  neg_mem ha := by
    refine ⟨?_, ?_⟩ <;> simp only <;> omega
  mul_mem ha hb := by
    refine ⟨?_, ?_⟩ <;> simp only [m2mul] <;>
      simp [ha.1, ha.2, hb.1, hb.2]
  star_mem ha := ⟨ha.2, ha.1⟩

def E2 : CondExp mat2 C2sub where
  fn x := ⟨x.a, 0, 0, x.d⟩
  mem_range _ := ⟨rfl, rfl⟩
  map_one := rfl
  map_add x y := by apply Mat2.ext' <;> simp
  map_star x := rfl
  bimod_left a x ha := by
    obtain ⟨aa, ab, ac, ad⟩ := a
    obtain ⟨h1, h2⟩ := ha
    simp only at h1 h2
    subst h1 h2
    apply Mat2.ext' <;> simp [m2mul]
  bimod_right x b hb := by
    obtain ⟨ba, bb, bc, bd⟩ := b
    obtain ⟨h1, h2⟩ := hb
    simp only at h1 h2
    subst h1 h2
    apply Mat2.ext' <;> simp [m2mul]
  faithful_sum := by
    let T : Mat2 -> Mat2 := fun x => ⟨x.a * x.a + x.c * x.c, 0, 0, x.b * x.b + x.d * x.d⟩
    have key : ∀ ys : List Mat2, 0 ≤ (sumList mat2 (ys.map T)).a + (sumList mat2 (ys.map T)).d ∧
        ((sumList mat2 (ys.map T)).a + (sumList mat2 (ys.map T)).d = 0 ->
          ∀ x, x ∈ ys -> x = mat2.zero) := by
      intro ys
      induction ys with
      | nil => exact ⟨Int.le_refl 0, fun _ x hx => absurd hx List.not_mem_nil⟩
      | cons y ys ih =>
        have e1 : (sumList mat2 ((y :: ys).map T)).a =
          y.a * y.a + y.c * y.c + (sumList mat2 (ys.map T)).a := rfl
        have e2 : (sumList mat2 ((y :: ys).map T)).d =
          y.b * y.b + y.d * y.d + (sumList mat2 (ys.map T)).d := rfl
        have q := fun (z : Int) (hz : z * z = 0) => (Int.mul_eq_zero.mp hz).elim id id
        have := sq_nn y.a; have := sq_nn y.b; have := sq_nn y.c; have := sq_nn y.d
        refine ⟨by omega, fun h x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Mat2.ext' (q x.a (by omega)) (q x.b (by omega)) (q x.c (by omega)) (q x.d (by omega))
        · exact ih.2 (by omega) x hx'
    intro xs h
    exact (key xs).2 (by rw [show sumList mat2 (xs.map T) = mat2.zero from h]; rfl)

def diagPart (x : Mat2) : List Mat2 := [⟨x.a, 0, 0, x.d⟩, ⟨0, x.b, 0, 0⟩, ⟨0, 0, x.c, 0⟩]

def act2 (g : Bool) (x : Mat2) : Mat2 := cond g ⟨x.a, -x.b, -x.c, x.d⟩ x

theorem diagPart_sum (x : Mat2) : sumList mat2 (diagPart x) = x := by
  apply Mat2.ext' <;> simp [diagPart, sumList]

theorem diagPart_good (x : Mat2) : ∀ v, v ∈ diagPart x ->
    IsGroupoidNormalizer mat2 C2sub v ∧ ∀ g, ∃ w, C2sub.mem w ∧ act2 g v = mat2.mul v w := by
  intro v hv
  simp only [diagPart, List.mem_cons, List.not_mem_nil, or_false] at hv
  have nz : ∀ (P : Mat2 -> Prop), (∀ p q : Int, P ⟨p, 0, 0, q⟩) -> ∀ a, C2sub.mem a -> P a := by
    intro P hP a ha
    obtain ⟨aa, ab, ac, ad⟩ := a
    obtain ⟨h1, h2⟩ := ha
    simp only at h1 h2
    subst h1 h2
    exact hP aa ad
  refine ⟨?_, ?_⟩
  · rcases hv with rfl | rfl | rfl <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, nz _ (fun p q => ⟨?_, ?_⟩), nz _ (fun p q => ⟨?_, ?_⟩)⟩ <;>
      simp [m2mul]
  · rcases hv with rfl | rfl | rfl <;> intro g <;> cases g <;>
      first
      | (refine ⟨⟨1, 0, 0, 1⟩, ⟨rfl, rfl⟩, ?_⟩; apply Mat2.ext' <;> simp [act2, m2mul]; done)
      | (refine ⟨⟨-1, 0, 0, -1⟩, ⟨rfl, rfl⟩, ?_⟩; apply Mat2.ext' <;> simp [act2, m2mul])

def C2 : CartanData mat2 where
  sub := C2sub
  masa := by
    refine ⟨fun a b ha hb => ?_, fun x hx => ?_⟩
    · obtain ⟨aa, ab, ac, ad⟩ := a
      obtain ⟨ba, bb, bc, bd⟩ := b
      obtain ⟨h1, h2⟩ := ha
      obtain ⟨h3, h4⟩ := hb
      simp only at h1 h2 h3 h4
      subst h1 h2 h3 h4
      apply Mat2.ext' <;> simp [m2mul, Int.mul_comm]
    · have h := hx ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
      have hb := congrArg Mat2.b h
      have hc := congrArg Mat2.c h
      simp [m2mul] at hb hc
      exact ⟨hb.symm, hc⟩
  exp := E2
  regular x := ⟨diagPart x, fun v hv => (diagPart_good x v hv).1, diagPart_sum x⟩

def G2 : FinAbGrp where
  G := Bool
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  decEq := fun a b => instDecidableEqBool a b
  elems := [false, true]
  elems_nodup := by decide
  elems_complete := by decide

def s2 : ModularAction G2 mat2 C2 where
  act := act2
  act_zero _ := rfl
  act_add g h x := by
    cases g <;> cases h <;> apply Mat2.ext' <;> simp [act2, G2]
  act_one g := by cases g <;> rfl
  act_add_alg g x y := by
    cases g <;> apply Mat2.ext' <;> simp [act2] <;> omega
  act_mul g x y := by
    cases g <;> apply Mat2.ext' <;> simp [act2, m2mul, Int.mul_neg, Int.neg_mul] <;> omega
  act_star g x := by cases g <;> rfl
  act_fix_sub g a ha := by
    obtain ⟨aa, ab, ac, ad⟩ := a
    obtain ⟨h1, h2⟩ := ha
    simp only at h1 h2
    subst h1 h2
    cases g <;> apply Mat2.ext' <;> simp [act2]
  act_comm_exp g x := by cases g <;> rfl
  cov_regular x := ⟨diagPart x, fun v hv => diagPart_good x v hv, diagPart_sum x⟩

def P2 : (core s2).Carrier := fun g => cond g ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩

theorem P2_proj : IsProjection (core s2) P2 := by
  refine ⟨funext fun g => ?_, funext fun g => ?_⟩ <;> cases g <;> decide

abbrev boolAlg : StarAlg where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := fun a b => a && b
  star := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  star_invol := by decide
  star_add := by decide
  star_mul := by decide
  star_one := rfl

theorem boolAlg_noCartan : ¬ HasCartanSubalgebra boolAlg := by
  rintro ⟨C⟩
  have h1 : C.exp.fn true = true := C.exp.map_one
  have hs : sumList boolAlg ([true, true].map fun x => C.exp.fn (boolAlg.mul (boolAlg.star x) x)) =
      boolAlg.zero := by
    show Bool.xor (C.exp.fn true) (Bool.xor (C.exp.fn true) false) = false
    rw [h1]
    rfl
  exact absurd (C.exp.faithful_sum _ hs true List.mem_cons_self) (by decide)

end OMA.S_mo_239671.D176Q

open OMA.S_mo_239671 OMA.S_mo_239671.D176Q in
theorem OMA.solution : type_of% @OMA.S_mo_239671.main := by
  refine ⟨fun M C p hp hpA => cornerCartan M C p hp hpA,
    fun G M C s => ⟨core s, coreCartan s, isCore s, fun _ _ => Iff.rfl⟩,
    ⟨fun M N h => hasCartan_iff h, fun G M C s => ⟨core s, coreCartan s, isCore s,
      fun p hp hpA N hN hiso => hN ((hasCartan_iff hiso).mp (cornerCartan _ _ p hp hpA))⟩⟩,
    ?_, ⟨boolAlg, by decide, boolAlg_noCartan⟩⟩
  have hP : (coreCartan s2).sub.mem P2 := by
    intro g
    cases g <;> exact ⟨rfl, rfl⟩
  exact ⟨G2, mat2, C2, s2, core s2, coreCartan s2, P2, P2_proj,
    ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, by decide⟩, ⟨true, ⟨0, 1, 0, 0⟩, by decide⟩, isCore s2, hP,
    fun h => absurd (congrFun h false) (by decide), fun h => absurd (congrFun h false) (by decide),
    cornerCartan _ _ P2 P2_proj hP⟩
