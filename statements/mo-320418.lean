import Mathlib.Tactic.Ring

namespace OMA.S_mo_320418

/-!
# Map from Coproduct of Products to Product of Coproducts (MO 320418)

For any k, l : Nat and any group variety d : Option Nat (where none denotes the
variety of all groups and some n denotes the variety of nilpotent groups of class
at most n), consider the canonical epimorphism from the verbal free product of
l copies of Z^k to the direct product of k copies of the relatively free group
F_d(l) on l generators:

  p : Z^k * ... (l times) ... * Z^k  --->  F_d(l)^k

with generators indexed by a k x l grid (i, j) : Fin k x Fin l.
We formalize both groups as genuine presented groups (quotients of free words),
the canonical epimorphism p, its kernel ker(p), its H-coinvariant abelianization
ker(p) / [G, ker(p)], and the row/column addition and deletion morphisms.
-/

/-! ## 1. Presented Groups -/

abbrev Signed (α : Type) := α × Bool

def invWord {α : Type} : List (Signed α) → List (Signed α)
  | [] => []
  | (a, b) :: t => invWord t ++ [(a, !b)]

def commWord {α : Type} (u v : List (Signed α)) : List (Signed α) :=
  u ++ v ++ invWord u ++ invWord v

def nilpCommWord {α : Type} : ∀ m : Nat, (Fin (m + 1) → List (Signed α)) → List (Signed α)
  | 0, f => f 0
  | m + 1, f => commWord (nilpCommWord m (fun i => f i.castSucc)) (f (Fin.last (m + 1)))

inductive GroupRel {α : Type} (R : List (Signed α) → List (Signed α) → Prop) :
    List (Signed α) → List (Signed α) → Prop where
  | of_rel {u v : List (Signed α)} : R u v → GroupRel R u v
  | cancel_right (a : α) (b : Bool) : GroupRel R [(a, b), (a, !b)] []
  | refl (u : List (Signed α)) : GroupRel R u u
  | symm {u v : List (Signed α)} : GroupRel R u v → GroupRel R v u
  | trans {u v w : List (Signed α)} : GroupRel R u v → GroupRel R v w → GroupRel R u w
  | mul_left (w : List (Signed α)) {u v : List (Signed α)} :
      GroupRel R u v → GroupRel R (w ++ u) (w ++ v)
  | mul_right (w : List (Signed α)) {u v : List (Signed α)} :
      GroupRel R u v → GroupRel R (u ++ w) (v ++ w)

def PresentGroup (α : Type) (R : List (Signed α) → List (Signed α) → Prop) : Type :=
  Quot (GroupRel R)

def pmk {α : Type} {R : List (Signed α) → List (Signed α) → Prop}
    (w : List (Signed α)) : PresentGroup α R :=
  Quot.mk (GroupRel R) w

def pgen {α : Type} {R : List (Signed α) → List (Signed α) → Prop}
    (a : α) : PresentGroup α R :=
  pmk [(a, true)]

def pmul {α : Type} {R : List (Signed α) → List (Signed α) → Prop} :
    PresentGroup α R → PresentGroup α R → PresentGroup α R :=
  Quot.lift₂ (fun u v => pmk (u ++ v))
    (fun u _ _ h => Quot.sound (GroupRel.mul_left u h))
    (fun _ _ v h => Quot.sound (GroupRel.mul_right v h))

def pinv {α : Type} {R : List (Signed α) → List (Signed α) → Prop} :
    PresentGroup α R → PresentGroup α R :=
  Quot.lift (fun u => pmk (invWord u)) (by
    intro u v h
    apply Quot.sound
    have hinv_r : ∀ w : List (Signed α), GroupRel R (w ++ invWord w) [] := by
      intro w
      induction w with
      | nil => exact GroupRel.refl []
      | cons x t ih =>
        rcases x with ⟨a, b⟩
        have h1 : (a, b) :: t ++ invWord ((a, b) :: t) = [(a, b)] ++ (t ++ invWord t) ++ [(a, !b)] := by
          simp [invWord, List.append_assoc]
        rw [h1]
        have h2 : GroupRel R ([(a, b)] ++ (t ++ invWord t) ++ [(a, !b)]) ([(a, b)] ++ [] ++ [(a, !b)]) :=
          GroupRel.mul_right [(a, !b)] (GroupRel.mul_left [(a, b)] ih)
        have h3 : [(a, b)] ++ [] ++ [(a, !b)] = [(a, b), (a, !b)] := rfl
        rw [h3] at h2
        exact GroupRel.trans h2 (GroupRel.cancel_right a b)
    have hinv_l : ∀ w : List (Signed α), GroupRel R (invWord w ++ w) [] := by
      intro w
      induction w with
      | nil => exact GroupRel.refl []
      | cons x t ih =>
        rcases x with ⟨a, b⟩
        have h1 : invWord ((a, b) :: t) ++ (a, b) :: t = invWord t ++ ([(a, !b), (a, b)] ++ t) := by
          simp [invWord, List.append_assoc]
        rw [h1]
        have hc : GroupRel R [(a, !b), (a, b)] [] := by
          have hc0 := GroupRel.cancel_right (R := R) a (!b)
          simpa [Bool.not_not] using hc0
        have h2 : GroupRel R (invWord t ++ ([(a, !b), (a, b)] ++ t)) (invWord t ++ ([] ++ t)) :=
          GroupRel.mul_left (invWord t) (GroupRel.mul_right t hc)
        exact GroupRel.trans h2 ih
    have s1 : GroupRel R (invWord u) (invWord u ++ (v ++ invWord v)) := by
      have := GroupRel.mul_left (invWord u) (GroupRel.symm (hinv_r v))
      simpa using this
    have s2 : GroupRel R (invWord u ++ (v ++ invWord v)) (invWord u ++ (u ++ invWord v)) :=
      GroupRel.mul_left (invWord u) (GroupRel.mul_right (invWord v) (GroupRel.symm h))
    have s3 : GroupRel R (invWord u ++ (u ++ invWord v)) ((invWord u ++ u) ++ invWord v) := by
      rw [List.append_assoc]; exact GroupRel.refl _
    have s4 : GroupRel R ((invWord u ++ u) ++ invWord v) ([] ++ invWord v) :=
      GroupRel.mul_right (invWord v) (hinv_l u)
    exact GroupRel.trans s1 (GroupRel.trans s2 (GroupRel.trans s3 s4)))

instance instGroupPresentGroup {α : Type} {R : List (Signed α) → List (Signed α) → Prop} :
    Group (PresentGroup α R) where
  mul := pmul
  one := pmk []
  inv := pinv
  mul_assoc := by
    intro a b c
    refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => Quot.inductionOn c (fun w => ?_)))
    change pmk ((u ++ v) ++ w) = pmk (u ++ (v ++ w))
    rw [List.append_assoc]
  one_mul := by
    intro a
    refine Quot.inductionOn a (fun u => ?_)
    change pmk ([] ++ u) = pmk u
    rfl
  mul_one := by
    intro a
    refine Quot.inductionOn a (fun u => ?_)
    change pmk (u ++ []) = pmk u
    simp
  inv_mul_cancel := by
    intro a
    refine Quot.inductionOn a (fun u => ?_)
    change pmk (invWord u ++ u) = pmk []
    apply Quot.sound
    induction u with
    | nil => exact GroupRel.refl []
    | cons x t ih =>
      rcases x with ⟨a, b⟩
      have h1 : invWord ((a, b) :: t) ++ (a, b) :: t = invWord t ++ ([(a, !b), (a, b)] ++ t) := by
        simp [invWord, List.append_assoc]
      rw [h1]
      have hc : GroupRel R [(a, !b), (a, b)] [] := by
        have hc0 := GroupRel.cancel_right (R := R) a (!b)
        simpa [Bool.not_not] using hc0
      exact GroupRel.trans (GroupRel.mul_left (invWord t) (GroupRel.mul_right t hc)) ih

def evalWord {α : Type} {G : Type*} [Group G] (f : α → G) : List (Signed α) → G
  | [] => 1
  | (a, true) :: t => f a * evalWord f t
  | (a, false) :: t => (f a)⁻¹ * evalWord f t

def presentLift {α : Type} {R : List (Signed α) → List (Signed α) → Prop}
    {G : Type*} [Group G] (f : α → G)
    (hR : ∀ u v, R u v → evalWord f u = evalWord f v) :
    PresentGroup α R →* G where
  toFun := Quot.lift (evalWord f) (by
    have hmul : ∀ u v : List (Signed α), evalWord f (u ++ v) = evalWord f u * evalWord f v := by
      intro u v
      induction u with
      | nil => simp [evalWord]
      | cons x t ih =>
        rcases x with ⟨a, b⟩
        cases b <;> simp [evalWord, ih, mul_assoc]
    intro u v h
    induction h with
    | of_rel hr => exact hR _ _ hr
    | cancel_right a b =>
      cases b <;> simp [evalWord]
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | mul_left w _ ih => rw [hmul, hmul, ih]
    | mul_right w _ ih => rw [hmul, hmul, ih])
  map_one' := rfl
  map_mul' := by
    have hmul : ∀ u v : List (Signed α), evalWord f (u ++ v) = evalWord f u * evalWord f v := by
      intro u v
      induction u with
      | nil => simp [evalWord]
      | cons x t ih =>
        rcases x with ⟨a, b⟩
        cases b <;> simp [evalWord, ih, mul_assoc]
    intro a b
    refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => ?_))
    exact hmul u v

def mapWordOpt {α β : Type} (f : α → Option β) : List (Signed α) → List (Signed β) :=
  List.flatMap (fun x => match f x.1 with | some b => [(b, x.2)] | none => [])

def presentMapOpt {α β : Type}
    {R₁ : List (Signed α) → List (Signed α) → Prop}
    {R₂ : List (Signed β) → List (Signed β) → Prop}
    (f : α → Option β)
    (hR : ∀ u v, R₁ u v → GroupRel R₂ (mapWordOpt f u) (mapWordOpt f v)) :
    PresentGroup α R₁ →* PresentGroup β R₂ :=
  presentLift (fun a => match f a with | some b => pgen b | none => 1) (by
    have heval : ∀ w : List (Signed α),
        evalWord (fun a => match f a with | some b => pgen (R := R₂) b | none => 1) w =
        pmk (R := R₂) (mapWordOpt f w) := by
      intro w
      induction w with
      | nil => rfl
      | cons x t ih =>
        rcases x with ⟨a, b⟩
        cases hfa : f a with
        | none =>
          cases b
          · simp only [evalWord, hfa, inv_one, one_mul, mapWordOpt, List.flatMap_cons, List.nil_append]
            exact ih
          · simp only [evalWord, hfa, one_mul, mapWordOpt, List.flatMap_cons, List.nil_append]
            exact ih
        | some y =>
          cases b
          · simp only [evalWord, hfa, mapWordOpt, List.flatMap_cons, List.cons_append, List.nil_append]
            rw [ih]
            rfl
          · simp only [evalWord, hfa, mapWordOpt, List.flatMap_cons, List.cons_append, List.nil_append]
            rw [ih]
            rfl
    intro u v h
    rw [heval u, heval v]
    exact Quot.sound (hR u v h))

/-! ## 2. The Coproduct of Products and Product of Coproducts -/

abbrev Grid (k l : Nat) := Fin k × Fin l

def NilpRel {α : Type} (d : Option Nat) (u v : List (Signed α)) : Prop :=
  match d with
  | none => False
  | some n => ∃ f : Fin (n + 1) → List (Signed α), u = nilpCommWord n f ∧ v = []

def SrcRel (d : Option Nat) (k l : Nat) (u v : List (Signed (Grid k l))) : Prop :=
  (∃ (i₁ i₂ : Fin k) (j : Fin l),
    u = commWord [((i₁, j), true)] [((i₂, j), true)] ∧ v = []) ∨
  NilpRel d u v

def TgtRel (d : Option Nat) (k l : Nat) (u v : List (Signed (Grid k l))) : Prop :=
  (∃ (i₁ i₂ : Fin k) (j₁ j₂ : Fin l), i₁ ≠ i₂ ∧
    u = commWord [((i₁, j₁), true)] [((i₂, j₂), true)] ∧ v = []) ∨
  NilpRel d u v

abbrev SrcGroup (d : Option Nat) (k l : Nat) := PresentGroup (Grid k l) (SrcRel d k l)
abbrev TgtGroup (d : Option Nat) (k l : Nat) := PresentGroup (Grid k l) (TgtRel d k l)

def srcGen (d : Option Nat) (k l : Nat) (i : Fin k) (j : Fin l) : SrcGroup d k l :=
  pgen (i, j)

def gcomm {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

def canonMap (d : Option Nat) (k l : Nat) : SrcGroup d k l →* TgtGroup d k l :=
  presentMapOpt (fun p => some p) (by
    have hmap : ∀ w : List (Signed (Grid k l)), mapWordOpt some w = w := by
      intro w; induction w with
      | nil => rfl
      | cons x t _ => simp [mapWordOpt]
    intro u v h
    rw [hmap u, hmap v]
    rcases h with ⟨i₁, i₂, j, rfl, rfl⟩ | hnilp
    · by_cases hi : i₁ = i₂
      · subst hi
        have h1 : commWord [((i₁, j), true)] [((i₁, j), true)] =
            [((i₁, j), true)] ++ ([((i₁, j), true), ((i₁, j), false)] ++ [((i₁, j), false)]) := rfl
        rw [h1]
        have h2 : GroupRel (TgtRel d k l)
            ([((i₁, j), true)] ++ ([((i₁, j), true), ((i₁, j), false)] ++ [((i₁, j), false)]))
            ([((i₁, j), true)] ++ ([] ++ [((i₁, j), false)])) :=
          GroupRel.mul_left [((i₁, j), true)]
            (GroupRel.mul_right [((i₁, j), false)] (GroupRel.cancel_right (i₁, j) true))
        exact GroupRel.trans h2 (GroupRel.cancel_right (i₁, j) true)
      · exact GroupRel.of_rel (Or.inl ⟨i₁, i₂, j, j, hi, rfl, rfl⟩)
    · exact GroupRel.of_rel (Or.inr hnilp))

/-! ## 3. Kernel, Normal Generation, Coinvariant Abelianization, and Free Lattice -/

abbrev KerCanon (d : Option Nat) (k l : Nat) :=
  { g : SrcGroup d k l // canonMap d k l g = 1 }

inductive InOffDiagNormGen (d : Option Nat) (k l : Nat) : SrcGroup d k l → Prop where
  | one : InOffDiagNormGen d k l 1
  | gen_conj (g : SrcGroup d k l) (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l) (hj : j₁.val < j₂.val) :
      InOffDiagNormGen d k l (g * gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂) * g⁻¹)
  | mul {a b : SrcGroup d k l} :
      InOffDiagNormGen d k l a → InOffDiagNormGen d k l b → InOffDiagNormGen d k l (a * b)
  | inv {a : SrcGroup d k l} :
      InOffDiagNormGen d k l a → InOffDiagNormGen d k l a⁻¹

inductive InCommGN (d : Option Nat) (k l : Nat) : SrcGroup d k l → Prop where
  | one : InCommGN d k l 1
  | comm (g : SrcGroup d k l) (z : KerCanon d k l) :
      InCommGN d k l (gcomm g z.val)
  | mul {a b : SrcGroup d k l} :
      InCommGN d k l a → InCommGN d k l b → InCommGN d k l (a * b)
  | inv {a : SrcGroup d k l} :
      InCommGN d k l a → InCommGN d k l a⁻¹

def KerCoinvRel (d : Option Nat) (k l : Nat) (u v : KerCanon d k l) : Prop :=
  InCommGN d k l (u.val * v.val⁻¹)

def KerCoinv (d : Option Nat) (k l : Nat) : Type :=
  Quot (KerCoinvRel d k l)

def kerToCoinv (d : Option Nat) (k l : Nat) (z : KerCanon d k l) : KerCoinv d k l :=
  Quot.mk (KerCoinvRel d k l) z

def offDiagCommKer (d : Option Nat) (k l : Nat)
    (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l) : KerCanon d k l :=
  ⟨gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂), by
    have hcm : ∀ a b : Grid k l,
        canonMap d k l (gcomm (pgen a) (pgen b)) =
        pmk (R := TgtRel d k l) (commWord [(a, true)] [(b, true)]) := by
      intro a b
      simp only [gcomm, map_mul, map_inv, canonMap, presentMapOpt, presentLift, pgen]
      rfl
    rw [srcGen, srcGen, hcm (i₁, j₁) (i₂, j₂)]
    exact Quot.sound (GroupRel.of_rel (Or.inl ⟨i₁, i₂, j₁, j₂, hi, rfl, rfl⟩))⟩

def kerCoinvGen (d : Option Nat) (k l : Nat)
    (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l) : KerCoinv d k l :=
  kerToCoinv d k l (offDiagCommKer d k l i₁ i₂ hi j₁ j₂)

abbrev StrictPair (l : Nat) := { p : Fin l × Fin l // p.1.val < p.2.val }
abbrev OffDiagPair (k : Nat) := { p : Fin k × Fin k // p.1 ≠ p.2 }
abbrev FreeKer (k l : Nat) := StrictPair l → OffDiagPair k → Int

def freeKerZero {k l : Nat} : FreeKer k l := fun _ _ => 0
def freeKerAdd {k l : Nat} (a b : FreeKer k l) : FreeKer k l := fun p q => a p q + b p q

def freeKerBasis {k l : Nat} (j₁ j₂ : Fin l) (i₁ i₂ : Fin k) : FreeKer k l :=
  fun p q => if p.val = (j₁, j₂) ∧ q.val = (i₁, i₂) then 1 else 0

/-! ## 4. Row and Column Addition / Deletion Functoriality -/

def rowAddSrc (d : Option Nat) {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) :
    SrcGroup d k₁ l →* SrcGroup d k₂ l :=
  presentMapOpt (fun p => some (f p.1, p.2)) (by
    have hmap_append : ∀ a b : List (Signed (Grid k₁ l)),
        mapWordOpt (fun p => some (f p.1, p.2)) (a ++ b) =
        mapWordOpt (fun p => some (f p.1, p.2)) a ++ mapWordOpt (fun p => some (f p.1, p.2)) b :=
      fun a b => List.flatMap_append
    have hmap_inv : ∀ w : List (Signed (Grid k₁ l)),
        mapWordOpt (fun p => some (f p.1, p.2)) (invWord w) =
        invWord (mapWordOpt (fun p => some (f p.1, p.2)) w) := by
      intro w; induction w with
      | nil => rfl
      | cons x t ih => rcases x with ⟨a, b⟩; simp [mapWordOpt, invWord]; exact ih
    have hmap_comm : ∀ a b : List (Signed (Grid k₁ l)),
        mapWordOpt (fun p => some (f p.1, p.2)) (commWord a b) =
        commWord (mapWordOpt (fun p => some (f p.1, p.2)) a)
          (mapWordOpt (fun p => some (f p.1, p.2)) b) := by
      intro a b; simp [commWord, hmap_append, hmap_inv]
    have hmap_nilp : ∀ m (g : Fin (m + 1) → List (Signed (Grid k₁ l))),
        mapWordOpt (fun p => some (f p.1, p.2)) (nilpCommWord m g) =
        nilpCommWord m (fun i => mapWordOpt (fun p => some (f p.1, p.2)) (g i)) := by
      intro m; induction m with
      | zero => intro g; rfl
      | succ m ih => intro g; simp [nilpCommWord, hmap_comm, ih]
    intro u v h
    rcases h with ⟨i₁, i₂, j, rfl, rfl⟩ | hnilp
    · exact GroupRel.of_rel (Or.inl ⟨f i₁, f i₂, j, rfl, rfl⟩)
    · cases d with
      | none => exact False.elim hnilp
      | some n =>
        rcases hnilp with ⟨wf, rfl, rfl⟩
        rw [hmap_nilp]
        exact GroupRel.of_rel (Or.inr ⟨fun i => mapWordOpt (fun p => some (f p.1, p.2)) (wf i), rfl, rfl⟩))

noncomputable def rowDelSrc (d : Option Nat) {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) :
    SrcGroup d k₂ l →* SrcGroup d k₁ l :=
  presentMapOpt (fun p => if h : ∃ i : Fin k₁, f i = p.1 then some (h.choose, p.2) else none) (by
    let phi : Grid k₂ l → Option (Grid k₁ l) :=
      fun p => if h : ∃ i : Fin k₁, f i = p.1 then some (h.choose, p.2) else none
    have hmap_append : ∀ a b : List (Signed (Grid k₂ l)),
        mapWordOpt phi (a ++ b) = mapWordOpt phi a ++ mapWordOpt phi b :=
      fun a b => List.flatMap_append
    have hmap_inv : ∀ w : List (Signed (Grid k₂ l)),
        mapWordOpt phi (invWord w) = invWord (mapWordOpt phi w) := by
      intro w; induction w with
      | nil => rfl
      | cons x t ih =>
        rcases x with ⟨a, b⟩
        simp only [invWord, mapWordOpt, List.flatMap_cons, List.flatMap_append]
        cases phi a <;> simp [invWord] <;> exact ih
    have hmap_comm : ∀ a b : List (Signed (Grid k₂ l)),
        mapWordOpt phi (commWord a b) = commWord (mapWordOpt phi a) (mapWordOpt phi b) := by
      intro a b; simp [commWord, hmap_append, hmap_inv]
    have hmap_nilp : ∀ m (g : Fin (m + 1) → List (Signed (Grid k₂ l))),
        mapWordOpt phi (nilpCommWord m g) = nilpCommWord m (fun i => mapWordOpt phi (g i)) := by
      intro m; induction m with
      | zero => intro g; rfl
      | succ m ih => intro g; simp [nilpCommWord, hmap_comm, ih]
    intro u v h
    rcases h with ⟨i₁, i₂, j, rfl, rfl⟩ | hnilp
    · by_cases h1 : ∃ a : Fin k₁, f a = i₁
      · by_cases h2 : ∃ b : Fin k₁, f b = i₂
        · have hm : mapWordOpt phi (commWord [((i₁, j), true)] [((i₂, j), true)]) =
              commWord [((h1.choose, j), true)] [((h2.choose, j), true)] := by
            simp [mapWordOpt, phi, commWord, invWord, h1, h2]
          rw [hm]
          exact GroupRel.of_rel (Or.inl ⟨h1.choose, h2.choose, j, rfl, rfl⟩)
        · have hm : mapWordOpt phi (commWord [((i₁, j), true)] [((i₂, j), true)]) =
              [((h1.choose, j), true), ((h1.choose, j), false)] := by
            simp [mapWordOpt, phi, commWord, invWord, h1, h2]
          rw [hm]
          exact GroupRel.cancel_right (h1.choose, j) true
      · by_cases h2 : ∃ b : Fin k₁, f b = i₂
        · have hm : mapWordOpt phi (commWord [((i₁, j), true)] [((i₂, j), true)]) =
              [((h2.choose, j), true), ((h2.choose, j), false)] := by
            simp [mapWordOpt, phi, commWord, invWord, h1, h2]
          rw [hm]
          exact GroupRel.cancel_right (h2.choose, j) true
        · have hm : mapWordOpt phi (commWord [((i₁, j), true)] [((i₂, j), true)]) = [] := by
            simp [mapWordOpt, phi, commWord, invWord, h1, h2]
          rw [hm]
          exact GroupRel.refl []
    · cases d with
      | none => exact False.elim hnilp
      | some n =>
        rcases hnilp with ⟨wf, rfl, rfl⟩
        rw [hmap_nilp]
        exact GroupRel.of_rel (Or.inr ⟨fun i => mapWordOpt phi (wf i), rfl, rfl⟩))

def colAddSrc (d : Option Nat) {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂) :
    SrcGroup d k l₁ →* SrcGroup d k l₂ :=
  presentMapOpt (fun p => some (p.1, g p.2)) (by
    have hmap_append : ∀ a b : List (Signed (Grid k l₁)),
        mapWordOpt (fun p => some (p.1, g p.2)) (a ++ b) =
        mapWordOpt (fun p => some (p.1, g p.2)) a ++ mapWordOpt (fun p => some (p.1, g p.2)) b :=
      fun a b => List.flatMap_append
    have hmap_inv : ∀ w : List (Signed (Grid k l₁)),
        mapWordOpt (fun p => some (p.1, g p.2)) (invWord w) =
        invWord (mapWordOpt (fun p => some (p.1, g p.2)) w) := by
      intro w; induction w with
      | nil => rfl
      | cons x t ih => rcases x with ⟨a, b⟩; simp [mapWordOpt, invWord]; exact ih
    have hmap_comm : ∀ a b : List (Signed (Grid k l₁)),
        mapWordOpt (fun p => some (p.1, g p.2)) (commWord a b) =
        commWord (mapWordOpt (fun p => some (p.1, g p.2)) a)
          (mapWordOpt (fun p => some (p.1, g p.2)) b) := by
      intro a b; simp [commWord, hmap_append, hmap_inv]
    have hmap_nilp : ∀ m (h' : Fin (m + 1) → List (Signed (Grid k l₁))),
        mapWordOpt (fun p => some (p.1, g p.2)) (nilpCommWord m h') =
        nilpCommWord m (fun i => mapWordOpt (fun p => some (p.1, g p.2)) (h' i)) := by
      intro m; induction m with
      | zero => intro h'; rfl
      | succ m ih => intro h'; simp [nilpCommWord, hmap_comm, ih]
    intro u v h
    rcases h with ⟨i₁, i₂, j, rfl, rfl⟩ | hnilp
    · exact GroupRel.of_rel (Or.inl ⟨i₁, i₂, g j, rfl, rfl⟩)
    · cases d with
      | none => exact False.elim hnilp
      | some n =>
        rcases hnilp with ⟨wf, rfl, rfl⟩
        rw [hmap_nilp]
        exact GroupRel.of_rel (Or.inr ⟨fun i => mapWordOpt (fun p => some (p.1, g p.2)) (wf i), rfl, rfl⟩))

noncomputable def colDelSrc (d : Option Nat) {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂) :
    SrcGroup d k l₂ →* SrcGroup d k l₁ :=
  presentMapOpt (fun p => if h : ∃ j : Fin l₁, g j = p.2 then some (p.1, h.choose) else none) (by
    let phi : Grid k l₂ → Option (Grid k l₁) :=
      fun p => if h : ∃ j : Fin l₁, g j = p.2 then some (p.1, h.choose) else none
    have hmap_append : ∀ a b : List (Signed (Grid k l₂)),
        mapWordOpt phi (a ++ b) = mapWordOpt phi a ++ mapWordOpt phi b :=
      fun a b => List.flatMap_append
    have hmap_inv : ∀ w : List (Signed (Grid k l₂)),
        mapWordOpt phi (invWord w) = invWord (mapWordOpt phi w) := by
      intro w; induction w with
      | nil => rfl
      | cons x t ih =>
        rcases x with ⟨a, b⟩
        simp only [invWord, mapWordOpt, List.flatMap_cons, List.flatMap_append]
        cases phi a <;> simp [invWord] <;> exact ih
    have hmap_comm : ∀ a b : List (Signed (Grid k l₂)),
        mapWordOpt phi (commWord a b) = commWord (mapWordOpt phi a) (mapWordOpt phi b) := by
      intro a b; simp [commWord, hmap_append, hmap_inv]
    have hmap_nilp : ∀ m (h' : Fin (m + 1) → List (Signed (Grid k l₂))),
        mapWordOpt phi (nilpCommWord m h') = nilpCommWord m (fun i => mapWordOpt phi (h' i)) := by
      intro m; induction m with
      | zero => intro h'; rfl
      | succ m ih => intro h'; simp [nilpCommWord, hmap_comm, ih]
    intro u v h
    rcases h with ⟨i₁, i₂, j, rfl, rfl⟩ | hnilp
    · by_cases h1 : ∃ a : Fin l₁, g a = j
      · have hm : mapWordOpt phi (commWord [((i₁, j), true)] [((i₂, j), true)]) =
            commWord [((i₁, h1.choose), true)] [((i₂, h1.choose), true)] := by
          simp [mapWordOpt, phi, commWord, invWord, h1]
        rw [hm]
        exact GroupRel.of_rel (Or.inl ⟨i₁, i₂, h1.choose, rfl, rfl⟩)
      · have hm : mapWordOpt phi (commWord [((i₁, j), true)] [((i₂, j), true)]) = [] := by
          simp [mapWordOpt, phi, commWord, invWord, h1]
        rw [hm]
        exact GroupRel.refl []
    · cases d with
      | none => exact False.elim hnilp
      | some n =>
        rcases hnilp with ⟨wf, rfl, rfl⟩
        rw [hmap_nilp]
        exact GroupRel.of_rel (Or.inr ⟨fun i => mapWordOpt phi (wf i), rfl, rfl⟩))

def freeKerRowPull {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) (hf : Function.Injective f)
    (ω : FreeKer k₂ l) : FreeKer k₁ l :=
  fun p q => ω p ⟨(f q.val.1, f q.val.2), fun h => q.property (hf h)⟩

noncomputable def freeKerRowPush {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂)
    (ω : FreeKer k₁ l) : FreeKer k₂ l :=
  fun p q =>
    if h1 : ∃ a : Fin k₁, f a = q.val.1 then
      if h2 : ∃ b : Fin k₁, f b = q.val.2 then
        ω p ⟨(h1.choose, h2.choose), fun h => q.property (by rw [← h1.choose_spec, ← h2.choose_spec]; exact congrArg f h)⟩
      else 0
    else 0

def freeKerColPull {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val)
    (ω : FreeKer k l₂) : FreeKer k l₁ :=
  fun p q => ω ⟨(g p.val.1, g p.val.2), hg p.val.1 p.val.2 p.property⟩ q

noncomputable def freeKerColPush {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (ω : FreeKer k l₁) : FreeKer k l₂ :=
  fun p q =>
    if h1 : ∃ a : Fin l₁, g a = p.val.1 then
      if h2 : ∃ b : Fin l₁, g b = p.val.2 then
        if hlt : h1.choose.val < h2.choose.val then
          ω ⟨(h1.choose, h2.choose), hlt⟩ q
        else 0
      else 0
    else 0

def ValidVariety (d : Option Nat) : Prop :=
  match d with
  | none => True
  | some n => 2 ≤ n

/-! ## 5. Main Theorem -/

theorem main :
    (∀ (d : Option Nat), ValidVariety d →
      (∀ (k l : Nat),
        -- (1) Surjectivity and exact normal generation of ker(p) by off-diagonal commutators
        Function.Surjective (canonMap d k l) ∧
        (∀ g : SrcGroup d k l, canonMap d k l g = 1 ↔ InOffDiagNormGen d k l g)) ∧
      -- (2) Uniform isomorphism ker(p) / [G, ker(p)] ~= Z^{k(k-1) * C(l,2)} with functoriality
      (∃ θ : ∀ k l : Nat, KerCoinv d k l → FreeKer k l,
        (∀ k l : Nat,
          Function.Bijective (θ k l) ∧
          (∀ u v : KerCanon d k l,
            θ k l (kerToCoinv d k l ⟨u.val * v.val, by simp [u.property, v.property]⟩) =
            freeKerAdd (θ k l (kerToCoinv d k l u)) (θ k l (kerToCoinv d k l v))) ∧
          θ k l (kerToCoinv d k l ⟨1, map_one _⟩) = freeKerZero ∧
          (∀ (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l), j₁.val < j₂.val →
            θ k l (kerCoinvGen d k l i₁ i₂ hi j₁ j₂) = freeKerBasis j₁ j₂ i₁ i₂)) ∧
        -- Uniqueness of θ
        (∀ θ' : ∀ k l : Nat, KerCoinv d k l → FreeKer k l,
          (∀ k l (u v : KerCanon d k l),
            θ' k l (kerToCoinv d k l ⟨u.val * v.val, by simp [u.property, v.property]⟩) =
            freeKerAdd (θ' k l (kerToCoinv d k l u)) (θ' k l (kerToCoinv d k l v))) →
          (∀ k l, θ' k l (kerToCoinv d k l ⟨1, map_one _⟩) = freeKerZero) →
          (∀ k l (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l), j₁.val < j₂.val →
            θ' k l (kerCoinvGen d k l i₁ i₂ hi j₁ j₂) = freeKerBasis j₁ j₂ i₁ i₂) →
          θ' = θ) ∧
        -- Row addition and deletion functoriality
        (∀ {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) (hf : Function.Injective f),
          (∀ x : SrcGroup d k₁ l, rowDelSrc d f (rowAddSrc d f x) = x) ∧
          (∀ z : KerCanon d k₁ l,
            ∃ hz : canonMap d k₂ l (rowAddSrc d f z.val) = 1,
              θ k₂ l (kerToCoinv d k₂ l ⟨rowAddSrc d f z.val, hz⟩) =
              freeKerRowPush f (θ k₁ l (kerToCoinv d k₁ l z))) ∧
          (∀ z : KerCanon d k₂ l,
            ∃ hz : canonMap d k₁ l (rowDelSrc d f z.val) = 1,
              θ k₁ l (kerToCoinv d k₁ l ⟨rowDelSrc d f z.val, hz⟩) =
              freeKerRowPull f hf (θ k₂ l (kerToCoinv d k₂ l z)))) ∧
        -- Column addition and deletion functoriality
        (∀ {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
          (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val),
          (∀ x : SrcGroup d k l₁, colDelSrc d g (colAddSrc d g x) = x) ∧
          (∀ z : KerCanon d k l₁,
            ∃ hz : canonMap d k l₂ (colAddSrc d g z.val) = 1,
              θ k l₂ (kerToCoinv d k l₂ ⟨colAddSrc d g z.val, hz⟩) =
              freeKerColPush g (θ k l₁ (kerToCoinv d k l₁ z))) ∧
          (∀ z : KerCanon d k l₂,
            ∃ hz : canonMap d k l₁ (colDelSrc d g z.val) = 1,
              θ k l₁ (kerToCoinv d k l₁ ⟨colDelSrc d g z.val, hz⟩) =
              freeKerColPull g hg (θ k l₂ (kerToCoinv d k l₂ z))))) ∧
      -- (3) Non-degeneracy and trivial boundary cases
      (∀ (k l : Nat) (hk : 2 ≤ k) (hl : 2 ≤ l),
        kerCoinvGen d k l ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have hv := congrArg Fin.val h; simp at hv) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
        kerToCoinv d k l ⟨1, map_one _⟩) ∧
      (∀ k l : Nat, (k ≤ 1 ∨ l ≤ 1) → Function.Injective (canonMap d k l))) ∧
    -- (4) Exact centrality, abelianness, and trivial H-action for class d = 2
    (∀ k l : Nat,
      (∀ g z : SrcGroup (some 2) k l, canonMap (some 2) k l z = 1 → g * z * g⁻¹ = z) ∧
      Function.Bijective (kerToCoinv (some 2) k l)) := by
  sorry

end OMA.S_mo_320418
