import OMAStatements.S_mo_401495

namespace CEx

def X := Bool × (Fin 4 ⊕ (Fin 3 × Fin 9))

instance : Fintype X := inferInstanceAs (Fintype (Bool × (Fin 4 ⊕ (Fin 3 × Fin 9))))
instance : DecidableEq X := inferInstanceAs (DecidableEq (Bool × (Fin 4 ⊕ (Fin 3 × Fin 9))))

def mainPt (b : Bool) (a : Fin 4) : X := (b, .inl a)
def auxPt (b : Bool) (a : Fin 3) (i : Fin 9) : X := (b, .inr (a,i))

def base (b : Bool) (g : ℕ) (i : Fin 9) : ℕ :=
  if g = 3 then (if b then 4 else 0) else
  if b then (if i.val % 3 = g then 3 else if (i.val + 1) % 3 = g then 2 else 1)
  else if i.val % 3 = g then 2 else 0

def side (x : X) (i : Fin 9) : ℕ :=
  match x.2 with
  | .inl g => base x.1 g i
  | .inr (g,j) => base (if i = j then !x.1 else x.1) g i

def clock (x : X) (t : Fin 2) : ℕ :=
  match x.2 with
  | .inr _ => if x.1 then 20 + t.val else t.val
  | .inl g => if g = 3 then (if x.1 then t.val else 20 + t.val) else
    if x.1 then
      if g = 0 then (if t = 0 then 5 else 8) else
      if g = 1 then (if t = 0 then 10 else 14) else (if t = 0 then 6 else 13)
    else if g = 0 then (if t = 0 then 9 else 12) else
      if g = 1 then (if t = 0 then 3 else 11) else (if t = 0 then 4 else 7)

def coords (x : X) (t : Fin 2) : Fin 10 → ℕ :=
  Fin.cases (clock x t) (fun i => 2 * side x i + t.val)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma uniq : ∀ x y : X, (∀ i, coords x 0 i = coords y 0 i) → x = y := by decide

instance : PartialOrder X := PartialOrder.lift (fun x => coords x 0) (fun x y h => uniq x y (congrFun h))

instance (x y : X) : Decidable (x ≤ y) := inferInstanceAs (Decidable (∀ i, coords x 0 i ≤ coords y 0 i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma cert : ∀ (x y : X) (s t : Fin 2), (∀ i, coords x s i ≤ coords y t i) ↔
    (∀ i, coords x 0 i ≤ coords y 0 i) ∧ s ≤ t := by decide

def upper : X × Fin 2 ↪o (Fin 10 → ℕ) :=
  OrderEmbedding.ofMapLEIff (fun a : X × Fin 2 => coords a.1 a.2) (fun {a b} => cert a.1 b.1 a.2 b.2)

abbrev Z := X × Fin 3

def A : Z := (mainPt false 3, 0)
def B : Z := (mainPt true 3, 2)
def R (g : Fin 3) (i : Fin 9) : Z := (auxPt false g i, 0)
def S (g : Fin 3) (i : Fin 9) : Z := (auxPt true g i, 2)
def U (g : Fin 3) : Z := (mainPt false g.castSucc, g)
def V (g : Fin 3) : Z := (mainPt true g.castSucc, ![2,0,1] g)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma obst : (¬ A ≤ B) ∧ ∀ g, (¬ U g ≤ V g) ∧ ∀ i, (¬ R g i ≤ S g i) ∧ A ≤ S g i ∧ R g i ≤ B ∧ U g ≤ S g i ∧ R g i ≤ V g ∧ ∀ j, i ≠ j → R g i ≤ S g j := by decide

lemma path : U 0 ≤ V 1 ∧ U 1 ≤ V 2 ∧ U 2 ≤ V 0 := by decide

lemma different {d : ℕ} (f : Z ↪o (Fin d → ℕ))
    {a b x y : Z} (h₁ : a ≤ y) (h₂ : x ≤ b) {i j : Fin d} (hi : f b i < f a i) (hj : f y j < f x j) : i ≠ j := by
  rintro rfl
  exact (not_lt_of_ge (f.monotone h₁ i)) (hj.trans_le (f.monotone h₂ i) |>.trans hi)

lemma witness {d : ℕ} (f : Z ↪o (Fin d → ℕ))
    {a b : Z} (h : ¬ a ≤ b) : ∃ i, f b i < f a i := by
  by_contra! hn
  exact h (f.le_iff_le.mp hn)

lemma large {d : ℕ} (f : Z ↪o (Fin d → ℕ)) (hd : d ≤ 10) : False := by
  classical
  obtain ⟨k,hk⟩ := witness f obst.1
  have same (g : Fin 3) : f (V g) k < f (U g) k := by
    obtain ⟨j,hj⟩ := witness f (obst.2 g).1
    suffices he : j = k by cases he; exact hj
    by_contra ne
    have hh (i : Fin 9) := witness f ((obst.2 g).2 i).1
    choose c hc using hh
    let F : Fin 9 ⊕ Bool → Fin d := Sum.elim c (fun b => if b then j else k)
    have inj : Function.Injective F := by
      intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl l =>
          by_contra hn
          have hil : i ≠ l := fun he => hn (by rw [he])
          exact different f (((obst.2 g).2 i).2.2.2.2.2 l hil) (((obst.2 g).2 l).2.2.2.2.2 i hil.symm) (hc i) (hc l) h
        | inr b =>
          cases b
          · exact False.elim (different f (((obst.2 g).2 i).2.2.1) (((obst.2 g).2 i).2.1) (hc i) hk h)
          · exact False.elim (different f (((obst.2 g).2 i).2.2.2.2.1) (((obst.2 g).2 i).2.2.2.1) (hc i) hj h)
      | inr b =>
        cases y with
        | inl i =>
          cases b
          · exact False.elim (different f (((obst.2 g).2 i).2.2.1) (((obst.2 g).2 i).2.1) (hc i) hk h.symm)
          · exact False.elim (different f (((obst.2 g).2 i).2.2.2.2.1) (((obst.2 g).2 i).2.2.2.1) (hc i) hj h.symm)
        | inr b' => cases b <;> cases b' <;> simp_all [F]
    have siz := Fintype.card_le_of_injective F inj
    simp at siz
    omega
  exact lt_irrefl _ ((same 0).trans_le (f.monotone path.1 k) |>.trans (same 1) |>.trans_le (f.monotone path.2.1 k) |>.trans (same 2) |>.trans_le (f.monotone path.2.2 k))

lemma hasFit (Q : Type) [PartialOrder Q] [Fintype Q] :
    ∃ d, Nonempty (Q ↪o (Fin d → ℕ)) := by
  classical
  let e := Fintype.equivFin Q
  let f (x : Q) (i : Fin (Fintype.card Q)) : ℕ := if e.symm i ≤ x then 1 else 0
  have hf (x y : Q) : f x ≤ f y ↔ x ≤ y := by
    constructor
    · intro h
      have hh := h (e x)
      change (if e.symm (e x) ≤ x then 1 else 0 : ℕ) ≤ (if e.symm (e x) ≤ y then 1 else 0) at hh
      by_contra hn
      simp [hn] at hh
    · intro h i
      change (if e.symm i ≤ x then 1 else 0 : ℕ) ≤ (if e.symm i ≤ y then 1 else 0)
      by_cases hx : e.symm i ≤ x
      · simp [hx,hx.trans h]
      · simp [hx]
  exact ⟨_, ⟨OrderEmbedding.ofMapLEIff f (fun {a b} => hf a b)⟩⟩

lemma transfer {Y : Type} [PartialOrder Y] [Fintype Y]
    (f : Y × Fin 2 ↪o (Fin 10 → ℕ))
    (lo : ∀ {d : ℕ}, (Y × Fin 3 ↪o (Fin d → ℕ)) → d ≤ 10 → False) :
    OMA.S_mo_401495.orderDim (Y × Fin 2) ≠ OMA.S_mo_401495.orderDim (Y × Fin 3) := by
  intro eq
  have h : OMA.S_mo_401495.orderDim (Y × Fin 2) ≤ 10 :=
    Nat.sInf_le (s := {d | Nonempty (Y × Fin 2 ↪o (Fin d → ℕ))}) ⟨f⟩
  rw [eq] at h
  obtain ⟨E⟩ := Nat.sInf_mem (s := {d | Nonempty (Y × Fin 3 ↪o (Fin d → ℕ))}) (hasFit _)
  exact lo E h

end CEx

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401495.main) := by
  intro hh
  exact CEx.transfer CEx.upper (fun f hd => CEx.large f hd) (hh CEx.X 2 3 (by decide) (by decide))
