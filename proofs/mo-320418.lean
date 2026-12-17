import OMAStatements.S_mo_320418

open OMA.S_mo_320418

namespace OMA.P_mo_320418

/-! ## Basic Group & PresentGroup Helpers -/

lemma evalWord_append {α : Type} {G : Type*} [Group G] (f : α → G) (u v : List (Signed α)) :
    evalWord f (u ++ v) = evalWord f u * evalWord f v := by
  induction u with
  | nil => simp [evalWord]
  | cons x t ih =>
    rcases x with ⟨a, b⟩
    cases b <;> simp [evalWord, ih, mul_assoc]

lemma evalWord_invWord {α : Type} {G : Type*} [Group G] (f : α → G) (u : List (Signed α)) :
    evalWord f (invWord u) = (evalWord f u)⁻¹ := by
  induction u with
  | nil => simp [invWord, evalWord]
  | cons x t ih =>
    rcases x with ⟨a, b⟩
    cases b <;> simp [invWord, evalWord, evalWord_append, ih, mul_assoc]

lemma evalWord_commWord {α : Type} {G : Type*} [Group G] (f : α → G) (u v : List (Signed α)) :
    evalWord f (commWord u v) = gcomm (evalWord f u) (evalWord f v) := by
  simp [commWord, gcomm, evalWord_append, evalWord_invWord, mul_assoc]

lemma map_evalWord {α : Type} {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (f : α → G) (w : List (Signed α)) :
    φ (evalWord f w) = evalWord (fun a => φ (f a)) w := by
  induction w with
  | nil => simp [evalWord]
  | cons x t ih =>
    rcases x with ⟨a, b⟩
    cases b <;> simp [evalWord, ih]

lemma pmk_append {α : Type} {R : List (Signed α) → List (Signed α) → Prop}
    (u v : List (Signed α)) :
    pmk (R := R) (u ++ v) = pmk u * pmk v := rfl

lemma pmk_invWord {α : Type} {R : List (Signed α) → List (Signed α) → Prop}
    (u : List (Signed α)) :
    pmk (R := R) (invWord u) = (pmk u)⁻¹ := rfl

lemma pmk_commWord {α : Type} {R : List (Signed α) → List (Signed α) → Prop}
    (u v : List (Signed α)) :
    pmk (R := R) (commWord u v) = gcomm (pmk u) (pmk v) := by
  simp only [commWord, gcomm, pmk_append, pmk_invWord, mul_assoc]

lemma evalWord_pgen {α : Type} {R : List (Signed α) → List (Signed α) → Prop}
    (w : List (Signed α)) :
    evalWord (pgen (R := R)) w = pmk w := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    rcases x with ⟨a, b⟩
    cases b with
    | true =>
      have h1 : pmk (R := R) ((a, true) :: t) = pmk [(a, true)] * pmk t := rfl
      rw [evalWord, ih, pgen, h1]
    | false =>
      have h1 : pmk (R := R) [(a, false)] = (pgen (R := R) a)⁻¹ := by
        change pmk (invWord [(a, true)]) = (pmk [(a, true)])⁻¹
        rfl
      have h2 : pmk (R := R) ((a, false) :: t) = pmk [(a, false)] * pmk t := rfl
      rw [evalWord, ih, h2, h1]

lemma presentGroup_hom_ext {α : Type} {R : List (Signed α) → List (Signed α) → Prop}
    {G : Type*} [Group G] (φ ψ : PresentGroup α R →* G)
    (h : ∀ a, φ (pgen a) = ψ (pgen a)) : φ = ψ := by
  ext x
  refine Quot.inductionOn x (fun w => ?_)
  change φ (pmk w) = ψ (pmk w)
  rw [← evalWord_pgen (R := R) w, map_evalWord, map_evalWord]
  congr 1
  funext a
  exact h a

lemma presentMapOpt_pgen {α β : Type}
    {R₁ : List (Signed α) → List (Signed α) → Prop}
    {R₂ : List (Signed β) → List (Signed β) → Prop}
    (f : α → Option β)
    (hR : ∀ u v, R₁ u v → GroupRel R₂ (mapWordOpt f u) (mapWordOpt f v))
    (a : α) :
    presentMapOpt f hR (pgen a) = match f a with | some b => pgen b | none => 1 := by
  unfold presentMapOpt presentLift pgen
  change evalWord (fun x => match f x with | some b => pmk [(b, true)] | none => 1) [(a, true)] = _
  simp [evalWord]

lemma gcomm_inv {G : Type*} [Group G] (a b : G) : (gcomm a b)⁻¹ = gcomm b a := by
  simp [gcomm, mul_assoc]

lemma gcomm_conj {G : Type*} [Group G] (h a b : G) :
    h * gcomm a b * h⁻¹ = gcomm (h * a * h⁻¹) (h * b * h⁻¹) := by
  simp [gcomm, mul_assoc]

lemma gcomm_one_right {G : Type*} [Group G] (a : G) : gcomm a 1 = 1 := by
  simp [gcomm]

lemma gcomm_one_left {G : Type*} [Group G] (b : G) : gcomm 1 b = 1 := by
  simp [gcomm]

lemma evalWord_nilpCommWord_class2 {α : Type} {G : Type*} [Group G]
    (h2 : ∀ x y z : G, gcomm (gcomm x y) z = 1)
    (n : Nat) (hn : 2 ≤ n) (f : α → G) (wf : Fin (n + 1) → List (Signed α)) :
    evalWord f (nilpCommWord n wf) = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero =>
        simp only [nilpCommWord, evalWord_commWord]
        exact h2 _ _ _
      | succ m'' =>
        have hih := ih (by omega) (fun i => wf i.castSucc)
        change evalWord f (commWord (nilpCommWord (m'' + 1 + 1) (fun i => wf i.castSucc))
          (wf (Fin.last _))) = 1
        rw [evalWord_commWord, hih, gcomm_one_left]

lemma quot_exact_of_equiv {α : Type*} {r : α → α → Prop} (hr : Equivalence r)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let f : Quot r → Prop := Quot.lift (fun x => r a x)
    (fun _ _ hxy => propext ⟨fun hax => hr.trans hax hxy, fun hay => hr.trans hay (hr.symm hxy)⟩)
  have ha : f (Quot.mk r a) := hr.refl a
  rw [h] at ha
  exact ha

/-! ## Part (1): Surjectivity and Normal Generation of Ker(canonMap) -/

lemma canonMap_pgen (d : Option Nat) (k l : Nat) (p : Grid k l) :
    canonMap d k l (pgen p) = pgen p := by
  rw [canonMap, presentMapOpt_pgen]

lemma canonMap_surj (d : Option Nat) (k l : Nat) : Function.Surjective (canonMap d k l) := by
  intro y
  refine Quot.inductionOn y (fun w => ?_)
  refine ⟨pmk w, ?_⟩
  change canonMap d k l (pmk w) = pmk w
  rw [← evalWord_pgen (R := SrcRel d k l) w, map_evalWord]
  have hfn : (fun a => canonMap d k l (pgen a)) = pgen (R := TgtRel d k l) := by
    funext a; exact canonMap_pgen d k l a
  rw [hfn, evalWord_pgen]

lemma inOffDiag_conj (d : Option Nat) (k l : Nat) (h : SrcGroup d k l)
    {x : SrcGroup d k l} (hx : InOffDiagNormGen d k l x) :
    InOffDiagNormGen d k l (h * x * h⁻¹) := by
  induction hx with
  | one =>
    simpa using InOffDiagNormGen.one (d := d) (k := k) (l := l)
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    have heq : h * (g * gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂) * g⁻¹) * h⁻¹ =
        (h * g) * gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂) * (h * g)⁻¹ := by
      simp [mul_assoc]
    rw [heq]
    exact InOffDiagNormGen.gen_conj (h * g) i₁ i₂ hi j₁ j₂ hj
  | mul _ _ iha ihb =>
    rw [show ∀ u v : SrcGroup d k l, h * (u * v) * h⁻¹ = (h * u * h⁻¹) * (h * v * h⁻¹)
      from fun u v => by simp [mul_assoc]]
    exact InOffDiagNormGen.mul iha ihb
  | inv _ iha =>
    rw [show ∀ u : SrcGroup d k l, h * u⁻¹ * h⁻¹ = (h * u * h⁻¹)⁻¹
      from fun u => by simp [mul_assoc]]
    exact InOffDiagNormGen.inv iha

def OffDiagRel (d : Option Nat) (k l : Nat) (u v : SrcGroup d k l) : Prop :=
  InOffDiagNormGen d k l (u * v⁻¹)

lemma offDiagRel_equiv (d : Option Nat) (k l : Nat) : Equivalence (OffDiagRel d k l) where
  refl u := by
    change InOffDiagNormGen d k l (u * u⁻¹)
    rw [mul_inv_cancel]
    exact InOffDiagNormGen.one
  symm {u v} h := by
    change InOffDiagNormGen d k l (v * u⁻¹)
    have heq : v * u⁻¹ = (u * v⁻¹)⁻¹ := by simp [mul_assoc]
    rw [heq]
    exact InOffDiagNormGen.inv h
  trans {u v w} h1 h2 := by
    change InOffDiagNormGen d k l (u * w⁻¹)
    have heq : u * w⁻¹ = (u * v⁻¹) * (v * w⁻¹) := by simp [mul_assoc]
    rw [heq]
    exact InOffDiagNormGen.mul h1 h2

def OffDiagQuot (d : Option Nat) (k l : Nat) : Type := Quot (OffDiagRel d k l)

def offDiagMul {d : Option Nat} {k l : Nat} :
    OffDiagQuot d k l → OffDiagQuot d k l → OffDiagQuot d k l :=
  Quot.lift₂ (fun u v => Quot.mk (OffDiagRel d k l) (u * v))
    (fun u v₁ v₂ hv => Quot.sound (by
      change InOffDiagNormGen d k l ((u * v₁) * (u * v₂)⁻¹)
      have heq : (u * v₁) * (u * v₂)⁻¹ = u * (v₁ * v₂⁻¹) * u⁻¹ := by simp [mul_assoc]
      rw [heq]
      exact inOffDiag_conj d k l u hv))
    (fun u₁ u₂ v hu => Quot.sound (by
      change InOffDiagNormGen d k l ((u₁ * v) * (u₂ * v)⁻¹)
      have heq : (u₁ * v) * (u₂ * v)⁻¹ = u₁ * u₂⁻¹ := by simp [mul_assoc]
      rw [heq]
      exact hu))

def offDiagInv {d : Option Nat} {k l : Nat} : OffDiagQuot d k l → OffDiagQuot d k l :=
  Quot.lift (fun u => Quot.mk (OffDiagRel d k l) u⁻¹)
    (fun u v h => Quot.sound (by
      change InOffDiagNormGen d k l (u⁻¹ * (v⁻¹)⁻¹)
      have heq : u⁻¹ * (v⁻¹)⁻¹ = u⁻¹ * (u * v⁻¹)⁻¹ * u := by simp [mul_assoc]
      rw [heq]
      have hc := inOffDiag_conj d k l u⁻¹ (InOffDiagNormGen.inv h)
      simpa [mul_assoc] using hc))

instance instGroupOffDiagQuot (d : Option Nat) (k l : Nat) : Group (OffDiagQuot d k l) where
  mul := offDiagMul
  one := Quot.mk (OffDiagRel d k l) 1
  inv := offDiagInv
  mul_assoc a b c := by
    refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => Quot.inductionOn c (fun w => ?_)))
    exact congrArg (Quot.mk _) (mul_assoc u v w)
  one_mul a := by
    refine Quot.inductionOn a (fun u => ?_)
    exact congrArg (Quot.mk _) (one_mul u)
  mul_one a := by
    refine Quot.inductionOn a (fun u => ?_)
    exact congrArg (Quot.mk _) (mul_one u)
  inv_mul_cancel a := by
    refine Quot.inductionOn a (fun u => ?_)
    exact congrArg (Quot.mk _) (inv_mul_cancel u)

def offDiagMk (d : Option Nat) (k l : Nat) : SrcGroup d k l →* OffDiagQuot d k l where
  toFun := Quot.mk (OffDiagRel d k l)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma offDiagMk_eq_one_iff (d : Option Nat) (k l : Nat) (x : SrcGroup d k l) :
    offDiagMk d k l x = 1 ↔ InOffDiagNormGen d k l x := by
  constructor
  · intro h
    have hr := quot_exact_of_equiv (offDiagRel_equiv d k l) h
    change InOffDiagNormGen d k l (x * 1⁻¹) at hr
    simpa using hr
  · intro hx
    apply Quot.sound
    change InOffDiagNormGen d k l (x * 1⁻¹)
    simpa using hx

lemma srcRel_comm_diag (d : Option Nat) (k l : Nat) (i₁ i₂ : Fin k) (j : Fin l) :
    gcomm (srcGen d k l i₁ j) (srcGen d k l i₂ j) = 1 := by
  simp only [srcGen, pgen]
  rw [← pmk_commWord]
  exact Quot.sound (GroupRel.of_rel (Or.inl ⟨i₁, i₂, j, rfl, rfl⟩))

lemma inOffDiag_gcomm_any (d : Option Nat) (k l : Nat) (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂)
    (j₁ j₂ : Fin l) :
    InOffDiagNormGen d k l (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂)) := by
  rcases Nat.lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
  · simpa using InOffDiagNormGen.gen_conj (1 : SrcGroup d k l) i₁ i₂ hi j₁ j₂ hlt
  · have hj : j₁ = j₂ := Fin.ext heq
    subst hj
    rw [srcRel_comm_diag]
    exact InOffDiagNormGen.one
  · have hinv : gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂) =
        (1 * gcomm (srcGen d k l i₂ j₂) (srcGen d k l i₁ j₁) * 1⁻¹)⁻¹ := by
      simp [gcomm_inv]
    rw [hinv]
    exact InOffDiagNormGen.inv (InOffDiagNormGen.gen_conj 1 i₂ i₁ hi.symm j₂ j₁ hgt)

def tgtToOffDiag (d : Option Nat) (k l : Nat) : TgtGroup d k l →* OffDiagQuot d k l :=
  presentLift (fun p => offDiagMk d k l (pgen p)) (by
    intro u v h
    have hev : ∀ w : List (Signed (Grid k l)),
        evalWord (fun p => offDiagMk d k l (pgen p)) w = offDiagMk d k l (pmk w) := by
      intro w
      rw [← map_evalWord, evalWord_pgen]
    rw [hev u, hev v]
    rcases h with ⟨i₁, i₂, j₁, j₂, hi, rfl, rfl⟩ | hnilp
    · rw [pmk_commWord]
      change offDiagMk d k l (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂)) = 1
      rw [offDiagMk_eq_one_iff]
      exact inOffDiag_gcomm_any d k l i₁ i₂ hi j₁ j₂
    · congr 1
      exact Quot.sound (GroupRel.of_rel (Or.inr hnilp)))

lemma tgtToOffDiag_canonMap (d : Option Nat) (k l : Nat) (g : SrcGroup d k l) :
    tgtToOffDiag d k l (canonMap d k l g) = offDiagMk d k l g := by
  have hcomp : (tgtToOffDiag d k l).comp (canonMap d k l) = offDiagMk d k l := by
    apply presentGroup_hom_ext
    intro p
    change tgtToOffDiag d k l (canonMap d k l (pgen p)) = offDiagMk d k l (pgen p)
    rw [canonMap_pgen]
    unfold tgtToOffDiag presentLift pgen
    change evalWord (fun q => offDiagMk d k l (pgen q)) [(p, true)] = offDiagMk d k l (pmk [(p, true)])
    simp [evalWord, pgen]
  exact congrArg (fun φ : SrcGroup d k l →* OffDiagQuot d k l => φ g) hcomp

lemma inOffDiag_of_canonMap (d : Option Nat) (k l : Nat) {g : SrcGroup d k l}
    (hg : canonMap d k l g = 1) : InOffDiagNormGen d k l g := by
  rw [← offDiagMk_eq_one_iff, ← tgtToOffDiag_canonMap, hg, map_one]

lemma canonMap_of_inOffDiag (d : Option Nat) (k l : Nat) {g : SrcGroup d k l}
    (hg : InOffDiagNormGen d k l g) : canonMap d k l g = 1 := by
  induction hg with
  | one => exact map_one _
  | gen_conj g i₁ i₂ hi j₁ j₂ _ =>
    simp only [map_mul, map_inv]
    have hc : canonMap d k l (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂)) = 1 :=
      (offDiagCommKer d k l i₁ i₂ hi j₁ j₂).property
    rw [hc, mul_one, mul_inv_cancel]
  | mul _ _ iha ihb =>
    rw [map_mul, iha, ihb, mul_one]
  | inv _ iha =>
    rw [map_inv, iha, inv_one]

lemma canonMap_eq_one_iff (d : Option Nat) (k l : Nat) (g : SrcGroup d k l) :
    canonMap d k l g = 1 ↔ InOffDiagNormGen d k l g :=
  ⟨inOffDiag_of_canonMap d k l, canonMap_of_inOffDiag d k l⟩

/-! ## Part (2) Setup: KerCanon Group, KerCoinv CommGroup, and Heisenberg Map -/

lemma kerCanon_ext {d : Option Nat} {k l : Nat} {a b : KerCanon d k l}
    (h : a.val = b.val) : a = b :=
  Subtype.ext h

instance instGroupKerCanon (d : Option Nat) (k l : Nat) : Group (KerCanon d k l) where
  mul a b := ⟨a.val * b.val, by rw [map_mul, a.property, b.property, mul_one]⟩
  one := ⟨1, map_one _⟩
  inv a := ⟨a.val⁻¹, by rw [map_inv, a.property, inv_one]⟩
  mul_assoc a b c := kerCanon_ext (mul_assoc a.val b.val c.val)
  one_mul a := kerCanon_ext (one_mul a.val)
  mul_one a := kerCanon_ext (mul_one a.val)
  inv_mul_cancel a := kerCanon_ext (inv_mul_cancel a.val)

lemma inCommGN_conj (d : Option Nat) (k l : Nat) (h : SrcGroup d k l)
    {x : SrcGroup d k l} (hx : InCommGN d k l x) :
    InCommGN d k l (h * x * h⁻¹) := by
  induction hx with
  | one => simpa using InCommGN.one (d := d) (k := k) (l := l)
  | comm g z =>
    rw [gcomm_conj]
    have hz' : canonMap d k l (h * z.val * h⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, z.property, mul_one, mul_inv_cancel]
    exact InCommGN.comm (h * g * h⁻¹) ⟨h * z.val * h⁻¹, hz'⟩
  | mul _ _ iha ihb =>
    rw [show ∀ u v : SrcGroup d k l, h * (u * v) * h⁻¹ = (h * u * h⁻¹) * (h * v * h⁻¹)
      from fun u v => by simp [mul_assoc]]
    exact InCommGN.mul iha ihb
  | inv _ iha =>
    rw [show ∀ u : SrcGroup d k l, h * u⁻¹ * h⁻¹ = (h * u * h⁻¹)⁻¹
      from fun u => by simp [mul_assoc]]
    exact InCommGN.inv iha

lemma kerCoinvRel_equiv (d : Option Nat) (k l : Nat) : Equivalence (KerCoinvRel d k l) where
  refl u := by
    change InCommGN d k l (u.val * u.val⁻¹)
    rw [mul_inv_cancel]
    exact InCommGN.one
  symm {u v} h := by
    change InCommGN d k l (v.val * u.val⁻¹)
    have heq : v.val * u.val⁻¹ = (u.val * v.val⁻¹)⁻¹ := by simp [mul_assoc]
    rw [heq]
    exact InCommGN.inv h
  trans {u v w} h1 h2 := by
    change InCommGN d k l (u.val * w.val⁻¹)
    have heq : u.val * w.val⁻¹ = (u.val * v.val⁻¹) * (v.val * w.val⁻¹) := by simp [mul_assoc]
    rw [heq]
    exact InCommGN.mul h1 h2

def kerCoinvMul {d : Option Nat} {k l : Nat} :
    KerCoinv d k l → KerCoinv d k l → KerCoinv d k l :=
  Quot.lift₂ (fun u v => kerToCoinv d k l (u * v))
    (fun u v₁ v₂ hv => Quot.sound (by
      change InCommGN d k l ((u.val * v₁.val) * (u.val * v₂.val)⁻¹)
      have heq : (u.val * v₁.val) * (u.val * v₂.val)⁻¹ = u.val * (v₁.val * v₂.val⁻¹) * u.val⁻¹ := by
        simp [mul_assoc]
      rw [heq]
      exact inCommGN_conj d k l u.val hv))
    (fun u₁ u₂ v hu => Quot.sound (by
      change InCommGN d k l ((u₁.val * v.val) * (u₂.val * v.val)⁻¹)
      have heq : (u₁.val * v.val) * (u₂.val * v.val)⁻¹ = u₁.val * u₂.val⁻¹ := by
        simp [mul_assoc]
      rw [heq]
      exact hu))

def kerCoinvInv {d : Option Nat} {k l : Nat} : KerCoinv d k l → KerCoinv d k l :=
  Quot.lift (fun u => kerToCoinv d k l u⁻¹)
    (fun u v h => Quot.sound (by
      change InCommGN d k l (u.val⁻¹ * (v.val⁻¹)⁻¹)
      have heq : u.val⁻¹ * (v.val⁻¹)⁻¹ = u.val⁻¹ * (u.val * v.val⁻¹)⁻¹ * u.val := by
        simp [mul_assoc]
      rw [heq]
      have hc := inCommGN_conj d k l u.val⁻¹ (InCommGN.inv h)
      simpa [mul_assoc] using hc))

instance instCommGroupKerCoinv (d : Option Nat) (k l : Nat) : CommGroup (KerCoinv d k l) where
  mul := kerCoinvMul
  one := kerToCoinv d k l 1
  inv := kerCoinvInv
  mul_assoc a b c := by
    refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => Quot.inductionOn c (fun w => ?_)))
    exact congrArg (kerToCoinv d k l) (mul_assoc u v w)
  one_mul a := by
    refine Quot.inductionOn a (fun u => ?_)
    exact congrArg (kerToCoinv d k l) (one_mul u)
  mul_one a := by
    refine Quot.inductionOn a (fun u => ?_)
    exact congrArg (kerToCoinv d k l) (mul_one u)
  inv_mul_cancel a := by
    refine Quot.inductionOn a (fun u => ?_)
    exact congrArg (kerToCoinv d k l) (inv_mul_cancel u)
  mul_comm a b := by
    refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => ?_))
    apply Quot.sound
    change InCommGN d k l ((u.val * v.val) * (v.val * u.val)⁻¹)
    have heq : (u.val * v.val) * (v.val * u.val)⁻¹ = gcomm u.val v.val := by
      simp [gcomm, mul_assoc]
    rw [heq]
    exact InCommGN.comm u.val v

lemma kerToCoinv_mul (d : Option Nat) (k l : Nat) (u v : KerCanon d k l) :
    kerToCoinv d k l (u * v) = kerToCoinv d k l u * kerToCoinv d k l v := rfl

lemma kerToCoinv_one (d : Option Nat) (k l : Nat) :
    kerToCoinv d k l 1 = 1 := rfl

lemma kerToCoinv_inv (d : Option Nat) (k l : Nat) (u : KerCanon d k l) :
    kerToCoinv d k l u⁻¹ = (kerToCoinv d k l u)⁻¹ := rfl

lemma kerToCoinv_conj (d : Option Nat) (k l : Nat) (g : SrcGroup d k l) (z : KerCanon d k l)
    (hz : canonMap d k l (g * z.val * g⁻¹) = 1) :
    kerToCoinv d k l ⟨g * z.val * g⁻¹, hz⟩ = kerToCoinv d k l z := by
  apply Quot.sound
  change InCommGN d k l ((g * z.val * g⁻¹) * z.val⁻¹)
  exact InCommGN.comm g z

/-! ## Heisenberg Group and Map θ -/

structure Heis (k l : Nat) where
  vec : Grid k l → Int
  ker : FreeKer k l

lemma heis_ext {k l : Nat} {a b : Heis k l}
    (hv : ∀ x, a.vec x = b.vec x) (hk : ∀ p q, a.ker p q = b.ker p q) : a = b := by
  cases a
  cases b
  congr 1
  · funext x; exact hv x
  · funext p q; exact hk p q

def heisBeta {k l : Nat} (u v : Grid k l → Int) : FreeKer k l :=
  fun p q => u (q.val.1, p.val.1) * v (q.val.2, p.val.2)

instance instGroupHeis (k l : Nat) : Group (Heis k l) where
  mul a b := ⟨fun x => a.vec x + b.vec x,
    fun p q => a.ker p q + b.ker p q + heisBeta a.vec b.vec p q⟩
  one := ⟨fun _ => 0, freeKerZero⟩
  inv a := ⟨fun x => -a.vec x, fun p q => -a.ker p q + heisBeta a.vec a.vec p q⟩
  mul_assoc a b c := by
    apply heis_ext
    · intro x
      change (a.vec x + b.vec x) + c.vec x = a.vec x + (b.vec x + c.vec x)
      ring
    · intro p q
      change (a.ker p q + b.ker p q + heisBeta a.vec b.vec p q) + c.ker p q +
          heisBeta (fun x => a.vec x + b.vec x) c.vec p q =
        a.ker p q + (b.ker p q + c.ker p q + heisBeta b.vec c.vec p q) +
          heisBeta a.vec (fun x => b.vec x + c.vec x) p q
      simp only [heisBeta]
      ring
  one_mul a := by
    apply heis_ext
    · intro x
      change 0 + a.vec x = a.vec x
      ring
    · intro p q
      change freeKerZero p q + a.ker p q + heisBeta (fun _ => 0) a.vec p q = a.ker p q
      simp [freeKerZero, heisBeta]
  mul_one a := by
    apply heis_ext
    · intro x
      change a.vec x + 0 = a.vec x
      ring
    · intro p q
      change a.ker p q + freeKerZero p q + heisBeta a.vec (fun _ => 0) p q = a.ker p q
      simp [freeKerZero, heisBeta]
  inv_mul_cancel a := by
    apply heis_ext
    · intro x
      change -a.vec x + a.vec x = 0
      ring
    · intro p q
      change (-a.ker p q + heisBeta a.vec a.vec p q) + a.ker p q +
          heisBeta (fun x => -a.vec x) a.vec p q = freeKerZero p q
      simp only [heisBeta, freeKerZero]
      ring

lemma heis_gcomm_vec {k l : Nat} (a b : Heis k l) (x : Grid k l) :
    (gcomm a b).vec x = 0 := by
  change (a.vec x + b.vec x + -a.vec x) + -b.vec x = 0
  ring

lemma heis_gcomm_ker {k l : Nat} (a b : Heis k l) (p : StrictPair l) (q : OffDiagPair k) :
    (gcomm a b).ker p q = heisBeta a.vec b.vec p q - heisBeta b.vec a.vec p q := by
  change ((a.ker p q + b.ker p q + heisBeta a.vec b.vec p q) +
      (-a.ker p q + heisBeta a.vec a.vec p q) +
      heisBeta (fun x => a.vec x + b.vec x) (fun x => -a.vec x) p q) +
    (-b.ker p q + heisBeta b.vec b.vec p q) +
    heisBeta (fun x => a.vec x + b.vec x + -a.vec x) (fun x => -b.vec x) p q =
    heisBeta a.vec b.vec p q - heisBeta b.vec a.vec p q
  simp only [heisBeta]
  ring

lemma heis_central_comm {k l : Nat} (c z : Heis k l) (hc : ∀ x, c.vec x = 0) :
    gcomm c z = 1 := by
  apply heis_ext
  · intro x; exact heis_gcomm_vec c z x
  · intro p q
    rw [heis_gcomm_ker]
    simp [heisBeta, hc]
    rfl

lemma heis_class2 {k l : Nat} (x y z : Heis k l) : gcomm (gcomm x y) z = 1 :=
  heis_central_comm (gcomm x y) z (heis_gcomm_vec x y)

def heisGen {k l : Nat} (p : Grid k l) : Heis k l :=
  ⟨fun x => if x = p then 1 else 0, freeKerZero⟩

def heisMap (d : Option Nat) (hd : ValidVariety d) (k l : Nat) : SrcGroup d k l →* Heis k l :=
  presentLift (heisGen (k := k) (l := l)) (by
    intro u v h
    rcases h with ⟨i₁, i₂, j, rfl, rfl⟩ | hnilp
    · rw [evalWord_commWord]
      simp only [evalWord, mul_one]
      apply heis_ext
      · intro x; exact heis_gcomm_vec _ _ x
      · intro p q
        rw [heis_gcomm_ker]
        have hlt : p.val.1 ≠ p.val.2 := by
          intro heq
          have hp := p.property
          rw [heq] at hp
          exact Nat.lt_irrefl _ hp
        simp only [heisGen, heisBeta, Prod.mk.injEq, freeKerZero]
        by_cases h1 : p.val.1 = j <;> by_cases h2 : p.val.2 = j
        · exact False.elim (hlt (h1.trans h2.symm))
        · simp [h1, h2]; rfl
        · simp [h1, h2]; rfl
        · simp [h1, h2]; rfl
    · cases d with
      | none => exact False.elim hnilp
      | some n =>
        rcases hnilp with ⟨wf, rfl, rfl⟩
        exact evalWord_nilpCommWord_class2 (heis_class2 (k := k) (l := l)) n hd heisGen wf)

lemma heisMap_pgen (d : Option Nat) (hd : ValidVariety d) (k l : Nat) (p : Grid k l) :
    heisMap d hd k l (pgen p) = heisGen p := by
  unfold heisMap presentLift pgen
  change evalWord (heisGen (k := k) (l := l)) [(p, true)] = heisGen p
  simp [evalWord]

lemma heisMap_gcomm_gen (d : Option Nat) (hd : ValidVariety d) (k l : Nat)
    (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l) (hj : j₁.val < j₂.val) :
    heisMap d hd k l (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂)) =
      ⟨fun _ => 0, freeKerBasis j₁ j₂ i₁ i₂⟩ := by
  simp only [gcomm, map_mul, map_inv, srcGen, heisMap_pgen]
  change gcomm (heisGen (i₁, j₁)) (heisGen (i₂, j₂)) = _
  apply heis_ext
  · intro x; exact heis_gcomm_vec _ _ x
  · intro p q
    rw [heis_gcomm_ker]
    simp only [heisBeta, heisGen, freeKerBasis, Prod.mk.injEq, Prod.ext_iff]
    have hneg : ¬ (p.val.1 = j₂ ∧ p.val.2 = j₁) := by
      intro ⟨hpa, hpb⟩
      have hp := p.property
      rw [hpa, hpb] at hp
      omega
    have heq1 : (if q.val.1 = i₁ ∧ p.val.1 = j₁ then (1 : Int) else 0) *
        (if q.val.2 = i₂ ∧ p.val.2 = j₂ then 1 else 0) =
        if (p.val.1 = j₁ ∧ p.val.2 = j₂) ∧ (q.val.1 = i₁ ∧ q.val.2 = i₂) then 1 else 0 := by
      split_ifs <;> simp_all
    have heq2 : (if q.val.1 = i₂ ∧ p.val.1 = j₂ then (1 : Int) else 0) *
        (if q.val.2 = i₁ ∧ p.val.2 = j₁ then 1 else 0) = 0 := by
      split_ifs with ha hb
      · exact False.elim (hneg ⟨ha.2, hb.2⟩)
      · simp
      · simp
      · simp
    rw [heq1, heq2]
    simp [Int.sub_zero]

lemma heisMap_inOffDiag_vec (d : Option Nat) (hd : ValidVariety d) (k l : Nat)
    {g : SrcGroup d k l} (hg : InOffDiagNormGen d k l g) (x : Grid k l) :
    (heisMap d hd k l g).vec x = 0 := by
  induction hg with
  | one => simp [map_one]; rfl
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    rw [map_mul, map_mul, map_inv, heisMap_gcomm_gen d hd k l i₁ i₂ hi j₁ j₂ hj]
    change (heisMap d hd k l g).vec x + 0 + -(heisMap d hd k l g).vec x = 0
    ring
  | mul _ _ iha ihb =>
    rw [map_mul]
    change (heisMap d hd k l _).vec x + (heisMap d hd k l _).vec x = 0
    rw [iha, ihb]; rfl
  | inv _ iha =>
    rw [map_inv]
    change -(heisMap d hd k l _).vec x = 0
    rw [iha]; rfl

lemma heisMap_ker_vec (d : Option Nat) (hd : ValidVariety d) (k l : Nat)
    (z : KerCanon d k l) (x : Grid k l) :
    (heisMap d hd k l z.val).vec x = 0 :=
  heisMap_inOffDiag_vec d hd k l (inOffDiag_of_canonMap d k l z.property) x

lemma heisMap_inCommGN (d : Option Nat) (hd : ValidVariety d) (k l : Nat)
    {x : SrcGroup d k l} (hx : InCommGN d k l x) :
    heisMap d hd k l x = 1 := by
  induction hx with
  | one => exact map_one _
  | comm g z =>
    simp only [gcomm, map_mul, map_inv]
    change gcomm (heisMap d hd k l g) (heisMap d hd k l z.val) = 1
    have hc : gcomm (heisMap d hd k l z.val) (heisMap d hd k l g) = 1 :=
      heis_central_comm _ _ (heisMap_ker_vec d hd k l z)
    rw [← gcomm_inv, hc, inv_one]
  | mul _ _ iha ihb => rw [map_mul, iha, ihb, mul_one]
  | inv _ iha => rw [map_inv, iha, inv_one]

def theta (d : Option Nat) (hd : ValidVariety d) (k l : Nat) : KerCoinv d k l → FreeKer k l :=
  Quot.lift (fun z => (heisMap d hd k l z.val).ker) (by
    intro u v h
    change InCommGN d k l (u.val * v.val⁻¹) at h
    have h1 := heisMap_inCommGN d hd k l h
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact congrArg Heis.ker h1)

lemma theta_mul (d : Option Nat) (hd : ValidVariety d) (k l : Nat) (u v : KerCanon d k l) :
    theta d hd k l (kerToCoinv d k l ⟨u.val * v.val, by simp [u.property, v.property]⟩) =
    freeKerAdd (theta d hd k l (kerToCoinv d k l u)) (theta d hd k l (kerToCoinv d k l v)) := by
  funext p q
  change (heisMap d hd k l (u.val * v.val)).ker p q =
    (heisMap d hd k l u.val).ker p q + (heisMap d hd k l v.val).ker p q
  rw [map_mul]
  change (heisMap d hd k l u.val).ker p q + (heisMap d hd k l v.val).ker p q +
    heisBeta (heisMap d hd k l u.val).vec (heisMap d hd k l v.val).vec p q = _
  simp [heisBeta, heisMap_ker_vec d hd k l u]

lemma theta_one (d : Option Nat) (hd : ValidVariety d) (k l : Nat) :
    theta d hd k l (kerToCoinv d k l ⟨1, map_one _⟩) = freeKerZero := by
  change (heisMap d hd k l 1).ker = freeKerZero
  rw [map_one]
  rfl

lemma theta_gen (d : Option Nat) (hd : ValidVariety d) (k l : Nat)
    (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l) (hj : j₁.val < j₂.val) :
    theta d hd k l (kerCoinvGen d k l i₁ i₂ hi j₁ j₂) = freeKerBasis j₁ j₂ i₁ i₂ := by
  change (heisMap d hd k l (gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂))).ker =
    freeKerBasis j₁ j₂ i₁ i₂
  rw [heisMap_gcomm_gen d hd k l i₁ i₂ hi j₁ j₂ hj]

/-! ## Bijectivity and Uniqueness of θ -/

def finProd {G : Type*} [CommGroup G] : ∀ n : Nat, (Fin n → G) → G
  | 0, _ => 1
  | n + 1, f => finProd n (fun i => f i.castSucc) * f (Fin.last n)

lemma finProd_one {G : Type*} [CommGroup G] (n : Nat) :
    finProd n (fun _ : Fin n => (1 : G)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finProd, ih]

lemma finProd_mul {G : Type*} [CommGroup G] (n : Nat) (f g : Fin n → G) :
    finProd n (fun i => f i * g i) = finProd n f * finProd n g := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, ih]
    ac_rfl

lemma finProd_inv {G : Type*} [CommGroup G] (n : Nat) (f : Fin n → G) :
    finProd n (fun i => (f i)⁻¹) = (finProd n f)⁻¹ := by
  induction n with
  | zero => simp [finProd]
  | succ n ih =>
    simp only [finProd, ih, mul_inv]

lemma finProd_single {G : Type*} [CommGroup G] (n : Nat) (k : Fin n) (x : G) :
    finProd n (fun i => if i = k then x else 1) = x := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finProd]
    by_cases hk : k = Fin.last n
    · subst hk
      have hsub : (fun i : Fin n => if i.castSucc = Fin.last n then x else (1 : G)) = fun _ => 1 := by
        funext i
        have hne : i.castSucc ≠ Fin.last n := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [hne]
      rw [hsub, finProd_one, one_mul]
      simp
    · have hklt : k.val < n := by
        have hkval := k.isLt
        have hne : k.val ≠ n := fun h => hk (Fin.ext h)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hsub : (fun i : Fin n => if i.castSucc = k then x else (1 : G)) =
          (fun i : Fin n => if i = k' then x else 1) := by
        funext i
        rw [hk_eq]
        have heq : (i.castSucc = k'.castSucc) ↔ (i = k') := by
          constructor
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro h; rw [h]
        simp [heq]
      rw [hsub, ih k']
      have hlast : Fin.last n ≠ k := Ne.symm hk
      simp [hlast]

def finSum : ∀ n : Nat, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

lemma finSum_zero (n : Nat) : finSum n (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

lemma finSum_single (n : Nat) (k : Fin n) (x : Int) :
    finSum n (fun i => if i = k then x else 0) = x := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last n
    · subst hk
      have hsub : (fun i : Fin n => if i.castSucc = Fin.last n then x else (0 : Int)) = fun _ => 0 := by
        funext i
        have hne : i.castSucc ≠ Fin.last n := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [hne]
      rw [hsub, finSum_zero, Int.zero_add]
      simp
    · have hklt : k.val < n := by
        have hkval := k.isLt
        have hne : k.val ≠ n := fun h => hk (Fin.ext h)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hsub : (fun i : Fin n => if i.castSucc = k then x else (0 : Int)) =
          (fun i : Fin n => if i = k' then x else 0) := by
        funext i
        rw [hk_eq]
        have heq : (i.castSucc = k'.castSucc) ↔ (i = k') := by
          constructor
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro h; rw [h]
        simp [heq]
      rw [hsub, ih k']
      have hlast : Fin.last n ≠ k := Ne.symm hk
      simp [hlast]

lemma hom_int_zpow {G : Type*} [Group G] (φ : G → Int)
    (h1 : φ 1 = 0) (hmul : ∀ a b, φ (a * b) = φ a + φ b) (g : G) (m : Int) :
    φ (g ^ m) = m * φ g := by
  have hinv : ∀ a, φ a⁻¹ = -φ a := by
    intro a
    have h0 := hmul a a⁻¹
    rw [mul_inv_cancel, h1] at h0
    omega
  have hnat : ∀ n : Nat, φ (g ^ n) = (n : Int) * φ g := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hmul, ih]
      push_cast
      ring
  cases m with
  | ofNat n =>
    have hof : Int.ofNat n = (n : Int) := rfl
    rw [hof, zpow_natCast]
    exact hnat n
  | negSucc n =>
    have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    rw [zpow_negSucc, hinv, hnat (n + 1), hneg]
    ring

lemma hom_int_finProd {G : Type*} [CommGroup G] (φ : G → Int)
    (h1 : φ 1 = 0) (hmul : ∀ a b, φ (a * b) = φ a + φ b) (n : Nat) (f : Fin n → G) :
    φ (finProd n f) = finSum n (fun i => φ (f i)) := by
  induction n with
  | zero => exact h1
  | succ n ih =>
    simp only [finProd, finSum, hmul, ih]

def freeKerToCoinv (d : Option Nat) (k l : Nat) (ω : FreeKer k l) : KerCoinv d k l :=
  finProd l fun j₁ =>
    finProd l fun j₂ =>
      finProd k fun i₁ =>
        finProd k fun i₂ =>
          if h : j₁.val < j₂.val ∧ i₁ ≠ i₂ then
            (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) ^ (ω ⟨(j₁, j₂), h.1⟩ ⟨(i₁, i₂), h.2⟩)
          else 1

lemma freeKerToCoinv_zero (d : Option Nat) (k l : Nat) :
    freeKerToCoinv d k l freeKerZero = 1 := by
  simp only [freeKerToCoinv, freeKerZero]
  have h4 : ∀ j₁ j₂ i₁ i₂,
      (if h : j₁.val < j₂.val ∧ i₁ ≠ i₂ then
        (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) ^ (0 : Int) else 1) = 1 := by
    intro j₁ j₂ i₁ i₂
    split_ifs <;> simp
  simp [h4, finProd_one]

lemma freeKerToCoinv_add (d : Option Nat) (k l : Nat) (a b : FreeKer k l) :
    freeKerToCoinv d k l (freeKerAdd a b) =
    freeKerToCoinv d k l a * freeKerToCoinv d k l b := by
  simp only [freeKerToCoinv, freeKerAdd]
  have h4 : ∀ j₁ j₂ i₁ i₂,
      (if h : j₁.val < j₂.val ∧ i₁ ≠ i₂ then
        (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) ^
          (a ⟨(j₁, j₂), h.1⟩ ⟨(i₁, i₂), h.2⟩ + b ⟨(j₁, j₂), h.1⟩ ⟨(i₁, i₂), h.2⟩)
      else 1) =
      (if h : j₁.val < j₂.val ∧ i₁ ≠ i₂ then
        (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) ^ (a ⟨(j₁, j₂), h.1⟩ ⟨(i₁, i₂), h.2⟩) else 1) *
      (if h : j₁.val < j₂.val ∧ i₁ ≠ i₂ then
        (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) ^ (b ⟨(j₁, j₂), h.1⟩ ⟨(i₁, i₂), h.2⟩) else 1) := by
    intro j₁ j₂ i₁ i₂
    split_ifs with h
    · exact zpow_add _ _ _
    · simp
  simp_rw [h4, finProd_mul]

lemma freeKerToCoinv_neg (d : Option Nat) (k l : Nat) (a : FreeKer k l) :
    freeKerToCoinv d k l (fun p q => -a p q) = (freeKerToCoinv d k l a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← freeKerToCoinv_add]
  have hzero : freeKerAdd (fun p q => -a p q) a = freeKerZero := by
    funext p q; simp [freeKerAdd, freeKerZero]
  rw [hzero, freeKerToCoinv_zero]

lemma freeKerToCoinv_basis (d : Option Nat) (k l : Nat)
    (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l) (hj : j₁.val < j₂.val) :
    freeKerToCoinv d k l (freeKerBasis j₁ j₂ i₁ i₂) = kerCoinvGen d k l i₁ i₂ hi j₁ j₂ := by
  simp only [freeKerToCoinv, freeKerBasis]
  have h4 : ∀ a₁ : Fin l, ∀ a₂ : Fin l, ∀ b₁ : Fin k, ∀ b₂ : Fin k,
      (if h : a₁.val < a₂.val ∧ b₁ ≠ b₂ then
        (kerCoinvGen d k l b₁ b₂ h.2 a₁ a₂) ^
          (if (a₁, a₂) = (j₁, j₂) ∧ (b₁, b₂) = (i₁, i₂) then (1 : Int) else 0)
      else 1) =
      if a₁ = j₁ then
        if a₂ = j₂ then
          if b₁ = i₁ then
            if b₂ = i₂ then kerCoinvGen d k l i₁ i₂ hi j₁ j₂ else 1
          else 1
        else 1
      else 1 := by
    intro a₁ a₂ b₁ b₂
    split_ifs with h1 h2 h3 h4 h5 <;> simp_all
  simp_rw [h4]
  have step1 : ∀ a₁ a₂ b₁,
      finProd k (fun b₂ =>
        if a₁ = j₁ then if a₂ = j₂ then if b₁ = i₁ then
          if b₂ = i₂ then kerCoinvGen d k l i₁ i₂ hi j₁ j₂ else 1
        else 1 else 1 else 1) =
      if a₁ = j₁ then if a₂ = j₂ then if b₁ = i₁ then
        kerCoinvGen d k l i₁ i₂ hi j₁ j₂
      else 1 else 1 else 1 := by
    intro a₁ a₂ b₁
    split_ifs
    · exact finProd_single k i₂ _
    · exact finProd_one k
    · exact finProd_one k
    · exact finProd_one k
  simp_rw [step1]
  have step2 : ∀ a₁ a₂,
      finProd k (fun b₁ =>
        if a₁ = j₁ then if a₂ = j₂ then if b₁ = i₁ then
          kerCoinvGen d k l i₁ i₂ hi j₁ j₂
        else 1 else 1 else 1) =
      if a₁ = j₁ then if a₂ = j₂ then
        kerCoinvGen d k l i₁ i₂ hi j₁ j₂
      else 1 else 1 := by
    intro a₁ a₂
    split_ifs
    · exact finProd_single k i₁ _
    · exact finProd_one k
    · exact finProd_one k
  simp_rw [step2]
  have step3 : ∀ a₁,
      finProd l (fun a₂ =>
        if a₁ = j₁ then if a₂ = j₂ then
          kerCoinvGen d k l i₁ i₂ hi j₁ j₂
        else 1 else 1) =
      if a₁ = j₁ then kerCoinvGen d k l i₁ i₂ hi j₁ j₂ else 1 := by
    intro a₁
    split_ifs
    · exact finProd_single l j₂ _
    · exact finProd_one l
  simp_rw [step3]
  exact finProd_single l j₁ _

lemma theta_neg (d : Option Nat) (hd : ValidVariety d) (k l : Nat) (u : KerCanon d k l) :
    theta d hd k l (kerToCoinv d k l u⁻¹) =
    fun p q => -(theta d hd k l (kerToCoinv d k l u) p q) := by
  funext p q
  have h1 := theta_mul d hd k l u u⁻¹
  have hmul : (⟨u.val * u⁻¹.val, (u * u⁻¹).property⟩ : KerCanon d k l) = ⟨1, map_one _⟩ := by
    apply kerCanon_ext; exact mul_inv_cancel u.val
  have h1' : theta d hd k l (kerToCoinv d k l ⟨u.val * u⁻¹.val, (u * u⁻¹).property⟩) =
      freeKerAdd (theta d hd k l (kerToCoinv d k l u)) (theta d hd k l (kerToCoinv d k l u⁻¹)) := h1
  rw [hmul, theta_one] at h1'
  have h0 := congrArg (fun f : FreeKer k l => f p q) h1'
  simp only [freeKerAdd, freeKerZero] at h0
  omega

lemma theta_eq_on_inOffDiag (d : Option Nat) (hd : ValidVariety d) (k l : Nat)
    (θ' : KerCoinv d k l → FreeKer k l)
    (hmul : ∀ u v : KerCanon d k l,
      θ' (kerToCoinv d k l ⟨u.val * v.val, by simp [u.property, v.property]⟩) =
      freeKerAdd (θ' (kerToCoinv d k l u)) (θ' (kerToCoinv d k l v)))
    (hone : θ' (kerToCoinv d k l ⟨1, map_one _⟩) = freeKerZero)
    (hgen : ∀ (i₁ i₂ : Fin k) (hi : i₁ ≠ i₂) (j₁ j₂ : Fin l), j₁.val < j₂.val →
      θ' (kerCoinvGen d k l i₁ i₂ hi j₁ j₂) = freeKerBasis j₁ j₂ i₁ i₂)
    {g : SrcGroup d k l} (hg : InOffDiagNormGen d k l g) :
    θ' (kerToCoinv d k l ⟨g, canonMap_of_inOffDiag d k l hg⟩) =
    theta d hd k l (kerToCoinv d k l ⟨g, canonMap_of_inOffDiag d k l hg⟩) := by
  induction hg with
  | one =>
    rw [hone, theta_one]
  | gen_conj g₀ i₁ i₂ hi j₁ j₂ hj =>
    have hconj1 : kerToCoinv d k l ⟨g₀ * gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂) * g₀⁻¹,
        canonMap_of_inOffDiag d k l (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj)⟩ =
        kerCoinvGen d k l i₁ i₂ hi j₁ j₂ :=
      kerToCoinv_conj d k l g₀ (offDiagCommKer d k l i₁ i₂ hi j₁ j₂) _
    rw [hconj1, hgen i₁ i₂ hi j₁ j₂ hj, theta_gen d hd k l i₁ i₂ hi j₁ j₂ hj]
  | mul ha hb iha ihb =>
    rename_i a b
    let u : KerCanon d k l := ⟨a, canonMap_of_inOffDiag d k l ha⟩
    let v : KerCanon d k l := ⟨b, canonMap_of_inOffDiag d k l hb⟩
    have hu : θ' (kerToCoinv d k l ⟨u.val * v.val, _⟩) =
        freeKerAdd (θ' (kerToCoinv d k l u)) (θ' (kerToCoinv d k l v)) := hmul u v
    have hv : theta d hd k l (kerToCoinv d k l ⟨u.val * v.val, _⟩) =
        freeKerAdd (theta d hd k l (kerToCoinv d k l u)) (theta d hd k l (kerToCoinv d k l v)) :=
      theta_mul d hd k l u v
    change θ' (kerToCoinv d k l ⟨u.val * v.val, _⟩) =
      theta d hd k l (kerToCoinv d k l ⟨u.val * v.val, _⟩)
    rw [hu, hv, iha, ihb]
  | inv ha iha =>
    rename_i a
    let u : KerCanon d k l := ⟨a, canonMap_of_inOffDiag d k l ha⟩
    have h1 : θ' (kerToCoinv d k l ⟨u.val * u⁻¹.val, (u * u⁻¹).property⟩) =
        freeKerAdd (θ' (kerToCoinv d k l u)) (θ' (kerToCoinv d k l u⁻¹)) := by
      have hm := hmul u u⁻¹
      exact hm
    have h2 : (⟨u.val * u⁻¹.val, (u * u⁻¹).property⟩ : KerCanon d k l) = ⟨1, map_one _⟩ := by
      apply kerCanon_ext; exact mul_inv_cancel u.val
    rw [h2, hone] at h1
    funext p q
    have hpq := congrArg (fun f : FreeKer k l => f p q) h1
    simp only [freeKerZero, freeKerAdd] at hpq
    have htneg := congrArg (fun f : FreeKer k l => f p q) (theta_neg d hd k l u)
    have hiha := congrArg (fun f : FreeKer k l => f p q) iha
    have hneg' : θ' (kerToCoinv d k l u⁻¹) p q = -(θ' (kerToCoinv d k l u) p q) := by
      change (0 : Int) = θ' (kerToCoinv d k l u) p q + θ' (kerToCoinv d k l u⁻¹) p q at hpq
      omega
    change θ' (kerToCoinv d k l u⁻¹) p q = theta d hd k l (kerToCoinv d k l u⁻¹) p q
    rw [htneg, hneg', hiha]

lemma theta_left_inv (d : Option Nat) (hd : ValidVariety d) (k l : Nat) (x : KerCoinv d k l) :
    freeKerToCoinv d k l (theta d hd k l x) = x := by
  refine Quot.inductionOn x (fun z => ?_)
  have hg := inOffDiag_of_canonMap d k l z.property
  have hrec : ∀ {g : SrcGroup d k l} (hg' : InOffDiagNormGen d k l g),
      freeKerToCoinv d k l (theta d hd k l (kerToCoinv d k l ⟨g, canonMap_of_inOffDiag d k l hg'⟩)) =
      kerToCoinv d k l ⟨g, canonMap_of_inOffDiag d k l hg'⟩ := by
    intro g hg'
    induction hg' with
    | one =>
      rw [theta_one, freeKerToCoinv_zero]
      rfl
    | gen_conj g₀ i₁ i₂ hi j₁ j₂ hj =>
      have hconj : kerToCoinv d k l ⟨g₀ * gcomm (srcGen d k l i₁ j₁) (srcGen d k l i₂ j₂) * g₀⁻¹,
          canonMap_of_inOffDiag d k l (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj)⟩ =
          kerCoinvGen d k l i₁ i₂ hi j₁ j₂ :=
        kerToCoinv_conj d k l g₀ (offDiagCommKer d k l i₁ i₂ hi j₁ j₂) _
      rw [hconj, theta_gen d hd k l i₁ i₂ hi j₁ j₂ hj, freeKerToCoinv_basis d k l i₁ i₂ hi j₁ j₂ hj]
    | mul ha hb iha ihb =>
      rename_i a b
      let u : KerCanon d k l := ⟨a, canonMap_of_inOffDiag d k l ha⟩
      let v : KerCanon d k l := ⟨b, canonMap_of_inOffDiag d k l hb⟩
      change freeKerToCoinv d k l (theta d hd k l (kerToCoinv d k l ⟨u.val * v.val, _⟩)) =
        kerToCoinv d k l ⟨u.val * v.val, _⟩
      rw [theta_mul, freeKerToCoinv_add, iha, ihb]
      rfl
    | inv ha iha =>
      rename_i a
      let u : KerCanon d k l := ⟨a, canonMap_of_inOffDiag d k l ha⟩
      change freeKerToCoinv d k l (theta d hd k l (kerToCoinv d k l u⁻¹)) =
        kerToCoinv d k l u⁻¹
      rw [theta_neg, freeKerToCoinv_neg, iha, kerToCoinv_inv]
  exact hrec hg

lemma theta_right_inv (d : Option Nat) (hd : ValidVariety d) (k l : Nat) (ω : FreeKer k l) :
    theta d hd k l (freeKerToCoinv d k l ω) = ω := by
  funext p q
  let φ : KerCoinv d k l → Int := fun x => theta d hd k l x p q
  have h1 : φ 1 = 0 := by
    change theta d hd k l (kerToCoinv d k l ⟨1, map_one _⟩) p q = 0
    rw [theta_one]; rfl
  have hmul : ∀ a b : KerCoinv d k l, φ (a * b) = φ a + φ b := by
    intro a b
    refine Quot.inductionOn a (fun u => Quot.inductionOn b (fun v => ?_))
    change theta d hd k l (kerToCoinv d k l ⟨u.val * v.val, by simp [u.property, v.property]⟩) p q =
      theta d hd k l (kerToCoinv d k l u) p q + theta d hd k l (kerToCoinv d k l v) p q
    rw [theta_mul]
    rfl
  change φ (freeKerToCoinv d k l ω) = ω p q
  simp only [freeKerToCoinv]
  rw [hom_int_finProd φ h1 hmul]
  have s1 : (fun j₁ : Fin l => φ (finProd l fun j₂ => finProd k fun i₁ => finProd k fun i₂ =>
      if h : j₁.val < j₂.val ∧ i₁ ≠ i₂ then
        (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) ^ (ω ⟨(j₁, j₂), h.1⟩ ⟨(i₁, i₂), h.2⟩)
      else 1)) =
      (fun j₁ : Fin l => if j₁ = p.val.1 then ω p q else 0) := by
    funext j₁
    rw [hom_int_finProd φ h1 hmul]
    have s2 : (fun j₂ : Fin l => φ (finProd k fun i₁ => finProd k fun i₂ =>
        if h : j₁.val < j₂.val ∧ i₁ ≠ i₂ then
          (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) ^ (ω ⟨(j₁, j₂), h.1⟩ ⟨(i₁, i₂), h.2⟩)
        else 1)) =
        (fun j₂ : Fin l => if j₂ = p.val.2 then (if j₁ = p.val.1 then ω p q else 0) else 0) := by
      funext j₂
      rw [hom_int_finProd φ h1 hmul]
      have s3 : (fun i₁ : Fin k => φ (finProd k fun i₂ =>
          if h : j₁.val < j₂.val ∧ i₁ ≠ i₂ then
            (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) ^ (ω ⟨(j₁, j₂), h.1⟩ ⟨(i₁, i₂), h.2⟩)
          else 1)) =
          (fun i₁ : Fin k => if i₁ = q.val.1 then
            (if j₂ = p.val.2 then if j₁ = p.val.1 then ω p q else 0 else 0) else 0) := by
        funext i₁
        rw [hom_int_finProd φ h1 hmul]
        have s4 : (fun i₂ : Fin k => φ (if h : j₁.val < j₂.val ∧ i₁ ≠ i₂ then
            (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) ^ (ω ⟨(j₁, j₂), h.1⟩ ⟨(i₁, i₂), h.2⟩) else 1)) =
            (fun i₂ : Fin k => if i₂ = q.val.2 then
              (if i₁ = q.val.1 then if j₂ = p.val.2 then if j₁ = p.val.1 then ω p q else 0
              else 0 else 0) else 0) := by
          funext i₂
          by_cases h : j₁.val < j₂.val ∧ i₁ ≠ i₂
          · rw [dif_pos h, hom_int_zpow φ h1 hmul]
            have hgen : φ (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) =
                if (j₁, j₂) = p.val ∧ (i₁, i₂) = q.val then 1 else 0 := by
              change theta d hd k l (kerCoinvGen d k l i₁ i₂ h.2 j₁ j₂) p q = _
              rw [theta_gen d hd k l i₁ i₂ h.2 j₁ j₂ h.1]
              simp only [freeKerBasis]
              by_cases hc : p.val = (j₁, j₂) ∧ q.val = (i₁, i₂)
              · rw [if_pos hc, if_pos ⟨hc.1.symm, hc.2.symm⟩]
              · have hc' : ¬ ((j₁, j₂) = p.val ∧ (i₁, i₂) = q.val) :=
                  fun h' => hc ⟨h'.1.symm, h'.2.symm⟩
                rw [if_neg hc, if_neg hc']
            rw [hgen]
            by_cases hm : (j₁, j₂) = p.val ∧ (i₁, i₂) = q.val
            · rw [if_pos hm, Int.mul_one]
              have hj1 : j₁ = p.val.1 := (Prod.ext_iff.mp hm.1).1
              have hj2 : j₂ = p.val.2 := (Prod.ext_iff.mp hm.1).2
              have hi1 : i₁ = q.val.1 := (Prod.ext_iff.mp hm.2).1
              have hi2 : i₂ = q.val.2 := (Prod.ext_iff.mp hm.2).2
              rw [if_pos hi2, if_pos hi1, if_pos hj2, if_pos hj1]
              have hp_eq : (⟨(j₁, j₂), h.1⟩ : StrictPair l) = p := Subtype.ext hm.1
              have hq_eq : (⟨(i₁, i₂), h.2⟩ : OffDiagPair k) = q := Subtype.ext hm.2
              rw [hp_eq, hq_eq]
            · rw [if_neg hm, Int.mul_zero]
              by_cases hi2 : i₂ = q.val.2
              · rw [if_pos hi2]
                by_cases hi1 : i₁ = q.val.1
                · rw [if_pos hi1]
                  by_cases hj2 : j₂ = p.val.2
                  · rw [if_pos hj2]
                    by_cases hj1 : j₁ = p.val.1
                    · exfalso; exact hm ⟨Prod.ext hj1 hj2, Prod.ext hi1 hi2⟩
                    · rw [if_neg hj1]
                  · rw [if_neg hj2]
                · rw [if_neg hi1]
              · rw [if_neg hi2]
          · rw [dif_neg h, h1]
            split_ifs with h2 h1' hp2 hp1
            · subst h2 h1' hp2 hp1
              exfalso
              exact h ⟨p.property, q.property⟩
            · rfl
            · rfl
            · rfl
            · rfl
        rw [s4, finSum_single]
      rw [s3, finSum_single]
    rw [s2, finSum_single]
  rw [s1, finSum_single]

lemma theta_bijective (d : Option Nat) (hd : ValidVariety d) (k l : Nat) :
    Function.Bijective (theta d hd k l) := by
  constructor
  · intro x y h
    have hx := theta_left_inv d hd k l x
    have hy := theta_left_inv d hd k l y
    rw [← hx, ← hy, h]
  · intro ω
    exact ⟨freeKerToCoinv d k l ω, theta_right_inv d hd k l ω⟩

/-! ## Row and Column Functoriality -/

lemma rowAddSrc_pgen (d : Option Nat) {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂)
    (i : Fin k₁) (j : Fin l) :
    rowAddSrc d f (srcGen d k₁ l i j) = srcGen d k₂ l (f i) j := by
  rw [srcGen, rowAddSrc, presentMapOpt_pgen]
  rfl

lemma rowDelSrc_pgen (d : Option Nat) {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂)
    (i : Fin k₂) (j : Fin l) :
    rowDelSrc d f (srcGen d k₂ l i j) =
      if h : ∃ a : Fin k₁, f a = i then srcGen d k₁ l h.choose j else 1 := by
  rw [srcGen, rowDelSrc, presentMapOpt_pgen]
  by_cases h : ∃ a : Fin k₁, f a = i <;> simp [h, srcGen]

lemma colAddSrc_pgen (d : Option Nat) {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (i : Fin k) (j : Fin l₁) :
    colAddSrc d g (srcGen d k l₁ i j) = srcGen d k l₂ i (g j) := by
  rw [srcGen, colAddSrc, presentMapOpt_pgen]
  rfl

lemma colDelSrc_pgen (d : Option Nat) {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (i : Fin k) (j : Fin l₂) :
    colDelSrc d g (srcGen d k l₂ i j) =
      if h : ∃ b : Fin l₁, g b = j then srcGen d k l₁ i h.choose else 1 := by
  rw [srcGen, colDelSrc, presentMapOpt_pgen]
  by_cases h : ∃ b : Fin l₁, g b = j <;> simp [h, srcGen]

lemma rowDel_rowAdd (d : Option Nat) {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂)
    (hf : Function.Injective f) (x : SrcGroup d k₁ l) :
    rowDelSrc d f (rowAddSrc d f x) = x := by
  have hcomp : (rowDelSrc d f).comp (rowAddSrc d f) = MonoidHom.id (SrcGroup d k₁ l) := by
    apply presentGroup_hom_ext
    intro p
    rcases p with ⟨i, j⟩
    change rowDelSrc d f (rowAddSrc d f (srcGen d k₁ l i j)) = srcGen d k₁ l i j
    rw [rowAddSrc_pgen, rowDelSrc_pgen]
    have hex : ∃ a : Fin k₁, f a = f i := ⟨i, rfl⟩
    rw [dif_pos hex]
    rw [hf hex.choose_spec]
  exact congrArg (fun φ : SrcGroup d k₁ l →* SrcGroup d k₁ l => φ x) hcomp

lemma colDel_colAdd (d : Option Nat) {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val)
    (x : SrcGroup d k l₁) :
    colDelSrc d g (colAddSrc d g x) = x := by
  have hg_inj : Function.Injective g := by
    intro a b hab
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · have h1 := hg a b hlt
      rw [hab] at h1
      exact False.elim (Nat.lt_irrefl _ h1)
    · exact Fin.ext heq
    · have h1 := hg b a hgt
      rw [hab] at h1
      exact False.elim (Nat.lt_irrefl _ h1)
  have hcomp : (colDelSrc d g).comp (colAddSrc d g) = MonoidHom.id (SrcGroup d k l₁) := by
    apply presentGroup_hom_ext
    intro p
    rcases p with ⟨i, j⟩
    change colDelSrc d g (colAddSrc d g (srcGen d k l₁ i j)) = srcGen d k l₁ i j
    rw [colAddSrc_pgen, colDelSrc_pgen]
    have hex : ∃ b : Fin l₁, g b = g j := ⟨j, rfl⟩
    rw [dif_pos hex]
    rw [hg_inj hex.choose_spec]
  exact congrArg (fun φ : SrcGroup d k l₁ →* SrcGroup d k l₁ => φ x) hcomp

lemma inOffDiag_rowAdd (d : Option Nat) {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂)
    (hf : Function.Injective f) {x : SrcGroup d k₁ l} (hx : InOffDiagNormGen d k₁ l x) :
    InOffDiagNormGen d k₂ l (rowAddSrc d f x) := by
  induction hx with
  | one => rw [map_one]; exact InOffDiagNormGen.one
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    rw [map_mul, map_mul, map_inv]
    have hgc : rowAddSrc d f (gcomm (srcGen d k₁ l i₁ j₁) (srcGen d k₁ l i₂ j₂)) =
        gcomm (srcGen d k₂ l (f i₁) j₁) (srcGen d k₂ l (f i₂) j₂) := by
      simp [gcomm, rowAddSrc_pgen]
    rw [hgc]
    exact InOffDiagNormGen.gen_conj _ (f i₁) (f i₂) (fun h => hi (hf h)) j₁ j₂ hj
  | mul _ _ iha ihb => rw [map_mul]; exact InOffDiagNormGen.mul iha ihb
  | inv _ iha => rw [map_inv]; exact InOffDiagNormGen.inv iha

lemma inOffDiag_rowDel (d : Option Nat) {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂)
    {x : SrcGroup d k₂ l} (hx : InOffDiagNormGen d k₂ l x) :
    InOffDiagNormGen d k₁ l (rowDelSrc d f x) := by
  induction hx with
  | one => rw [map_one]; exact InOffDiagNormGen.one
  | gen_conj g i₁ i₂ hi j₁ j₂ hj =>
    rw [map_mul, map_mul, map_inv]
    have hgc : rowDelSrc d f (gcomm (srcGen d k₂ l i₁ j₁) (srcGen d k₂ l i₂ j₂)) =
        if h1 : ∃ a : Fin k₁, f a = i₁ then
          if h2 : ∃ b : Fin k₁, f b = i₂ then
            gcomm (srcGen d k₁ l h1.choose j₁) (srcGen d k₁ l h2.choose j₂)
          else 1
        else 1 := by
      simp only [gcomm, map_mul, map_inv, rowDelSrc_pgen]
      split_ifs <;> simp [mul_assoc]
    rw [hgc]
    split_ifs with h1 h2
    · have hne : h1.choose ≠ h2.choose := by
        intro heq
        apply hi
        rw [← h1.choose_spec, ← h2.choose_spec, heq]
      exact InOffDiagNormGen.gen_conj _ h1.choose h2.choose hne j₁ j₂ hj
    · simp [InOffDiagNormGen.one]
    · simp [InOffDiagNormGen.one]
  | mul _ _ iha ihb => rw [map_mul]; exact InOffDiagNormGen.mul iha ihb
  | inv _ iha => rw [map_inv]; exact InOffDiagNormGen.inv iha

lemma inOffDiag_colAdd (d : Option Nat) {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val)
    {x : SrcGroup d k l₁} (hx : InOffDiagNormGen d k l₁ x) :
    InOffDiagNormGen d k l₂ (colAddSrc d g x) := by
  induction hx with
  | one => rw [map_one]; exact InOffDiagNormGen.one
  | gen_conj g₀ i₁ i₂ hi j₁ j₂ hj =>
    rw [map_mul, map_mul, map_inv]
    have hgc : colAddSrc d g (gcomm (srcGen d k l₁ i₁ j₁) (srcGen d k l₁ i₂ j₂)) =
        gcomm (srcGen d k l₂ i₁ (g j₁)) (srcGen d k l₂ i₂ (g j₂)) := by
      simp [gcomm, colAddSrc_pgen]
    rw [hgc]
    exact InOffDiagNormGen.gen_conj _ i₁ i₂ hi (g j₁) (g j₂) (hg j₁ j₂ hj)
  | mul _ _ iha ihb => rw [map_mul]; exact InOffDiagNormGen.mul iha ihb
  | inv _ iha => rw [map_inv]; exact InOffDiagNormGen.inv iha

lemma inOffDiag_colDel (d : Option Nat) {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val)
    {x : SrcGroup d k l₂} (hx : InOffDiagNormGen d k l₂ x) :
    InOffDiagNormGen d k l₁ (colDelSrc d g x) := by
  induction hx with
  | one => rw [map_one]; exact InOffDiagNormGen.one
  | gen_conj g₀ i₁ i₂ hi j₁ j₂ hj =>
    rw [map_mul, map_mul, map_inv]
    have hgc : colDelSrc d g (gcomm (srcGen d k l₂ i₁ j₁) (srcGen d k l₂ i₂ j₂)) =
        if h1 : ∃ a : Fin l₁, g a = j₁ then
          if h2 : ∃ b : Fin l₁, g b = j₂ then
            gcomm (srcGen d k l₁ i₁ h1.choose) (srcGen d k l₁ i₂ h2.choose)
          else 1
        else 1 := by
      simp only [gcomm, map_mul, map_inv, colDelSrc_pgen]
      split_ifs <;> simp [mul_assoc]
    rw [hgc]
    split_ifs with h1 h2
    · have hlt : h1.choose.val < h2.choose.val := by
        by_contra hge
        have hle : h2.choose.val ≤ h1.choose.val := Nat.le_of_not_lt hge
        rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
        · have h' := hg h2.choose h1.choose hlt2
          rw [h2.choose_spec, h1.choose_spec] at h'
          omega
        · have heq' : h2.choose = h1.choose := Fin.ext heq2
          have h' : j₂ = j₁ := by rw [← h2.choose_spec, ← h1.choose_spec, heq']
          rw [h'] at hj
          exact Nat.lt_irrefl _ hj
      exact InOffDiagNormGen.gen_conj _ i₁ i₂ hi h1.choose h2.choose hlt
    · simp [InOffDiagNormGen.one]
    · simp [InOffDiagNormGen.one]
  | mul _ _ iha ihb => rw [map_mul]; exact InOffDiagNormGen.mul iha ihb
  | inv _ iha => rw [map_inv]; exact InOffDiagNormGen.inv iha

lemma freeKerRowPush_zero {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) :
    freeKerRowPush f (freeKerZero (k := k₁) (l := l)) = freeKerZero := by
  funext p q
  simp only [freeKerRowPush, freeKerZero]
  split_ifs <;> rfl

lemma freeKerRowPush_add {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) (a b : FreeKer k₁ l) :
    freeKerRowPush f (freeKerAdd a b) = freeKerAdd (freeKerRowPush f a) (freeKerRowPush f b) := by
  funext p q
  simp only [freeKerRowPush, freeKerAdd]
  split_ifs <;> simp

lemma freeKerRowPush_neg {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) (a : FreeKer k₁ l) :
    freeKerRowPush f (fun p q => -a p q) = fun p q => -(freeKerRowPush f a p q) := by
  funext p q
  simp only [freeKerRowPush]
  split_ifs <;> simp

lemma freeKerRowPush_basis {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) (hf : Function.Injective f)
    (j₁ j₂ : Fin l) (i₁ i₂ : Fin k₁) :
    freeKerRowPush f (freeKerBasis j₁ j₂ i₁ i₂) = freeKerBasis j₁ j₂ (f i₁) (f i₂) := by
  funext p q
  simp only [freeKerRowPush]
  by_cases h1 : ∃ a : Fin k₁, f a = q.val.1
  · rw [dif_pos h1]
    by_cases h2 : ∃ b : Fin k₁, f b = q.val.2
    · rw [dif_pos h2]
      dsimp only [freeKerBasis]
      by_cases hc1 : p.val = (j₁, j₂) ∧ (h1.choose, h2.choose) = (i₁, i₂)
      · rw [if_pos hc1]
        have hc1a : h1.choose = i₁ := (Prod.ext_iff.mp hc1.2).1
        have hc1b : h2.choose = i₂ := (Prod.ext_iff.mp hc1.2).2
        have hq1 : q.val.1 = f i₁ := by rw [← h1.choose_spec, hc1a]
        have hq2 : q.val.2 = f i₂ := by rw [← h2.choose_spec, hc1b]
        rw [if_pos ⟨hc1.1, Prod.ext hq1 hq2⟩]
      · rw [if_neg hc1, if_neg]
        intro hc2
        apply hc1
        have ha : h1.choose = i₁ := hf (h1.choose_spec.trans (Prod.ext_iff.mp hc2.2).1)
        have hb : h2.choose = i₂ := hf (h2.choose_spec.trans (Prod.ext_iff.mp hc2.2).2)
        exact ⟨hc2.1, Prod.ext ha hb⟩
    · rw [dif_neg h2]
      dsimp only [freeKerBasis]
      rw [if_neg]
      intro hc2
      exact h2 ⟨i₂, (Prod.ext_iff.mp hc2.2).2.symm⟩
  · rw [dif_neg h1]
    dsimp only [freeKerBasis]
    rw [if_neg]
    intro hc2
    exact h1 ⟨i₁, (Prod.ext_iff.mp hc2.2).1.symm⟩

lemma freeKerRowPull_zero {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) :
    freeKerRowPull f hf (freeKerZero (k := k₂) (l := l)) = freeKerZero := rfl

lemma freeKerRowPull_add {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) (hf : Function.Injective f)
    (a b : FreeKer k₂ l) :
    freeKerRowPull f hf (freeKerAdd a b) =
      freeKerAdd (freeKerRowPull f hf a) (freeKerRowPull f hf b) := rfl

lemma freeKerRowPull_neg {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) (hf : Function.Injective f)
    (a : FreeKer k₂ l) :
    freeKerRowPull f hf (fun p q => -a p q) = fun p q => -(freeKerRowPull f hf a p q) := rfl

lemma freeKerRowPull_basis {k₁ k₂ l : Nat} (f : Fin k₁ → Fin k₂) (hf : Function.Injective f)
    (j₁ j₂ : Fin l) (i₁ i₂ : Fin k₂) :
    freeKerRowPull f hf (freeKerBasis j₁ j₂ i₁ i₂) =
      if h1 : ∃ a : Fin k₁, f a = i₁ then
        if h2 : ∃ b : Fin k₁, f b = i₂ then
          freeKerBasis j₁ j₂ h1.choose h2.choose
        else freeKerZero
      else freeKerZero := by
  funext p q
  simp only [freeKerRowPull]
  by_cases h1 : ∃ a : Fin k₁, f a = i₁
  · rw [dif_pos h1]
    by_cases h2 : ∃ b : Fin k₁, f b = i₂
    · rw [dif_pos h2]
      dsimp only [freeKerBasis]
      by_cases hc1 : p.val = (j₁, j₂) ∧ (f q.val.1, f q.val.2) = (i₁, i₂)
      · rw [if_pos hc1]
        have hq1 : q.val.1 = h1.choose := hf ((Prod.ext_iff.mp hc1.2).1.trans h1.choose_spec.symm)
        have hq2 : q.val.2 = h2.choose := hf ((Prod.ext_iff.mp hc1.2).2.trans h2.choose_spec.symm)
        rw [if_pos ⟨hc1.1, Prod.ext hq1 hq2⟩]
      · rw [if_neg hc1, if_neg]
        intro hc2
        apply hc1
        have hq1 : f q.val.1 = i₁ := by rw [(Prod.ext_iff.mp hc2.2).1, h1.choose_spec]
        have hq2 : f q.val.2 = i₂ := by rw [(Prod.ext_iff.mp hc2.2).2, h2.choose_spec]
        exact ⟨hc2.1, Prod.ext hq1 hq2⟩
    · rw [dif_neg h2]
      dsimp only [freeKerBasis, freeKerZero]
      rw [if_neg]
      intro hc1
      exact h2 ⟨q.val.2, (Prod.ext_iff.mp hc1.2).2⟩
  · rw [dif_neg h1]
    dsimp only [freeKerBasis, freeKerZero]
    rw [if_neg]
    intro hc1
    exact h1 ⟨q.val.1, (Prod.ext_iff.mp hc1.2).1⟩

lemma freeKerColPush_zero {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂) :
    freeKerColPush g (freeKerZero (k := k) (l := l₁)) = freeKerZero := by
  funext p q
  simp only [freeKerColPush, freeKerZero]
  split_ifs <;> rfl

lemma freeKerColPush_add {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂) (a b : FreeKer k l₁) :
    freeKerColPush g (freeKerAdd a b) = freeKerAdd (freeKerColPush g a) (freeKerColPush g b) := by
  funext p q
  simp only [freeKerColPush, freeKerAdd]
  split_ifs <;> simp

lemma freeKerColPush_neg {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂) (a : FreeKer k l₁) :
    freeKerColPush g (fun p q => -a p q) = fun p q => -(freeKerColPush g a p q) := by
  funext p q
  simp only [freeKerColPush]
  split_ifs <;> simp

lemma freeKerColPush_basis {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val)
    (j₁ j₂ : Fin l₁) (hj : j₁.val < j₂.val) (i₁ i₂ : Fin k) :
    freeKerColPush g (freeKerBasis j₁ j₂ i₁ i₂) = freeKerBasis (g j₁) (g j₂) i₁ i₂ := by
  have hg_inj : Function.Injective g := by
    intro a b hab
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · have h' := hg a b hlt; rw [hab] at h'; exact False.elim (Nat.lt_irrefl _ h')
    · exact Fin.ext heq
    · have h' := hg b a hgt; rw [hab] at h'; exact False.elim (Nat.lt_irrefl _ h')
  funext p q
  simp only [freeKerColPush, freeKerBasis]
  by_cases h1 : ∃ a : Fin l₁, g a = p.val.1
  · rw [dif_pos h1]
    by_cases h2 : ∃ b : Fin l₁, g b = p.val.2
    · rw [dif_pos h2]
      by_cases hlt : h1.choose.val < h2.choose.val
      · rw [dif_pos hlt]
        by_cases hc1 : (h1.choose, h2.choose) = (j₁, j₂) ∧ q.val = (i₁, i₂)
        · rw [if_pos hc1]
          have hc1a : h1.choose = j₁ := (Prod.ext_iff.mp hc1.1).1
          have hc1b : h2.choose = j₂ := (Prod.ext_iff.mp hc1.1).2
          have hp1 : p.val.1 = g j₁ := by rw [← h1.choose_spec, hc1a]
          have hp2 : p.val.2 = g j₂ := by rw [← h2.choose_spec, hc1b]
          rw [if_pos ⟨Prod.ext hp1 hp2, hc1.2⟩]
        · rw [if_neg hc1, if_neg]
          intro hc2
          apply hc1
          have ha : h1.choose = j₁ := hg_inj (h1.choose_spec.trans (Prod.ext_iff.mp hc2.1).1)
          have hb : h2.choose = j₂ := hg_inj (h2.choose_spec.trans (Prod.ext_iff.mp hc2.1).2)
          exact ⟨Prod.ext ha hb, hc2.2⟩
      · rw [dif_neg hlt, if_neg]
        intro hc2
        apply hlt
        have ha : h1.choose = j₁ := hg_inj (h1.choose_spec.trans (Prod.ext_iff.mp hc2.1).1)
        have hb : h2.choose = j₂ := hg_inj (h2.choose_spec.trans (Prod.ext_iff.mp hc2.1).2)
        rw [ha, hb]
        exact hj
    · rw [dif_neg h2, if_neg]
      intro hc2
      exact h2 ⟨j₂, (Prod.ext_iff.mp hc2.1).2.symm⟩
  · rw [dif_neg h1, if_neg]
    intro hc2
    exact h1 ⟨j₁, (Prod.ext_iff.mp hc2.1).1.symm⟩

lemma freeKerColPull_zero {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val) :
    freeKerColPull g hg (freeKerZero (k := k) (l := l₂)) = freeKerZero := rfl

lemma freeKerColPull_add {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val) (a b : FreeKer k l₂) :
    freeKerColPull g hg (freeKerAdd a b) =
      freeKerAdd (freeKerColPull g hg a) (freeKerColPull g hg b) := rfl

lemma freeKerColPull_neg {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val) (a : FreeKer k l₂) :
    freeKerColPull g hg (fun p q => -a p q) = fun p q => -(freeKerColPull g hg a p q) := rfl

lemma freeKerColPull_basis {k l₁ l₂ : Nat} (g : Fin l₁ → Fin l₂)
    (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val)
    (j₁ j₂ : Fin l₂) (i₁ i₂ : Fin k) :
    freeKerColPull g hg (freeKerBasis j₁ j₂ i₁ i₂) =
      if h1 : ∃ a : Fin l₁, g a = j₁ then
        if h2 : ∃ b : Fin l₁, g b = j₂ then
          freeKerBasis h1.choose h2.choose i₁ i₂
        else freeKerZero
      else freeKerZero := by
  have hg_inj : Function.Injective g := by
    intro a b hab
    rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
    · have h' := hg a b hlt; rw [hab] at h'; exact False.elim (Nat.lt_irrefl _ h')
    · exact Fin.ext heq
    · have h' := hg b a hgt; rw [hab] at h'; exact False.elim (Nat.lt_irrefl _ h')
  funext p q
  simp only [freeKerColPull]
  by_cases h1 : ∃ a : Fin l₁, g a = j₁
  · rw [dif_pos h1]
    by_cases h2 : ∃ b : Fin l₁, g b = j₂
    · rw [dif_pos h2]
      dsimp only [freeKerBasis]
      by_cases hc1 : (g p.val.1, g p.val.2) = (j₁, j₂) ∧ q.val = (i₁, i₂)
      · rw [if_pos hc1]
        have hp1 : p.val.1 = h1.choose := hg_inj ((Prod.ext_iff.mp hc1.1).1.trans h1.choose_spec.symm)
        have hp2 : p.val.2 = h2.choose := hg_inj ((Prod.ext_iff.mp hc1.1).2.trans h2.choose_spec.symm)
        rw [if_pos ⟨Prod.ext hp1 hp2, hc1.2⟩]
      · rw [if_neg hc1, if_neg]
        intro hc2
        apply hc1
        have hp1 : g p.val.1 = j₁ := by rw [(Prod.ext_iff.mp hc2.1).1, h1.choose_spec]
        have hp2 : g p.val.2 = j₂ := by rw [(Prod.ext_iff.mp hc2.1).2, h2.choose_spec]
        exact ⟨Prod.ext hp1 hp2, hc2.2⟩
    · rw [dif_neg h2]
      dsimp only [freeKerBasis, freeKerZero]
      rw [if_neg]
      intro hc1
      exact h2 ⟨p.val.2, (Prod.ext_iff.mp hc1.1).2⟩
  · rw [dif_neg h1]
    dsimp only [freeKerBasis, freeKerZero]
    rw [if_neg]
    intro hc1
    exact h1 ⟨p.val.1, (Prod.ext_iff.mp hc1.1).1⟩

lemma theta_rowAdd (d : Option Nat) (hd : ValidVariety d) {k₁ k₂ l : Nat}
    (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (z : KerCanon d k₁ l) :
    ∃ hz : canonMap d k₂ l (rowAddSrc d f z.val) = 1,
      theta d hd k₂ l (kerToCoinv d k₂ l ⟨rowAddSrc d f z.val, hz⟩) =
      freeKerRowPush f (theta d hd k₁ l (kerToCoinv d k₁ l z)) := by
  have hz_orig := inOffDiag_of_canonMap d k₁ l z.property
  have hz_push := inOffDiag_rowAdd d f hf hz_orig
  refine ⟨canonMap_of_inOffDiag d k₂ l hz_push, ?_⟩
  have hrec : ∀ {g : SrcGroup d k₁ l} (hg : InOffDiagNormGen d k₁ l g),
      theta d hd k₂ l (kerToCoinv d k₂ l ⟨rowAddSrc d f g,
        canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf hg)⟩) =
      freeKerRowPush f (theta d hd k₁ l (kerToCoinv d k₁ l ⟨g, canonMap_of_inOffDiag d k₁ l hg⟩)) := by
    intro g hg
    induction hg with
    | one =>
      have hone : (⟨rowAddSrc d f 1, canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf InOffDiagNormGen.one)⟩ :
          KerCanon d k₂ l) = ⟨1, map_one _⟩ := kerCanon_ext (map_one _)
      rw [hone, theta_one, theta_one, freeKerRowPush_zero]
    | gen_conj g₀ i₁ i₂ hi j₁ j₂ hj =>
      have hconj1 : kerToCoinv d k₁ l ⟨g₀ * gcomm (srcGen d k₁ l i₁ j₁) (srcGen d k₁ l i₂ j₂) * g₀⁻¹,
          canonMap_of_inOffDiag d k₁ l (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj)⟩ =
          kerCoinvGen d k₁ l i₁ i₂ hi j₁ j₂ :=
        kerToCoinv_conj d k₁ l g₀ (offDiagCommKer d k₁ l i₁ i₂ hi j₁ j₂) _
      rw [hconj1, theta_gen d hd k₁ l i₁ i₂ hi j₁ j₂ hj, freeKerRowPush_basis f hf]
      have hgc : rowAddSrc d f (g₀ * gcomm (srcGen d k₁ l i₁ j₁) (srcGen d k₁ l i₂ j₂) * g₀⁻¹) =
          (rowAddSrc d f g₀) * gcomm (srcGen d k₂ l (f i₁) j₁) (srcGen d k₂ l (f i₂) j₂) *
          (rowAddSrc d f g₀)⁻¹ := by
        simp [gcomm, rowAddSrc_pgen]
      have hsub : (⟨rowAddSrc d f (g₀ * gcomm (srcGen d k₁ l i₁ j₁) (srcGen d k₁ l i₂ j₂) * g₀⁻¹),
          canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :
          KerCanon d k₂ l) =
          ⟨(rowAddSrc d f g₀) * gcomm (srcGen d k₂ l (f i₁) j₁) (srcGen d k₂ l (f i₂) j₂) *
          (rowAddSrc d f g₀)⁻¹, by rw [← hgc]; exact canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :=
        kerCanon_ext hgc
      rw [hsub]
      have hne : f i₁ ≠ f i₂ := fun h => hi (hf h)
      have hconj2 : kerToCoinv d k₂ l ⟨(rowAddSrc d f g₀) *
          gcomm (srcGen d k₂ l (f i₁) j₁) (srcGen d k₂ l (f i₂) j₂) * (rowAddSrc d f g₀)⁻¹,
          by rw [← hgc]; exact canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ =
          kerCoinvGen d k₂ l (f i₁) (f i₂) hne j₁ j₂ :=
        kerToCoinv_conj d k₂ l (rowAddSrc d f g₀) (offDiagCommKer d k₂ l (f i₁) (f i₂) hne j₁ j₂) _
      rw [hconj2, theta_gen d hd k₂ l (f i₁) (f i₂) hne j₁ j₂ hj]
    | mul ha hb iha ihb =>
      rename_i a b
      let u₁ : KerCanon d k₁ l := ⟨a, canonMap_of_inOffDiag d k₁ l ha⟩
      let v₁ : KerCanon d k₁ l := ⟨b, canonMap_of_inOffDiag d k₁ l hb⟩
      let u₂ : KerCanon d k₂ l := ⟨rowAddSrc d f a, canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf ha)⟩
      let v₂ : KerCanon d k₂ l := ⟨rowAddSrc d f b, canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf hb)⟩
      have heq1 : (⟨a * b, canonMap_of_inOffDiag d k₁ l (InOffDiagNormGen.mul ha hb)⟩ : KerCanon d k₁ l) =
          ⟨u₁.val * v₁.val, by simp [u₁.property, v₁.property]⟩ := rfl
      have heq2 : (⟨rowAddSrc d f (a * b), canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf (InOffDiagNormGen.mul ha hb))⟩ :
          KerCanon d k₂ l) = ⟨u₂.val * v₂.val, by simp [u₂.property, v₂.property]⟩ :=
        kerCanon_ext (map_mul _ a b)
      rw [heq1, heq2, theta_mul, theta_mul, freeKerRowPush_add, iha, ihb]
    | inv ha iha =>
      rename_i a
      let u₁ : KerCanon d k₁ l := ⟨a, canonMap_of_inOffDiag d k₁ l ha⟩
      let u₂ : KerCanon d k₂ l := ⟨rowAddSrc d f a, canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf ha)⟩
      have heq1 : (⟨a⁻¹, canonMap_of_inOffDiag d k₁ l (InOffDiagNormGen.inv ha)⟩ : KerCanon d k₁ l) = u₁⁻¹ := rfl
      have heq2 : (⟨rowAddSrc d f a⁻¹, canonMap_of_inOffDiag d k₂ l (inOffDiag_rowAdd d f hf (InOffDiagNormGen.inv ha))⟩ :
          KerCanon d k₂ l) = u₂⁻¹ := kerCanon_ext (map_inv _ a)
      rw [heq1, heq2, theta_neg, theta_neg, freeKerRowPush_neg, iha]
  exact hrec hz_orig

lemma theta_rowDel (d : Option Nat) (hd : ValidVariety d) {k₁ k₂ l : Nat}
    (f : Fin k₁ → Fin k₂) (hf : Function.Injective f) (z : KerCanon d k₂ l) :
    ∃ hz : canonMap d k₁ l (rowDelSrc d f z.val) = 1,
      theta d hd k₁ l (kerToCoinv d k₁ l ⟨rowDelSrc d f z.val, hz⟩) =
      freeKerRowPull f hf (theta d hd k₂ l (kerToCoinv d k₂ l z)) := by
  have hz_orig := inOffDiag_of_canonMap d k₂ l z.property
  have hz_pull := inOffDiag_rowDel d f hz_orig
  refine ⟨canonMap_of_inOffDiag d k₁ l hz_pull, ?_⟩
  have hrec : ∀ {g : SrcGroup d k₂ l} (hg : InOffDiagNormGen d k₂ l g),
      theta d hd k₁ l (kerToCoinv d k₁ l ⟨rowDelSrc d f g,
        canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f hg)⟩) =
      freeKerRowPull f hf (theta d hd k₂ l (kerToCoinv d k₂ l ⟨g, canonMap_of_inOffDiag d k₂ l hg⟩)) := by
    intro g hg
    induction hg with
    | one =>
      have hone : (⟨rowDelSrc d f 1, canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f InOffDiagNormGen.one)⟩ :
          KerCanon d k₁ l) = ⟨1, map_one _⟩ := kerCanon_ext (map_one _)
      rw [hone, theta_one, theta_one, freeKerRowPull_zero]
    | gen_conj g₀ i₁ i₂ hi j₁ j₂ hj =>
      have hconj1 : kerToCoinv d k₂ l ⟨g₀ * gcomm (srcGen d k₂ l i₁ j₁) (srcGen d k₂ l i₂ j₂) * g₀⁻¹,
          canonMap_of_inOffDiag d k₂ l (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj)⟩ =
          kerCoinvGen d k₂ l i₁ i₂ hi j₁ j₂ :=
        kerToCoinv_conj d k₂ l g₀ (offDiagCommKer d k₂ l i₁ i₂ hi j₁ j₂) _
      rw [hconj1, theta_gen d hd k₂ l i₁ i₂ hi j₁ j₂ hj, freeKerRowPull_basis f hf]
      have hgc : rowDelSrc d f (gcomm (srcGen d k₂ l i₁ j₁) (srcGen d k₂ l i₂ j₂)) =
          if h1 : ∃ a : Fin k₁, f a = i₁ then
            if h2 : ∃ b : Fin k₁, f b = i₂ then
              gcomm (srcGen d k₁ l h1.choose j₁) (srcGen d k₁ l h2.choose j₂)
            else 1
          else 1 := by
        simp only [gcomm, map_mul, map_inv, rowDelSrc_pgen]
        split_ifs <;> simp [mul_assoc]
      by_cases h1 : ∃ a : Fin k₁, f a = i₁
      · by_cases h2 : ∃ b : Fin k₁, f b = i₂
        · rw [dif_pos h1, dif_pos h2]
          have hne : h1.choose ≠ h2.choose := fun heq => hi (by rw [← h1.choose_spec, ← h2.choose_spec, heq])
          have hgc' : rowDelSrc d f (g₀ * gcomm (srcGen d k₂ l i₁ j₁) (srcGen d k₂ l i₂ j₂) * g₀⁻¹) =
              (rowDelSrc d f g₀) * gcomm (srcGen d k₁ l h1.choose j₁) (srcGen d k₁ l h2.choose j₂) *
              (rowDelSrc d f g₀)⁻¹ := by
            rw [map_mul, map_mul, map_inv, hgc, dif_pos h1, dif_pos h2]
          have hsub : (⟨rowDelSrc d f (g₀ * gcomm (srcGen d k₂ l i₁ j₁) (srcGen d k₂ l i₂ j₂) * g₀⁻¹),
              canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :
              KerCanon d k₁ l) =
              ⟨(rowDelSrc d f g₀) * gcomm (srcGen d k₁ l h1.choose j₁) (srcGen d k₁ l h2.choose j₂) *
              (rowDelSrc d f g₀)⁻¹, by rw [← hgc']; exact canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :=
            kerCanon_ext hgc'
          have hconj2 : kerToCoinv d k₁ l ⟨(rowDelSrc d f g₀) *
              gcomm (srcGen d k₁ l h1.choose j₁) (srcGen d k₁ l h2.choose j₂) * (rowDelSrc d f g₀)⁻¹,
              by rw [← hgc']; exact canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ =
              kerCoinvGen d k₁ l h1.choose h2.choose hne j₁ j₂ :=
            kerToCoinv_conj d k₁ l (rowDelSrc d f g₀)
              (offDiagCommKer d k₁ l h1.choose h2.choose hne j₁ j₂) _
          rw [hsub, hconj2, theta_gen d hd k₁ l h1.choose h2.choose hne j₁ j₂ hj]
        · rw [dif_pos h1, dif_neg h2]
          have hgc' : rowDelSrc d f (g₀ * gcomm (srcGen d k₂ l i₁ j₁) (srcGen d k₂ l i₂ j₂) * g₀⁻¹) = 1 := by
            rw [map_mul, map_mul, map_inv, hgc, dif_pos h1, dif_neg h2, mul_one, mul_inv_cancel]
          have hsub : (⟨rowDelSrc d f (g₀ * gcomm (srcGen d k₂ l i₁ j₁) (srcGen d k₂ l i₂ j₂) * g₀⁻¹),
              canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :
              KerCanon d k₁ l) = ⟨1, map_one _⟩ := kerCanon_ext hgc'
          rw [hsub, theta_one]
      · rw [dif_neg h1]
        have hgc' : rowDelSrc d f (g₀ * gcomm (srcGen d k₂ l i₁ j₁) (srcGen d k₂ l i₂ j₂) * g₀⁻¹) = 1 := by
          rw [map_mul, map_mul, map_inv, hgc, dif_neg h1, mul_one, mul_inv_cancel]
        have hsub : (⟨rowDelSrc d f (g₀ * gcomm (srcGen d k₂ l i₁ j₁) (srcGen d k₂ l i₂ j₂) * g₀⁻¹),
            canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :
            KerCanon d k₁ l) = ⟨1, map_one _⟩ := kerCanon_ext hgc'
        rw [hsub, theta_one]
    | mul ha hb iha ihb =>
      rename_i a b
      let u₂ : KerCanon d k₂ l := ⟨a, canonMap_of_inOffDiag d k₂ l ha⟩
      let v₂ : KerCanon d k₂ l := ⟨b, canonMap_of_inOffDiag d k₂ l hb⟩
      let u₁ : KerCanon d k₁ l := ⟨rowDelSrc d f a, canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f ha)⟩
      let v₁ : KerCanon d k₁ l := ⟨rowDelSrc d f b, canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f hb)⟩
      have heq2 : (⟨a * b, canonMap_of_inOffDiag d k₂ l (InOffDiagNormGen.mul ha hb)⟩ : KerCanon d k₂ l) =
          ⟨u₂.val * v₂.val, by simp [u₂.property, v₂.property]⟩ := rfl
      have heq1 : (⟨rowDelSrc d f (a * b), canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f (InOffDiagNormGen.mul ha hb))⟩ :
          KerCanon d k₁ l) = ⟨u₁.val * v₁.val, by simp [u₁.property, v₁.property]⟩ :=
        kerCanon_ext (map_mul _ a b)
      rw [heq1, heq2, theta_mul, theta_mul, freeKerRowPull_add, iha, ihb]
    | inv ha iha =>
      rename_i a
      let u₂ : KerCanon d k₂ l := ⟨a, canonMap_of_inOffDiag d k₂ l ha⟩
      let u₁ : KerCanon d k₁ l := ⟨rowDelSrc d f a, canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f ha)⟩
      have heq2 : (⟨a⁻¹, canonMap_of_inOffDiag d k₂ l (InOffDiagNormGen.inv ha)⟩ : KerCanon d k₂ l) = u₂⁻¹ := rfl
      have heq1 : (⟨rowDelSrc d f a⁻¹, canonMap_of_inOffDiag d k₁ l (inOffDiag_rowDel d f (InOffDiagNormGen.inv ha))⟩ :
          KerCanon d k₁ l) = u₁⁻¹ := kerCanon_ext (map_inv _ a)
      rw [heq1, heq2, theta_neg, theta_neg, freeKerRowPull_neg, iha]
  exact hrec hz_orig

lemma theta_colAdd (d : Option Nat) (hd : ValidVariety d) {k l₁ l₂ : Nat}
    (g : Fin l₁ → Fin l₂) (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val)
    (z : KerCanon d k l₁) :
    ∃ hz : canonMap d k l₂ (colAddSrc d g z.val) = 1,
      theta d hd k l₂ (kerToCoinv d k l₂ ⟨colAddSrc d g z.val, hz⟩) =
      freeKerColPush g (theta d hd k l₁ (kerToCoinv d k l₁ z)) := by
  have hz_orig := inOffDiag_of_canonMap d k l₁ z.property
  have hz_push := inOffDiag_colAdd d g hg hz_orig
  refine ⟨canonMap_of_inOffDiag d k l₂ hz_push, ?_⟩
  have hrec : ∀ {x : SrcGroup d k l₁} (hx : InOffDiagNormGen d k l₁ x),
      theta d hd k l₂ (kerToCoinv d k l₂ ⟨colAddSrc d g x,
        canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg hx)⟩) =
      freeKerColPush g (theta d hd k l₁ (kerToCoinv d k l₁ ⟨x, canonMap_of_inOffDiag d k l₁ hx⟩)) := by
    intro x hx
    induction hx with
    | one =>
      have hone : (⟨colAddSrc d g 1, canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg InOffDiagNormGen.one)⟩ :
          KerCanon d k l₂) = ⟨1, map_one _⟩ := kerCanon_ext (map_one _)
      rw [hone, theta_one, theta_one, freeKerColPush_zero]
    | gen_conj g₀ i₁ i₂ hi j₁ j₂ hj =>
      have hconj1 : kerToCoinv d k l₁ ⟨g₀ * gcomm (srcGen d k l₁ i₁ j₁) (srcGen d k l₁ i₂ j₂) * g₀⁻¹,
          canonMap_of_inOffDiag d k l₁ (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj)⟩ =
          kerCoinvGen d k l₁ i₁ i₂ hi j₁ j₂ :=
        kerToCoinv_conj d k l₁ g₀ (offDiagCommKer d k l₁ i₁ i₂ hi j₁ j₂) _
      rw [hconj1, theta_gen d hd k l₁ i₁ i₂ hi j₁ j₂ hj, freeKerColPush_basis g hg j₁ j₂ hj]
      have hgc : colAddSrc d g (g₀ * gcomm (srcGen d k l₁ i₁ j₁) (srcGen d k l₁ i₂ j₂) * g₀⁻¹) =
          (colAddSrc d g g₀) * gcomm (srcGen d k l₂ i₁ (g j₁)) (srcGen d k l₂ i₂ (g j₂)) *
          (colAddSrc d g g₀)⁻¹ := by
        simp [gcomm, colAddSrc_pgen]
      have hsub : (⟨colAddSrc d g (g₀ * gcomm (srcGen d k l₁ i₁ j₁) (srcGen d k l₁ i₂ j₂) * g₀⁻¹),
          canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :
          KerCanon d k l₂) =
          ⟨(colAddSrc d g g₀) * gcomm (srcGen d k l₂ i₁ (g j₁)) (srcGen d k l₂ i₂ (g j₂)) *
          (colAddSrc d g g₀)⁻¹, by rw [← hgc]; exact canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :=
        kerCanon_ext hgc
      have hconj2 : kerToCoinv d k l₂ ⟨(colAddSrc d g g₀) *
          gcomm (srcGen d k l₂ i₁ (g j₁)) (srcGen d k l₂ i₂ (g j₂)) * (colAddSrc d g g₀)⁻¹,
          by rw [← hgc]; exact canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ =
          kerCoinvGen d k l₂ i₁ i₂ hi (g j₁) (g j₂) :=
        kerToCoinv_conj d k l₂ (colAddSrc d g g₀)
          (offDiagCommKer d k l₂ i₁ i₂ hi (g j₁) (g j₂)) _
      rw [hsub, hconj2, theta_gen d hd k l₂ i₁ i₂ hi (g j₁) (g j₂) (hg j₁ j₂ hj)]
    | mul ha hb iha ihb =>
      rename_i a b
      let u₁ : KerCanon d k l₁ := ⟨a, canonMap_of_inOffDiag d k l₁ ha⟩
      let v₁ : KerCanon d k l₁ := ⟨b, canonMap_of_inOffDiag d k l₁ hb⟩
      let u₂ : KerCanon d k l₂ := ⟨colAddSrc d g a, canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg ha)⟩
      let v₂ : KerCanon d k l₂ := ⟨colAddSrc d g b, canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg hb)⟩
      have heq1 : (⟨a * b, canonMap_of_inOffDiag d k l₁ (InOffDiagNormGen.mul ha hb)⟩ : KerCanon d k l₁) =
          ⟨u₁.val * v₁.val, by simp [u₁.property, v₁.property]⟩ := rfl
      have heq2 : (⟨colAddSrc d g (a * b), canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg (InOffDiagNormGen.mul ha hb))⟩ :
          KerCanon d k l₂) = ⟨u₂.val * v₂.val, by simp [u₂.property, v₂.property]⟩ :=
        kerCanon_ext (map_mul _ a b)
      rw [heq1, heq2, theta_mul, theta_mul, freeKerColPush_add, iha, ihb]
    | inv ha iha =>
      rename_i a
      let u₁ : KerCanon d k l₁ := ⟨a, canonMap_of_inOffDiag d k l₁ ha⟩
      let u₂ : KerCanon d k l₂ := ⟨colAddSrc d g a, canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg ha)⟩
      have heq1 : (⟨a⁻¹, canonMap_of_inOffDiag d k l₁ (InOffDiagNormGen.inv ha)⟩ : KerCanon d k l₁) = u₁⁻¹ := rfl
      have heq2 : (⟨colAddSrc d g a⁻¹, canonMap_of_inOffDiag d k l₂ (inOffDiag_colAdd d g hg (InOffDiagNormGen.inv ha))⟩ :
          KerCanon d k l₂) = u₂⁻¹ := kerCanon_ext (map_inv _ a)
      rw [heq1, heq2, theta_neg, theta_neg, freeKerColPush_neg, iha]
  exact hrec hz_orig

lemma theta_colDel (d : Option Nat) (hd : ValidVariety d) {k l₁ l₂ : Nat}
    (g : Fin l₁ → Fin l₂) (hg : ∀ a b : Fin l₁, a.val < b.val → (g a).val < (g b).val)
    (z : KerCanon d k l₂) :
    ∃ hz : canonMap d k l₁ (colDelSrc d g z.val) = 1,
      theta d hd k l₁ (kerToCoinv d k l₁ ⟨colDelSrc d g z.val, hz⟩) =
      freeKerColPull g hg (theta d hd k l₂ (kerToCoinv d k l₂ z)) := by
  have hz_orig := inOffDiag_of_canonMap d k l₂ z.property
  have hz_pull := inOffDiag_colDel d g hg hz_orig
  refine ⟨canonMap_of_inOffDiag d k l₁ hz_pull, ?_⟩
  have hrec : ∀ {x : SrcGroup d k l₂} (hx : InOffDiagNormGen d k l₂ x),
      theta d hd k l₁ (kerToCoinv d k l₁ ⟨colDelSrc d g x,
        canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg hx)⟩) =
      freeKerColPull g hg (theta d hd k l₂ (kerToCoinv d k l₂ ⟨x, canonMap_of_inOffDiag d k l₂ hx⟩)) := by
    intro x hx
    induction hx with
    | one =>
      have hone : (⟨colDelSrc d g 1, canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg InOffDiagNormGen.one)⟩ :
          KerCanon d k l₁) = ⟨1, map_one _⟩ := kerCanon_ext (map_one _)
      rw [hone, theta_one, theta_one, freeKerColPull_zero]
    | gen_conj g₀ i₁ i₂ hi j₁ j₂ hj =>
      have hconj1 : kerToCoinv d k l₂ ⟨g₀ * gcomm (srcGen d k l₂ i₁ j₁) (srcGen d k l₂ i₂ j₂) * g₀⁻¹,
          canonMap_of_inOffDiag d k l₂ (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj)⟩ =
          kerCoinvGen d k l₂ i₁ i₂ hi j₁ j₂ :=
        kerToCoinv_conj d k l₂ g₀ (offDiagCommKer d k l₂ i₁ i₂ hi j₁ j₂) _
      rw [hconj1, theta_gen d hd k l₂ i₁ i₂ hi j₁ j₂ hj, freeKerColPull_basis g hg]
      have hgc : colDelSrc d g (gcomm (srcGen d k l₂ i₁ j₁) (srcGen d k l₂ i₂ j₂)) =
          if h1 : ∃ a : Fin l₁, g a = j₁ then
            if h2 : ∃ b : Fin l₁, g b = j₂ then
              gcomm (srcGen d k l₁ i₁ h1.choose) (srcGen d k l₁ i₂ h2.choose)
            else 1
          else 1 := by
        simp only [gcomm, map_mul, map_inv, colDelSrc_pgen]
        split_ifs <;> simp [mul_assoc]
      by_cases h1 : ∃ a : Fin l₁, g a = j₁
      · by_cases h2 : ∃ b : Fin l₁, g b = j₂
        · rw [dif_pos h1, dif_pos h2]
          have hlt : h1.choose.val < h2.choose.val := by
            by_contra hge
            have hle : h2.choose.val ≤ h1.choose.val := Nat.le_of_not_lt hge
            rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
            · have h' := hg h2.choose h1.choose hlt2
              rw [h2.choose_spec, h1.choose_spec] at h'
              omega
            · have heq' : h2.choose = h1.choose := Fin.ext heq2
              have h' : j₂ = j₁ := by rw [← h2.choose_spec, ← h1.choose_spec, heq']
              rw [h'] at hj
              exact Nat.lt_irrefl _ hj
          have hgc' : colDelSrc d g (g₀ * gcomm (srcGen d k l₂ i₁ j₁) (srcGen d k l₂ i₂ j₂) * g₀⁻¹) =
              (colDelSrc d g g₀) * gcomm (srcGen d k l₁ i₁ h1.choose) (srcGen d k l₁ i₂ h2.choose) *
              (colDelSrc d g g₀)⁻¹ := by
            rw [map_mul, map_mul, map_inv, hgc, dif_pos h1, dif_pos h2]
          have hsub : (⟨colDelSrc d g (g₀ * gcomm (srcGen d k l₂ i₁ j₁) (srcGen d k l₂ i₂ j₂) * g₀⁻¹),
              canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :
              KerCanon d k l₁) =
              ⟨(colDelSrc d g g₀) * gcomm (srcGen d k l₁ i₁ h1.choose) (srcGen d k l₁ i₂ h2.choose) *
              (colDelSrc d g g₀)⁻¹, by rw [← hgc']; exact canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :=
            kerCanon_ext hgc'
          have hconj2 : kerToCoinv d k l₁ ⟨(colDelSrc d g g₀) *
              gcomm (srcGen d k l₁ i₁ h1.choose) (srcGen d k l₁ i₂ h2.choose) *
              (colDelSrc d g g₀)⁻¹,
              by rw [← hgc']; exact canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ =
              kerCoinvGen d k l₁ i₁ i₂ hi h1.choose h2.choose :=
            kerToCoinv_conj d k l₁ (colDelSrc d g g₀)
              (offDiagCommKer d k l₁ i₁ i₂ hi h1.choose h2.choose) _
          rw [hsub, hconj2, theta_gen d hd k l₁ i₁ i₂ hi h1.choose h2.choose hlt]
        · rw [dif_pos h1, dif_neg h2]
          have hgc' : colDelSrc d g (g₀ * gcomm (srcGen d k l₂ i₁ j₁) (srcGen d k l₂ i₂ j₂) * g₀⁻¹) = 1 := by
            rw [map_mul, map_mul, map_inv, hgc, dif_pos h1, dif_neg h2, mul_one, mul_inv_cancel]
          have hsub : (⟨colDelSrc d g (g₀ * gcomm (srcGen d k l₂ i₁ j₁) (srcGen d k l₂ i₂ j₂) * g₀⁻¹),
              canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :
              KerCanon d k l₁) = ⟨1, map_one _⟩ := kerCanon_ext hgc'
          rw [hsub, theta_one]
      · rw [dif_neg h1]
        have hgc' : colDelSrc d g (g₀ * gcomm (srcGen d k l₂ i₁ j₁) (srcGen d k l₂ i₂ j₂) * g₀⁻¹) = 1 := by
          rw [map_mul, map_mul, map_inv, hgc, dif_neg h1, mul_one, mul_inv_cancel]
        have hsub : (⟨colDelSrc d g (g₀ * gcomm (srcGen d k l₂ i₁ j₁) (srcGen d k l₂ i₂ j₂) * g₀⁻¹),
            canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg (InOffDiagNormGen.gen_conj g₀ i₁ i₂ hi j₁ j₂ hj))⟩ :
            KerCanon d k l₁) = ⟨1, map_one _⟩ := kerCanon_ext hgc'
        rw [hsub, theta_one]
    | mul ha hb iha ihb =>
      rename_i a b
      let u₂ : KerCanon d k l₂ := ⟨a, canonMap_of_inOffDiag d k l₂ ha⟩
      let v₂ : KerCanon d k l₂ := ⟨b, canonMap_of_inOffDiag d k l₂ hb⟩
      let u₁ : KerCanon d k l₁ := ⟨colDelSrc d g a, canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg ha)⟩
      let v₁ : KerCanon d k l₁ := ⟨colDelSrc d g b, canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg hb)⟩
      have heq2 : (⟨a * b, canonMap_of_inOffDiag d k l₂ (InOffDiagNormGen.mul ha hb)⟩ : KerCanon d k l₂) =
          ⟨u₂.val * v₂.val, by simp [u₂.property, v₂.property]⟩ := rfl
      have heq1 : (⟨colDelSrc d g (a * b), canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg (InOffDiagNormGen.mul ha hb))⟩ :
          KerCanon d k l₁) = ⟨u₁.val * v₁.val, by simp [u₁.property, v₁.property]⟩ :=
        kerCanon_ext (map_mul _ a b)
      rw [heq1, heq2, theta_mul, theta_mul, freeKerColPull_add, iha, ihb]
    | inv ha iha =>
      rename_i a
      let u₂ : KerCanon d k l₂ := ⟨a, canonMap_of_inOffDiag d k l₂ ha⟩
      let u₁ : KerCanon d k l₁ := ⟨colDelSrc d g a, canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg ha)⟩
      have heq2 : (⟨a⁻¹, canonMap_of_inOffDiag d k l₂ (InOffDiagNormGen.inv ha)⟩ : KerCanon d k l₂) = u₂⁻¹ := rfl
      have heq1 : (⟨colDelSrc d g a⁻¹, canonMap_of_inOffDiag d k l₁ (inOffDiag_colDel d g hg (InOffDiagNormGen.inv ha))⟩ :
          KerCanon d k l₁) = u₁⁻¹ := kerCanon_ext (map_inv _ a)
      rw [heq1, heq2, theta_neg, theta_neg, freeKerColPull_neg, iha]
  exact hrec hz_orig

/-! ## Part (3) and Part (4) -/

lemma canonMap_inj_boundary (d : Option Nat) (k l : Nat) (hkl : k ≤ 1 ∨ l ≤ 1) :
    Function.Injective (canonMap d k l) := by
  have hnd_eq_one : ∀ {x : SrcGroup d k l}, InOffDiagNormGen d k l x → x = 1 := by
    intro x hnd
    induction hnd with
    | one => rfl
    | gen_conj _ i₁ i₂ hi j₁ j₂ hj =>
      exfalso
      rcases hkl with hk | hl
      · exact hi (Fin.ext (by omega))
      · omega
    | mul _ _ iha ihb => rw [iha, ihb, mul_one]
    | inv _ iha => rw [iha, inv_one]
  intro a b hab
  have h1 : canonMap d k l (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
  exact mul_inv_eq_one.mp (hnd_eq_one (inOffDiag_of_canonMap d k l h1))

lemma src_class2 (k l : Nat) (x y z : SrcGroup (some 2) k l) :
    gcomm (gcomm x y) z = 1 := by
  refine Quot.inductionOn x (fun u => Quot.inductionOn y (fun v => Quot.inductionOn z (fun w => ?_)))
  let wf : Fin 3 → List (Signed (Grid k l)) := fun i =>
    match i.val with
    | 0 => u
    | 1 => v
    | _ => w
  have hnilp : nilpCommWord 2 wf = commWord (commWord u v) w := by
    simp [nilpCommWord, wf, Fin.castSucc, Fin.last]
  change pmk (commWord (commWord u v) w) = pmk []
  rw [← hnilp]
  exact Quot.sound (GroupRel.of_rel (Or.inr ⟨wf, rfl, rfl⟩))

lemma src_class2_central (k l : Nat) (g z : SrcGroup (some 2) k l)
    (hz : canonMap (some 2) k l z = 1) : g * z * g⁻¹ = z := by
  have hnd := inOffDiag_of_canonMap (some 2) k l hz
  have hcomm_central : ∀ (h a b : SrcGroup (some 2) k l), h * gcomm a b * h⁻¹ = gcomm a b := by
    intro h a b
    have hc := src_class2 k l a b h
    change gcomm a b * h * (gcomm a b)⁻¹ * h⁻¹ = 1 at hc
    have hc2 : (gcomm a b)⁻¹ = h * (gcomm a b)⁻¹ * h⁻¹ := by
      calc (gcomm a b)⁻¹
          = (gcomm a b)⁻¹ * (gcomm a b * h * (gcomm a b)⁻¹ * h⁻¹) := by rw [hc, mul_one]
        _ = h * (gcomm a b)⁻¹ * h⁻¹ := by simp [mul_assoc]
    have hc3 := congrArg Inv.inv hc2
    simpa [mul_assoc] using hc3.symm
  have hnd_central : ∀ {w : SrcGroup (some 2) k l},
      InOffDiagNormGen (some 2) k l w → g * w * g⁻¹ = w := by
    intro w hw
    induction hw with
    | one => simp
    | gen_conj g₀ i₁ i₂ _ j₁ j₂ _ =>
      rw [hcomm_central g₀, hcomm_central g]
    | mul _ _ iha ihb =>
      rw [show ∀ u v : SrcGroup (some 2) k l, g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹)
        from fun u v => by simp [mul_assoc], iha, ihb]
    | inv _ iha =>
      rw [show ∀ u : SrcGroup (some 2) k l, g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹
        from fun u => by simp [mul_assoc], iha]
  exact hnd_central hnd

lemma kerToCoinv_class2_bijective (k l : Nat) :
    Function.Bijective (kerToCoinv (some 2) k l) := by
  constructor
  · intro u v h
    have hr := quot_exact_of_equiv (kerCoinvRel_equiv (some 2) k l) h
    change InCommGN (some 2) k l (u.val * v.val⁻¹) at hr
    have h1 : ∀ {x : SrcGroup (some 2) k l}, InCommGN (some 2) k l x → x = 1 := by
      intro x hx
      induction hx with
      | one => rfl
      | comm g z =>
        have hcz := src_class2_central k l g z.val z.property
        change g * z.val * g⁻¹ * z.val⁻¹ = 1
        rw [hcz, mul_inv_cancel]
      | mul _ _ iha ihb => rw [iha, ihb, mul_one]
      | inv _ iha => rw [iha, inv_one]
    exact kerCanon_ext (mul_inv_eq_one.mp (h1 hr))
  · intro x
    refine Quot.inductionOn x (fun z => ⟨z, rfl⟩)

end OMA.P_mo_320418

theorem OMA.solution : type_of% @OMA.S_mo_320418.main := by
  refine ⟨?_, ?_⟩
  · intro d hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k l
      exact ⟨OMA.P_mo_320418.canonMap_surj d k l,
             OMA.P_mo_320418.canonMap_eq_one_iff d k l⟩
    · refine ⟨fun k l => OMA.P_mo_320418.theta d hd k l, ?_, ?_, ?_, ?_⟩
      · intro k l
        exact ⟨OMA.P_mo_320418.theta_bijective d hd k l,
               OMA.P_mo_320418.theta_mul d hd k l,
               OMA.P_mo_320418.theta_one d hd k l,
               OMA.P_mo_320418.theta_gen d hd k l⟩
      · intro θ' hmul hone hgen
        funext k l x
        refine Quot.inductionOn x (fun z => ?_)
        have hg := OMA.P_mo_320418.inOffDiag_of_canonMap d k l z.property
        exact OMA.P_mo_320418.theta_eq_on_inOffDiag d hd k l (θ' k l) (hmul k l) (hone k l) (hgen k l) hg
      · intro k₁ k₂ l f hf
        exact ⟨OMA.P_mo_320418.rowDel_rowAdd d f hf,
               OMA.P_mo_320418.theta_rowAdd d hd f hf,
               OMA.P_mo_320418.theta_rowDel d hd f hf⟩
      · intro k l₁ l₂ g hg
        exact ⟨OMA.P_mo_320418.colDel_colAdd d g hg,
               OMA.P_mo_320418.theta_colAdd d hd g hg,
               OMA.P_mo_320418.theta_colDel d hd g hg⟩
    · intro k l hk hl heq
      have h0 := congrArg (fun x => OMA.P_mo_320418.theta d hd k l x
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by intro h; have hv := congrArg Fin.val h; simp at hv⟩) heq
      rw [OMA.P_mo_320418.theta_gen d hd k l _ _ _ _ _ (by simp),
          OMA.P_mo_320418.theta_one d hd k l] at h0
      simp [freeKerBasis, freeKerZero] at h0
    · intro k l hkl
      exact OMA.P_mo_320418.canonMap_inj_boundary d k l hkl
  · intro k l
    exact ⟨OMA.P_mo_320418.src_class2_central k l,
           OMA.P_mo_320418.kerToCoinv_class2_bijective k l⟩
