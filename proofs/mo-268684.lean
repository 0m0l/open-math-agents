import OMAStatements.S_mo_268684

namespace OMA.S_mo_268684.Proof

open OMA.S_mo_268684

/-! ### Helper lemmas for `GroupObj`, `wordGroup`, `K0`, and `pi1Q` -/

lemma group_mul_left_cancel (G : GroupObj) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

lemma group_mul_right_cancel (G : GroupObj) {a b c : G.Carrier}
    (h : G.mul b a = G.mul c a) : b = c := by
  have h1 := congrArg (fun x => G.mul x (G.inv a)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_right_inv, G.mul_one, G.mul_one] at h1
  exact h1

lemma group_inv_unique (G : GroupObj) {a b : G.Carrier}
    (h : G.mul a b = G.one) : b = G.inv a := by
  apply group_mul_left_cancel G (a := a)
  rw [h, G.mul_right_inv]

lemma groupHom_map_inv {G H : GroupObj} (f : GroupHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply group_inv_unique H
  rw [← f.map_mul, G.mul_right_inv, f.map_one]

def groupHomComp {G H K : GroupObj} (f : GroupHom G H) (g : GroupHom H K) : GroupHom G K where
  toFun := fun x => g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

def groupIsoSymm {G H : GroupObj} (e : GroupIso G H) : GroupIso H G where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

def groupIsoTrans {G H K : GroupObj} (e₁ : GroupIso G H) (e₂ : GroupIso H K) : GroupIso G K where
  toHom := groupHomComp e₁.toHom e₂.toHom
  invHom := groupHomComp e₂.invHom e₁.invHom
  left_inv := fun x => by dsimp [groupHomComp]; rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by dsimp [groupHomComp]; rw [e₁.right_inv, e₂.right_inv]

/-- Evaluate a word of signed generators in a target group `G`. -/
def evalWord {α : Type} (G : GroupObj) (f : α → G.Carrier) : List (SignedGen α) → G.Carrier
  | [] => G.one
  | SignedGen.pos a :: rest => G.mul (f a) (evalWord G f rest)
  | SignedGen.neg a :: rest => G.mul (G.inv (f a)) (evalWord G f rest)

lemma evalWord_append {α : Type} (G : GroupObj) (f : α → G.Carrier)
    (u v : List (SignedGen α)) :
    evalWord G f (u ++ v) = G.mul (evalWord G f u) (evalWord G f v) := by
  induction u with
  | nil => simp [evalWord, G.one_mul]
  | cons g rest ih =>
    cases g with
    | pos a => simp [evalWord, ih, G.mul_assoc]
    | neg a => simp [evalWord, ih, G.mul_assoc]

lemma evalWord_cancel_pn {α : Type} (G : GroupObj) (f : α → G.Carrier)
    (u v : List (SignedGen α)) (a : α) :
    evalWord G f (u ++ [SignedGen.pos a, SignedGen.neg a] ++ v) = evalWord G f (u ++ v) := by
  rw [evalWord_append, evalWord_append, evalWord_append]
  simp only [evalWord, G.mul_one, G.mul_right_inv]

lemma evalWord_cancel_np {α : Type} (G : GroupObj) (f : α → G.Carrier)
    (u v : List (SignedGen α)) (a : α) :
    evalWord G f (u ++ [SignedGen.neg a, SignedGen.pos a] ++ v) = evalWord G f (u ++ v) := by
  rw [evalWord_append, evalWord_append, evalWord_append]
  simp only [evalWord, G.mul_one, G.mul_left_inv]

/-- Universal property of `K0 E`: define a `GroupHom (K0 E) G` from an object map. -/
def K0.lift {E : ExactCat} (G : GroupObj) (f : E.Obj → G.Carrier)
    (hzero : f E.zero = G.one)
    (hiso : ∀ {X Y : E.Obj}, ExactIso E X Y → f X = f Y)
    (hses : ∀ {X Y Z : E.Obj} {i : E.Hom X Y} {p : E.Hom Y Z},
      E.SES i p → G.mul (f X) (f Z) = f Y) : GroupHom (K0 E) G where
  toFun := fun x =>
    Quot.liftOn x (evalWord G f) (fun w₁ w₂ hr => by
      cases hr with
      | cancel_pos_neg u v X => exact evalWord_cancel_pn G f u v X
      | cancel_neg_pos u v X => exact evalWord_cancel_np G f u v X
      | zero_rel u v =>
        rw [evalWord_append, evalWord_append, evalWord_append]
        simp only [evalWord, hzero, G.mul_one]
      | iso_rel u v iso =>
        rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
        simp only [evalWord, hiso iso]
      | ses_rel u v h =>
        rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
        simp only [evalWord, G.mul_one, hses h])
  map_one := rfl
  map_mul := fun a b => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    exact evalWord_append G f u v

lemma K0.lift_ofObj {E : ExactCat} {G : GroupObj} {f : E.Obj → G.Carrier}
    {hzero : f E.zero = G.one}
    {hiso : ∀ {X Y : E.Obj}, ExactIso E X Y → f X = f Y}
    {hses : ∀ {X Y Z : E.Obj} {i : E.Hom X Y} {p : E.Hom Y Z},
      E.SES i p → G.mul (f X) (f Z) = f Y} (X : E.Obj) :
    (K0.lift G f hzero hiso hses).toFun (K0.ofObj X) = f X := by
  change G.mul (f X) G.one = f X
  exact G.mul_one _

/-- Universal property of `pi1Q E`: define a `GroupHom (pi1Q E) G` from a span map. -/
def pi1Q.lift {E : ExactCat} (G : GroupObj) (f : QSpan E → G.Carrier)
    (htree : ∀ X : E.Obj, f (QSpan.treeMono E X) = G.one)
    (hiso : ∀ {u v : QSpan E}, QSpanIso E u v → f u = f v)
    (hcomp : ∀ {u v w : QSpan E}, QSpanComp E u v w → G.mul (f v) (f u) = f w) :
    GroupHom (pi1Q E) G where
  toFun := fun x =>
    Quot.liftOn x (evalWord G f) (fun w₁ w₂ hr => by
      cases hr with
      | cancel_pos_neg u v e => exact evalWord_cancel_pn G f u v e
      | cancel_neg_pos u v e => exact evalWord_cancel_np G f u v e
      | tree_trivial u v X =>
        rw [evalWord_append, evalWord_append, evalWord_append]
        simp only [evalWord, htree X, G.mul_one]
      | span_iso u v h =>
        rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
        simp only [evalWord, hiso h]
      | comp_rel u v h =>
        rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
        simp only [evalWord, G.mul_one, hcomp h])
  map_one := rfl
  map_mul := fun a b => by
    induction a using Quot.ind with | _ u =>
    induction b using Quot.ind with | _ v =>
    exact evalWord_append G f u v

lemma pi1Q.lift_ofSpan {E : ExactCat} {G : GroupObj} {f : QSpan E → G.Carrier}
    {htree : ∀ X : E.Obj, f (QSpan.treeMono E X) = G.one}
    {hiso : ∀ {u v : QSpan E}, QSpanIso E u v → f u = f v}
    {hcomp : ∀ {u v w : QSpan E}, QSpanComp E u v w → G.mul (f v) (f u) = f w}
    (u : QSpan E) :
    (pi1Q.lift G f htree hiso hcomp).toFun (pi1Q.ofSpan u) = f u := by
  change G.mul (f u) G.one = f u
  exact G.mul_one _

/-- Two homomorphisms out of `K0 E` agree if they agree on all `K0.ofObj X`. -/
lemma K0.hom_ext {E : ExactCat} {G : GroupObj} (f g : GroupHom (K0 E) G)
    (h : ∀ X : E.Obj, f.toFun (K0.ofObj X) = g.toFun (K0.ofObj X)) :
    ∀ x : (K0 E).Carrier, f.toFun x = g.toFun x := by
  intro x
  induction x using Quot.ind with | _ w =>
  induction w with
  | nil => exact f.map_one.trans g.map_one.symm
  | cons s rest ih =>
    let gs : (K0 E).Carrier := Quot.mk (K0Rel E) [s]
    let gr : (K0 E).Carrier := Quot.mk (K0Rel E) rest
    have hcons : Quot.mk (K0Rel E) (s :: rest) = (K0 E).mul gs gr := rfl
    have ih' : f.toFun gr = g.toFun gr := ih
    rw [hcons, f.map_mul, g.map_mul, ih']
    cases s with
    | pos X => exact congrArg (fun z => G.mul z (g.toFun gr)) (h X)
    | neg X =>
      have hneg : gs = (K0 E).inv (K0.ofObj X) := rfl
      rw [hneg, groupHom_map_inv, groupHom_map_inv, h X]

/-- Two homomorphisms out of `pi1Q E` agree if they agree on all `pi1Q.ofSpan u`. -/
lemma pi1Q.hom_ext {E : ExactCat} {G : GroupObj} (f g : GroupHom (pi1Q E) G)
    (h : ∀ u : QSpan E, f.toFun (pi1Q.ofSpan u) = g.toFun (pi1Q.ofSpan u)) :
    ∀ x : (pi1Q E).Carrier, f.toFun x = g.toFun x := by
  intro x
  induction x using Quot.ind with | _ w =>
  induction w with
  | nil => exact f.map_one.trans g.map_one.symm
  | cons s rest ih =>
    let gs : (pi1Q E).Carrier := Quot.mk (Pi1QRel E) [s]
    let gr : (pi1Q E).Carrier := Quot.mk (Pi1QRel E) rest
    have hcons : Quot.mk (Pi1QRel E) (s :: rest) = (pi1Q E).mul gs gr := rfl
    have ih' : f.toFun gr = g.toFun gr := ih
    rw [hcons, f.map_mul, g.map_mul, ih']
    cases s with
    | pos u => exact congrArg (fun z => G.mul z (g.toFun gr)) (h u)
    | neg u =>
      have hneg : gs = (pi1Q E).inv (pi1Q.ofSpan u) := rfl
      rw [hneg, groupHom_map_inv, groupHom_map_inv, h u]

/-! ### Part (1): `pi0Q`, abelian `K0`, and natural `K0 E ≅ pi1Q E` -/

lemma pi0Q_subsingleton (E : ExactCat) : ∀ x y : pi0Q E, x = y := by
  have h0 : ∀ x : pi0Q E, x = Quot.mk (Pi0QRel E) E.zero := by
    intro x
    induction x using Quot.ind with | _ X =>
    exact (Quot.sound (Pi0QRel.edge (QSpan.treeMono E X))).symm
  intro x y
  exact (h0 x).trans (h0 y).symm

lemma K0_ofObj_comm (E : ExactCat) (X Y : E.Obj) :
    (K0 E).mul (K0.ofObj X) (K0.ofObj Y) = (K0 E).mul (K0.ofObj Y) (K0.ofObj X) := by
  rcases E.biprod_ses_left X Y with ⟨i₁, p₁, h₁⟩
  rcases E.biprod_ses_right X Y with ⟨i₂, p₂, h₂⟩
  have hL : (K0 E).mul (K0.ofObj X) (K0.ofObj Y) = K0.ofObj (E.biproduct X Y) :=
    Quot.sound (K0Rel.ses_rel (E := E) [] [] h₁)
  have hR : (K0 E).mul (K0.ofObj Y) (K0.ofObj X) = K0.ofObj (E.biproduct X Y) :=
    Quot.sound (K0Rel.ses_rel (E := E) [] [] h₂)
  exact hL.trans hR.symm

lemma K0_comm (E : ExactCat) : ∀ a b : (K0 E).Carrier, (K0 E).mul a b = (K0 E).mul b a := by
  have hgen : ∀ (X : E.Obj) (b : (K0 E).Carrier),
      (K0 E).mul (K0.ofObj X) b = (K0 E).mul b (K0.ofObj X) := by
    intro X b
    induction b using Quot.ind with | _ w =>
    induction w with
    | nil =>
      change (K0 E).mul (K0.ofObj X) (K0 E).one = (K0 E).mul (K0 E).one (K0.ofObj X)
      rw [(K0 E).mul_one, (K0 E).one_mul]
    | cons s rest ih =>
      let gs : (K0 E).Carrier := Quot.mk (K0Rel E) [s]
      let gr : (K0 E).Carrier := Quot.mk (K0Rel E) rest
      have hcons : Quot.mk (K0Rel E) (s :: rest) = (K0 E).mul gs gr := rfl
      rw [hcons, ← (K0 E).mul_assoc]
      have hs : (K0 E).mul (K0.ofObj X) gs = (K0 E).mul gs (K0.ofObj X) := by
        cases s with
        | pos Y => exact K0_ofObj_comm E X Y
        | neg Y =>
          have hneg : gs = (K0 E).inv (K0.ofObj Y) := rfl
          rw [hneg]
          apply group_mul_left_cancel (K0 E) (a := K0.ofObj Y)
          rw [← (K0 E).mul_assoc, ← (K0 E).mul_assoc, (K0 E).mul_right_inv, (K0 E).one_mul]
          rw [K0_ofObj_comm E Y X, (K0 E).mul_assoc, (K0 E).mul_right_inv, (K0 E).mul_one]
      have ih' : (K0 E).mul (K0.ofObj X) gr = (K0 E).mul gr (K0.ofObj X) := ih
      rw [hs, (K0 E).mul_assoc, ih', ← (K0 E).mul_assoc]
  intro a b
  induction a using Quot.ind with | _ w =>
  induction w with
  | nil =>
    change (K0 E).mul (K0 E).one b = (K0 E).mul b (K0 E).one
    rw [(K0 E).one_mul, (K0 E).mul_one]
  | cons s rest ih =>
    let gs : (K0 E).Carrier := Quot.mk (K0Rel E) [s]
    let gr : (K0 E).Carrier := Quot.mk (K0Rel E) rest
    have hcons : Quot.mk (K0Rel E) (s :: rest) = (K0 E).mul gs gr := rfl
    have ih' : (K0 E).mul gr b = (K0 E).mul b gr := ih
    rw [hcons, (K0 E).mul_assoc, ih', ← (K0 E).mul_assoc]
    have hs : (K0 E).mul gs b = (K0 E).mul b gs := by
      cases s with
      | pos X => exact hgen X b
      | neg X =>
        have hneg : gs = (K0 E).inv (K0.ofObj X) := rfl
        rw [hneg]
        apply group_mul_left_cancel (K0 E) (a := K0.ofObj X)
        rw [← (K0 E).mul_assoc, ← (K0 E).mul_assoc, (K0 E).mul_right_inv, (K0 E).one_mul]
        rw [hgen X b, (K0 E).mul_assoc, (K0 E).mul_right_inv, (K0 E).mul_one]
    rw [hs, (K0 E).mul_assoc]

/-- Pure mono span `X ↞ X ↣ Y`. -/
def monoSpan (E : ExactCat) {X Y : E.Obj} (m : E.Hom X Y) (hm : E.IsMono m) : QSpan E where
  src := X
  tgt := Y
  mid := X
  epi := E.id X
  mono := m
  isEpi := E.epi_id X
  isMono := hm

/-- Pure epi span `X ↞ Y ↣ Y`. -/
def epiSpan (E : ExactCat) {X Y : E.Obj} (p : E.Hom Y X) (hp : E.IsEpi p) : QSpan E where
  src := X
  tgt := Y
  mid := Y
  epi := p
  mono := E.id Y
  isEpi := hp
  isMono := E.mono_id Y

lemma pi1Q_treeMono_eq_one (E : ExactCat) (X : E.Obj) :
    pi1Q.ofSpan (QSpan.treeMono E X) = (pi1Q E).one :=
  Quot.sound (Pi1QRel.tree_trivial (E := E) [] [] X)

lemma pi1Q_span_iso (E : ExactCat) {u v : QSpan E} (h : QSpanIso E u v) :
    pi1Q.ofSpan u = pi1Q.ofSpan v :=
  Quot.sound (Pi1QRel.span_iso (E := E) [] [] h)

lemma pi1Q_comp_rel (E : ExactCat) {u v w : QSpan E} (h : QSpanComp E u v w) :
    (pi1Q E).mul (pi1Q.ofSpan v) (pi1Q.ofSpan u) = pi1Q.ofSpan w :=
  Quot.sound (Pi1QRel.comp_rel (E := E) [] [] h)

/-- Every pure mono span is trivial in `π_1(BQ(E), 0)`. -/
lemma pi1Q_monoSpan_eq_one (E : ExactCat) {X Y : E.Obj} (m : E.Hom X Y) (hm : E.IsMono m) :
    pi1Q.ofSpan (monoSpan E m hm) = (pi1Q E).one := by
  have hcomp : QSpanComp E (QSpan.treeMono E X) (monoSpan E m hm) (QSpan.treeMono E Y) := by
    refine ⟨rfl, rfl, rfl, E.id E.zero, E.fromZero X, E.zero, E.fromZero X, E.fromZero E.zero,
      E.epi_id E.zero, E.mono_fromZero X, ?_, E.ses_zero_left X, E.ses_zero_left E.zero,
      ?_, ?_, ?_⟩
    · dsimp [QSpan.treeMono, monoSpan]; rw [E.id_comp, E.comp_id]
    · exact E.fromZero_unique _
    · dsimp [QSpan.treeMono]; exact (E.id_comp _).symm
    · dsimp [QSpan.treeMono, monoSpan]; exact (E.fromZero_unique _).symm
  have h1 := pi1Q_comp_rel E hcomp
  rw [pi1Q_treeMono_eq_one E X, pi1Q_treeMono_eq_one E Y, (pi1Q E).mul_one] at h1
  exact h1

/-- For any conflation `0 → K --k--> Y --p--> X → 0`, the pure epi span `X ↞ Y ↣ Y`
    represents `[epiEdge K]` in `π_1(BQ(E), 0)`. -/
lemma pi1Q_epiSpan_eq_epiEdge (E : ExactCat) {K Y X : E.Obj}
    (k : E.Hom K Y) (p : E.Hom Y X) (hses : E.SES k p) :
    pi1Q.ofSpan (epiSpan E p (E.ses_epi hses)) = pi1Q.ofSpan (QSpan.epiEdge E K) := by
  let w : QSpan E :=
    { src := E.zero
      tgt := Y
      mid := K
      epi := E.toZero K
      mono := k
      isEpi := E.epi_toZero K
      isMono := E.ses_mono hses }
  have hcomp1 : QSpanComp E (QSpan.treeMono E X) (epiSpan E p (E.ses_epi hses)) w := by
    refine ⟨rfl, rfl, rfl, E.toZero K, k, K, k, E.id K,
      E.epi_toZero K, E.ses_mono hses, ?_, hses, E.ses_zero_right K, ?_, ?_, ?_⟩
    · dsimp [QSpan.treeMono, epiSpan]
      exact (E.ses_comp_zero hses).symm
    · exact E.id_comp _
    · dsimp [w, QSpan.treeMono]; exact (E.comp_id _).symm
    · dsimp [w, epiSpan]; exact (E.comp_id _).symm
  have hcomp2 : QSpanComp E (QSpan.epiEdge E K) (monoSpan E k (E.ses_mono hses)) w := by
    refine ⟨rfl, rfl, rfl, E.id K, E.id K, E.zero, E.fromZero K, E.fromZero K,
      E.epi_id K, E.mono_id K, ?_, E.ses_zero_left K, E.ses_zero_left K, ?_, ?_, ?_⟩
    · dsimp [QSpan.epiEdge, monoSpan]
    · exact E.comp_id _
    · dsimp [w, QSpan.epiEdge]; exact (E.id_comp _).symm
    · dsimp [w, monoSpan]; exact (E.id_comp _).symm
  have h1 := pi1Q_comp_rel E hcomp1
  rw [pi1Q_treeMono_eq_one E X, (pi1Q E).mul_one] at h1
  have h2 := pi1Q_comp_rel E hcomp2
  rw [pi1Q_monoSpan_eq_one E k (E.ses_mono hses), (pi1Q E).one_mul] at h2
  exact h1.trans h2.symm

/-- Every span `u` represents `[epiEdge (ker u.epi)]` in `π_1(BQ(E), 0)`. -/
lemma pi1Q_ofSpan_eq_epiEdge_ker (E : ExactCat) (u : QSpan E) :
    pi1Q.ofSpan u = pi1Q.ofSpan (QSpan.epiEdge E (E.kerObj u.epi u.isEpi)) := by
  have hcomp : QSpanComp E (epiSpan E u.epi u.isEpi) (monoSpan E u.mono u.isMono) u := by
    refine ⟨rfl, rfl, rfl, E.id u.mid, E.id u.mid, E.zero, E.fromZero u.mid, E.fromZero u.mid,
      E.epi_id u.mid, E.mono_id u.mid, ?_, E.ses_zero_left u.mid, E.ses_zero_left u.mid,
      ?_, ?_, ?_⟩
    · dsimp [epiSpan, monoSpan]
    · exact E.comp_id _
    · dsimp [epiSpan]; exact (E.id_comp _).symm
    · dsimp [monoSpan]; exact (E.id_comp _).symm
  have h1 := pi1Q_comp_rel E hcomp
  rw [pi1Q_monoSpan_eq_one E u.mono u.isMono, (pi1Q E).one_mul] at h1
  rw [← h1]
  exact pi1Q_epiSpan_eq_epiEdge E (E.kerHom u.epi u.isEpi) u.epi (E.ker_ses u.epi u.isEpi)

/-- Forward map `K0 E → pi1Q E` sending `[X] ↦ [epiEdge X]`. -/
def K0ToPi1Q (E : ExactCat) : GroupHom (K0 E) (pi1Q E) :=
  K0.lift (pi1Q E) (fun X => pi1Q.ofSpan (QSpan.epiEdge E X))
    (by
      have hiso : QSpanIso E (QSpan.epiEdge E E.zero) (QSpan.treeMono E E.zero) := by
        refine ⟨rfl, rfl, ⟨E.id E.zero, E.id E.zero, E.id_comp _, E.id_comp _⟩, ?_, ?_⟩
        · dsimp [QSpan.epiEdge, QSpan.treeMono]; rw [E.id_comp]; exact E.toZero_unique _
        · dsimp [QSpan.epiEdge, QSpan.treeMono]; rw [E.id_comp]; exact (E.fromZero_unique _).symm
      exact (pi1Q_span_iso E hiso).trans (pi1Q_treeMono_eq_one E E.zero))
    (fun {X Y} iso => by
      have hses_bwd := E.iso_ses iso.bwd iso.fwd iso.bwd_fwd iso.fwd_bwd
      have he : E.IsEpi iso.bwd := E.ses_epi hses_bwd
      have hcomp : QSpanComp E (QSpan.epiEdge E X) (epiSpan E iso.bwd he)
          (QSpan.epiEdge E Y) := by
        refine ⟨rfl, rfl, rfl, iso.bwd, E.id Y, E.zero, E.fromZero Y, E.fromZero Y,
          he, E.mono_id Y, ?_, hses_bwd, hses_bwd, ?_, ?_, ?_⟩
        · dsimp [QSpan.epiEdge, epiSpan]; rw [E.comp_id, E.id_comp]
        · exact E.comp_id _
        · dsimp [QSpan.epiEdge]; exact (E.toZero_unique _).symm
        · dsimp [QSpan.epiEdge, epiSpan]; exact (E.id_comp _).symm
      have h1 := pi1Q_comp_rel E hcomp
      rw [pi1Q_epiSpan_eq_epiEdge E (E.fromZero Y) iso.bwd hses_bwd] at h1
      have hzero_edge : pi1Q.ofSpan (QSpan.epiEdge E E.zero) = (pi1Q E).one := by
        have hiso : QSpanIso E (QSpan.epiEdge E E.zero) (QSpan.treeMono E E.zero) := by
          refine ⟨rfl, rfl, ⟨E.id E.zero, E.id E.zero, E.id_comp _, E.id_comp _⟩, ?_, ?_⟩
          · dsimp [QSpan.epiEdge, QSpan.treeMono]; rw [E.id_comp]; exact E.toZero_unique _
          · dsimp [QSpan.epiEdge, QSpan.treeMono]; rw [E.id_comp]; exact (E.fromZero_unique _).symm
        exact (pi1Q_span_iso E hiso).trans (pi1Q_treeMono_eq_one E E.zero)
      rw [hzero_edge, (pi1Q E).one_mul] at h1
      exact h1)
    (fun {X Y Z i p} hses => by
      have hcomp : QSpanComp E (QSpan.epiEdge E Z) (epiSpan E p (E.ses_epi hses))
          (QSpan.epiEdge E Y) := by
        refine ⟨rfl, rfl, rfl, p, E.id Y, X, i, i,
          E.ses_epi hses, E.mono_id Y, ?_, hses, hses, ?_, ?_, ?_⟩
        · dsimp [QSpan.epiEdge, epiSpan]; rw [E.comp_id, E.id_comp]
        · exact E.comp_id _
        · dsimp [QSpan.epiEdge]; exact (E.toZero_unique _).symm
        · dsimp [QSpan.epiEdge, epiSpan]; rw [E.id_comp]
      have h1 := pi1Q_comp_rel E hcomp
      rw [pi1Q_epiSpan_eq_epiEdge E i p hses] at h1
      exact h1)

lemma K0ToPi1Q_ofObj (E : ExactCat) (X : E.Obj) :
    (K0ToPi1Q E).toFun (K0.ofObj X) = pi1Q.ofSpan (QSpan.epiEdge E X) :=
  (pi1Q E).mul_one (pi1Q.ofSpan (QSpan.epiEdge E X))

/-- Backward map `pi1Q E → K0 E` sending `[u] ↦ [ker u.epi]`. -/
def pi1QToK0 (E : ExactCat) : GroupHom (pi1Q E) (K0 E) :=
  pi1Q.lift (K0 E) (fun u => K0.ofObj (E.kerObj u.epi u.isEpi))
    (fun X => by
      have hses1 := E.ker_ses (QSpan.treeMono E X).epi (QSpan.treeMono E X).isEpi
      have hses2 := E.ses_zero_left E.zero
      rcases E.ses_ker_iso hses1 hses2 with ⟨θ, θinv, h1, h2, _⟩
      have hiso : ExactIso E (E.kerObj (QSpan.treeMono E X).epi (QSpan.treeMono E X).isEpi) E.zero :=
        ⟨θ, θinv, h1, h2⟩
      exact (Quot.sound (K0Rel.iso_rel (E := E) [] [] hiso)).trans
        (Quot.sound (K0Rel.zero_rel (E := E) [] [])))
    (fun {u v} hiso => by
      cases u with | mk s₁ t₁ m₁ ep₁ mn₁ hep₁ hmn₁ =>
      cases v with | mk s₂ t₂ m₂ ep₂ mn₂ hep₂ hmn₂ =>
      rcases hiso with ⟨hsrc, htgt, θ, hepi, _⟩
      dsimp at hsrc htgt θ hepi
      subst hsrc
      subst htgt
      -- `E.comp θ.fwd ep₂ = ep₁`, so `E.comp (kerHom ep₁) θ.fwd` is a kernel of `ep₂`
      have hses1 : E.SES (E.kerHom ep₁ hep₁) (E.comp θ.fwd ep₂) := by
        rw [hepi]; exact E.ker_ses ep₁ hep₁
      have hses2 := E.ker_ses ep₂ hep₂
      have hses_theta := E.iso_ses θ.fwd θ.bwd θ.fwd_bwd θ.bwd_fwd
      rcases E.epi_comp_ker_ses hses_theta hses1 hses2 with ⟨a, b, hab⟩
      have hzero_k0 : K0.ofObj E.zero = (K0 E).one := Quot.sound (K0Rel.zero_rel (E := E) [] [])
      have hrel : (K0 E).mul (K0.ofObj E.zero) (K0.ofObj (E.kerObj ep₂ hep₂)) =
          K0.ofObj (E.kerObj ep₁ hep₁) := Quot.sound (K0Rel.ses_rel (E := E) [] [] hab)
      rw [hzero_k0, (K0 E).one_mul] at hrel
      exact hrel.symm)
    (fun {u v w} hcomp => by
      cases u with | mk s₁ t₁ m₁ ep₁ mn₁ hep₁ hmn₁ =>
      cases v with | mk s₂ t₂ m₂ ep₂ mn₂ hep₂ hmn₂ =>
      cases w with | mk s₃ t₃ m₃ ep₃ mn₃ hep₃ hmn₃ =>
      rcases hcomp with ⟨hmid, hsrc, htgt, π₁, π₂, K, k, k', _, _, _, hk, hk', _, hepi, _⟩
      dsimp at hmid hsrc htgt π₁ π₂ K k k' hk hk' hepi
      subst hmid
      subst hsrc
      subst htgt
      have hses_w : E.SES (E.kerHom ep₃ hep₃) (E.comp π₁ ep₁) := by
        rw [← hepi]; exact E.ker_ses ep₃ hep₃
      have hses_u := E.ker_ses ep₁ hep₁
      rcases E.epi_comp_ker_ses hk' hses_w hses_u with ⟨a, b, hab⟩
      have hrel : (K0 E).mul (K0.ofObj K) (K0.ofObj (E.kerObj ep₁ hep₁)) =
          K0.ofObj (E.kerObj ep₃ hep₃) := Quot.sound (K0Rel.ses_rel (E := E) [] [] hab)
      rcases E.ses_ker_iso (E.ker_ses ep₂ hep₂) hk with ⟨θ, θinv, h1, h2, _⟩
      have hiso : ExactIso E (E.kerObj ep₂ hep₂) K := ⟨θ, θinv, h1, h2⟩
      have hk_eq : K0.ofObj (E.kerObj ep₂ hep₂) = K0.ofObj K :=
        Quot.sound (K0Rel.iso_rel (E := E) [] [] hiso)
      rw [hk_eq]
      exact hrel)

lemma pi1QToK0_ofSpan (E : ExactCat) (u : QSpan E) :
    (pi1QToK0 E).toFun (pi1Q.ofSpan u) = K0.ofObj (E.kerObj u.epi u.isEpi) :=
  (K0 E).mul_one (K0.ofObj (E.kerObj u.epi u.isEpi))

def K0IsoPi1Q (E : ExactCat) : GroupIso (K0 E) (pi1Q E) where
  toHom := K0ToPi1Q E
  invHom := pi1QToK0 E
  left_inv := by
    intro x
    exact K0.hom_ext (groupHomComp (K0ToPi1Q E) (pi1QToK0 E))
      { toFun := fun y => y, map_one := rfl, map_mul := fun _ _ => rfl } (fun X => by
        dsimp [groupHomComp]
        rw [K0ToPi1Q_ofObj E X, pi1QToK0_ofSpan E (QSpan.epiEdge E X)]
        rcases E.ses_ker_iso (E.ker_ses (QSpan.epiEdge E X).epi (QSpan.epiEdge E X).isEpi)
          (E.ses_zero_right X) with ⟨θ, θinv, h1, h2, _⟩
        exact Quot.sound (K0Rel.iso_rel (E := E) [] [] ⟨θ, θinv, h1, h2⟩)) x
  right_inv := by
    intro y
    exact pi1Q.hom_ext (groupHomComp (pi1QToK0 E) (K0ToPi1Q E))
      { toFun := fun z => z, map_one := rfl, map_mul := fun _ _ => rfl } (fun u => by
        dsimp [groupHomComp]
        rw [pi1QToK0_ofSpan E u, K0ToPi1Q_ofObj E (E.kerObj u.epi u.isEpi)]
        exact (pi1Q_ofSpan_eq_epiEdge_ker E u).symm) y

lemma K0IsoPi1Q_natural {E₁ E₂ : ExactCat} (F : ExactFunctor E₁ E₂)
    (hzero : F.obj E₁.zero = E₂.zero)
    (Φ₁ : GroupIso (K0 E₁) (pi1Q E₁)) (Φ₂ : GroupIso (K0 E₂) (pi1Q E₂))
    (h₁ : ∀ X : E₁.Obj, Φ₁.toHom.toFun (K0.ofObj X) = pi1Q.ofSpan (QSpan.epiEdge E₁ X))
    (h₂ : ∀ Y : E₂.Obj, Φ₂.toHom.toFun (K0.ofObj Y) = pi1Q.ofSpan (QSpan.epiEdge E₂ Y))
    (x : (K0 E₁).Carrier) :
    (pi1Q.map F hzero).toFun (Φ₁.toHom.toFun x) = Φ₂.toHom.toFun ((K0.map F).toFun x) := by
  exact K0.hom_ext (groupHomComp Φ₁.toHom (pi1Q.map F hzero))
    (groupHomComp (K0.map F) Φ₂.toHom) (fun X => by
      dsimp [groupHomComp]
      rw [h₁ X]
      have hmapK0 : (K0.map F).toFun (K0.ofObj X) = K0.ofObj (F.obj X) := rfl
      rw [hmapK0, h₂ (F.obj X)]
      have hmapPi1 : (pi1Q.map F hzero).toFun (pi1Q.ofSpan (QSpan.epiEdge E₁ X)) =
          pi1Q.ofSpan (QSpan.map F (QSpan.epiEdge E₁ X)) := rfl
      rw [hmapPi1]
      apply pi1Q_span_iso E₂
      have aux : ∀ (z : E₂.Obj) (hz : z = E₂.zero) (e : E₂.Hom (F.obj X) z)
          (m : E₂.Hom (F.obj X) (F.obj X)),
          m = E₂.id (F.obj X) →
          ∃ (hsrc : z = E₂.zero) (htgt : F.obj X = F.obj X) (θ : ExactIso E₂ (F.obj X) (F.obj X)),
            E₂.comp θ.fwd (E₂.toZero (F.obj X)) = hsrc ▸ e ∧
            E₂.comp θ.fwd (E₂.id (F.obj X)) = m := by
        intro z hz e m hm
        subst hz
        refine ⟨rfl, rfl, ⟨E₂.id (F.obj X), E₂.id (F.obj X), E₂.id_comp _, E₂.id_comp _⟩, ?_, ?_⟩
        · rw [E₂.id_comp]; exact (E₂.toZero_unique e).symm
        · rw [E₂.id_comp, hm]
      exact aux (F.obj E₁.zero) hzero (F.map (E₁.toZero X)) (F.map (E₁.id X)) (F.map_id X)) x

/-! ### Part (2): Serre Localization & Homotopy Fibration Sequences -/

lemma K0_serre_comp_eq_one (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B)
    (x : (K0 (serreExactCat A B)).Carrier) :
    (K0.map L.s).toFun ((K0.map (serreIncl A B)).toFun x) = (K0 L.quotCat).one := by
  exact K0.hom_ext (groupHomComp (K0.map (serreIncl A B)) (K0.map L.s))
    { toFun := fun _ => (K0 L.quotCat).one, map_one := rfl,
      map_mul := fun _ _ => ((K0 L.quotCat).mul_one _).symm } (fun X => by
      dsimp [groupHomComp]
      have h1 : (K0.map L.s).toFun ((K0.map (serreIncl A B)).toFun (K0.ofObj X)) =
          K0.ofObj (L.s.obj X.val) := rfl
      rw [h1]
      rcases (L.s_zero_iff X.val).mpr X.property with ⟨iso⟩
      exact (Quot.sound (K0Rel.iso_rel (E := L.quotCat) [] [] iso)).trans
        (Quot.sound (K0Rel.zero_rel (E := L.quotCat) [] []))) x

lemma pi1Q_serre_comp_eq_one (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B)
    (x : (pi1Q (serreExactCat A B)).Carrier) :
    (pi1Q.map L.s L.s_zero).toFun ((pi1Q.map (serreIncl A B) rfl).toFun x) =
      (pi1Q L.quotCat).one := by
  let ΦB := K0IsoPi1Q (serreExactCat A B)
  let ΦA := K0IsoPi1Q A
  let ΦQ := K0IsoPi1Q L.quotCat
  have hx := ΦB.right_inv x
  rw [← hx]
  rw [K0IsoPi1Q_natural (serreIncl A B) rfl ΦB ΦA
    (K0ToPi1Q_ofObj (serreExactCat A B)) (K0ToPi1Q_ofObj A)]
  rw [K0IsoPi1Q_natural L.s L.s_zero ΦA ΦQ
    (K0ToPi1Q_ofObj A) (K0ToPi1Q_ofObj L.quotCat)]
  rw [K0_serre_comp_eq_one A B L]
  exact ΦQ.toHom.map_one

lemma K0_serre_surj (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B) :
    IsSurjective (K0.map L.s) := by
  intro y
  induction y using Quot.ind with | _ w =>
  induction w with
  | nil => exact ⟨(K0 A).one, (K0.map L.s).map_one⟩
  | cons g rest ih =>
    rcases ih with ⟨xr, hxr⟩
    have hcons : Quot.mk (K0Rel L.quotCat) (g :: rest) =
        (K0 L.quotCat).mul (Quot.mk (K0Rel L.quotCat) [g]) (Quot.mk (K0Rel L.quotCat) rest) := rfl
    rw [hcons, ← hxr]
    cases g with
    | pos Y =>
      rcases L.liftObj_iso Y with ⟨iso⟩
      refine ⟨(K0 A).mul (K0.ofObj (L.liftObj Y)) xr, ?_⟩
      rw [(K0.map L.s).map_mul]
      have hY : (K0.map L.s).toFun (K0.ofObj (L.liftObj Y)) = K0.ofObj Y :=
        Quot.sound (K0Rel.iso_rel (E := L.quotCat) [] [] iso)
      rw [hY]
      rfl
    | neg Y =>
      rcases L.liftObj_iso Y with ⟨iso⟩
      refine ⟨(K0 A).mul ((K0 A).inv (K0.ofObj (L.liftObj Y))) xr, ?_⟩
      rw [(K0.map L.s).map_mul, groupHom_map_inv]
      have hY : (K0.map L.s).toFun (K0.ofObj (L.liftObj Y)) = K0.ofObj Y :=
        Quot.sound (K0Rel.iso_rel (E := L.quotCat) [] [] iso)
      rw [hY]
      rfl

/-- Quotient of an abelian group `G` by the image of `f : H → G`. -/
def CokerRel {H G : GroupObj} (f : GroupHom H G) (a b : G.Carrier) : Prop :=
  ∃ h : H.Carrier, G.mul a (G.inv b) = f.toFun h

lemma cokerRel_refl {H G : GroupObj} (f : GroupHom H G) (a : G.Carrier) :
    CokerRel f a a :=
  ⟨H.one, by rw [G.mul_right_inv, f.map_one]⟩

lemma cokerRel_symm {H G : GroupObj} (f : GroupHom H G)
    {a b : G.Carrier} (hab : CokerRel f a b) : CokerRel f b a := by
  rcases hab with ⟨h, hh⟩
  refine ⟨H.inv h, ?_⟩
  rw [groupHom_map_inv, ← hh]
  apply group_inv_unique G
  rw [G.mul_assoc, ← G.mul_assoc (G.inv b) b (G.inv a), G.mul_left_inv, G.one_mul, G.mul_right_inv]

lemma cokerRel_trans {H G : GroupObj} (f : GroupHom H G)
    {a b c : G.Carrier} (hab : CokerRel f a b) (hbc : CokerRel f b c) :
    CokerRel f a c := by
  rcases hab with ⟨h₁, hh₁⟩
  rcases hbc with ⟨h₂, hh₂⟩
  refine ⟨H.mul h₁ h₂, ?_⟩
  rw [f.map_mul, ← hh₁, ← hh₂]
  rw [G.mul_assoc, ← G.mul_assoc (G.inv b) b (G.inv c), G.mul_left_inv, G.one_mul]

def cokerSetoid {H G : GroupObj} (f : GroupHom H G) : Setoid G.Carrier where
  r := CokerRel f
  iseqv := ⟨cokerRel_refl f, cokerRel_symm f, cokerRel_trans f⟩

def cokerGroup {H G : GroupObj} (f : GroupHom H G)
    (hcomm : ∀ x y : G.Carrier, G.mul x y = G.mul y x) : GroupObj :=
  let s := cokerSetoid f
  { Carrier := Quotient s
    mul := Quotient.lift₂ (fun a b => Quotient.mk s (G.mul a b)) (fun a₁ b₁ a₂ b₂ ha hb => by
      apply Quotient.sound
      rcases ha with ⟨h₁, hh₁⟩
      rcases hb with ⟨h₂, hh₂⟩
      refine ⟨H.mul h₁ h₂, ?_⟩
      rw [f.map_mul, ← hh₁, ← hh₂]
      have hinv : G.inv (G.mul a₂ b₂) = G.mul (G.inv b₂) (G.inv a₂) := by
        apply (group_inv_unique G ?_).symm
        rw [G.mul_assoc, ← G.mul_assoc b₂ (G.inv b₂), G.mul_right_inv, G.one_mul, G.mul_right_inv]
      rw [hinv]
      calc G.mul (G.mul a₁ b₁) (G.mul (G.inv b₂) (G.inv a₂))
          = G.mul a₁ (G.mul b₁ (G.mul (G.inv b₂) (G.inv a₂))) := G.mul_assoc _ _ _
        _ = G.mul a₁ (G.mul (G.mul b₁ (G.inv b₂)) (G.inv a₂)) := by rw [G.mul_assoc]
        _ = G.mul a₁ (G.mul (G.inv a₂) (G.mul b₁ (G.inv b₂))) := by rw [hcomm (G.mul b₁ (G.inv b₂)) (G.inv a₂)]
        _ = G.mul (G.mul a₁ (G.inv a₂)) (G.mul b₁ (G.inv b₂)) := (G.mul_assoc _ _ _).symm)
    one := Quotient.mk s G.one
    inv := Quotient.lift (fun a => Quotient.mk s (G.inv a)) (fun a b hab => by
      apply Quotient.sound
      rcases hab with ⟨h, hh⟩
      refine ⟨H.inv h, ?_⟩
      rw [groupHom_map_inv, ← hh]
      have hinv_inv : G.inv (G.inv b) = b := by
        apply (group_inv_unique G (G.mul_left_inv b)).symm
      rw [hinv_inv]
      apply group_inv_unique G
      rw [G.mul_assoc, hcomm (G.inv a) b,
        ← G.mul_assoc (G.inv b) b (G.inv a), G.mul_left_inv, G.one_mul, G.mul_right_inv])
    mul_assoc := fun a b c => by
      induction a using Quotient.ind with | _ x =>
      induction b using Quotient.ind with | _ y =>
      induction c using Quotient.ind with | _ z =>
      exact congrArg (Quotient.mk s) (G.mul_assoc x y z)
    one_mul := fun a => by
      induction a using Quotient.ind with | _ x =>
      exact congrArg (Quotient.mk s) (G.one_mul x)
    mul_one := fun a => by
      induction a using Quotient.ind with | _ x =>
      exact congrArg (Quotient.mk s) (G.mul_one x)
    mul_left_inv := fun a => by
      induction a using Quotient.ind with | _ x =>
      exact congrArg (Quotient.mk s) (G.mul_left_inv x)
    mul_right_inv := fun a => by
      induction a using Quotient.ind with | _ x =>
      exact congrArg (Quotient.mk s) (G.mul_right_inv x) }

lemma K0_serre_exact (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B) :
    IsExactAt (K0.map (serreIncl A B)) (K0.map L.s) := by
  refine ⟨K0_serre_comp_eq_one A B L, ?_⟩
  let e := K0.map (serreIncl A B)
  let sSetoid := cokerSetoid e
  let C := cokerGroup e (K0_comm A)
  let q : (K0 A).Carrier → C.Carrier := Quotient.mk sSetoid
  have hq_mul : ∀ a b : (K0 A).Carrier, q ((K0 A).mul a b) = C.mul (q a) (q b) := fun _ _ => rfl
  have hq_B : ∀ X : A.Obj, B.mem X → q (K0.ofObj X) = C.one := fun X hX => by
    apply Quotient.sound
    refine ⟨K0.ofObj ⟨X, hX⟩, ?_⟩
    have hinv1 : (K0 A).inv (K0 A).one = (K0 A).one := by
      apply (group_inv_unique (K0 A) ((K0 A).mul_one _)).symm
    rw [hinv1, (K0 A).mul_one]
    rfl
  have hq_iso_s : ∀ {X₁ X₂ : A.Obj},
      Nonempty (ExactIso L.quotCat (L.s.obj X₁) (L.s.obj X₂)) →
      q (K0.ofObj X₁) = q (K0.ofObj X₂) := by
    intro X₁ X₂ hiso
    rcases L.iso_roof hiso with
      ⟨Z, I₁, I₂, K₁, C₁, K₂, C₂, k₁, q₁, j₁, c₁, k₂, q₂, j₂, c₂,
       hK₁, hC₁, hK₂, hC₂, hs₁, hs₂, hs₃, hs₄⟩
    have heq₁ : q (K0.ofObj Z) = q (K0.ofObj I₁) := by
      have h : (K0 A).mul (K0.ofObj K₁) (K0.ofObj I₁) = K0.ofObj Z :=
        Quot.sound (K0Rel.ses_rel (E := A) [] [] hs₁)
      rw [← h, hq_mul, hq_B K₁ hK₁, C.one_mul]
    have heq₂ : q (K0.ofObj X₁) = q (K0.ofObj I₁) := by
      have h : (K0 A).mul (K0.ofObj I₁) (K0.ofObj C₁) = K0.ofObj X₁ :=
        Quot.sound (K0Rel.ses_rel (E := A) [] [] hs₂)
      rw [← h, hq_mul, hq_B C₁ hC₁, C.mul_one]
    have heq₃ : q (K0.ofObj Z) = q (K0.ofObj I₂) := by
      have h : (K0 A).mul (K0.ofObj K₂) (K0.ofObj I₂) = K0.ofObj Z :=
        Quot.sound (K0Rel.ses_rel (E := A) [] [] hs₃)
      rw [← h, hq_mul, hq_B K₂ hK₂, C.one_mul]
    have heq₄ : q (K0.ofObj X₂) = q (K0.ofObj I₂) := by
      have h : (K0 A).mul (K0.ofObj I₂) (K0.ofObj C₂) = K0.ofObj X₂ :=
        Quot.sound (K0Rel.ses_rel (E := A) [] [] hs₄)
      rw [← h, hq_mul, hq_B C₂ hC₂, C.mul_one]
    exact heq₂.trans (heq₁.symm.trans (heq₃.trans heq₄.symm))
  let ψ : GroupHom (K0 L.quotCat) C :=
    K0.lift C (fun Y => q (K0.ofObj (L.liftObj Y)))
      (by
        have hB : B.mem (L.liftObj L.quotCat.zero) :=
          (L.s_zero_iff _).mp (L.liftObj_iso L.quotCat.zero)
        exact hq_B _ hB)
      (fun {Y₁ Y₂} iso => by
        rcases L.liftObj_iso Y₁ with ⟨i₁⟩
        rcases L.liftObj_iso Y₂ with ⟨i₂⟩
        apply hq_iso_s
        refine ⟨{
          fwd := L.quotCat.comp (L.quotCat.comp i₁.fwd iso.fwd) i₂.bwd
          bwd := L.quotCat.comp (L.quotCat.comp i₂.fwd iso.bwd) i₁.bwd
          fwd_bwd := by
            rw [L.quotCat.comp_assoc, L.quotCat.comp_assoc, L.quotCat.comp_assoc,
              ← L.quotCat.comp_assoc i₂.bwd i₂.fwd, i₂.bwd_fwd, L.quotCat.id_comp,
              ← L.quotCat.comp_assoc iso.fwd iso.bwd, iso.fwd_bwd, L.quotCat.id_comp, i₁.fwd_bwd]
          bwd_fwd := by
            rw [L.quotCat.comp_assoc, L.quotCat.comp_assoc, L.quotCat.comp_assoc,
              ← L.quotCat.comp_assoc i₁.bwd i₁.fwd, i₁.bwd_fwd, L.quotCat.id_comp,
              ← L.quotCat.comp_assoc iso.bwd iso.fwd, iso.bwd_fwd, L.quotCat.id_comp, i₂.fwd_bwd] }⟩)
      (fun {Y₁ Y₂ Y₃ i p} hses => by
        rcases L.lift_ses hses with ⟨X₁, X₂, X₃, iA, pA, hsesA, hi₁, hi₂, hi₃⟩
        have mkIso : ∀ {Y : L.quotCat.Obj} {X : A.Obj},
            Nonempty (ExactIso L.quotCat (L.s.obj X) Y) →
            q (K0.ofObj (L.liftObj Y)) = q (K0.ofObj X) := by
          intro Y X hX
          rcases L.liftObj_iso Y with ⟨iL⟩
          rcases hX with ⟨iX⟩
          apply hq_iso_s
          exact ⟨{
            fwd := L.quotCat.comp iL.fwd iX.bwd
            bwd := L.quotCat.comp iX.fwd iL.bwd
            fwd_bwd := by
              rw [L.quotCat.comp_assoc, ← L.quotCat.comp_assoc iX.bwd iX.fwd,
                iX.bwd_fwd, L.quotCat.id_comp, iL.fwd_bwd]
            bwd_fwd := by
              rw [L.quotCat.comp_assoc, ← L.quotCat.comp_assoc iL.bwd iL.fwd,
                iL.bwd_fwd, L.quotCat.id_comp, iX.fwd_bwd] }⟩
        rw [mkIso hi₁, mkIso hi₂, mkIso hi₃, ← hq_mul]
        exact congrArg q (Quot.sound (K0Rel.ses_rel (E := A) [] [] hsesA)))
  have hψs : ∀ x : (K0 A).Carrier, ψ.toFun ((K0.map L.s).toFun x) = q x := by
    let qHom : GroupHom (K0 A) C := ⟨q, rfl, fun _ _ => rfl⟩
    exact K0.hom_ext (groupHomComp (K0.map L.s) ψ) qHom (fun X => by
      dsimp [groupHomComp, qHom, ψ]
      have h1 : (K0.map L.s).toFun (K0.ofObj X) = K0.ofObj (L.s.obj X) := rfl
      rw [h1, K0.lift_ofObj]
      exact hq_iso_s (L.liftObj_iso (L.s.obj X)))
  intro y hy
  have hqy : q y = C.one := by
    rw [← hψs y, hy, ψ.map_one]
  have hrel : CokerRel e y (K0 A).one := Quotient.exact hqy
  rcases hrel with ⟨x, hx⟩
  have hinv1 : (K0 A).inv (K0 A).one = (K0 A).one := by
    apply (group_inv_unique (K0 A) ((K0 A).mul_one _)).symm
  rw [hinv1, (K0 A).mul_one] at hx
  exact ⟨x, hx.symm⟩

lemma homotopy_fibration_to_K0_exact
    (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B)
    (F E Q : PointedHomotopyData)
    (i : PointedHomotopyMap F E) (p : PointedHomotopyMap E Q)
    (eF : GroupIso (F.piSucc 0) (pi1Q (serreExactCat A B)))
    (eE : GroupIso (E.piSucc 0) (pi1Q A))
    (_eQ : GroupIso (Q.piSucc 0) (pi1Q L.quotCat))
    (_hpi0 : F.pi0 = pi0Q (serreExactCat A B))
    (hi : ∀ x, eE.toHom.toFun ((i.mapSucc 0).toFun x) =
      (pi1Q.map (serreIncl A B) rfl).toFun (eF.toHom.toFun x))
    (_hp : ∀ y, _eQ.toHom.toFun ((p.mapSucc 0).toFun y) =
      (pi1Q.map L.s L.s_zero).toFun (eE.toHom.toFun y))
    (H : HomotopyFibrationSeq F E Q i p) :
    ∃ d0 : GroupHom (Q.piSucc 1) (K0 (serreExactCat A B)),
      IsExactAt d0 (K0.map (serreIncl A B)) ∧
      IsExactAt (K0.map (serreIncl A B)) (K0.map L.s) ∧
      IsSurjective (K0.map L.s) := by
  let ΦB := K0IsoPi1Q (serreExactCat A B)
  let ΦA := K0IsoPi1Q A
  let d0 : GroupHom (Q.piSucc 1) (K0 (serreExactCat A B)) :=
    groupHomComp (groupHomComp (H.boundary 0) eF.toHom) ΦB.invHom
  refine ⟨d0, ?_, K0_serre_exact A B L, K0_serre_surj A B L⟩
  have hnat : ∀ x : (K0 (serreExactCat A B)).Carrier,
      (pi1Q.map (serreIncl A B) rfl).toFun (ΦB.toHom.toFun x) =
        ΦA.toHom.toFun ((K0.map (serreIncl A B)).toFun x) :=
    K0IsoPi1Q_natural (serreIncl A B) rfl ΦB ΦA
      (K0ToPi1Q_ofObj (serreExactCat A B)) (K0ToPi1Q_ofObj A)
  rcases H.exact_F 0 with ⟨hF1, hF2⟩
  refine ⟨?_, ?_⟩
  · intro q
    dsimp [d0, groupHomComp]
    have h1 := hnat (ΦB.invHom.toFun (eF.toHom.toFun ((H.boundary 0).toFun q)))
    rw [ΦB.right_inv, ← hi ((H.boundary 0).toFun q), hF1 q, eE.toHom.map_one] at h1
    have h2 := congrArg ΦA.invHom.toFun h1
    rw [ΦA.invHom.map_one, ΦA.left_inv] at h2
    exact h2.symm
  · intro y hy
    let xF := eF.invHom.toFun (ΦB.toHom.toFun y)
    have hix : (i.mapSucc 0).toFun xF = (E.piSucc 0).one := by
      have h1 := hi xF
      rw [eF.right_inv, hnat y, hy, ΦA.toHom.map_one] at h1
      have h2 := congrArg eE.invHom.toFun h1
      rw [eE.left_inv, eE.invHom.map_one] at h2
      exact h2
    rcases hF2 xF hix with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    dsimp [d0, groupHomComp]
    rw [hq, eF.right_inv, ΦB.left_inv]

/-! ### Part (3): Strict Strength of Homotopy Fibration -/

def trivialGroup : GroupObj where
  Carrier := Unit
  mul := fun _ _ => ()
  one := ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  mul_left_inv := fun _ => rfl
  mul_right_inv := fun _ => rfl

def trivialHom (G : GroupObj) : GroupHom G trivialGroup where
  toFun := fun _ => ()
  map_one := rfl
  map_mul := fun _ _ => rfl

lemma part3_counterexample :
    ∃ (F E B : PointedHomotopyData)
      (i : PointedHomotopyMap F E) (p : PointedHomotopyMap E B),
      (∀ x y : F.pi0, x = y) ∧
      (∀ x y : E.pi0, x = y) ∧
      (∀ x y : B.pi0, x = y) ∧
      IsExactAt (i.mapSucc 0) (p.mapSucc 0) ∧
      IsSurjective (p.mapSucc 0) ∧
      ¬ Nonempty (HomotopyFibrationSeq F E B i p) := by
  let F : PointedHomotopyData :=
    { pi0 := Unit
      base0 := ()
      piSucc := fun n => match n with | 1 => intGroup | _ => trivialGroup }
  let E : PointedHomotopyData :=
    { pi0 := Unit
      base0 := ()
      piSucc := fun _ => trivialGroup }
  let B : PointedHomotopyData :=
    { pi0 := Unit
      base0 := ()
      piSucc := fun _ => trivialGroup }
  let i : PointedHomotopyMap F E :=
    { map0 := fun _ => ()
      map0_base := rfl
      mapSucc := fun n => trivialHom (F.piSucc n) }
  let p : PointedHomotopyMap E B :=
    { map0 := fun _ => ()
      map0_base := rfl
      mapSucc := fun n => trivialHom (E.piSucc n) }
  refine ⟨F, E, B, i, p,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
    fun _ => ⟨(), rfl⟩, ?_⟩
  rintro ⟨H⟩
  rcases (H.exact_F 1).2 (1 : Int) rfl with ⟨u, hu⟩
  have hu0 : u = () := rfl
  rw [hu0] at hu
  have h1 := (H.boundary 1).map_one
  have h01 : (0 : Int) = 1 := h1.symm.trans hu
  exact Int.zero_ne_one h01

/-! ### Part (4): Concrete Non-Vacuous Serre Localization (`K_0(B) ≅ ℤ`, `K_0(A) ≅ ℤ × ℤ`, `K_0(A/B) ≅ ℤ`) -/

/-- Partial injections `Fin m ⇀ Fin n`. -/
structure PartInj (m n : Nat) where
  fn : Fin m → Option (Fin n)
  inj : ∀ {i j : Fin m} {y : Fin n}, fn i = some y → fn j = some y → i = j

lemma PartInj.ext {m n : Nat} {f g : PartInj m n} (h : ∀ i, f.fn i = g.fn i) : f = g := by
  cases f; cases g; congr; funext i; exact h i

def PartInj.id (m : Nat) : PartInj m m where
  fn := fun i => some i
  inj := fun h1 h2 => Option.some.inj (h1.trans h2.symm)

def PartInj.comp {m n k : Nat} (f : PartInj m n) (g : PartInj n k) : PartInj m k where
  fn := fun i => (f.fn i).bind g.fn
  inj := by
    intro i j y hi hj
    cases hfi : f.fn i with
    | none => simp [hfi] at hi
    | some a =>
      cases hfj : f.fn j with
      | none => simp [hfj] at hj
      | some b =>
        simp [hfi] at hi
        simp [hfj] at hj
        have hab : a = b := g.inj hi hj
        subst hab
        exact f.inj hfi hfj

def PartInj.toZero (m : Nat) : PartInj m 0 where
  fn := fun _ => none
  inj := fun h1 _ => nomatch h1

def PartInj.fromZero (n : Nat) : PartInj 0 n where
  fn := fun i => Fin.elim0 i
  inj := fun {i} => Fin.elim0 i

def PartInj.IsMono {m n : Nat} (f : PartInj m n) : Prop :=
  ∀ i : Fin m, (f.fn i).isSome = true

def PartInj.IsEpi {m n : Nat} (f : PartInj m n) : Prop :=
  ∀ j : Fin n, ∃ i : Fin m, f.fn i = some j

def PartInj.SES {m n k : Nat} (i : PartInj m n) (p : PartInj n k) : Prop :=
  i.IsMono ∧ p.IsEpi ∧
  (∀ x : Fin m, ∀ y : Fin n, i.fn x = some y → p.fn y = none) ∧
  (∀ y : Fin n, p.fn y = none → ∃ x : Fin m, i.fn x = some y)

/-- List of elements `y : Fin n` where `p.fn y = none`. -/
def kerList {n k : Nat} (p : PartInj n k) : List (Fin n) :=
  (List.finRange n).filter (fun y => (p.fn y).isNone)

lemma mem_kerList {n k : Nat} (p : PartInj n k) (y : Fin n) :
    y ∈ kerList p ↔ p.fn y = none := by
  simp [kerList, List.mem_filter, List.mem_finRange, Option.isNone_iff_eq_none]

lemma kerList_nodup {n k : Nat} (p : PartInj n k) : (kerList p).Nodup :=
  (List.nodup_finRange n).filter _

lemma nodup_get_inj {α : Type} {l : List α} (hnd : l.Nodup) {i j : Fin l.length}
    (h : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, ht⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp only [List.get_cons_zero] at h
        exact absurd (h ▸ List.get_mem t j') ha
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp only [List.get_cons_zero] at h
        exact absurd (h.symm ▸ List.get_mem t i') ha
      | succ j' =>
        exact congrArg Fin.succ (ih ht h)

def PartInj.kerHom {n k : Nat} (p : PartInj n k) : PartInj (kerList p).length n where
  fn := fun idx => some ((kerList p).get idx)
  inj := by
    intro i j y hi hj
    have hget : (kerList p).get i = (kerList p).get j :=
      Option.some.inj (hi.trans hj.symm)
    exact nodup_get_inj (kerList_nodup p) hget

lemma PartInj.ker_ses {n k : Nat} (p : PartInj n k) (hp : p.IsEpi) :
    PartInj.SES (PartInj.kerHom p) p := by
  refine ⟨fun _ => rfl, hp, ?_, ?_⟩
  · intro x y hxy
    have hy : y = (kerList p).get x := (Option.some.inj hxy).symm
    rw [hy]
    exact (mem_kerList p _).mp (List.get_mem _ _)
  · intro y hy
    have hmem : y ∈ kerList p := (mem_kerList p y).mpr hy
    rcases List.mem_iff_get.mp hmem with ⟨idx, hidx⟩
    exact ⟨idx, congrArg some hidx⟩

/-- Helper: extract a witness `x` from `∃ x : Fin m, f.fn x = some y` using `Classical.choose`. -/
noncomputable def PartInj.ses_ker_iso_aux {m₁ m₂ n k : Nat}
    (i₁ : PartInj m₁ n) (i₂ : PartInj m₂ n) (p : PartInj n k)
    (h₁ : PartInj.SES i₁ p) (h₂ : PartInj.SES i₂ p) : PartInj m₁ m₂ where
  fn := fun x₁ =>
    let y := Option.get (i₁.fn x₁) (h₁.1 x₁)
    have hy : i₁.fn x₁ = some y := (Option.some_get (h₁.1 x₁)).symm
    have hp : p.fn y = none := h₁.2.2.1 x₁ y hy
    some (Classical.choose (h₂.2.2.2 y hp))
  inj := by
    intro a b u ha hb
    have hu : Classical.choose (h₂.2.2.2 _ (h₁.2.2.1 a _ (Option.some_get (h₁.1 a)).symm)) =
        Classical.choose (h₂.2.2.2 _ (h₁.2.2.1 b _ (Option.some_get (h₁.1 b)).symm)) :=
      Option.some.inj (ha.trans hb.symm)
    have hspecA := Classical.choose_spec (h₂.2.2.2 _ (h₁.2.2.1 a _ (Option.some_get (h₁.1 a)).symm))
    have hspecB := Classical.choose_spec (h₂.2.2.2 _ (h₁.2.2.1 b _ (Option.some_get (h₁.1 b)).symm))
    rw [hu] at hspecA
    have hget : Option.get (i₁.fn a) (h₁.1 a) = Option.get (i₁.fn b) (h₁.1 b) :=
      Option.some.inj (hspecA.symm.trans hspecB)
    have hia : i₁.fn a = some (Option.get (i₁.fn a) (h₁.1 a)) := (Option.some_get (h₁.1 a)).symm
    have hib : i₁.fn b = some (Option.get (i₁.fn b) (h₁.1 b)) := (Option.some_get (h₁.1 b)).symm
    rw [← hget] at hib
    exact i₁.inj hia hib

lemma PartInj.ses_ker_iso_comp {m₁ m₂ n k : Nat}
    (i₁ : PartInj m₁ n) (i₂ : PartInj m₂ n) (p : PartInj n k)
    (h₁ : PartInj.SES i₁ p) (h₂ : PartInj.SES i₂ p) :
    PartInj.comp (PartInj.ses_ker_iso_aux i₁ i₂ p h₁ h₂) i₂ = i₁ := by
  apply PartInj.ext
  intro x₁
  dsimp [PartInj.comp, PartInj.ses_ker_iso_aux]
  rw [Classical.choose_spec (h₂.2.2.2 _ (h₁.2.2.1 x₁ _ (Option.some_get (h₁.1 x₁)).symm))]
  exact Option.some_get (h₁.1 x₁)

/-- The concrete 1D exact category `FinNatCat` of finite sets with partial injections. -/
noncomputable abbrev FinNatCat : ExactCat where
  Obj := Nat
  Hom := PartInj
  id := PartInj.id
  comp := PartInj.comp
  id_comp := fun f => PartInj.ext (fun _ => rfl)
  comp_id := fun f => PartInj.ext (fun i => by
    dsimp [PartInj.comp, PartInj.id]
    cases f.fn i <;> rfl)
  comp_assoc := fun f g h => PartInj.ext (fun i => by
    dsimp [PartInj.comp]
    cases f.fn i <;> rfl)
  zero := 0
  toZero := PartInj.toZero
  fromZero := PartInj.fromZero
  toZero_unique := fun f => PartInj.ext (fun i => by
    dsimp [PartInj.toZero]
    cases h : f.fn i with
    | none => rfl
    | some y => exact Fin.elim0 y)
  fromZero_unique := fun f => PartInj.ext (fun i => Fin.elim0 i)
  IsMono := PartInj.IsMono
  IsEpi := PartInj.IsEpi
  mono_id := fun _ _ => rfl
  epi_id := fun _ j => ⟨j, rfl⟩
  mono_fromZero := fun _ i => Fin.elim0 i
  epi_toZero := fun _ j => Fin.elim0 j
  mono_comp := fun {X Y Z f g} hf hg i => by
    dsimp [PartInj.comp]
    cases hfi : f.fn i with
    | none =>
      have h := hf i
      rw [hfi] at h
      exact nomatch h
    | some y => simp [hg y]
  epi_comp := fun {X Y Z f g} hf hg k => by
    rcases hg k with ⟨j, hj⟩
    rcases hf j with ⟨i, hi⟩
    exact ⟨i, by simp [PartInj.comp, hi, hj]⟩
  SES := PartInj.SES
  ses_mono := fun h => h.1
  ses_epi := fun h => h.2.1
  ses_comp_zero := fun {X Y Z i p} h => PartInj.ext (fun x => by
    dsimp [PartInj.comp, PartInj.toZero, PartInj.fromZero]
    cases hix : i.fn x with
    | none => rfl
    | some y => exact h.2.2.1 x y hix)
  ses_zero_left := fun X =>
    ⟨fun i => Fin.elim0 i, fun j => ⟨j, rfl⟩, fun i => Fin.elim0 i,
     fun y hy => nomatch hy⟩
  ses_zero_right := fun X =>
    ⟨fun _ => rfl, fun j => Fin.elim0 j, fun _ _ _ => rfl, fun y _ => ⟨y, rfl⟩⟩
  iso_ses := fun {X Y} f g hfg hgf => by
    refine ⟨fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i, ?_⟩
    · intro j
      have h := congrArg (fun u => u.fn j) hgf
      dsimp [PartInj.comp, PartInj.id] at h
      cases hgj : g.fn j with
      | none => simp [hgj] at h
      | some i => simp [hgj] at h; exact ⟨i, h⟩
    · intro x hx
      have h := congrArg (fun u => u.fn x) hfg
      dsimp [PartInj.comp, PartInj.id] at h
      simp [hx] at h
  biproduct := fun m n => m + n
  biprod_ses_left := fun m n => by
    let i : PartInj m (m + n) :=
      { fn := fun x => some ⟨x.val, by omega⟩
        inj := fun h1 h2 => Fin.ext (by
          have h := congrArg Fin.val (Option.some.inj (h1.trans h2.symm))
          exact h) }
    let p : PartInj (m + n) n :=
      { fn := fun y => if h : y.val < m then none else some ⟨y.val - m, by omega⟩
        inj := fun {a b z} ha hb => by
          split at ha
          · exact nomatch ha
          · split at hb
            · exact nomatch hb
            · have h := congrArg Fin.val (Option.some.inj (ha.trans hb.symm))
              dsimp at h
              exact Fin.ext (by omega) }
    refine ⟨i, p, fun _ => rfl, ?_, ?_, ?_⟩
    · intro j
      refine ⟨⟨m + j.val, by omega⟩, ?_⟩
      dsimp [p]
      split
      · omega
      · congr 1; exact Fin.ext (by dsimp; omega)
    · intro x y hxy
      have hy : y.val = x.val := (congrArg Fin.val (Option.some.inj hxy)).symm
      dsimp [p]
      split
      · rfl
      · omega
    · intro y hy
      dsimp [p] at hy
      split at hy
      · next hlt =>
        refine ⟨⟨y.val, hlt⟩, ?_⟩
        rfl
      · exact nomatch hy
  biprod_ses_right := fun m n => by
    let i : PartInj n (m + n) :=
      { fn := fun x => some ⟨m + x.val, by omega⟩
        inj := fun h1 h2 => Fin.ext (by
          have h := congrArg Fin.val (Option.some.inj (h1.trans h2.symm))
          dsimp at h
          omega) }
    let p : PartInj (m + n) m :=
      { fn := fun y => if h : y.val < m then some ⟨y.val, h⟩ else none
        inj := fun {a b z} ha hb => by
          split at ha
          · split at hb
            · have h := congrArg Fin.val (Option.some.inj (ha.trans hb.symm))
              exact Fin.ext h
            · exact nomatch hb
          · exact nomatch ha }
    refine ⟨i, p, fun _ => rfl, ?_, ?_, ?_⟩
    · intro j
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      dsimp [p]
      split
      · congr 1
      · omega
    · intro x y hxy
      have hy : y.val = m + x.val := (congrArg Fin.val (Option.some.inj hxy)).symm
      dsimp [p]
      split
      · omega
      · rfl
    · intro y hy
      dsimp [p] at hy
      split at hy
      · exact nomatch hy
      · next hge =>
        refine ⟨⟨y.val - m, by omega⟩, ?_⟩
        dsimp [i]; congr 1; exact Fin.ext (by dsimp; omega)
  kerObj := fun p _ => (kerList p).length
  kerHom := fun p _ => PartInj.kerHom p
  ker_ses := fun p hp => PartInj.ker_ses p hp
  ses_ker_iso := fun {X₁ X₂ Y Z i₁ i₂ p} h₁ h₂ => by
    let θ := PartInj.ses_ker_iso_aux i₁ i₂ p h₁ h₂
    let θinv := PartInj.ses_ker_iso_aux i₂ i₁ p h₂ h₁
    have hcomp1 : PartInj.comp θ i₂ = i₁ := PartInj.ses_ker_iso_comp i₁ i₂ p h₁ h₂
    have hcomp2 : PartInj.comp θinv i₁ = i₂ := PartInj.ses_ker_iso_comp i₂ i₁ p h₂ h₁
    refine ⟨θ, θinv, ?_, ?_, hcomp1⟩
    · apply PartInj.ext
      intro x
      have h := congrArg (fun u : PartInj X₁ Y => u.fn x) (by
        calc PartInj.comp (PartInj.comp θ θinv) i₁
            = PartInj.comp θ (PartInj.comp θinv i₁) := by
              apply PartInj.ext; intro a; dsimp [PartInj.comp]; cases θ.fn a <;> rfl
          _ = PartInj.comp θ i₂ := by rw [hcomp2]
          _ = i₁ := hcomp1)
      dsimp [PartInj.comp, PartInj.id] at h ⊢
      cases hxx : (θ.fn x).bind θinv.fn with
      | none =>
        rw [hxx] at h
        have hsome := h₁.1 x
        rw [← h] at hsome
        simp at hsome
      | some x' =>
        rw [hxx] at h
        have hx' : i₁.fn x' = some (Option.get (i₁.fn x) (h₁.1 x)) :=
          h.trans (Option.some_get (h₁.1 x)).symm
        have hx : i₁.fn x = some (Option.get (i₁.fn x) (h₁.1 x)) :=
          (Option.some_get (h₁.1 x)).symm
        rw [i₁.inj hx' hx]
    · apply PartInj.ext
      intro x
      have h := congrArg (fun u : PartInj X₂ Y => u.fn x) (by
        calc PartInj.comp (PartInj.comp θinv θ) i₂
            = PartInj.comp θinv (PartInj.comp θ i₂) := by
              apply PartInj.ext; intro a; dsimp [PartInj.comp]; cases θinv.fn a <;> rfl
          _ = PartInj.comp θinv i₁ := by rw [hcomp1]
          _ = i₂ := hcomp2)
      dsimp [PartInj.comp, PartInj.id] at h ⊢
      cases hxx : (θinv.fn x).bind θ.fn with
      | none =>
        rw [hxx] at h
        have hsome := h₂.1 x
        rw [← h] at hsome
        simp at hsome
      | some x' =>
        rw [hxx] at h
        have hx' : i₂.fn x' = some (Option.get (i₂.fn x) (h₂.1 x)) :=
          h.trans (Option.some_get (h₂.1 x)).symm
        have hx : i₂.fn x = some (Option.get (i₂.fn x) (h₂.1 x)) :=
          (Option.some_get (h₂.1 x)).symm
        rw [i₂.inj hx' hx]
  epi_comp_ker_ses := fun {P Z X K₁ K₁₂ K₂ π₁ q₁ i₁ i₁₂ i₂} h₁ h₁₂ h₂ => by
    let a : PartInj K₁ K₁₂ :=
      { fn := fun x₁ =>
          let y := Option.get (i₁.fn x₁) (h₁.1 x₁)
          have hy : i₁.fn x₁ = some y := (Option.some_get (h₁.1 x₁)).symm
          have hπ : π₁.fn y = none := h₁.2.2.1 x₁ y hy
          have hcomp : (PartInj.comp π₁ q₁).fn y = none := by simp [PartInj.comp, hπ]
          some (Classical.choose (h₁₂.2.2.2 y hcomp))
        inj := by
          intro u v w hu hv
          have hw := Option.some.inj (hu.trans hv.symm)
          have hsu := Classical.choose_spec (h₁₂.2.2.2 (Option.get (i₁.fn u) (h₁.1 u)) (by
            simp [PartInj.comp, h₁.2.2.1 u _ (Option.some_get (h₁.1 u)).symm]))
          have hsv := Classical.choose_spec (h₁₂.2.2.2 (Option.get (i₁.fn v) (h₁.1 v)) (by
            simp [PartInj.comp, h₁.2.2.1 v _ (Option.some_get (h₁.1 v)).symm]))
          rw [hw] at hsu
          have hget := Option.some.inj (hsu.symm.trans hsv)
          have hiu := (Option.some_get (h₁.1 u)).symm
          have hiv := (Option.some_get (h₁.1 v)).symm
          rw [← hget] at hiv
          exact i₁.inj hiu hiv }
    let b : PartInj K₁₂ K₂ :=
      { fn := fun x₁₂ =>
          let y := Option.get (i₁₂.fn x₁₂) (h₁₂.1 x₁₂)
          have hy : i₁₂.fn x₁₂ = some y := (Option.some_get (h₁₂.1 x₁₂)).symm
          have hcomp : (PartInj.comp π₁ q₁).fn y = none := h₁₂.2.2.1 x₁₂ y hy
          match hπ : π₁.fn y with
          | none => none
          | some z =>
            have hq : q₁.fn z = none := by simp [PartInj.comp, hπ] at hcomp; exact hcomp
            some (Classical.choose (h₂.2.2.2 z hq))
        inj := by
          intro u v w hu hv
          dsimp at hu hv
          split at hu
          · exact nomatch hu
          · next zu hπu =>
            split at hv
            · exact nomatch hv
            · next zv hπv =>
              have hw := Option.some.inj (hu.trans hv.symm)
              have hsu := Classical.choose_spec (h₂.2.2.2 zu (by
                have hc := h₁₂.2.2.1 u _ (Option.some_get (h₁₂.1 u)).symm
                simp [PartInj.comp, hπu] at hc; exact hc))
              have hsv := Classical.choose_spec (h₂.2.2.2 zv (by
                have hc := h₁₂.2.2.1 v _ (Option.some_get (h₁₂.1 v)).symm
                simp [PartInj.comp, hπv] at hc; exact hc))
              rw [hw] at hsu
              have hzz : zu = zv := Option.some.inj (hsu.symm.trans hsv)
              subst hzz
              have hyy : Option.get (i₁₂.fn u) (h₁₂.1 u) = Option.get (i₁₂.fn v) (h₁₂.1 v) :=
                π₁.inj hπu hπv
              have hiu := (Option.some_get (h₁₂.1 u)).symm
              have hiv := (Option.some_get (h₁₂.1 v)).symm
              rw [← hyy] at hiv
              exact i₁₂.inj hiu hiv }
    refine ⟨a, b, fun _ => rfl, ?_, ?_, ?_⟩
    · intro k₂
      let z := Option.get (i₂.fn k₂) (h₂.1 k₂)
      have hz : i₂.fn k₂ = some z := (Option.some_get (h₂.1 k₂)).symm
      have hq : q₁.fn z = none := h₂.2.2.1 k₂ z hz
      rcases h₁.2.1 z with ⟨y, hy⟩
      have hcomp : (PartInj.comp π₁ q₁).fn y = none := by simp [PartInj.comp, hy, hq]
      rcases h₁₂.2.2.2 y hcomp with ⟨x₁₂, hx₁₂⟩
      refine ⟨x₁₂, ?_⟩
      dsimp [b]
      have hget : Option.get (i₁₂.fn x₁₂) (h₁₂.1 x₁₂) = y :=
        Option.some.inj ((Option.some_get (h₁₂.1 x₁₂)).trans hx₁₂)
      split
      · next hπ =>
        rw [hget] at hπ
        rw [hy] at hπ
        exact nomatch hπ
      · next z' hπ =>
        rw [hget] at hπ
        rw [hy] at hπ
        have hzz : z' = z := Option.some.inj hπ.symm
        subst hzz
        have hspec := Classical.choose_spec (h₂.2.2.2 z (by
          have hc := h₁₂.2.2.1 x₁₂ _ (Option.some_get (h₁₂.1 x₁₂)).symm
          simp [PartInj.comp, hget, hy] at hc; exact hc))
        congr 1
        exact i₂.inj hspec hz
    · intro x₁ x₁₂ ha
      dsimp [a] at ha
      have hspec := Classical.choose_spec (h₁₂.2.2.2 (Option.get (i₁.fn x₁) (h₁.1 x₁)) (by
        simp [PartInj.comp, h₁.2.2.1 x₁ _ (Option.some_get (h₁.1 x₁)).symm]))
      rw [Option.some.inj ha] at hspec
      have hget : Option.get (i₁₂.fn x₁₂) (h₁₂.1 x₁₂) = Option.get (i₁.fn x₁) (h₁.1 x₁) :=
        Option.some.inj ((Option.some_get (h₁₂.1 x₁₂)).trans hspec)
      dsimp [b]
      split
      · rfl
      · next z hπ =>
        rw [hget, h₁.2.2.1 x₁ _ (Option.some_get (h₁.1 x₁)).symm] at hπ
        exact nomatch hπ
    · intro x₁₂ hb
      dsimp [b] at hb
      split at hb
      · next hπ =>
        rcases h₁.2.2.2 _ hπ with ⟨x₁, hx₁⟩
        refine ⟨x₁, ?_⟩
        dsimp [a]
        have hget1 : Option.get (i₁.fn x₁) (h₁.1 x₁) = Option.get (i₁₂.fn x₁₂) (h₁₂.1 x₁₂) :=
          Option.some.inj ((Option.some_get (h₁.1 x₁)).trans hx₁)
        have hspec := Classical.choose_spec (h₁₂.2.2.2 (Option.get (i₁.fn x₁) (h₁.1 x₁)) (by
          simp [PartInj.comp, h₁.2.2.1 x₁ _ (Option.some_get (h₁.1 x₁)).symm]))
        exact congrArg some (i₁₂.inj (hspec.trans (congrArg some hget1)) (Option.some_get (h₁₂.1 x₁₂)).symm)
      · cases hb

lemma nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hanot : a ∉ t := (List.nodup_cons.mp hnd).1
    have hsub_t : ∀ x, x ∈ t → x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hanot (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd_t hsub_t
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- Counting lemma: if `SES i p` in `FinNatCat` (`i : m → n`, `p : n → k`), then `m + k = n`. -/
lemma finNatCat_ses_add {m n k : Nat} {i : PartInj m n} {p : PartInj n k}
    (h : PartInj.SES i p) : m + k = n := by
  have h1 : (List.finRange n).length =
      ((List.finRange n).filter (fun y => (p.fn y).isNone)).length +
      ((List.finRange n).filter (fun y => !(p.fn y).isNone)).length := by
    induction (List.finRange n) with
    | nil => rfl
    | cons a l ih =>
      simp only [List.length_cons, List.filter_cons]
      cases (p.fn a).isNone <;> simp only [Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, List.length_cons] <;> omega
  rw [List.length_finRange] at h1
  -- Bijection between `Fin m` and `filter isNone`
  have hm : ((List.finRange n).filter (fun y => (p.fn y).isNone)).length = m := by
    let L₁ := (List.finRange n).filter (fun y => (p.fn y).isNone)
    let L₂ := (List.finRange m).map (fun x => Option.get (i.fn x) (h.1 x))
    have hnd1 : L₁.Nodup := (List.nodup_finRange n).filter _
    have hnd2 : L₂.Nodup := by
      apply (List.nodup_finRange m).map
      intro a b hne hab
      apply hne
      have hia := (Option.some_get (h.1 a)).symm
      have hib := (Option.some_get (h.1 b)).symm
      rw [← hab] at hib
      exact i.inj hia hib
    have hsub1 : ∀ y, y ∈ L₁ → y ∈ L₂ := by
      intro y hy
      have hp : p.fn y = none := by
        simp [L₁, List.mem_filter, List.mem_finRange, Option.isNone_iff_eq_none] at hy
        exact hy
      rcases h.2.2.2 y hp with ⟨x, hx⟩
      refine List.mem_map.mpr ⟨x, List.mem_finRange x, ?_⟩
      exact Option.some.inj ((Option.some_get (h.1 x)).symm.symm.trans hx)
    have hsub2 : ∀ y, y ∈ L₂ → y ∈ L₁ := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
      simp [L₁, List.mem_filter, List.mem_finRange, Option.isNone_iff_eq_none]
      exact h.2.2.1 x _ (Option.some_get (h.1 x)).symm
    have hle1 : L₁.length ≤ L₂.length := nodup_length_le_of_subset hnd1 hsub1
    have hle2 : L₂.length ≤ L₁.length := nodup_length_le_of_subset hnd2 hsub2
    have hL2 : L₂.length = m := by simp [L₂]
    exact Nat.le_antisymm (Nat.le_trans hle1 (Nat.le_of_eq hL2)) (Nat.le_trans (Nat.le_of_eq hL2.symm) hle2)
  -- Bijection between `Fin k` and `filter (!isNone)`
  have hk : ((List.finRange n).filter (fun y => !(p.fn y).isNone)).length = k := by
    let L₁ := (List.finRange n).filter (fun y => !(p.fn y).isNone)
    let L₂ := (List.finRange k).map (fun z => Classical.choose (h.2.1 z))
    have hnd1 : L₁.Nodup := (List.nodup_finRange n).filter _
    have hnd2 : L₂.Nodup := by
      apply (List.nodup_finRange k).map
      intro a b hne hab
      apply hne
      have ha := Classical.choose_spec (h.2.1 a)
      have hb := Classical.choose_spec (h.2.1 b)
      rw [hab] at ha
      exact Option.some.inj (ha.symm.trans hb)
    have hsub1 : ∀ y, y ∈ L₁ → y ∈ L₂ := by
      intro y hy
      simp [L₁, List.mem_filter, List.mem_finRange] at hy
      cases hpy : p.fn y with
      | none => simp [hpy] at hy
      | some z =>
        refine List.mem_map.mpr ⟨z, List.mem_finRange z, ?_⟩
        exact p.inj (Classical.choose_spec (h.2.1 z)) hpy
    have hsub2 : ∀ y, y ∈ L₂ → y ∈ L₁ := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      simp [L₁, List.mem_filter, List.mem_finRange, Classical.choose_spec (h.2.1 z)]
    have hle1 : L₁.length ≤ L₂.length := nodup_length_le_of_subset hnd1 hsub1
    have hle2 : L₂.length ≤ L₁.length := nodup_length_le_of_subset hnd2 hsub2
    have hL2 : L₂.length = k := by simp [L₂]
    exact Nat.le_antisymm (Nat.le_trans hle1 (Nat.le_of_eq hL2)) (Nat.le_trans (Nat.le_of_eq hL2.symm) hle2)
  omega

lemma finNatCat_iso_eq {m n : Nat} (iso : ExactIso FinNatCat m n) : m = n := by
  have hses := FinNatCat.iso_ses iso.fwd iso.bwd iso.fwd_bwd iso.bwd_fwd
  have hadd : 0 + n = m := finNatCat_ses_add hses
  omega

/-- Product of two exact categories `E₁ × E₂`. -/
def prodExactCat (E₁ E₂ : ExactCat) : ExactCat where
  Obj := E₁.Obj × E₂.Obj
  Hom := fun X Y => E₁.Hom X.1 Y.1 × E₂.Hom X.2 Y.2
  id := fun X => (E₁.id X.1, E₂.id X.2)
  comp := fun f g => (E₁.comp f.1 g.1, E₂.comp f.2 g.2)
  id_comp := fun f => Prod.ext (E₁.id_comp f.1) (E₂.id_comp f.2)
  comp_id := fun f => Prod.ext (E₁.comp_id f.1) (E₂.comp_id f.2)
  comp_assoc := fun f g h => Prod.ext (E₁.comp_assoc f.1 g.1 h.1) (E₂.comp_assoc f.2 g.2 h.2)
  zero := (E₁.zero, E₂.zero)
  toZero := fun X => (E₁.toZero X.1, E₂.toZero X.2)
  fromZero := fun X => (E₁.fromZero X.1, E₂.fromZero X.2)
  toZero_unique := fun f => Prod.ext (E₁.toZero_unique f.1) (E₂.toZero_unique f.2)
  fromZero_unique := fun f => Prod.ext (E₁.fromZero_unique f.1) (E₂.fromZero_unique f.2)
  IsMono := fun f => E₁.IsMono f.1 ∧ E₂.IsMono f.2
  IsEpi := fun f => E₁.IsEpi f.1 ∧ E₂.IsEpi f.2
  mono_id := fun X => ⟨E₁.mono_id X.1, E₂.mono_id X.2⟩
  epi_id := fun X => ⟨E₁.epi_id X.1, E₂.epi_id X.2⟩
  mono_fromZero := fun X => ⟨E₁.mono_fromZero X.1, E₂.mono_fromZero X.2⟩
  epi_toZero := fun X => ⟨E₁.epi_toZero X.1, E₂.epi_toZero X.2⟩
  mono_comp := fun hf hg => ⟨E₁.mono_comp hf.1 hg.1, E₂.mono_comp hf.2 hg.2⟩
  epi_comp := fun hf hg => ⟨E₁.epi_comp hf.1 hg.1, E₂.epi_comp hf.2 hg.2⟩
  SES := fun i p => E₁.SES i.1 p.1 ∧ E₂.SES i.2 p.2
  ses_mono := fun h => ⟨E₁.ses_mono h.1, E₂.ses_mono h.2⟩
  ses_epi := fun h => ⟨E₁.ses_epi h.1, E₂.ses_epi h.2⟩
  ses_comp_zero := fun h => Prod.ext (E₁.ses_comp_zero h.1) (E₂.ses_comp_zero h.2)
  ses_zero_left := fun X => ⟨E₁.ses_zero_left X.1, E₂.ses_zero_left X.2⟩
  ses_zero_right := fun X => ⟨E₁.ses_zero_right X.1, E₂.ses_zero_right X.2⟩
  iso_ses := fun f g h1 h2 =>
    ⟨E₁.iso_ses f.1 g.1 (congrArg Prod.fst h1) (congrArg Prod.fst h2),
     E₂.iso_ses f.2 g.2 (congrArg Prod.snd h1) (congrArg Prod.snd h2)⟩
  biproduct := fun X Y => (E₁.biproduct X.1 Y.1, E₂.biproduct X.2 Y.2)
  biprod_ses_left := fun X Y =>
    match E₁.biprod_ses_left X.1 Y.1, E₂.biprod_ses_left X.2 Y.2 with
    | ⟨i₁, p₁, h₁⟩, ⟨i₂, p₂, h₂⟩ => ⟨(i₁, i₂), (p₁, p₂), h₁, h₂⟩
  biprod_ses_right := fun X Y =>
    match E₁.biprod_ses_right X.1 Y.1, E₂.biprod_ses_right X.2 Y.2 with
    | ⟨i₁, p₁, h₁⟩, ⟨i₂, p₂, h₂⟩ => ⟨(i₁, i₂), (p₁, p₂), h₁, h₂⟩
  kerObj := fun p hp => (E₁.kerObj p.1 hp.1, E₂.kerObj p.2 hp.2)
  kerHom := fun p hp => (E₁.kerHom p.1 hp.1, E₂.kerHom p.2 hp.2)
  ker_ses := fun p hp => ⟨E₁.ker_ses p.1 hp.1, E₂.ker_ses p.2 hp.2⟩
  ses_ker_iso := fun h₁ h₂ =>
    match E₁.ses_ker_iso h₁.1 h₂.1, E₂.ses_ker_iso h₁.2 h₂.2 with
    | ⟨θ₁, θ₁', a₁, b₁, c₁⟩, ⟨θ₂, θ₂', a₂, b₂, c₂⟩ =>
      ⟨(θ₁, θ₂), (θ₁', θ₂'), Prod.ext a₁ a₂, Prod.ext b₁ b₂, Prod.ext c₁ c₂⟩
  epi_comp_ker_ses := fun h₁ h₁₂ h₂ =>
    match E₁.epi_comp_ker_ses h₁.1 h₁₂.1 h₂.1, E₂.epi_comp_ker_ses h₁.2 h₁₂.2 h₂.2 with
    | ⟨a₁, b₁, hab₁⟩, ⟨a₂, b₂, hab₂⟩ => ⟨(a₁, a₂), (b₁, b₂), hab₁, hab₂⟩

/-- Integer power homomorphism `ℤ → G` sending `1 ↦ g`. -/
def natPow (G : GroupObj) (g : G.Carrier) : Nat → G.Carrier
  | 0 => G.one
  | n + 1 => G.mul g (natPow G g n)

lemma natPow_add (G : GroupObj) (g : G.Carrier) (m n : Nat) :
    natPow G g (m + n) = G.mul (natPow G g m) (natPow G g n) := by
  induction m with
  | zero => simp [natPow, G.one_mul]
  | succ m ih =>
    rw [Nat.succ_add, natPow, natPow, ih, G.mul_assoc]

lemma natPow_comm (G : GroupObj) (g : G.Carrier) (n : Nat) :
    G.mul g (natPow G g n) = G.mul (natPow G g n) g := by
  induction n with
  | zero => simp [natPow, G.mul_one, G.one_mul]
  | succ n ih =>
    simp only [natPow]
    rw [ih, ← G.mul_assoc, ih]

def intPow (G : GroupObj) (g : G.Carrier) : Int → G.Carrier
  | Int.ofNat n => natPow G g n
  | Int.negSucc n => G.inv (natPow G g (n + 1))

def intPow_hom (G : GroupObj) (g : G.Carrier) : GroupHom intGroup G where
  toFun := intPow G g
  map_one := rfl
  map_mul := fun a b => by
    have hinv_nat : ∀ n : Nat, G.mul (natPow G g n) (G.inv (natPow G g n)) = G.one :=
      fun n => G.mul_right_inv _
    have hinv_add : ∀ m n : Nat,
        G.inv (G.mul (natPow G g m) (natPow G g n)) =
          G.mul (G.inv (natPow G g m)) (G.inv (natPow G g n)) := by
      intro m n
      apply (group_inv_unique G ?_).symm
      have hcomm : G.mul (natPow G g m) (natPow G g n) = G.mul (natPow G g n) (natPow G g m) := by
        rw [← natPow_add, ← natPow_add, Nat.add_comm]
      rw [hcomm, G.mul_assoc, ← G.mul_assoc (natPow G g m) (G.inv (natPow G g m)),
        G.mul_right_inv, G.one_mul, G.mul_right_inv]
    have hsub : ∀ m n : Nat,
        intPow G g ((m : Int) - (n : Int)) = G.mul (natPow G g m) (G.inv (natPow G g n)) := by
      intro m n
      by_cases hle : n ≤ m
      · have h1 : (m : Int) - (n : Int) = Int.ofNat (m - n) := by
          change (m : Int) - (n : Int) = ((m - n : Nat) : Int)
          omega
        rw [h1]
        dsimp [intPow]
        apply group_mul_right_cancel G (a := natPow G g n)
        rw [← natPow_add, Nat.sub_add_cancel hle, G.mul_assoc, G.mul_left_inv, G.mul_one]
      · have hlt : m < n := by omega
        have h1 : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
        rw [h1]
        dsimp [intPow]
        have h2 : n - m - 1 + 1 = n - m := by omega
        rw [h2]
        apply group_mul_left_cancel G (a := natPow G g (n - m))
        rw [G.mul_right_inv, ← G.mul_assoc, ← natPow_add, Nat.sub_add_cancel (by omega),
          G.mul_right_inv]
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        change intPow G g (Int.ofNat (m + n)) = G.mul (natPow G g m) (natPow G g n)
        exact natPow_add G g m n
      | negSucc n =>
        have h1 : Int.add (Int.ofNat m) (Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
          change (m : Int) + Int.negSucc n = _
          omega
        change intPow G g (Int.add (Int.ofNat m) (Int.negSucc n)) = _
        rw [h1]
        exact hsub m (n + 1)
    | negSucc m =>
      cases b with
      | ofNat n =>
        have h1 : Int.add (Int.negSucc m) (Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
          change Int.negSucc m + (n : Int) = _
          omega
        change intPow G g (Int.add (Int.negSucc m) (Int.ofNat n)) = _
        rw [h1, hsub n (m + 1)]
        dsimp [intPow]
        apply group_mul_left_cancel G (a := natPow G g (m + 1))
        rw [← G.mul_assoc, ← G.mul_assoc, G.mul_right_inv, G.one_mul]
        have hc : G.mul (natPow G g (m + 1)) (natPow G g n) =
            G.mul (natPow G g n) (natPow G g (m + 1)) := by
          rw [← natPow_add, ← natPow_add, Nat.add_comm]
        rw [hc, G.mul_assoc, G.mul_right_inv, G.mul_one]
      | negSucc n =>
        have h1 : Int.add (Int.negSucc m) (Int.negSucc n) = Int.negSucc (m + n + 1) := by
          change Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1)
          omega
        change intPow G g (Int.add (Int.negSucc m) (Int.negSucc n)) = _
        rw [h1]
        dsimp [intPow]
        have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
        rw [h2, natPow_add, hinv_add]

lemma K0_FinNatCat_ofObj_eq_natPow (n : Nat) :
    K0.ofObj (E := FinNatCat) n = natPow (K0 FinNatCat) (K0.ofObj (E := FinNatCat) 1) n := by
  induction n with
  | zero => exact Quot.sound (K0Rel.zero_rel (E := FinNatCat) [] [])
  | succ n ih =>
    rcases FinNatCat.biprod_ses_left 1 n with ⟨i, p, hses⟩
    have h1 : (K0 FinNatCat).mul (K0.ofObj (E := FinNatCat) 1) (K0.ofObj (E := FinNatCat) n) =
        K0.ofObj (E := FinNatCat) (1 + n) :=
      Quot.sound (K0Rel.ses_rel (E := FinNatCat) [] [] hses)
    have h2 : 1 + n = n + 1 := Nat.add_comm 1 n
    rw [h2] at h1
    rw [← h1, ih]
    rfl

noncomputable def K0FinNatCatToInt : GroupHom (K0 FinNatCat) intGroup :=
  K0.lift intGroup (fun n => (n : Int)) rfl
    (fun iso => congrArg Int.ofNat (finNatCat_iso_eq iso))
    (fun {X Y Z i p} hses => by
      have h : X + Z = Y := finNatCat_ses_add hses
      exact congrArg Int.ofNat h)

lemma K0FinNatCatToInt_ofObj (n : Nat) :
    K0FinNatCatToInt.toFun (K0.ofObj (E := FinNatCat) n) = (n : Int) :=
  intGroup.mul_one (n : Int)

noncomputable def K0FinNatCatIsoInt : GroupIso (K0 FinNatCat) intGroup where
  toHom := K0FinNatCatToInt
  invHom := intPow_hom (K0 FinNatCat) (K0.ofObj (E := FinNatCat) 1)
  left_inv := fun x =>
    K0.hom_ext
      (groupHomComp K0FinNatCatToInt (intPow_hom (K0 FinNatCat) (K0.ofObj (E := FinNatCat) 1)))
      { toFun := fun y => y, map_one := rfl, map_mul := fun _ _ => rfl }
      (fun n => by
        dsimp [groupHomComp, intPow_hom]
        rw [K0FinNatCatToInt_ofObj n]
        exact (K0_FinNatCat_ofObj_eq_natPow n).symm) x
  right_inv := fun k => by
    have h1 : ∀ n : Nat,
        K0FinNatCatToInt.toFun
          (natPow (K0 FinNatCat) (K0.ofObj (E := FinNatCat) 1) n) = (n : Int) := by
      intro n
      rw [← K0_FinNatCat_ofObj_eq_natPow n]
      exact K0FinNatCatToInt_ofObj n
    cases k with
    | ofNat n => exact h1 n
    | negSucc n =>
      dsimp [intPow_hom, intPow]
      rw [groupHom_map_inv, h1 (n + 1)]
      rfl

lemma part4_realization :
    ∃ (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B),
      Nonempty (GroupIso (K0 (serreExactCat A B)) intGroup) ∧
      Nonempty (GroupIso (K0 A) (prodGroup intGroup intGroup)) ∧
      Nonempty (GroupIso (K0 L.quotCat) intGroup) := by
  let A : ExactCat := prodExactCat FinNatCat FinNatCat
  let B : SerreSubcat A :=
    { mem := fun X => X.2 = 0
      mem_zero := rfl
      mem_iso := fun {X Y} iso hX => by
        have h2 : X.2 = Y.2 :=
          finNatCat_iso_eq ⟨iso.fwd.2, iso.bwd.2, congrArg Prod.snd iso.fwd_bwd, congrArg Prod.snd iso.bwd_fwd⟩
        exact h2.symm.trans hX
      mem_ses := fun {X Y Z i p} hses => by
        have h2 : X.2 + Z.2 = Y.2 := finNatCat_ses_add hses.2
        constructor
        · intro h
          have h0 : X.2 + Z.2 = 0 := h2.trans h
          exact ⟨Nat.eq_zero_of_add_eq_zero_right h0, Nat.eq_zero_of_add_eq_zero_left h0⟩
        · rintro ⟨hX, hZ⟩
          exact h2.symm.trans (by rw [hX, hZ]) }
  let sF : ExactFunctor A FinNatCat :=
    { obj := fun X => X.2
      map := fun f => f.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_zero_iso := ⟨FinNatCat.id 0, FinNatCat.id 0, FinNatCat.id_comp _, FinNatCat.id_comp _⟩
      map_mono := fun h => h.2
      map_epi := fun h => h.2
      map_ses := fun h => h.2 }
  let L : SerreLocalization A B :=
    { quotCat := FinNatCat
      s := sF
      s_zero := rfl
      s_zero_iff := fun X =>
        ⟨fun ⟨iso⟩ => finNatCat_iso_eq iso,
         fun hX => by
           have hX' : sF.obj X = 0 := hX
           rw [hX']
           exact ⟨⟨FinNatCat.id 0, FinNatCat.id 0, FinNatCat.id_comp _, FinNatCat.id_comp _⟩⟩⟩
      liftObj := fun n => (0, n)
      liftObj_iso := fun n =>
        ⟨⟨FinNatCat.id n, FinNatCat.id n, FinNatCat.id_comp _, FinNatCat.id_comp _⟩⟩
      lift_ses := fun {Y₁ Y₂ Y₃ i p} hses =>
        ⟨(0, Y₁), (0, Y₂), (0, Y₃), (FinNatCat.fromZero 0, i), (FinNatCat.id 0, p),
         ⟨FinNatCat.ses_zero_left 0, hses⟩,
         ⟨⟨FinNatCat.id Y₁, FinNatCat.id Y₁, FinNatCat.id_comp _, FinNatCat.id_comp _⟩⟩,
         ⟨⟨FinNatCat.id Y₂, FinNatCat.id Y₂, FinNatCat.id_comp _, FinNatCat.id_comp _⟩⟩,
         ⟨⟨FinNatCat.id Y₃, FinNatCat.id Y₃, FinNatCat.id_comp _, FinNatCat.id_comp _⟩⟩⟩
      iso_roof := fun {X₁ X₂} ⟨iso⟩ => by
        refine ⟨(0, X₁.2), (0, X₁.2), (0, X₂.2), (0, 0), (X₁.1, 0), (0, 0), (X₂.1, 0),
          (FinNatCat.fromZero 0, FinNatCat.fromZero X₁.2), (FinNatCat.id 0, FinNatCat.id X₁.2),
          (FinNatCat.fromZero X₁.1, FinNatCat.id X₁.2), (FinNatCat.id X₁.1, FinNatCat.toZero X₁.2),
          (FinNatCat.fromZero 0, FinNatCat.fromZero X₁.2),
          (FinNatCat.id 0, iso.fwd),
          (FinNatCat.fromZero X₂.1, FinNatCat.id X₂.2), (FinNatCat.id X₂.1, FinNatCat.toZero X₂.2),
          rfl, rfl, rfl, rfl,
          ⟨FinNatCat.ses_zero_left 0, FinNatCat.ses_zero_left X₁.2⟩,
          ⟨FinNatCat.ses_zero_left X₁.1, FinNatCat.ses_zero_right X₁.2⟩,
          ⟨FinNatCat.ses_zero_left 0, FinNatCat.iso_ses iso.fwd iso.bwd iso.fwd_bwd iso.bwd_fwd⟩,
          ⟨FinNatCat.ses_zero_left X₂.1, FinNatCat.ses_zero_right X₂.2⟩⟩ }
  -- `K0 (serreExactCat A B) ≅ K0 FinNatCat ≅ intGroup`
  let F_B : ExactFunctor (serreExactCat A B) FinNatCat :=
    { obj := fun X => X.val.1
      map := fun f => f.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_zero_iso := ⟨FinNatCat.id 0, FinNatCat.id 0, FinNatCat.id_comp _, FinNatCat.id_comp _⟩
      map_mono := fun h => h.1
      map_epi := fun h => h.1
      map_ses := fun h => h.1 }
  let G_B : ExactFunctor FinNatCat (serreExactCat A B) :=
    { obj := fun n => ⟨(n, 0), rfl⟩
      map := fun f => (f, FinNatCat.id 0)
      map_id := fun _ => rfl
      map_comp := fun _ _ => Prod.ext rfl (FinNatCat.id_comp _).symm
      map_zero_iso := ⟨(FinNatCat.id 0, FinNatCat.id 0), (FinNatCat.id 0, FinNatCat.id 0),
        Prod.ext (FinNatCat.id_comp _) (FinNatCat.id_comp _),
        Prod.ext (FinNatCat.id_comp _) (FinNatCat.id_comp _)⟩
      map_mono := fun h => ⟨h, FinNatCat.mono_id 0⟩
      map_epi := fun h => ⟨h, FinNatCat.epi_id 0⟩
      map_ses := fun h =>
        ⟨h, ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j,
             fun i => Fin.elim0 i, fun y => Fin.elim0 y⟩⟩ }
  let isoB : GroupIso (K0 (serreExactCat A B)) (K0 FinNatCat) :=
    { toHom := K0.map F_B
      invHom := K0.map G_B
      left_inv := fun x =>
        K0.hom_ext (groupHomComp (K0.map F_B) (K0.map G_B))
          { toFun := fun y => y, map_one := rfl, map_mul := fun _ _ => rfl }
          (fun X => by
            cases X with | mk val prop =>
            cases val with | mk a b =>
            dsimp [B] at prop
            subst prop
            rfl) x
      right_inv := fun y =>
        K0.hom_ext (groupHomComp (K0.map G_B) (K0.map F_B))
          { toFun := fun z => z, map_one := rfl, map_mul := fun _ _ => rfl }
          (fun _ => rfl) y }
  -- `K0 A ≅ prodGroup intGroup intGroup`
  let toA : GroupHom (K0 A) (prodGroup intGroup intGroup) :=
    K0.lift (prodGroup intGroup intGroup) (fun X => ((X.1 : Int), (X.2 : Int))) rfl
      (fun {X Y} iso => Prod.ext
        (congrArg Int.ofNat (finNatCat_iso_eq
          ⟨iso.fwd.1, iso.bwd.1, congrArg Prod.fst iso.fwd_bwd, congrArg Prod.fst iso.bwd_fwd⟩))
        (congrArg Int.ofNat (finNatCat_iso_eq
          ⟨iso.fwd.2, iso.bwd.2, congrArg Prod.snd iso.fwd_bwd, congrArg Prod.snd iso.bwd_fwd⟩)))
      (fun {X Y Z i p} hses => by
        have h1 : X.1 + Z.1 = Y.1 := finNatCat_ses_add hses.1
        have h2 : X.2 + Z.2 = Y.2 := finNatCat_ses_add hses.2
        exact Prod.ext (congrArg Int.ofNat h1) (congrArg Int.ofNat h2))
  let invA : GroupHom (prodGroup intGroup intGroup) (K0 A) :=
    { toFun := fun p =>
        (K0 A).mul (intPow (K0 A) (K0.ofObj (E := A) (1, 0)) p.1)
                   (intPow (K0 A) (K0.ofObj (E := A) (0, 1)) p.2)
      map_one := (K0 A).one_mul _
      map_mul := fun x y => by
        dsimp [prodGroup]
        have h1 := (intPow_hom (K0 A) (K0.ofObj (E := A) (1, 0))).map_mul x.1 y.1
        have h2 := (intPow_hom (K0 A) (K0.ofObj (E := A) (0, 1))).map_mul x.2 y.2
        dsimp [intPow_hom] at h1 h2
        rw [h1, h2]
        rw [(K0 A).mul_assoc, ← (K0 A).mul_assoc (intPow (K0 A) _ y.1),
            K0_comm A (intPow (K0 A) _ y.1) (intPow (K0 A) _ x.2),
            (K0 A).mul_assoc, ← (K0 A).mul_assoc] }
  have hA_obj : ∀ a b : Nat,
      K0.ofObj (E := A) (a, b) =
        (K0 A).mul (natPow (K0 A) (K0.ofObj (E := A) (1, 0)) a)
                   (natPow (K0 A) (K0.ofObj (E := A) (0, 1)) b) := by
    intro a b
    have ha : ∀ n : Nat,
        K0.ofObj (E := A) (n, 0) = natPow (K0 A) (K0.ofObj (E := A) (1, 0)) n := by
      intro n
      induction n with
      | zero => exact Quot.sound (K0Rel.zero_rel (E := A) [] [])
      | succ n ih =>
        rcases A.biprod_ses_left (1, 0) (n, 0) with ⟨i, p, hses⟩
        have h1 : (K0 A).mul (K0.ofObj (E := A) (1, 0)) (K0.ofObj (E := A) (n, 0)) =
            K0.ofObj (E := A) (1 + n, 0) := Quot.sound (K0Rel.ses_rel (E := A) [] [] hses)
        rw [Nat.add_comm 1 n] at h1
        rw [← h1, ih]; rfl
    have hb : ∀ n : Nat,
        K0.ofObj (E := A) (0, n) = natPow (K0 A) (K0.ofObj (E := A) (0, 1)) n := by
      intro n
      induction n with
      | zero => exact Quot.sound (K0Rel.zero_rel (E := A) [] [])
      | succ n ih =>
        rcases A.biprod_ses_left (0, 1) (0, n) with ⟨i, p, hses⟩
        have h1 : (K0 A).mul (K0.ofObj (E := A) (0, 1)) (K0.ofObj (E := A) (0, n)) =
            K0.ofObj (E := A) (0, 1 + n) := Quot.sound (K0Rel.ses_rel (E := A) [] [] hses)
        rw [Nat.add_comm 1 n] at h1
        rw [← h1, ih]; rfl
    rcases A.biprod_ses_left (a, 0) (0, b) with ⟨i, p, hses⟩
    have h1 : (K0 A).mul (K0.ofObj (E := A) (a, 0)) (K0.ofObj (E := A) (0, b)) =
        K0.ofObj (E := A) (a + 0, 0 + b) := Quot.sound (K0Rel.ses_rel (E := A) [] [] hses)
    simp only [Nat.add_zero, Nat.zero_add] at h1
    rw [← h1, ha a, hb b]
  let isoA : GroupIso (K0 A) (prodGroup intGroup intGroup) :=
    { toHom := toA
      invHom := invA
      left_inv := fun x =>
        K0.hom_ext (groupHomComp toA invA)
          { toFun := fun y => y, map_one := rfl, map_mul := fun _ _ => rfl }
          (fun X => by
            dsimp [groupHomComp, invA]
            have hof : toA.toFun (K0.ofObj (E := A) X) = ((X.1 : Int), (X.2 : Int)) :=
              K0.lift_ofObj (E := A) X
            rw [hof]
            exact (hA_obj X.1 X.2).symm) x
      right_inv := fun p => by
        dsimp [toA, invA]
        rw [toA.map_mul]
        have h1 : ∀ k : Int, toA.toFun (intPow (K0 A) (K0.ofObj (E := A) (1, 0)) k) = ((k : Int), (0 : Int)) := by
          intro k
          have hnat : ∀ n : Nat,
              toA.toFun (natPow (K0 A) (K0.ofObj (E := A) (1, 0)) n) = ((n : Int), (0 : Int)) := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
              dsimp [natPow]
              rw [toA.map_mul, ih]
              have hof : toA.toFun (K0.ofObj (E := A) (1, 0)) = ((1 : Int), (0 : Int)) :=
                K0.lift_ofObj (E := A) ((1, 0) : A.Obj)
              rw [hof]
              exact Prod.ext (by change (1 : Int) + (n : Int) = ((n + 1 : Nat) : Int); omega) rfl
          cases k with
          | ofNat n => exact hnat n
          | negSucc n =>
            dsimp [intPow]
            rw [groupHom_map_inv, hnat (n + 1)]
            exact Prod.ext rfl rfl
        have h2 : ∀ k : Int, toA.toFun (intPow (K0 A) (K0.ofObj (E := A) (0, 1)) k) = ((0 : Int), (k : Int)) := by
          intro k
          have hnat : ∀ n : Nat,
              toA.toFun (natPow (K0 A) (K0.ofObj (E := A) (0, 1)) n) = ((0 : Int), (n : Int)) := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
              dsimp [natPow]
              rw [toA.map_mul, ih]
              have hof : toA.toFun (K0.ofObj (E := A) (0, 1)) = ((0 : Int), (1 : Int)) :=
                K0.lift_ofObj (E := A) ((0, 1) : A.Obj)
              rw [hof]
              exact Prod.ext rfl (by change (1 : Int) + (n : Int) = ((n + 1 : Nat) : Int); omega)
          cases k with
          | ofNat n => exact hnat n
          | negSucc n =>
            dsimp [intPow]
            rw [groupHom_map_inv, hnat (n + 1)]
            exact Prod.ext rfl rfl
        rw [h1 p.1, h2 p.2]
        exact Prod.ext (Int.add_zero p.1) (Int.zero_add p.2) }
  exact ⟨A, B, L,
    ⟨groupIsoTrans isoB K0FinNatCatIsoInt⟩,
    ⟨isoA⟩,
    ⟨K0FinNatCatIsoInt⟩⟩

end OMA.S_mo_268684.Proof

theorem OMA.solution : type_of% @OMA.S_mo_268684.main := by
  refine ⟨?_, ?_, ?_, OMA.S_mo_268684.Proof.part3_counterexample,
    OMA.S_mo_268684.Proof.part4_realization⟩
  · intro E
    exact ⟨OMA.S_mo_268684.Proof.pi0Q_subsingleton E,
           OMA.S_mo_268684.Proof.K0_comm E,
           ⟨OMA.S_mo_268684.Proof.K0IsoPi1Q E,
            OMA.S_mo_268684.Proof.K0ToPi1Q_ofObj E⟩⟩
  · intro E₁ E₂ F hzero Φ₁ Φ₂ h₁ h₂ x
    exact OMA.S_mo_268684.Proof.K0IsoPi1Q_natural F hzero Φ₁ Φ₂ h₁ h₂ x
  · intro A B L
    refine ⟨OMA.S_mo_268684.Proof.pi1Q_serre_comp_eq_one A B L,
            OMA.S_mo_268684.Proof.K0_serre_exact A B L,
            OMA.S_mo_268684.Proof.K0_serre_surj A B L, ?_⟩
    intro F E Q i p eF eE eQ hpi0 hi hp H
    exact OMA.S_mo_268684.Proof.homotopy_fibration_to_K0_exact A B L F E Q i p eF eE eQ hpi0 hi hp H
