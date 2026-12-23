import OMAStatements.S_mo_396289
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Int.Units

open OMA.S_mo_396289
namespace WallProof
variable {L : Type} (Q : IntQuadForm L)

lemma az (x : L) : Q.add x Q.zero = x := by rw [Q.add_comm, Q.zero_add]

lemma sz (k : Int) : Q.smul k Q.zero = Q.zero := by
  have h := Q.mul_smul k 0 Q.zero
  simpa [Q.zero_smul] using h.symm

lemma qz : Q.q Q.zero = 0 := by
  simpa [Q.zero_smul] using Q.q_smul 0 Q.zero

lemma mz (s : OrthIso Q) : s.toFun Q.zero = Q.zero := by
  simpa [Q.zero_smul] using s.map_smul 0 Q.zero

lemma bc (x y : L) : bilin Q x y = bilin Q y x := by
  unfold bilin
  rw [Q.add_comm]
  ring

lemma ba (x y z : L) : bilin Q (Q.add x y) z = bilin Q x z + bilin Q y z :=
  Q.bilin_add_left x y z

lemma bs (k : Int) (x y : L) : bilin Q (Q.smul k x) y = k * bilin Q x y :=
  Q.bilin_smul_left k x y

lemma qa (x y : L) : Q.q (Q.add x y) = Q.q x + Q.q y + bilin Q x y := by
  unfold bilin
  ring

lemma bm (s : OrthIso Q) (x y : L) :
    bilin Q (s.toFun x) (s.toFun y) = bilin Q x y := by
  unfold bilin
  rw [← s.map_add, s.map_q, s.map_q, s.map_q]

lemma ez (p : L × Int × Int) : eichlerEFun Q Q.zero p = p := by
  simp [eichlerEFun, sz, az, bilin, qz]

lemma ec (x y : L) (p : L × Int × Int) :
    eichlerEFun Q x (eichlerEFun Q y p) = eichlerEFun Q (Q.add x y) p := by
  simp only [eichlerEFun, Prod.mk.injEq, Q.smul_add, Q.add_assoc, Q.add_comm x y,
    ba, bs, qa, bc Q p.1 (Q.add y x), bc Q y p.1, bc Q x p.1, and_true, true_and]
  ring

def E (x : L) : OrthIso (addHyp Q) where
  toFun := eichlerEFun Q x
  invFun := eichlerEFun Q (Q.neg x)
  left_inv p := by rw [ec, Q.neg_add_cancel, ez]
  right_inv p := by rw [ec, Q.add_comm, Q.neg_add_cancel, ez]
  map_add p r := by
    simp only [addHyp, eichlerEFun, Q.add_smul, ba, Prod.mk.injEq, and_true]
    constructor
    · rw [Q.add_assoc, Q.add_assoc, ← Q.add_assoc r.1, Q.add_comm r.1 (Q.smul _ _),
        Q.add_assoc]
    · ring
  map_smul k p := by
    simp only [addHyp, eichlerEFun, Q.smul_add, Q.mul_smul, bs, Prod.mk.injEq,
      and_true, true_and]
    ring
  map_q p := by
    simp only [addHyp, eichlerEFun, qa, Q.q_smul]
    rw [bc Q p.1, bs, bc Q x]
    ring

lemma gen (x : L) : WallGen Q (E Q x) := .of_eichlerE x _ (fun _ => rfl)

lemma conj (s : OrthIso Q) (x : L) :
    OrthEq (orthComp (embedOrth Q s) (orthComp (E Q x) (orthInv (embedOrth Q s))))
      (E Q (s.toFun x)) := by
  intro p
  have h := bm Q s (s.invFun p.1) x
  rw [s.right_inv] at h
  simp [orthComp, embedOrth, orthInv, E, eichlerEFun, s.map_add, s.map_smul,
    s.right_inv, s.map_q, h]

def F : L × Int × Int := (Q.zero, 0, 1)

lemma coord (g : OrthIso (addHyp Q)) (h : g.toFun (hypE Q) = hypE Q)
    (p : L × Int × Int) : (g.toFun p).2.2 = p.2.2 := by
  have t := bm _ g (hypE Q) p
  rw [h] at t
  simpa [bilin, hypE, addHyp, Q.zero_add, qz, add_mul, add_assoc,
    add_comm, add_left_comm, sub_eq_add_neg] using t

lemma plane (g : OrthIso (addHyp Q)) (h : g.toFun (hypE Q) = hypE Q)
    (j : g.toFun (F Q) = F Q) (p : L × Int × Int) : (g.toFun p).2 = p.2 := by
  refine Prod.ext ?_ (coord Q g h p)
  exact coord Q (orthComp (hypSwap Q) (orthComp g (hypSwap Q)))
    (congrArg (hypSwap Q).toFun j) ((hypSwap Q).toFun p)

def i (x : L) : L × Int × Int := (x, 0, 0)

lemma rest (g : OrthIso (addHyp Q)) (h : g.toFun (hypE Q) = hypE Q)
    (j : g.toFun (F Q) = F Q) :
    ∃ s : OrthIso Q, OrthEq g (embedOrth Q s) := by
  have t (x : L) : g.toFun (i x) = i (g.toFun (i x)).1 :=
    Prod.ext rfl (plane Q g h j (i x))
  have u (x : L) : g.invFun (i x) = i (g.invFun (i x)).1 :=
    Prod.ext rfl (plane Q (orthInv g) (by change g.invFun _ = _; rw [← h, g.left_inv, h])
      (by change g.invFun _ = _; rw [← j, g.left_inv, j]) (i x))
  let s : OrthIso Q := {
    toFun := fun x => (g.toFun (i x)).1
    invFun := fun x => (g.invFun (i x)).1
    left_inv := fun x => by rw [← t, g.left_inv]; rfl
    right_inv := fun x => by rw [← u, g.right_inv]; rfl
    map_add := fun x y => by
      simpa [i, addHyp] using congrArg Prod.fst (g.map_add (i x) (i y))
    map_smul := fun k x => by
      simpa [i, addHyp] using congrArg Prod.fst (g.map_smul k (i x))
    map_q := fun x => by
      have v := g.map_q (i x)
      rw [t] at v
      simpa [i, addHyp] using v }
  refine ⟨s, ?_⟩
  rintro ⟨x,a,b⟩
  refine Prod.ext ?_ (plane Q g h j _)
  change (g.toFun (x,a,b)).1 = (g.toFun (i x)).1
  have d : (x,a,b) = (addHyp Q).add (i x)
      ((addHyp Q).add ((addHyp Q).smul a (hypE Q)) ((addHyp Q).smul b (F Q))) := by
    simp [i, hypE, F, addHyp, sz, az]
  rw [d, g.map_add, g.map_add, g.map_smul, g.map_smul, h, j]
  simp [addHyp, hypE, F, sz, az]

lemma ef (x : L) : (E Q x).toFun (F Q) = (x, -Q.q x, 1) := by
  simp [E, F, eichlerEFun, bilin, Q.zero_add, Q.one_smul, qz]

lemma ee (x : L) : (E Q x).toFun (hypE Q) = hypE Q := by
  simp [E, hypE, eichlerEFun, bilin, Q.zero_add, Q.zero_smul, qz]

lemma decomp (g : OrthIso (addHyp Q)) (h : g.toFun (hypE Q) = hypE Q) :
    ∃ x s, OrthEq g (orthComp (E Q x) (embedOrth Q s)) := by
  let x := (g.toFun (F Q)).1
  have v : g.toFun (F Q) = (E Q x).toFun (F Q) := by
    rw [ef]
    have b : (g.toFun (F Q)).2.2 = 1 := coord Q g h _
    refine Prod.ext rfl (Prod.ext ?_ b)
    have t := g.map_q (F Q)
    change Q.q x + (g.toFun (F Q)).2.1 * (g.toFun (F Q)).2.2 = Q.q Q.zero + 0 * 1 at t
    rw [b, qz, mul_one] at t
    change (g.toFun (F Q)).2.1 = -Q.q x
    omega
  obtain ⟨s,w⟩ := rest Q (orthComp (orthInv (E Q x)) g)
    (by change (E Q x).invFun (g.toFun _) = _
        rw [h]; exact ee Q (Q.neg x))
    (by change (E Q x).invFun (g.toFun _) = _
        rw [v, (E Q x).left_inv])
  refine ⟨x,s,fun p => ?_⟩
  exact ((E Q x).right_inv _).symm.trans (congrArg (E Q x).toFun (w p))

lemma uniq (x y : L) (s t : OrthIso Q)
    (w : OrthEq (orthComp (E Q x) (embedOrth Q s)) (orthComp (E Q y) (embedOrth Q t))) :
    x = y ∧ OrthEq s t := by
  constructor
  · have a := congrArg Prod.fst (w (F Q))
    simpa [orthComp, E, embedOrth, F, eichlerEFun, mz, Q.one_smul, Q.zero_add] using a
  · intro p
    simpa [orthComp, E, embedOrth, i, eichlerEFun, Q.zero_smul, az] using
      congrArg Prod.fst (w (i p))

lemma stabil (g : OrthIso (addHyp Q)) (h : g.toFun (hypE Q) = hypE Q) : WallGen Q g := by
  obtain ⟨x,s,w⟩ := decomp Q g h
  exact .of_eq (.of_comp (gen Q x) (.of_embed s)) (fun p => (w p).symm)

lemma inverse {g : OrthIso (addHyp Q)} (h : WallGen Q g) : WallGen Q (orthInv g) := by
  induction h with
  | of_embed s => exact .of_eq (.of_embed (orthInv s)) (fun _ => rfl)
  | of_eichlerE x e he =>
    apply WallGen.of_eq (gen Q (Q.neg x))
    intro p
    change eichlerEFun Q (Q.neg x) p = e.invFun p
    have t := he (e.invFun p)
    rw [e.right_inv] at t
    exact (congrArg (eichlerEFun Q (Q.neg x)) t).trans ((E Q x).left_inv _)
  | of_swap => exact .of_eq .of_swap (fun _ => rfl)
  | of_neg => exact .of_eq .of_neg (fun _ => rfl)
  | of_comp _ _ a b => exact .of_eq (.of_comp b a) (fun _ => rfl)
  | @of_eq f g _ w a =>
    apply WallGen.of_eq a
    intro p
    change f.invFun p = g.invFun p
    rw [← f.left_inv (g.invFun p), w, g.right_inv]

abbrev Z := zeroQuadForm

lemma determined (g k : OrthIso (addHyp Z)) (h : g.toFun (hypE Z) = k.toFun (hypE Z)) :
    OrthEq g k := by
  obtain ⟨x,s,w⟩ := decomp Z (orthComp (orthInv k) g)
    (by change k.invFun (g.toFun _) = _
        rw [h, k.left_inv])
  intro p
  have t : k.invFun (g.toFun p) = p := by
    refine (w p).trans ?_
    rcases p with ⟨⟨⟩,a,b⟩
    simp [orthComp, E, embedOrth, eichlerEFun, bilin, Z, zeroQuadForm]
  exact (k.right_inv _).symm.trans (congrArg k.toFun t)

lemma four (g : OrthIso (addHyp Z)) :
    OrthEq g (orthId (addHyp Z)) ∨ OrthEq g (hypNeg Z) ∨ OrthEq g (hypSwap Z) ∨
    OrthEq g (orthComp (hypNeg Z) (hypSwap Z)) := by
  have t := g.map_q (hypE Z)
  have w := bm _ g (hypE Z) (F Z)
  generalize hv : g.toFun (hypE Z) = v at t w
  generalize g.toFun (F Z) = u at w
  rcases v with ⟨⟨⟩,a,b⟩
  rcases u with ⟨⟨⟩,c,d⟩
  simp [bilin, hypE, F, addHyp, Z, zeroQuadForm] at t w
  rcases t with ha | hb
  · subst a
    simp [mul_add] at w
    have m : b * c = 1 := by rw [mul_comm]; omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one m with rfl | rfl
    · exact .inr (.inr (.inl (determined g _ hv)))
    · exact .inr (.inr (.inr (determined g _ hv)))
  · subst b
    simp [add_mul] at w
    have m : a * d = 1 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one m with rfl | rfl
    · exact .inl (determined g _ hv)
    · exact .inr (.inl (determined g _ hv))

end WallProof
open WallProof

theorem OMA.solution : type_of% @OMA.S_mo_396289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L Q
    constructor
    · refine ⟨E Q, fun x => orthComp (hypSwap Q) (orthComp (E Q x) (hypSwap Q)),
        fun _ _ => rfl, fun _ _ => rfl, ez Q, ec Q, fun _ _ => rfl,
        fun x => .of_comp .of_swap (.of_comp (gen Q x) .of_swap), conj Q, ?_⟩
      intro g h
      obtain ⟨x,s,w⟩ := decomp Q g h
      refine ⟨x,s,w,stabil Q g h,?_⟩
      intro y t v
      exact uniq Q y x t s (fun p => (v p).symm.trans (w p))
    · intro g
      constructor
      · intro w
        exact ⟨orthInv g, inverse Q w, g.left_inv _⟩
      · rintro ⟨k,w,h⟩
        exact .of_eq (.of_comp (inverse Q w) (stabil Q (orthComp k g) h))
          (fun p => k.left_inv (g.toFun p))
  · intro g
    refine ⟨?_, four g⟩
    rcases four g with h | h | h | h
    · exact .of_eq (.of_embed (orthId Z)) (fun p => (h p).symm)
    · exact .of_eq .of_neg (fun p => (h p).symm)
    · exact .of_eq .of_swap (fun p => (h p).symm)
    · exact .of_eq (.of_comp .of_neg .of_swap) (fun p => (h p).symm)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro h
      have t := h (hypE Z)
      simp [orthId, orthComp, hypNeg, hypSwap, hypE, Z] at t
