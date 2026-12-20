import OMAStatements.S_mo_362350

namespace OMA.P_mo_362350

open OMA.S_mo_362350

/-! ## Section 1: Basic QSpace, QLin, QIso, and qTransport lemmas -/

private theorem qs_neg_add_cancel (V : QSpace) (x : V.Carrier) :
    V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg]

private theorem qs_add_left_cancel (V : QSpace) {x y z : V.Carrier}
    (h : V.add x y = V.add x z) : y = z := by
  have h1 := congrArg (V.add (V.neg x)) h
  rw [← V.add_assoc, ← V.add_assoc, qs_neg_add_cancel V, V.zero_add, V.zero_add] at h1
  exact h1

private theorem qs_zero_smul (V : QSpace) (x : V.Carrier) :
    V.smul 0 x = V.zero := by
  apply qs_add_left_cancel V (x := V.smul 0 x)
  rw [← V.add_smul, Rat.zero_add, V.add_zero]

private theorem qs_smul_zero (V : QSpace) (a : ℚ) :
    V.smul a V.zero = V.zero := by
  apply qs_add_left_cancel V (x := V.smul a V.zero)
  rw [← V.smul_add, V.zero_add, V.add_zero]

private theorem qs_neg_eq_neg_one_smul (V : QSpace) (x : V.Carrier) :
    V.neg x = V.smul (-1) x := by
  apply qs_add_left_cancel V (x := x)
  rw [V.add_neg]
  conv => rhs; lhs; rw [← V.one_smul x]
  rw [← V.add_smul, Rat.add_neg_cancel, qs_zero_smul V]

private theorem qs_smul_eq_zero_of_ne (V : QSpace) {a : ℚ} (ha : a ≠ 0) {x : V.Carrier}
    (h : V.smul a x = V.zero) : x = V.zero := by
  have h1 := congrArg (V.smul a⁻¹) h
  rw [← V.mul_smul, Rat.inv_mul_cancel a ha, V.one_smul, qs_smul_zero V] at h1
  exact h1

private theorem qs_smul_inj (V : QSpace) {a : ℚ} (ha : a ≠ 0) {x y : V.Carrier}
    (h : V.smul a x = V.smul a y) : x = y := by
  have h1 := congrArg (V.smul a⁻¹) h
  rw [← V.mul_smul, ← V.mul_smul, Rat.inv_mul_cancel a ha, V.one_smul, V.one_smul] at h1
  exact h1

private theorem qlin_map_zero {V W : QSpace} (f : QLin V W) :
    f.toFun V.zero = W.zero := by
  rw [← qs_zero_smul V V.zero, f.map_smul, qs_zero_smul W]

private theorem qiso_map_zero {V W : QSpace} (f : QIso V W) :
    f.toFun V.zero = W.zero := by
  rw [← qs_zero_smul V V.zero, f.map_smul, qs_zero_smul W]

private theorem qiso_inv_map_add {V W : QSpace} (f : QIso V W) (x y : W.Carrier) :
    f.invFun (W.add x y) = V.add (f.invFun x) (f.invFun y) := by
  rw [← f.left_inv (V.add (f.invFun x) (f.invFun y))]
  congr 1
  rw [f.map_add, f.right_inv, f.right_inv]

private theorem qiso_inv_map_smul {V W : QSpace} (f : QIso V W) (a : ℚ) (x : W.Carrier) :
    f.invFun (W.smul a x) = V.smul a (f.invFun x) := by
  rw [← f.left_inv (V.smul a (f.invFun x))]
  congr 1
  rw [f.map_smul, f.right_inv]

private def qiso_refl (V : QSpace) : QIso V V where
  toFun := id
  invFun := id
  map_add _ _ := rfl
  map_smul _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def qiso_symm {V W : QSpace} (f : QIso V W) : QIso W V where
  toFun := f.invFun
  invFun := f.toFun
  map_add := qiso_inv_map_add f
  map_smul := qiso_inv_map_smul f
  left_inv := f.right_inv
  right_inv := f.left_inv

private def qiso_trans {U V W : QSpace} (f : QIso U V) (g : QIso V W) : QIso U W where
  toFun x := g.toFun (f.toFun x)
  invFun z := f.invFun (g.invFun z)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul a x := by rw [f.map_smul, g.map_smul]
  left_inv x := by rw [g.left_inv, f.left_inv]
  right_inv z := by rw [f.right_inv, g.right_inv]

private def qiso_toQLin {V W : QSpace} (f : QIso V W) : QLin V W where
  toFun := f.toFun
  map_add := f.map_add
  map_smul := f.map_smul

private theorem qTransport_rfl {m : Nat} (V : Fin m → QSpace) {a : Fin m} (v : (V a).Carrier) :
    qTransport V rfl v = v := rfl

private theorem qTransport_add {m : Nat} (V : Fin m → QSpace) {a b : Fin m} (h : a = b)
    (x y : (V a).Carrier) :
    qTransport V h ((V a).add x y) = (V b).add (qTransport V h x) (qTransport V h y) := by
  cases h; rfl

private theorem qTransport_smul {m : Nat} (V : Fin m → QSpace) {a b : Fin m} (h : a = b)
    (c : ℚ) (x : (V a).Carrier) :
    qTransport V h ((V a).smul c x) = (V b).smul c (qTransport V h x) := by
  cases h; rfl

private theorem qTransport_zero {m : Nat} (V : Fin m → QSpace) {a b : Fin m} (h : a = b) :
    qTransport V h (V a).zero = (V b).zero := by
  cases h; rfl

private theorem qTransport_trans {m : Nat} (V : Fin m → QSpace) {a b c : Fin m}
    (h1 : a = b) (h2 : b = c) (v : (V a).Carrier) :
    qTransport V h2 (qTransport V h1 v) = qTransport V (h1.trans h2) v := by
  cases h1; cases h2; rfl

private theorem qTransport_symm_left {m : Nat} (V : Fin m → QSpace) {a b : Fin m}
    (h : a = b) (v : (V a).Carrier) :
    qTransport V h.symm (qTransport V h v) = v := by
  cases h; rfl

private theorem qTransport_symm_right {m : Nat} (V : Fin m → QSpace) {a b : Fin m}
    (h : a = b) (v : (V b).Carrier) :
    qTransport V h (qTransport V h.symm v) = v := by
  cases h; rfl

private theorem qTransport_map {m : Nat} {V₁ V₂ : Fin m → QSpace}
    (φ : (k : Fin m) → QIso (V₁ k) (V₂ k)) {a b : Fin m} (h : a = b) (v : (V₁ a).Carrier) :
    (φ b).toFun (qTransport V₁ h v) = qTransport V₂ h ((φ a).toFun v) := by
  cases h; rfl

/-! ## Section 2: Quiver combinatorics and linearity of aMap / bMap -/

private theorem dirEdge_opp_opp {n : Nat} (h : DirEdge n) : DirEdge.opp (DirEdge.opp h) = h := by
  cases h with | mk e b => cases b <;> rfl

private theorem dirEdge_eps_opp {n : Nat} (h : DirEdge n) :
    DirEdge.eps (DirEdge.opp h) = -DirEdge.eps h := by
  cases h with | mk e b => cases b <;> rfl

private theorem dirEdge_eps_sq {n : Nat} (h : DirEdge n) :
    DirEdge.eps h * DirEdge.eps h = 1 := by
  cases h with
  | mk e b =>
    cases b
    · exact Rat.one_mul 1
    · change (-1 : ℚ) * (-1 : ℚ) = 1
      rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]

private theorem quiver_out_opp (Q : Quiver) (h : DirEdge Q.numEdges) :
    Q.out (DirEdge.opp h) = Q.inV h := by
  cases h with | mk e b => cases b <;> rfl

private theorem quiver_inV_opp (Q : Quiver) (h : DirEdge Q.numEdges) :
    Q.inV (DirEdge.opp h) = Q.out h := by
  cases h with | mk e b => cases b <;> rfl

private theorem quiver_out_ne_inV (Q : Quiver) (h : DirEdge Q.numEdges) :
    Q.out h ≠ Q.inV h := by
  cases h with
  | mk e b =>
    cases b
    · exact Q.no_loop e
    · exact fun heq => Q.no_loop e heq.symm

private theorem quiver_out_ne_of_inV_eq {Q : Quiver} {h : DirEdge Q.numEdges} {k : Fin Q.numVerts}
    (heq : Q.inV h = k) : Q.out h ≠ k := by
  rw [← heq]
  exact quiver_out_ne_inV Q h

private theorem mem_allDirEdges {n : Nat} (h : DirEdge n) : h ∈ allDirEdges n := by
  unfold allDirEdges
  rw [List.mem_flatMap]
  refine ⟨h.1, List.mem_finRange h.1, ?_⟩
  cases h with | mk e b => cases b <;> simp

private theorem nodup_flatMap_pair {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) :
    (l.flatMap (fun e => [(e, false), (e, true)])).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
    refine ⟨?_, ?_, ih hnd.2⟩
    · intro hmem
      simp only [List.mem_cons, List.mem_flatMap] at hmem
      rcases hmem with h1 | ⟨e, he, h2⟩
      · cases h1
      · simp only [List.not_mem_nil, or_false] at h2
        rcases h2 with h2 | h2
        · have hae : a = e := congrArg Prod.fst h2
          exact hnd.1 (hae ▸ he)
        · cases h2
    · intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨e, he, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2
      · cases h2
      · have hae : a = e := congrArg Prod.fst h2
        exact hnd.1 (hae ▸ he)

private theorem nodup_allDirEdges (n : Nat) : (allDirEdges n).Nodup :=
  nodup_flatMap_pair (List.finRange n) (List.nodup_finRange n)

private theorem mem_incEdges (Q : Quiver) (k : Fin Q.numVerts) (h : IncEdge Q k) :
    h ∈ incEdges Q k := by
  unfold incEdges
  rw [List.mem_filterMap]
  refine ⟨h.1, mem_allDirEdges h.1, ?_⟩
  simp [h.2]

private theorem nodup_filterMap_inc (Q : Quiver) (k : Fin Q.numVerts)
    (l : List (DirEdge Q.numEdges)) (hnd : l.Nodup) :
    (l.filterMap (fun h => if heq : Q.inV h = k then some (⟨h, heq⟩ : IncEdge Q k) else none)).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    by_cases heq : Q.inV a = k
    · simp only [heq, ↓reduceDIte]
      rw [List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨b, hb, hsome⟩
      by_cases hbeq : Q.inV b = k
      · simp only [hbeq, ↓reduceDIte] at hsome
        have hba : b = a := congrArg Subtype.val (Option.some.inj hsome)
        exact hnd.1 (hba ▸ hb)
      · simp only [hbeq, ↓reduceDIte] at hsome
        cases hsome
    · simp only [heq, ↓reduceDIte]
      exact ih hnd.2

private theorem nodup_incEdges (Q : Quiver) (k : Fin Q.numVerts) : (incEdges Q k).Nodup :=
  nodup_filterMap_inc Q k (allDirEdges Q.numEdges) (nodup_allDirEdges Q.numEdges)

private theorem foldr_add_dist {α : Type} (V : QSpace) (l : List α)
    (f g : α → V.Carrier) :
    l.foldr (fun x acc => V.add (V.add (f x) (g x)) acc) V.zero =
    V.add (l.foldr (fun x acc => V.add (f x) acc) V.zero)
          (l.foldr (fun x acc => V.add (g x) acc) V.zero) := by
  induction l with
  | nil => simp [V.zero_add]
  | cons a t ih =>
    simp only [List.foldr_cons, ih]
    rw [V.add_assoc (f a) (g a), ← V.add_assoc (g a), V.add_comm (g a) (t.foldr _ _),
        V.add_assoc (t.foldr _ _), ← V.add_assoc (f a)]

private theorem foldr_smul_dist {α : Type} (V : QSpace) (l : List α)
    (c : ℚ) (f : α → V.Carrier) :
    l.foldr (fun x acc => V.add (V.smul c (f x)) acc) V.zero =
    V.smul c (l.foldr (fun x acc => V.add (f x) acc) V.zero) := by
  induction l with
  | nil => exact (qs_smul_zero V c).symm
  | cons a t ih => simp only [List.foldr_cons, ih, V.smul_add]

private theorem foldr_zero_fn {α : Type} (V : QSpace) (l : List α) :
    l.foldr (fun _ acc => V.add V.zero acc) V.zero = V.zero := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    rw [List.foldr_cons, V.zero_add]
    exact ih

private theorem foldr_congr {α : Type} (V : QSpace) (l : List α) (f g : α → V.Carrier)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldr (fun x acc => V.add (f x) acc) V.zero =
    l.foldr (fun x acc => V.add (g x) acc) V.zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem foldr_map_lin {α : Type} {V W : QSpace} (φ : QLin V W) (l : List α)
    (f : α → V.Carrier) :
    φ.toFun (l.foldr (fun x acc => V.add (f x) acc) V.zero) =
    l.foldr (fun x acc => W.add (φ.toFun (f x)) acc) W.zero := by
  induction l with
  | nil => exact qlin_map_zero φ
  | cons a t ih => simp only [List.foldr_cons, φ.map_add, ih]

private theorem foldr_single {α : Type} [DecidableEq α] (V : QSpace) (l : List α)
    (hnd : l.Nodup) (a₀ : α) (hmem : a₀ ∈ l) (v : V.Carrier) :
    l.foldr (fun x acc => V.add (if x = a₀ then v else V.zero) acc) V.zero = v := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons]
    by_cases h : a = a₀
    · subst h
      rw [if_pos rfl]
      have hrest : t.foldr (fun x acc => V.add (if x = a then v else V.zero) acc) V.zero = V.zero := by
        rw [foldr_congr V t _ (fun _ => V.zero) (fun x hx => by
          have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
          rw [if_neg hne])]
        exact foldr_zero_fn V t
      rw [hrest, V.add_zero]
    · rw [if_neg h, V.zero_add]
      have hmem' : a₀ ∈ t := by
        cases hmem with
        | head => exact absurd rfl h
        | tail _ ht => exact ht
      exact ih hnd.2 hmem'

private theorem foldr_const_filter {α : Type} (V : QSpace) (l : List α) (p : α → Bool)
    (v : V.Carrier) :
    l.foldr (fun x acc => V.add (if p x then v else V.zero) acc) V.zero =
    V.smul ((l.filter p).length : ℚ) v := by
  induction l with
  | nil =>
    change V.zero = V.smul (0 : ℚ) v
    exact (qs_zero_smul V v).symm
  | cons a t ih =>
    simp only [List.foldr_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, V.zero_add]
      exact ih
    · simp only [↓reduceIte, List.length_cons]
      rw [ih, Rat.natCast_add, V.add_smul]
      have h1 : ((1 : Nat) : ℚ) = 1 := rfl
      rw [h1, V.one_smul, V.add_comm]

private theorem aMapTerm_add (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (h : IncEdge Q k)
    (x y : (V (Q.out h.1)).Carrier) :
    aMapTerm Q rep k h ((V (Q.out h.1)).add x y) =
    (V k).add (aMapTerm Q rep k h x) (aMapTerm Q rep k h y) := by
  unfold aMapTerm
  rw [(rep.B h.1).map_add, qTransport_add, (V k).smul_add]

private theorem aMapTerm_smul (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (h : IncEdge Q k)
    (c : ℚ) (x : (V (Q.out h.1)).Carrier) :
    aMapTerm Q rep k h ((V (Q.out h.1)).smul c x) =
    (V k).smul c (aMapTerm Q rep k h x) := by
  unfold aMapTerm
  rw [(rep.B h.1).map_smul, qTransport_smul, ← (V k).mul_smul, ← (V k).mul_smul, Rat.mul_comm]

private theorem aMapTerm_zero (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (h : IncEdge Q k) :
    aMapTerm Q rep k h (V (Q.out h.1)).zero = (V k).zero := by
  unfold aMapTerm
  rw [qlin_map_zero (rep.B h.1), qTransport_zero, qs_smul_zero (V k)]

private theorem aMap_add (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (u₁ u₂ : (USpace Q V W k).Carrier) :
    aMap Q rep k ((USpace Q V W k).add u₁ u₂) =
    (V k).add (aMap Q rep k u₁) (aMap Q rep k u₂) := by
  unfold aMap USpace
  simp only
  have h1 : (incEdges Q k).foldr
      (fun h acc => (V k).add (aMapTerm Q rep k h ((V (Q.out h.1)).add (u₁.1 h) (u₂.1 h))) acc)
      (V k).zero =
      (V k).add
        ((incEdges Q k).foldr (fun h acc => (V k).add (aMapTerm Q rep k h (u₁.1 h)) acc) (V k).zero)
        ((incEdges Q k).foldr (fun h acc => (V k).add (aMapTerm Q rep k h (u₂.1 h)) acc) (V k).zero) := by
    rw [foldr_congr (V k) (incEdges Q k) _
      (fun h => (V k).add (aMapTerm Q rep k h (u₁.1 h)) (aMapTerm Q rep k h (u₂.1 h)))
      (fun h _ => aMapTerm_add Q rep k h _ _)]
    exact foldr_add_dist (V k) (incEdges Q k) _ _
  rw [h1, (rep.i k).map_add]
  rw [(V k).add_assoc, ← (V k).add_assoc ((incEdges Q k).foldr (fun h acc => (V k).add (aMapTerm Q rep k h (u₂.1 h)) acc) (V k).zero),
      (V k).add_comm ((incEdges Q k).foldr (fun h acc => (V k).add (aMapTerm Q rep k h (u₂.1 h)) acc) (V k).zero) ((rep.i k).toFun u₁.2),
      (V k).add_assoc ((rep.i k).toFun u₁.2), ← (V k).add_assoc]

private theorem aMap_smul (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (c : ℚ) (u : (USpace Q V W k).Carrier) :
    aMap Q rep k ((USpace Q V W k).smul c u) = (V k).smul c (aMap Q rep k u) := by
  unfold aMap USpace
  simp only
  rw [foldr_congr (V k) (incEdges Q k) _
      (fun h => (V k).smul c (aMapTerm Q rep k h (u.1 h)))
      (fun h _ => aMapTerm_smul Q rep k h c _)]
  rw [foldr_smul_dist, (rep.i k).map_smul, ← (V k).smul_add]

private theorem aMap_zero (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) :
    aMap Q rep k (USpace Q V W k).zero = (V k).zero := by
  rw [← qs_zero_smul (USpace Q V W k) (USpace Q V W k).zero, aMap_smul, qs_zero_smul (V k)]

private theorem bMapCoord_add (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (h : IncEdge Q k) (x y : (V k).Carrier) :
    bMapCoord Q rep k h ((V k).add x y) =
    (V (Q.out h.1)).add (bMapCoord Q rep k h x) (bMapCoord Q rep k h y) := by
  unfold bMapCoord
  dsimp only
  rw [qTransport_add, (rep.B (DirEdge.opp h.1)).map_add, qTransport_add]

private theorem bMapCoord_smul (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (h : IncEdge Q k) (c : ℚ) (x : (V k).Carrier) :
    bMapCoord Q rep k h ((V k).smul c x) = (V (Q.out h.1)).smul c (bMapCoord Q rep k h x) := by
  unfold bMapCoord
  dsimp only
  rw [qTransport_smul, (rep.B (DirEdge.opp h.1)).map_smul, qTransport_smul]

private theorem bMap_add (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (x y : (V k).Carrier) :
    bMap Q rep k ((V k).add x y) = (USpace Q V W k).add (bMap Q rep k x) (bMap Q rep k y) := by
  apply Prod.ext
  · funext h; exact bMapCoord_add Q rep k h x y
  · exact (rep.j k).map_add x y

private theorem bMap_smul (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (c : ℚ) (x : (V k).Carrier) :
    bMap Q rep k ((V k).smul c x) = (USpace Q V W k).smul c (bMap Q rep k x) := by
  apply Prod.ext
  · funext h; exact bMapCoord_smul Q rep k h c x
  · exact (rep.j k).map_smul c x

private theorem bMap_zero (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) :
    bMap Q rep k (V k).zero = (USpace Q V W k).zero := by
  rw [← qs_zero_smul (V k) (V k).zero, bMap_smul, qs_zero_smul (USpace Q V W k)]

private theorem aMap_injEdge (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts)
    (h₀ : IncEdge Q k) (v : (V (Q.out h₀.1)).Carrier) :
    aMap Q rep k (injEdge Q V W k h₀ v) = aMapTerm Q rep k h₀ v := by
  unfold aMap injEdge
  simp only
  rw [qlin_map_zero (rep.i k), (V k).add_zero]
  have hcongr : (incEdges Q k).foldr
      (fun h acc => (V k).add (aMapTerm Q rep k h (if heq : h = h₀ then
        qTransport V (congrArg (fun x => Q.out x.1) heq.symm) v
      else (V (Q.out h.1)).zero)) acc) (V k).zero =
      (incEdges Q k).foldr
      (fun h acc => (V k).add (if h = h₀ then aMapTerm Q rep k h₀ v else (V k).zero) acc)
      (V k).zero := by
    apply foldr_congr
    intro h _
    by_cases heq : h = h₀
    · subst heq
      simp [qTransport_rfl]
    · simp [heq, aMapTerm_zero]
  rw [hcongr]
  exact foldr_single (V k) (incEdges Q k) (nodup_incEdges Q k) h₀ (mem_incEdges Q k h₀) _

private theorem aMap_injFraming (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (w : (W k).Carrier) :
    aMap Q rep k (injFraming Q V W k w) = (rep.i k).toFun w := by
  unfold aMap injFraming
  simp only
  rw [foldr_congr (V k) (incEdges Q k) _ (fun _ => (V k).zero) (fun h _ => aMapTerm_zero Q rep k h),
      foldr_zero_fn, (V k).zero_add]

/-- Decomposition of any `u ∈ U_k` as a finite sum of `injEdge` and `injFraming`. -/
private theorem uSpace_decomp (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts)
    (u : (USpace Q V W k).Carrier) :
    u = (USpace Q V W k).add
      ((incEdges Q k).foldr
        (fun h acc => (USpace Q V W k).add (injEdge Q V W k h (u.1 h)) acc)
        (USpace Q V W k).zero)
      (injFraming Q V W k u.2) := by
  apply Prod.ext
  · funext h₀
    have hfold : ∀ (l : List (IncEdge Q k)),
        (l.foldr (fun h acc => (USpace Q V W k).add (injEdge Q V W k h (u.1 h)) acc)
          (USpace Q V W k).zero).1 h₀ =
        l.foldr (fun h acc => (V (Q.out h₀.1)).add ((injEdge Q V W k h (u.1 h)).1 h₀) acc)
          (V (Q.out h₀.1)).zero := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih => simp only [List.foldr_cons]; exact congrArg ((V _).add _) ih
    change u.1 h₀ = (V (Q.out h₀.1)).add _ (V (Q.out h₀.1)).zero
    rw [(V (Q.out h₀.1)).add_zero, hfold]
    have hcongr : (incEdges Q k).foldr
        (fun h acc => (V (Q.out h₀.1)).add ((injEdge Q V W k h (u.1 h)).1 h₀) acc)
        (V (Q.out h₀.1)).zero =
        (incEdges Q k).foldr
        (fun h acc => (V (Q.out h₀.1)).add (if h = h₀ then u.1 h₀ else (V (Q.out h₀.1)).zero) acc)
        (V (Q.out h₀.1)).zero := by
      apply foldr_congr
      intro h _
      unfold injEdge
      by_cases heq : h = h₀
      · subst heq; simp [qTransport_rfl]
      · have hne : h₀ ≠ h := fun h' => heq h'.symm
        simp [heq, hne]
    rw [hcongr, foldr_single (V (Q.out h₀.1)) (incEdges Q k) (nodup_incEdges Q k) h₀
      (mem_incEdges Q k h₀) (u.1 h₀)]
  · have hfold2 : ∀ (l : List (IncEdge Q k)),
        (l.foldr (fun h acc => (USpace Q V W k).add (injEdge Q V W k h (u.1 h)) acc)
          (USpace Q V W k).zero).2 = (W k).zero := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        change (W k).add (W k).zero _ = (W k).zero
        rw [(W k).zero_add, ih]
    change u.2 = (W k).add _ u.2
    rw [hfold2, (W k).zero_add]

/-- Symmetry of adjacency counts: `adjCount Q k ℓ = adjCount Q ℓ k`. -/
private theorem adjCount_comm (Q : Quiver) (k ℓ : Fin Q.numVerts) :
    adjCount Q k ℓ = adjCount Q ℓ k := by
  unfold adjCount
  have hlen : ∀ (a b : Fin Q.numVerts),
      ((incEdges Q b).filter (fun h => decide (Q.out h.1 = a))).length =
      ((allDirEdges Q.numEdges).filter (fun h => decide (Q.inV h = b) && decide (Q.out h = a))).length := by
    intro a b
    unfold incEdges
    generalize allDirEdges Q.numEdges = l
    induction l with
    | nil => simp
    | cons h t ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hi : Q.inV h = b
      · simp only [hi, ↓reduceDIte, List.filter_cons, decide_true, Bool.true_and]
        by_cases ho : Q.out h = a
        · simp [ho, ih]
        · simp [ho, ih]
      · simp [hi, ih]
  rw [hlen k ℓ, hlen ℓ k]
  unfold allDirEdges
  generalize List.finRange Q.numEdges = l
  induction l with
  | nil => rfl
  | cons e t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons]
    let p : DirEdge Q.numEdges → Bool := fun h => decide (Q.inV h = ℓ) && decide (Q.out h = k)
    let q : DirEdge Q.numEdges → Bool := fun h => decide (Q.inV h = k) && decide (Q.out h = ℓ)
    change (if p (e, false) then (e, false) :: (if p (e, true) then (e, true) :: _ else _)
            else (if p (e, true) then (e, true) :: _ else _)).length =
           (if q (e, false) then (e, false) :: (if q (e, true) then (e, true) :: _ else _)
            else (if q (e, true) then (e, true) :: _ else _)).length
    have hpf : p (e, false) = q (e, true) := Bool.and_comm _ _
    have hpt : p (e, true) = q (e, false) := Bool.and_comm _ _
    rw [hpf, hpt]
    cases q (e, false) <;> cases q (e, true) <;> simp [ih]

private theorem weylReflectParam_invol (Q : Quiver) (k : Fin Q.numVerts)
    (zeta : Fin Q.numVerts → ℚ) :
    weylReflectParam Q k (weylReflectParam Q k zeta) = zeta := by
  funext ℓ
  unfold weylReflectParam
  by_cases h : ℓ = k
  · subst h
    simp only [↓reduceIte, Rat.neg_neg]
  · simp only [h, ↓reduceIte, Rat.mul_neg, Rat.add_assoc]
    have hcancel : (adjCount Q ℓ k : ℚ) * zeta k + -((adjCount Q ℓ k : ℚ) * zeta k) = 0 :=
      Rat.add_neg_cancel _
    rw [hcancel, Rat.add_zero]

private theorem weylWordAct_append (Q : Quiver) (σ₁ σ₂ : List (Fin Q.numVerts))
    (zeta : Fin Q.numVerts → ℚ) :
    weylWordAct Q (σ₁ ++ σ₂) zeta = weylWordAct Q σ₂ (weylWordAct Q σ₁ zeta) := by
  induction σ₁ generalizing zeta with
  | nil => rfl
  | cons k rest ih => exact ih (weylReflectParam Q k zeta)

private theorem weylWordAct_reverse (Q : Quiver) (σ : List (Fin Q.numVerts))
    (zeta : Fin Q.numVerts → ℚ) :
    weylWordAct Q σ.reverse (weylWordAct Q σ zeta) = zeta := by
  induction σ generalizing zeta with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.reverse_cons, weylWordAct, weylWordAct_append]
    rw [ih (weylReflectParam Q k zeta), weylReflectParam_invol]

private theorem weylReflectParam_scale (Q : Quiver) (k : Fin Q.numVerts)
    (c : ℚ) (zeta : Fin Q.numVerts → ℚ) :
    weylReflectParam Q k (fun ℓ => c * zeta ℓ) = fun ℓ => c * weylReflectParam Q k zeta ℓ := by
  funext ℓ
  unfold weylReflectParam
  by_cases h : ℓ = k
  · subst h; simp only [↓reduceIte, Rat.mul_neg]
  · simp only [h, ↓reduceIte, Rat.mul_add]
    congr 1
    rw [← Rat.mul_assoc, Rat.mul_comm (adjCount Q ℓ k : ℚ) c, Rat.mul_assoc]

/-! ## Section 3: GaugeIso equivalence relation and ReflectedByWord composition -/

private def gaugeIso_refl {Q : Quiver} {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) : GaugeIso rep rep where
  φ k := qiso_refl (V k)
  comm_B _ _ := rfl
  comm_i _ _ := rfl
  comm_j _ _ := rfl

private def gaugeIso_symm {Q : Quiver} {V₁ V₂ W : Fin Q.numVerts → QSpace}
    {rep₁ : FramedRep Q V₁ W} {rep₂ : FramedRep Q V₂ W}
    (g : GaugeIso rep₁ rep₂) : GaugeIso rep₂ rep₁ where
  φ k := qiso_symm (g.φ k)
  comm_B h v := by
    change (g.φ (Q.inV h)).invFun ((rep₂.B h).toFun v) =
      (rep₁.B h).toFun ((g.φ (Q.out h)).invFun v)
    rw [← (g.φ (Q.inV h)).left_inv ((rep₁.B h).toFun ((g.φ (Q.out h)).invFun v))]
    congr 1
    rw [g.comm_B, (g.φ (Q.out h)).right_inv]
  comm_i k w := by
    change (g.φ k).invFun ((rep₂.i k).toFun w) = (rep₁.i k).toFun w
    rw [← g.comm_i, (g.φ k).left_inv]
  comm_j k v := by
    change (rep₂.j k).toFun v = (rep₁.j k).toFun ((g.φ k).invFun v)
    rw [g.comm_j, (g.φ k).right_inv]

private def gaugeIso_trans {Q : Quiver} {V₁ V₂ V₃ W : Fin Q.numVerts → QSpace}
    {rep₁ : FramedRep Q V₁ W} {rep₂ : FramedRep Q V₂ W} {rep₃ : FramedRep Q V₃ W}
    (g₁ : GaugeIso rep₁ rep₂) (g₂ : GaugeIso rep₂ rep₃) : GaugeIso rep₁ rep₃ where
  φ k := qiso_trans (g₁.φ k) (g₂.φ k)
  comm_B h v := by
    change (g₂.φ (Q.inV h)).toFun ((g₁.φ (Q.inV h)).toFun ((rep₁.B h).toFun v)) =
      (rep₃.B h).toFun ((g₂.φ (Q.out h)).toFun ((g₁.φ (Q.out h)).toFun v))
    rw [g₁.comm_B, g₂.comm_B]
  comm_i k w := by
    change (g₂.φ k).toFun ((g₁.φ k).toFun ((rep₁.i k).toFun w)) = (rep₃.i k).toFun w
    rw [g₁.comm_i, g₂.comm_i]
  comm_j k v := by
    change (rep₁.j k).toFun v = (rep₃.j k).toFun ((g₂.φ k).toFun ((g₁.φ k).toFun v))
    rw [g₁.comm_j, g₂.comm_j]

private theorem isReflectionStep_comp_left {Q : Quiver} {V₁ V₂ V' W : Fin Q.numVerts → QSpace}
    {k : Fin Q.numVerts} {zeta : Fin Q.numVerts → ℚ}
    {rep₁ : FramedRep Q V₁ W} {rep₂ : FramedRep Q V₂ W} {rep' : FramedRep Q V' W}
    (g : GaugeIso rep₁ rep₂) (hstep : IsReflectionStep Q k zeta rep₂ rep') :
    IsReflectionStep Q k zeta rep₁ rep' := by
  rcases hstep with ⟨ψ, ι, hinj, hker, hb, hj, haB, hai, hB, hi, hj'⟩
  let Φinv : (USpace Q V₂ W k).Carrier → (USpace Q V₁ W k).Carrier :=
    fun u => (fun h => (g.φ (Q.out h.1)).invFun (u.1 h), u.2)
  let Φ : (USpace Q V₁ W k).Carrier → (USpace Q V₂ W k).Carrier :=
    fun u => (fun h => (g.φ (Q.out h.1)).toFun (u.1 h), u.2)
  have hΦ_inv : ∀ u, Φ (Φinv u) = u := fun u =>
    Prod.ext (funext fun h => (g.φ _).right_inv _) rfl
  have hinv_Φ : ∀ u, Φinv (Φ u) = u := fun u =>
    Prod.ext (funext fun h => (g.φ _).left_inv _) rfl
  have hΦ_add : ∀ u₁ u₂, Φ ((USpace Q V₁ W k).add u₁ u₂) = (USpace Q V₂ W k).add (Φ u₁) (Φ u₂) :=
    fun _ _ => Prod.ext (funext fun h => (g.φ _).map_add _ _) rfl
  have hΦ_smul : ∀ c u, Φ ((USpace Q V₁ W k).smul c u) = (USpace Q V₂ W k).smul c (Φ u) :=
    fun _ _ => Prod.ext (funext fun h => (g.φ _).map_smul _ _) rfl
  have hΦinv_add : ∀ u₁ u₂, Φinv ((USpace Q V₂ W k).add u₁ u₂) =
      (USpace Q V₁ W k).add (Φinv u₁) (Φinv u₂) :=
    fun _ _ => Prod.ext (funext fun h => qiso_inv_map_add (g.φ _) _ _) rfl
  have hΦinv_smul : ∀ c u, Φinv ((USpace Q V₂ W k).smul c u) =
      (USpace Q V₁ W k).smul c (Φinv u) :=
    fun _ _ => Prod.ext (funext fun h => qiso_inv_map_smul (g.φ _) _ _) rfl
  have ha_comm : ∀ u, (g.φ k).toFun (aMap Q rep₁ k u) = aMap Q rep₂ k (Φ u) := by
    intro u
    unfold aMap
    rw [(g.φ k).map_add, g.comm_i]
    congr 1
    have hfl := foldr_map_lin (qiso_toQLin (g.φ k)) (incEdges Q k) (fun h => aMapTerm Q rep₁ k h (u.1 h))
    dsimp only [qiso_toQLin] at hfl
    rw [hfl]
    apply foldr_congr
    intro h _
    unfold aMapTerm
    change (g.φ k).toFun ((V₁ k).smul (DirEdge.eps h.1) (qTransport V₁ h.2 ((rep₁.B h.1).toFun (u.1 h)))) = _
    rw [(g.φ k).map_smul, qTransport_map g.φ h.2, g.comm_B]
  have hb_comm : ∀ v, Φ (bMap Q rep₁ k v) = bMap Q rep₂ k ((g.φ k).toFun v) := by
    intro v
    apply Prod.ext
    · funext h
      change (g.φ (Q.out h.1)).toFun (bMapCoord Q rep₁ k h v) = bMapCoord Q rep₂ k h ((g.φ k).toFun v)
      unfold bMapCoord
      dsimp only
      rw [qTransport_map g.φ, g.comm_B, qTransport_map g.φ]
    · exact g.comm_j k v
  have hinjEdge_comm : ∀ (h : IncEdge Q k) (v : (V₁ (Q.out h.1)).Carrier),
      Φ (injEdge Q V₁ W k h v) = injEdge Q V₂ W k h ((g.φ (Q.out h.1)).toFun v) := by
    intro h v
    apply Prod.ext
    · funext h'
      change (g.φ (Q.out h'.1)).toFun ((injEdge Q V₁ W k h v).1 h') = _
      unfold injEdge
      by_cases heq : h' = h
      · subst heq; simp [qTransport_rfl]
      · simp only [heq, ↓reduceDIte]
        exact qiso_map_zero (g.φ (Q.out h'.1))
    · rfl
  have hinjFraming_comm : ∀ w, Φ (injFraming Q V₁ W k w) = injFraming Q V₂ W k w := by
    intro w
    apply Prod.ext
    · funext h; exact qiso_map_zero (g.φ (Q.out h.1))
    · rfl
  refine ⟨fun ℓ hℓ => qiso_trans (g.φ ℓ) (ψ ℓ hℓ),
    { toFun := fun v' => Φinv (ι.toFun v')
      map_add := fun x y => by rw [ι.map_add, hΦinv_add]
      map_smul := fun c x => by rw [ι.map_smul, hΦinv_smul] },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ heq
    apply hinj
    have := congrArg Φ heq
    rw [hΦ_inv, hΦ_inv] at this
    exact this
  · intro u
    constructor
    · intro hu
      have hu2 : aMap Q rep₂ k (Φ u) = (V₂ k).zero := by
        rw [← ha_comm u, hu, qiso_map_zero (g.φ k)]
      rcases (hker (Φ u)).mp hu2 with ⟨v', hv'⟩
      exact ⟨v', by change Φinv (ι.toFun v') = u; rw [hv', hinv_Φ]⟩
    · rintro ⟨v', hv'⟩
      change Φinv (ι.toFun v') = u at hv'
      have hu2 : Φ u = ι.toFun v' := by rw [← hv', hΦ_inv]
      have h0 : aMap Q rep₂ k (Φ u) = (V₂ k).zero := (hker (Φ u)).mpr ⟨v', hu2.symm⟩
      rw [← ha_comm u] at h0
      have h1 := congrArg (g.φ k).invFun h0
      rw [(g.φ k).left_inv, ← qiso_map_zero (g.φ k), (g.φ k).left_inv] at h1
      exact h1
  · intro h hne v'
    rw [hb h hne v']
    change (ψ (Q.out h.1) hne).toFun ((ι.toFun v').1 h) =
      (ψ (Q.out h.1) hne).toFun ((g.φ (Q.out h.1)).toFun ((g.φ (Q.out h.1)).invFun ((ι.toFun v').1 h)))
    rw [(g.φ _).right_inv]
  · intro v'; exact hj v'
  · intro h hne v
    change Φinv (ι.toFun (qTransport V' h.2 ((rep'.B h.1).toFun ((ψ (Q.out h.1) hne).toFun ((g.φ (Q.out h.1)).toFun v))))) = _
    rw [haB h hne ((g.φ (Q.out h.1)).toFun v), ← hinjEdge_comm h v, ← ha_comm, ← hb_comm,
        ← hΦ_smul, ← hΦ_add, ← hΦ_smul, hinv_Φ]
  · intro w
    change Φinv (ι.toFun ((rep'.i k).toFun w)) = _
    rw [hai w, ← hinjFraming_comm w, ← ha_comm, ← hb_comm,
        ← hΦ_smul, ← hΦ_add, hinv_Φ]
  · intro h ho hi v
    change (ψ (Q.inV h) hi).toFun ((g.φ (Q.inV h)).toFun ((rep₁.B h).toFun v)) =
      (rep'.B h).toFun ((ψ (Q.out h) ho).toFun ((g.φ (Q.out h)).toFun v))
    rw [g.comm_B, hB h ho hi]
  · intro ℓ hℓ w
    change (ψ ℓ hℓ).toFun ((g.φ ℓ).toFun ((rep₁.i ℓ).toFun w)) = (rep'.i ℓ).toFun w
    rw [g.comm_i, hi ℓ hℓ]
  · intro ℓ hℓ v
    change (rep₁.j ℓ).toFun v = (rep'.j ℓ).toFun ((ψ ℓ hℓ).toFun ((g.φ ℓ).toFun v))
    rw [g.comm_j, hj' ℓ hℓ]

private theorem reflectedByWord_comp_left {Q : Quiver} {W : Fin Q.numVerts → QSpace}
    {σ : List (Fin Q.numVerts)} {zeta : Fin Q.numVerts → ℚ}
    {x₁ x₂ z : Σ V, FramedRep Q V W}
    (g : GaugeIso x₁.2 x₂.2) (href : ReflectedByWord Q W σ zeta x₂ z) :
    ReflectedByWord Q W σ zeta x₁ z := by
  cases href with
  | nil _ _ _ hg =>
    rcases hg with ⟨g₂⟩
    exact ReflectedByWord.nil zeta x₁ z ⟨gaugeIso_trans g g₂⟩
  | cons k rest _ _ y _ hstep hrest =>
    exact ReflectedByWord.cons k rest zeta x₁ y z (isReflectionStep_comp_left g hstep) hrest

private theorem reflectedByWord_append {Q : Quiver} {W : Fin Q.numVerts → QSpace}
    {σ₁ σ₂ : List (Fin Q.numVerts)} {zeta : Fin Q.numVerts → ℚ}
    {x y z : Σ V, FramedRep Q V W}
    (h1 : ReflectedByWord Q W σ₁ zeta x y)
    (h2 : ReflectedByWord Q W σ₂ (weylWordAct Q σ₁ zeta) y z) :
    ReflectedByWord Q W (σ₁ ++ σ₂) zeta x z := by
  induction h1 with
  | nil zeta x y hg =>
    rcases hg with ⟨g⟩
    exact reflectedByWord_comp_left g h2
  | cons k rest zeta x y₁ y₂ hstep _ ih =>
    exact ReflectedByWord.cons k (rest ++ σ₂) zeta x y₁ z hstep (ih h2)

/-! ## Section 4: Core single-step Nakajima–Maffei reflection theorems -/

/-- Kernel space `ker(a_k) ⊆ U_k` as a concrete `QSpace`. -/
private def kerSpace (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) : QSpace where
  Carrier := { u : (USpace Q V W k).Carrier // aMap Q rep k u = (V k).zero }
  zero := ⟨(USpace Q V W k).zero, aMap_zero Q rep k⟩
  add x y := ⟨(USpace Q V W k).add x.1 y.1, by rw [aMap_add, x.2, y.2, (V k).add_zero]⟩
  neg x := ⟨(USpace Q V W k).neg x.1, by
    rw [qs_neg_eq_neg_one_smul (USpace Q V W k), aMap_smul, x.2, qs_smul_zero (V k)]⟩
  smul c x := ⟨(USpace Q V W k).smul c x.1, by rw [aMap_smul, x.2, qs_smul_zero (V k)]⟩
  add_assoc _ _ _ := Subtype.ext ((USpace Q V W k).add_assoc _ _ _)
  zero_add _ := Subtype.ext ((USpace Q V W k).zero_add _)
  add_zero _ := Subtype.ext ((USpace Q V W k).add_zero _)
  add_comm _ _ := Subtype.ext ((USpace Q V W k).add_comm _ _)
  add_neg _ := Subtype.ext ((USpace Q V W k).add_neg _)
  smul_add _ _ _ := Subtype.ext ((USpace Q V W k).smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext ((USpace Q V W k).add_smul _ _ _)
  mul_smul _ _ _ := Subtype.ext ((USpace Q V W k).mul_smul _ _ _)
  one_smul _ := Subtype.ext ((USpace Q V W k).one_smul _)

private theorem aMap_reflectProj_eq_zero (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (zeta : Fin Q.numVerts → ℚ)
    (hμ : SatisfiesMomentMap Q rep zeta) (u : (USpace Q V W k).Carrier) :
    aMap Q rep k ((USpace Q V W k).add
      ((USpace Q V W k).smul (-zeta k) u)
      (bMap Q rep k (aMap Q rep k u))) = (V k).zero := by
  rw [aMap_add, aMap_smul]
  have hm : aMap Q rep k (bMap Q rep k (aMap Q rep k u)) = (V k).smul (zeta k) (aMap Q rep k u) :=
    hμ k (aMap Q rep k u)
  rw [hm, ← (V k).add_smul, Rat.neg_add_cancel, qs_zero_smul (V k)]

/-- Concrete reflected spaces `V'_k = ker(a_k)`, `V'_ℓ = V_ℓ` for `ℓ ≠ k`. -/
private def reflectSpace (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (ℓ : Fin Q.numVerts) : QSpace :=
  if ℓ = k then kerSpace Q rep k else V ℓ

private def reflectSpaceIsoNe (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k ℓ : Fin Q.numVerts) (hne : ℓ ≠ k) :
    QIso (V ℓ) (reflectSpace Q rep k ℓ) := by
  unfold reflectSpace
  rw [if_neg hne]
  exact qiso_refl (V ℓ)

private def reflectSpaceIsoEq (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) :
    QIso (reflectSpace Q rep k k) (kerSpace Q rep k) := by
  unfold reflectSpace
  rw [if_pos rfl]
  exact qiso_refl (kerSpace Q rep k)

private theorem injEdge_add (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts)
    (h : IncEdge Q k) (a b : (V (Q.out h.1)).Carrier) :
    injEdge Q V W k h ((V (Q.out h.1)).add a b) =
    (USpace Q V W k).add (injEdge Q V W k h a) (injEdge Q V W k h b) := by
  apply Prod.ext
  · funext h'
    change (if heq : h' = h then qTransport V _ ((V (Q.out h.1)).add a b) else (V (Q.out h'.1)).zero) =
      (V (Q.out h'.1)).add
        (if heq : h' = h then qTransport V _ a else (V (Q.out h'.1)).zero)
        (if heq : h' = h then qTransport V _ b else (V (Q.out h'.1)).zero)
    by_cases heq : h' = h
    · subst heq; simp [qTransport_rfl]
    · simp [heq, (V _).add_zero]
  · exact ((W k).add_zero (W k).zero).symm

private theorem injEdge_smul (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts)
    (h : IncEdge Q k) (c : ℚ) (a : (V (Q.out h.1)).Carrier) :
    injEdge Q V W k h ((V (Q.out h.1)).smul c a) =
    (USpace Q V W k).smul c (injEdge Q V W k h a) := by
  apply Prod.ext
  · funext h'
    change (if heq : h' = h then qTransport V _ ((V (Q.out h.1)).smul c a) else (V (Q.out h'.1)).zero) =
      (V (Q.out h'.1)).smul c (if heq : h' = h then qTransport V _ a else (V (Q.out h'.1)).zero)
    by_cases heq : h' = h
    · subst heq; simp [qTransport_rfl]
    · simp only [heq, ↓reduceDIte]
      exact (qs_smul_zero (V (Q.out h'.1)) c).symm
  · exact (qs_smul_zero (W k) c).symm

private theorem injFraming_add (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts)
    (x y : (W k).Carrier) :
    injFraming Q V W k ((W k).add x y) =
    (USpace Q V W k).add (injFraming Q V W k x) (injFraming Q V W k y) := by
  apply Prod.ext
  · funext h'; exact ((V (Q.out h'.1)).add_zero _).symm
  · rfl

private theorem injFraming_smul (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (k : Fin Q.numVerts)
    (c : ℚ) (x : (W k).Carrier) :
    injFraming Q V W k ((W k).smul c x) =
    (USpace Q V W k).smul c (injFraming Q V W k x) := by
  apply Prod.ext
  · funext h'; exact (qs_smul_zero (V (Q.out h'.1)) c).symm
  · rfl

/-- Explicit Nakajima–Maffei reflected representation on `reflectSpace Q rep k`. -/
private def reflectRep (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (zeta : Fin Q.numVerts → ℚ)
    (hμ : SatisfiesMomentMap Q rep zeta) :
    FramedRep Q (reflectSpace Q rep k) W where
  B h :=
    if hi : Q.inV h = k then
      have ho : Q.out h ≠ k := quiver_out_ne_of_inV_eq hi
      let f_in := reflectSpaceIsoNe Q rep k (Q.out h) ho
      let f_out := reflectSpaceIsoEq Q rep k
      { toFun := fun v' =>
          let v := f_in.invFun v'
          let u := injEdge Q V W k ⟨h, hi⟩ v
          let val : (kerSpace Q rep k).Carrier :=
            ⟨(USpace Q V W k).smul (DirEdge.eps h)
              ((USpace Q V W k).add ((USpace Q V W k).smul (-zeta k) u)
                (bMap Q rep k (aMap Q rep k u))),
             by rw [aMap_smul, aMap_reflectProj_eq_zero Q rep k zeta hμ u, qs_smul_zero (V k)]⟩
          qTransport (reflectSpace Q rep k) hi.symm (f_out.invFun val)
        map_add := fun x y => by
          refine Eq.trans ?_ (qTransport_add (reflectSpace Q rep k) hi.symm _ _)
          apply congrArg (qTransport (reflectSpace Q rep k) hi.symm)
          refine Eq.trans ?_ (qiso_inv_map_add f_out _ _)
          apply congrArg f_out.invFun
          apply Subtype.ext
          change (USpace Q V W k).smul (DirEdge.eps h) _ = (USpace Q V W k).add _ _
          dsimp only
          rw [qiso_inv_map_add f_in, injEdge_add, aMap_add, bMap_add,
              (USpace Q V W k).smul_add (-zeta k), ← (USpace Q V W k).smul_add (DirEdge.eps h)]
          congr 1
          rw [(USpace Q V W k).add_assoc,
              ← (USpace Q V W k).add_assoc ((USpace Q V W k).smul (-zeta k) (injEdge Q V W k ⟨h, hi⟩ (f_in.invFun y))),
              (USpace Q V W k).add_comm ((USpace Q V W k).smul (-zeta k) (injEdge Q V W k ⟨h, hi⟩ (f_in.invFun y))),
              (USpace Q V W k).add_assoc (bMap Q rep k _),
              ← (USpace Q V W k).add_assoc]
        map_smul := fun c x => by
          refine Eq.trans ?_ (qTransport_smul (reflectSpace Q rep k) hi.symm _ _)
          apply congrArg (qTransport (reflectSpace Q rep k) hi.symm)
          refine Eq.trans ?_ (qiso_inv_map_smul f_out _ _)
          apply congrArg f_out.invFun
          apply Subtype.ext
          change (USpace Q V W k).smul (DirEdge.eps h) _ = (USpace Q V W k).smul c _
          rw [qiso_inv_map_smul f_in, injEdge_smul, aMap_smul, bMap_smul,
              ← (USpace Q V W k).mul_smul, Rat.mul_comm (-zeta k) c, (USpace Q V W k).mul_smul,
              ← (USpace Q V W k).smul_add,
              ← (USpace Q V W k).mul_smul, Rat.mul_comm (DirEdge.eps h) c, (USpace Q V W k).mul_smul] }
    else if ho : Q.out h = k then
      have hi' : Q.inV h ≠ k := hi
      have hopp_in : Q.inV (DirEdge.opp h) = k := by rw [quiver_inV_opp Q]; exact ho
      have hopp_out : Q.out (DirEdge.opp h) = Q.inV h := quiver_out_opp Q h
      let f_in := reflectSpaceIsoEq Q rep k
      let f_out := reflectSpaceIsoNe Q rep k (Q.inV h) hi'
      { toFun := fun v' =>
          let u := (f_in.toFun (qTransport (reflectSpace Q rep k) ho v')).1
          f_out.toFun (qTransport V hopp_out (u.1 ⟨DirEdge.opp h, hopp_in⟩))
        map_add := fun x y => by
          dsimp only
          rw [qTransport_add, f_in.map_add, ← f_out.map_add, ← qTransport_add]
          rfl
        map_smul := fun c x => by
          dsimp only
          rw [qTransport_smul, f_in.map_smul, ← f_out.map_smul, ← qTransport_smul]
          rfl }
    else
      let f_in := reflectSpaceIsoNe Q rep k (Q.out h) ho
      let f_out := reflectSpaceIsoNe Q rep k (Q.inV h) hi
      { toFun := fun v' => f_out.toFun ((rep.B h).toFun (f_in.invFun v'))
        map_add := fun x y => by rw [qiso_inv_map_add f_in, (rep.B h).map_add, f_out.map_add]
        map_smul := fun c x => by rw [qiso_inv_map_smul f_in, (rep.B h).map_smul, f_out.map_smul] }
  i ℓ :=
    if hℓ : ℓ = k then
      let f_out := reflectSpaceIsoEq Q rep k
      { toFun := fun w =>
          let u := injFraming Q V W k (qTransport W hℓ w)
          let val : (kerSpace Q rep k).Carrier :=
            ⟨(USpace Q V W k).add ((USpace Q V W k).smul (-zeta k) u)
              (bMap Q rep k (aMap Q rep k u)),
             aMap_reflectProj_eq_zero Q rep k zeta hμ u⟩
          qTransport (reflectSpace Q rep k) hℓ.symm (f_out.invFun val)
        map_add := fun x y => by
          refine Eq.trans ?_ (qTransport_add (reflectSpace Q rep k) hℓ.symm _ _)
          apply congrArg (qTransport (reflectSpace Q rep k) hℓ.symm)
          refine Eq.trans ?_ (qiso_inv_map_add f_out _ _)
          apply congrArg f_out.invFun
          apply Subtype.ext
          change (USpace Q V W k).add _ _ = (USpace Q V W k).add _ _
          rw [qTransport_add, injFraming_add, aMap_add, bMap_add, (USpace Q V W k).smul_add]
          rw [(USpace Q V W k).add_assoc,
              ← (USpace Q V W k).add_assoc ((USpace Q V W k).smul (-zeta k) (injFraming Q V W k (qTransport W hℓ y))),
              (USpace Q V W k).add_comm ((USpace Q V W k).smul (-zeta k) (injFraming Q V W k (qTransport W hℓ y))),
              (USpace Q V W k).add_assoc (bMap Q rep k _),
              ← (USpace Q V W k).add_assoc]
        map_smul := fun c x => by
          refine Eq.trans ?_ (qTransport_smul (reflectSpace Q rep k) hℓ.symm _ _)
          apply congrArg (qTransport (reflectSpace Q rep k) hℓ.symm)
          refine Eq.trans ?_ (qiso_inv_map_smul f_out _ _)
          apply congrArg f_out.invFun
          apply Subtype.ext
          change (USpace Q V W k).add _ _ = (USpace Q V W k).smul c _
          rw [qTransport_smul, injFraming_smul, aMap_smul, bMap_smul,
              ← (USpace Q V W k).mul_smul, Rat.mul_comm (-zeta k) c, (USpace Q V W k).mul_smul,
              ← (USpace Q V W k).smul_add] }
    else
      let f_out := reflectSpaceIsoNe Q rep k ℓ hℓ
      { toFun := fun w => f_out.toFun ((rep.i ℓ).toFun w)
        map_add := fun x y => by rw [(rep.i ℓ).map_add, f_out.map_add]
        map_smul := fun c x => by rw [(rep.i ℓ).map_smul, f_out.map_smul] }
  j ℓ :=
    if hℓ : ℓ = k then
      let f_in := reflectSpaceIsoEq Q rep k
      { toFun := fun v' => qTransport W hℓ.symm ((f_in.toFun (qTransport (reflectSpace Q rep k) hℓ v')).1.2)
        map_add := fun x y => by
          rw [qTransport_add, f_in.map_add, ← qTransport_add]; rfl
        map_smul := fun c x => by
          rw [qTransport_smul, f_in.map_smul, ← qTransport_smul]; rfl }
    else
      let f_in := reflectSpaceIsoNe Q rep k ℓ hℓ
      { toFun := fun v' => (rep.j ℓ).toFun (f_in.invFun v')
        map_add := fun x y => by rw [qiso_inv_map_add f_in, (rep.j ℓ).map_add]
        map_smul := fun c x => by rw [qiso_inv_map_smul f_in, (rep.j ℓ).map_smul] }

/-- Proof that `reflectRep` satisfies `IsReflectionStep`. -/
private theorem reflectRep_isReflectionStep (Q : Quiver) {V W : Fin Q.numVerts → QSpace}
    (rep : FramedRep Q V W) (k : Fin Q.numVerts) (zeta : Fin Q.numVerts → ℚ)
    (hμ : SatisfiesMomentMap Q rep zeta) :
    IsReflectionStep Q k zeta rep (reflectRep Q rep k zeta hμ) := by
  let f_eq := reflectSpaceIsoEq Q rep k
  refine ⟨fun ℓ hℓ => reflectSpaceIsoNe Q rep k ℓ hℓ,
    { toFun := fun v' => (f_eq.toFun v').1
      map_add := fun x y => by rw [f_eq.map_add]; rfl
      map_smul := fun c x => by rw [f_eq.map_smul]; rfl },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ heq
    have h1 : f_eq.toFun v₁ = f_eq.toFun v₂ := Subtype.ext heq
    have h2 := congrArg f_eq.invFun h1
    rw [f_eq.left_inv, f_eq.left_inv] at h2
    exact h2
  · intro u
    constructor
    · intro hu
      exact ⟨f_eq.invFun ⟨u, hu⟩, congrArg Subtype.val (f_eq.right_inv (⟨u, hu⟩ : (kerSpace Q rep k).Carrier))⟩
    · rintro ⟨v', rfl⟩
      exact (f_eq.toFun v').2
  · intro h hne v'
    unfold bMapCoord reflectRep
    dsimp only
    have hi_opp : ¬ Q.inV (DirEdge.opp h.1) = k := by
      rw [quiver_inV_opp Q]; exact hne
    have ho_opp : Q.out (DirEdge.opp h.1) = k := by
      rw [quiver_out_opp Q]; exact h.2
    simp only [hi_opp, ↓reduceDIte, ho_opp]
    rw [qTransport_trans, qTransport_rfl]
    have hsub : (⟨DirEdge.opp (DirEdge.opp h.1),
        by rw [quiver_inV_opp Q]; exact ho_opp⟩ : IncEdge Q k) = h :=
      Subtype.ext (dirEdge_opp_opp h.1)
    have hfin_aux : ∀ (h₁ h₂ : IncEdge Q k) (heq : h₁ = h₂),
        (f_eq.toFun v').1.1 h₁ =
        qTransport V (congrArg (fun x => Q.out x.1) heq.symm) ((f_eq.toFun v').1.1 h₂) := by
      intro h₁ h₂ heq; subst heq; rfl
    have hfin := hfin_aux ⟨DirEdge.opp (DirEdge.opp h.1), by rw [quiver_inV_opp Q]; exact ho_opp⟩ h hsub
    rw [hfin, qTransport_trans]
    have htr : ∀ (a b : Fin Q.numVerts) (hab : a = b) (ha : a ≠ k) (hb : b ≠ k)
        (x : (V a).Carrier),
        qTransport (reflectSpace Q rep k) hab ((reflectSpaceIsoNe Q rep k a ha).toFun x) =
        (reflectSpaceIsoNe Q rep k b hb).toFun (qTransport V hab x) := by
      intro a b hab ha hb x
      cases hab; rfl
    rw [htr _ _ (quiver_inV_opp Q h.1) hi_opp hne, qTransport_trans, qTransport_rfl]
  · intro v'
    unfold reflectRep
    simp only [↓reduceDIte, qTransport_rfl]
    rfl
  · intro h hne v
    unfold reflectRep
    simp only [h.2, ↓reduceDIte]
    rw [qTransport_symm_right]
    refine (congrArg Subtype.val (f_eq.right_inv _)).trans ?_
    dsimp only
    rw [(reflectSpaceIsoNe Q rep k (Q.out h.1) hne).left_inv]
  · intro w
    unfold reflectRep
    simp only [↓reduceDIte, qTransport_rfl]
    exact congrArg Subtype.val (f_eq.right_inv _)
  · intro h ho hi v
    unfold reflectRep
    simp only [hi, ho, ↓reduceDIte]
    rw [(reflectSpaceIsoNe Q rep k (Q.out h) ho).left_inv]
  · intro ℓ hℓ w
    unfold reflectRep
    simp only [hℓ, ↓reduceDIte]
  · intro ℓ hℓ v
    unfold reflectRep
    simp only [hℓ, ↓reduceDIte]
    rw [(reflectSpaceIsoNe Q rep k ℓ hℓ).left_inv]

/-- Key identity: for any `IsReflectionStep`, `ι(a'_k(ψ_U u)) = (-ζ_k) • u + b_k(a_k(u))`. -/
private theorem isReflectionStep_iota_aMap {Q : Quiver} {V V' W : Fin Q.numVerts → QSpace}
    {k : Fin Q.numVerts} {zeta : Fin Q.numVerts → ℚ}
    {rep : FramedRep Q V W} {rep' : FramedRep Q V' W}
    (ψ : (ℓ : Fin Q.numVerts) → ℓ ≠ k → QIso (V ℓ) (V' ℓ))
    (ι : QLin (V' k) (USpace Q V W k))
    (haB : ∀ (h : IncEdge Q k) (hne : Q.out h.1 ≠ k) (v : (V (Q.out h.1)).Carrier),
      ι.toFun (qTransport V' h.2 ((rep'.B h.1).toFun ((ψ (Q.out h.1) hne).toFun v))) =
      (USpace Q V W k).smul (DirEdge.eps h.1)
        ((USpace Q V W k).add
          ((USpace Q V W k).smul (-zeta k) (injEdge Q V W k h v))
          (bMap Q rep k (aMap Q rep k (injEdge Q V W k h v)))))
    (hai : ∀ w : (W k).Carrier,
      ι.toFun ((rep'.i k).toFun w) =
      (USpace Q V W k).add
        ((USpace Q V W k).smul (-zeta k) (injFraming Q V W k w))
        (bMap Q rep k (aMap Q rep k (injFraming Q V W k w))))
    (u : (USpace Q V W k).Carrier) :
    ι.toFun (aMap Q rep' k
      (fun h => (ψ (Q.out h.1) (quiver_out_ne_of_inV_eq h.2)).toFun (u.1 h), u.2)) =
    (USpace Q V W k).add
      ((USpace Q V W k).smul (-zeta k) u)
      (bMap Q rep k (aMap Q rep k u)) := by
  unfold aMap
  rw [ι.map_add, hai u.2, foldr_map_lin ι]
  have hterm : ∀ h ∈ incEdges Q k,
      ι.toFun (aMapTerm Q rep' k h ((ψ (Q.out h.1) (quiver_out_ne_of_inV_eq h.2)).toFun (u.1 h))) =
      (USpace Q V W k).add
        ((USpace Q V W k).smul (-zeta k) (injEdge Q V W k h (u.1 h)))
        (bMap Q rep k (aMap Q rep k (injEdge Q V W k h (u.1 h)))) := by
    intro h _
    unfold aMapTerm
    rw [ι.map_smul, haB h (quiver_out_ne_of_inV_eq h.2) (u.1 h),
        ← (USpace Q V W k).mul_smul, dirEdge_eps_sq, (USpace Q V W k).one_smul]
  rw [foldr_congr (USpace Q V W k) (incEdges Q k) _ _ hterm]
  rw [foldr_add_dist (USpace Q V W k) (incEdges Q k)]
  rw [foldr_smul_dist (USpace Q V W k) (incEdges Q k)]
  let baLin : QLin (USpace Q V W k) (USpace Q V W k) :=
    { toFun := fun x => bMap Q rep k (aMap Q rep k x)
      map_add := fun x y => by rw [aMap_add, bMap_add]
      map_smul := fun c x => by rw [aMap_smul, bMap_smul] }
  rw [← foldr_map_lin baLin (incEdges Q k) (fun h => injEdge Q V W k h (u.1 h))]
  have hU := uSpace_decomp Q V W k u
  set S := (incEdges Q k).foldr
    (fun h acc => (USpace Q V W k).add (injEdge Q V W k h (u.1 h)) acc)
    (USpace Q V W k).zero
  change (USpace Q V W k).add
    ((USpace Q V W k).add ((USpace Q V W k).smul (-zeta k) S) (baLin.toFun S))
    ((USpace Q V W k).add ((USpace Q V W k).smul (-zeta k) (injFraming Q V W k u.2))
      (baLin.toFun (injFraming Q V W k u.2))) = _
  rw [(USpace Q V W k).add_assoc ((USpace Q V W k).smul (-zeta k) S),
      ← (USpace Q V W k).add_assoc (baLin.toFun S),
      (USpace Q V W k).add_comm (baLin.toFun S) ((USpace Q V W k).smul (-zeta k) (injFraming Q V W k u.2)),
      (USpace Q V W k).add_assoc ((USpace Q V W k).smul (-zeta k) (injFraming Q V W k u.2)),
      ← (USpace Q V W k).add_assoc ((USpace Q V W k).smul (-zeta k) S),
      ← (USpace Q V W k).smul_add, ← baLin.map_add, ← hU]
  rfl

/-- Single-step moment map preservation: `μ(rep') = (s_k · ζ) · id`. -/
private theorem isReflectionStep_momentMap {Q : Quiver} {V V' W : Fin Q.numVerts → QSpace}
    {k : Fin Q.numVerts} {zeta : Fin Q.numVerts → ℚ}
    {rep : FramedRep Q V W} {rep' : FramedRep Q V' W}
    (hstep : IsReflectionStep Q k zeta rep rep')
    (hμ : SatisfiesMomentMap Q rep zeta) :
    SatisfiesMomentMap Q rep' (weylReflectParam Q k zeta) := by
  rcases hstep with ⟨ψ, ι, hinj, hker, hb, hj, haB, hai, hB, hi, hj'⟩
  intro ℓ v'
  unfold weylReflectParam
  by_cases hℓ : ℓ = k
  · subst hℓ
    simp only [↓reduceIte]
    apply hinj
    rw [ι.map_smul]
    have hb_eq : bMap Q rep' ℓ v' =
        (fun h => (ψ (Q.out h.1) (quiver_out_ne_of_inV_eq h.2)).toFun ((ι.toFun v').1 h),
         (ι.toFun v').2) := by
      apply Prod.ext
      · funext h; exact hb h (quiver_out_ne_of_inV_eq h.2) v'
      · exact hj v'
    unfold momentMap
    rw [hb_eq, isReflectionStep_iota_aMap ψ ι haB hai (ι.toFun v')]
    have ha0 : aMap Q rep ℓ (ι.toFun v') = (V ℓ).zero := (hker (ι.toFun v')).mpr ⟨v', rfl⟩
    rw [ha0, bMap_zero, (USpace Q V W ℓ).add_zero]
  · simp only [hℓ, ↓reduceIte]
    let v := (ψ ℓ hℓ).invFun v'
    have hv' : (ψ ℓ hℓ).toFun v = v' := (ψ ℓ hℓ).right_inv v'
    rw [← hv']
    unfold momentMap aMap bMap
    rw [← hj' ℓ hℓ v, ← hi ℓ hℓ]
    have hfold_eq :
        (incEdges Q ℓ).foldr
          (fun h acc => (V' ℓ).add (aMapTerm Q rep' ℓ h (bMapCoord Q rep' ℓ h ((ψ ℓ hℓ).toFun v))) acc)
          (V' ℓ).zero =
        (V' ℓ).add
          ((V' ℓ).smul ((adjCount Q ℓ k : ℚ) * zeta k) ((ψ ℓ hℓ).toFun v))
          ((ψ ℓ hℓ).toFun
            ((incEdges Q ℓ).foldr
              (fun h acc => (V ℓ).add (aMapTerm Q rep ℓ h (bMapCoord Q rep ℓ h v)) acc)
              (V ℓ).zero)) := by
      have hterm : ∀ h ∈ incEdges Q ℓ,
          aMapTerm Q rep' ℓ h (bMapCoord Q rep' ℓ h ((ψ ℓ hℓ).toFun v)) =
          (V' ℓ).add
            (if Q.out h.1 = k then (V' ℓ).smul (zeta k) ((ψ ℓ hℓ).toFun v) else (V' ℓ).zero)
            ((ψ ℓ hℓ).toFun (aMapTerm Q rep ℓ h (bMapCoord Q rep ℓ h v))) := by
        intro h _
        by_cases ho : Q.out h.1 = k
        · rw [if_pos ho]
          have hopp_in : Q.inV (DirEdge.opp h.1) = k := by rw [quiver_inV_opp Q]; exact ho
          have hopp_out : Q.out (DirEdge.opp h.1) = ℓ := by rw [quiver_out_opp Q]; exact h.2
          let hbar : IncEdge Q k := ⟨DirEdge.opp h.1, hopp_in⟩
          have hbar_out : Q.out hbar.1 ≠ k := by rw [hopp_out]; exact hℓ
          have hb_step : bMapCoord Q rep' ℓ h ((ψ ℓ hℓ).toFun v) =
              qTransport V' ho.symm
                (qTransport V' hbar.2
                  ((rep'.B hbar.1).toFun ((ψ (Q.out hbar.1) hbar_out).toFun (qTransport V hopp_out.symm v)))) := by
            unfold bMapCoord
            dsimp only
            have htr : ∀ (a b : Fin Q.numVerts) (hab : a = b) (ha : a ≠ k) (hb : b ≠ k)
                (x : (V a).Carrier),
                qTransport V' hab ((ψ a ha).toFun x) = (ψ b hb).toFun (qTransport V hab x) := by
              intro a b hab ha hb x; cases hab; rfl
            rw [htr ℓ (Q.out hbar.1) hopp_out.symm hℓ hbar_out v]
            rw [qTransport_trans]
          have ha_step : ∀ (z : (V' k).Carrier),
              aMapTerm Q rep' ℓ h (qTransport V' ho.symm z) =
              (V' ℓ).smul (DirEdge.eps h.1)
                (qTransport V' hopp_out (bMapCoord Q rep' k hbar z)) := by
            intro z
            unfold aMapTerm bMapCoord
            dsimp only
            have hopp2 : DirEdge.opp hbar.1 = h.1 := dirEdge_opp_opp h.1
            have htrB : ∀ (e₁ e₂ : DirEdge Q.numEdges) (he : e₁ = e₂)
                (h1 : k = Q.out e₁) (h2 : Q.inV e₁ = ℓ)
                (h3 : k = Q.out e₂) (h4 : Q.inV e₂ = ℓ),
                qTransport V' h2 ((rep'.B e₁).toFun (qTransport V' h1 z)) =
                qTransport V' h4 ((rep'.B e₂).toFun (qTransport V' h3 z)) := by
              intro e₁ e₂ he; subst he; intro _ _ _ _; rfl
            rw [qTransport_trans]
            congr 1
            exact (htrB (DirEdge.opp hbar.1) h.1 hopp2 _ _ ho.symm h.2).symm
          rw [hb_step, ha_step]
          rw [hb hbar hbar_out]
          rw [haB hbar hbar_out (qTransport V hopp_out.symm v)]
          have hcoord :
              (((USpace Q V W k).smul (DirEdge.eps hbar.1)
                ((USpace Q V W k).add
                  ((USpace Q V W k).smul (-zeta k) (injEdge Q V W k hbar (qTransport V hopp_out.symm v)))
                  (bMap Q rep k (aMap Q rep k (injEdge Q V W k hbar (qTransport V hopp_out.symm v)))))).1 hbar) =
              (V (Q.out hbar.1)).smul (DirEdge.eps hbar.1)
                ((V (Q.out hbar.1)).add
                  ((V (Q.out hbar.1)).smul (-zeta k) (qTransport V hopp_out.symm v))
                  (bMapCoord Q rep k hbar (aMapTerm Q rep k hbar (qTransport V hopp_out.symm v)))) := by
            rw [aMap_injEdge]
            change (V (Q.out hbar.1)).smul (DirEdge.eps hbar.1)
              ((V (Q.out hbar.1)).add
                ((V (Q.out hbar.1)).smul (-zeta k) ((injEdge Q V W k hbar (qTransport V hopp_out.symm v)).1 hbar))
                (bMapCoord Q rep k hbar (aMapTerm Q rep k hbar (qTransport V hopp_out.symm v)))) = _
            unfold injEdge
            simp [qTransport_rfl]
          rw [hcoord]
          have htrψ : ∀ (a b : Fin Q.numVerts) (hab : a = b) (ha : a ≠ k) (hb : b ≠ k)
              (x : (V a).Carrier),
              qTransport V' hab ((ψ a ha).toFun x) = (ψ b hb).toFun (qTransport V hab x) := by
            intro a b hab ha hb x; cases hab; rfl
          rw [htrψ _ ℓ hopp_out hbar_out hℓ,
              qTransport_smul, qTransport_add, qTransport_smul, qTransport_symm_right,
              (ψ ℓ hℓ).map_smul, (ψ ℓ hℓ).map_add, (ψ ℓ hℓ).map_smul,
              ← (V' ℓ).mul_smul, (V' ℓ).smul_add, ← (V' ℓ).mul_smul]
          have heps_prod : DirEdge.eps h.1 * DirEdge.eps hbar.1 = -1 := by
            change DirEdge.eps h.1 * DirEdge.eps (DirEdge.opp h.1) = -1
            rw [dirEdge_eps_opp, Rat.mul_neg, dirEdge_eps_sq]
          rw [heps_prod]
          have hneg1 : (-1 : ℚ) * -zeta k = zeta k := by
            rw [Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
          rw [hneg1]
          congr 1
          rw [← (ψ ℓ hℓ).map_smul]
          congr 1
          unfold aMapTerm bMapCoord
          dsimp only
          have hpull : ∀ (c : ℚ) (x : (V (Q.out (DirEdge.opp hbar.1))).Carrier),
              (rep.B (DirEdge.opp hbar.1)).toFun ((V _).smul c x) =
              (V _).smul c ((rep.B (DirEdge.opp hbar.1)).toFun x) :=
            fun c x => (rep.B _).map_smul c x
          rw [qTransport_smul, hpull, qTransport_smul, qTransport_smul, ← (V ℓ).mul_smul]
          have heps2 : (-1 : ℚ) * DirEdge.eps hbar.1 = DirEdge.eps h.1 := by
            change (-1 : ℚ) * DirEdge.eps (DirEdge.opp h.1) = DirEdge.eps h.1
            rw [dirEdge_eps_opp, Rat.neg_mul, Rat.one_mul, Rat.neg_neg]
          rw [heps2]
          congr 1
          have hopp2 : DirEdge.opp hbar.1 = h.1 := dirEdge_opp_opp h.1
          have htrB : ∀ (e₁ e₂ : DirEdge Q.numEdges) (he : e₁ = e₂)
              (h1 : Q.inV hbar.1 = Q.out e₁) (h2 : Q.inV e₁ = ℓ)
              (h3 : Q.inV hbar.1 = Q.out e₂) (h4 : Q.inV e₂ = ℓ)
              (y : (V (Q.inV hbar.1)).Carrier),
              qTransport V h2 ((rep.B e₁).toFun (qTransport V h1 y)) =
              qTransport V h4 ((rep.B e₂).toFun (qTransport V h3 y)) := by
            intro e₁ e₂ he; subst he; intro _ _ _ _ _; rfl
          rw [qTransport_trans, qTransport_trans]
          exact htrB (DirEdge.opp hbar.1) h.1 hopp2 _ _ _ h.2 _
        · rw [if_neg ho, (V' ℓ).zero_add]
          unfold aMapTerm bMapCoord
          dsimp only
          have hi' : Q.inV h.1 ≠ k := by rw [h.2]; exact hℓ
          have hopp_in : Q.inV (DirEdge.opp h.1) ≠ k := by rw [quiver_inV_opp Q]; exact ho
          have hopp_out : Q.out (DirEdge.opp h.1) ≠ k := by rw [quiver_out_opp Q]; exact hi'
          have htrψ : ∀ (a b : Fin Q.numVerts) (hab : a = b) (ha : a ≠ k) (hb : b ≠ k)
              (x : (V a).Carrier),
              qTransport V' hab ((ψ a ha).toFun x) = (ψ b hb).toFun (qTransport V hab x) := by
            intro a b hab ha hb x; cases hab; rfl
          rw [(ψ ℓ hℓ).map_smul]
          congr 1
          rw [← htrψ (Q.inV h.1) ℓ h.2 hi' hℓ, hB h.1 ho hi']
          congr 2
          rw [← htrψ (Q.inV (DirEdge.opp h.1)) (Q.out h.1) (quiver_inV_opp Q h.1) hopp_in ho,
              hB (DirEdge.opp h.1) hopp_out hopp_in,
              htrψ ℓ (Q.out (DirEdge.opp h.1)) _ hℓ hopp_out]
      rw [foldr_congr (V' ℓ) (incEdges Q ℓ) _ _ hterm]
      rw [foldr_add_dist (V' ℓ) (incEdges Q ℓ)]
      have hfl := foldr_map_lin (qiso_toQLin (ψ ℓ hℓ)) (incEdges Q ℓ) (fun h => aMapTerm Q rep ℓ h (bMapCoord Q rep ℓ h v))
      dsimp only [qiso_toQLin] at hfl
      rw [← hfl]
      congr 1
      have hfilt := foldr_const_filter (V' ℓ) (incEdges Q ℓ) (fun h => decide (Q.out h.1 = k))
        ((V' ℓ).smul (zeta k) ((ψ ℓ hℓ).toFun v))
      have hcongr2 :
          (incEdges Q ℓ).foldr
            (fun h acc => (V' ℓ).add (if Q.out h.1 = k then (V' ℓ).smul (zeta k) ((ψ ℓ hℓ).toFun v) else (V' ℓ).zero) acc)
            (V' ℓ).zero =
          (incEdges Q ℓ).foldr
            (fun h acc => (V' ℓ).add (if decide (Q.out h.1 = k) then (V' ℓ).smul (zeta k) ((ψ ℓ hℓ).toFun v) else (V' ℓ).zero) acc)
            (V' ℓ).zero := by
        apply foldr_congr
        intro h _; by_cases heq : Q.out h.1 = k <;> simp [heq]
      rw [hcongr2, hfilt, ← (V' ℓ).mul_smul]
      have hcnt : ((incEdges Q ℓ).filter (fun h => decide (Q.out h.1 = k))).length = adjCount Q ℓ k := by
        change adjCount Q k ℓ = adjCount Q ℓ k
        exact adjCount_comm Q k ℓ
      rw [hcnt]
    rw [hfold_eq, (V' ℓ).add_assoc, ← (ψ ℓ hℓ).map_add]
    have hμℓ : (V ℓ).add
        ((incEdges Q ℓ).foldr (fun h acc => (V ℓ).add (aMapTerm Q rep ℓ h (bMapCoord Q rep ℓ h v)) acc) (V ℓ).zero)
        ((rep.i ℓ).toFun ((rep.j ℓ).toFun v)) = (V ℓ).smul (zeta ℓ) v := hμ ℓ v
    rw [hμℓ, (ψ ℓ hℓ).map_smul, (V' ℓ).add_comm, ← (V' ℓ).add_smul]

/-- Single-step gauge uniqueness: if `rep₁ ≅ rep₂` and both reflect at `k` to `rep'₁, rep'₂`,
    then `rep'₁ ≅ rep'₂`. -/
private theorem isReflectionStep_gauge_unique {Q : Quiver}
    {V₁ V₂ V'₁ V'₂ W : Fin Q.numVerts → QSpace}
    {k : Fin Q.numVerts} {zeta : Fin Q.numVerts → ℚ}
    {rep₁ : FramedRep Q V₁ W} {rep₂ : FramedRep Q V₂ W}
    {rep'₁ : FramedRep Q V'₁ W} {rep'₂ : FramedRep Q V'₂ W}
    (g : GaugeIso rep₁ rep₂)
    (hstep₁ : IsReflectionStep Q k zeta rep₁ rep'₁)
    (hstep₂ : IsReflectionStep Q k zeta rep₂ rep'₂) :
    Nonempty (GaugeIso rep'₁ rep'₂) := by
  have hstep₂' : IsReflectionStep Q k zeta rep₁ rep'₂ := isReflectionStep_comp_left g hstep₂
  rcases hstep₁ with ⟨ψ₁, ι₁, hinj₁, hker₁, hb₁, hj₁, haB₁, hai₁, hB₁, hi₁, hj'₁⟩
  rcases hstep₂' with ⟨ψ₂, ι₂, hinj₂, hker₂, hb₂, hj₂, haB₂, hai₂, hB₂, hi₂, hj'₂⟩
  have hto_ex : ∀ v₁ : (V'₁ k).Carrier, ∃ v₂ : (V'₂ k).Carrier, ι₂.toFun v₂ = ι₁.toFun v₁ :=
    fun v₁ => (hker₂ (ι₁.toFun v₁)).mp ((hker₁ (ι₁.toFun v₁)).mpr ⟨v₁, rfl⟩)
  have hinv_ex : ∀ v₂ : (V'₂ k).Carrier, ∃ v₁ : (V'₁ k).Carrier, ι₁.toFun v₁ = ι₂.toFun v₂ :=
    fun v₂ => (hker₁ (ι₂.toFun v₂)).mp ((hker₂ (ι₂.toFun v₂)).mpr ⟨v₂, rfl⟩)
  let toK : (V'₁ k).Carrier → (V'₂ k).Carrier := fun v₁ => Classical.choose (hto_ex v₁)
  let invK : (V'₂ k).Carrier → (V'₁ k).Carrier := fun v₂ => Classical.choose (hinv_ex v₂)
  have htoK : ∀ v₁, ι₂.toFun (toK v₁) = ι₁.toFun v₁ := fun v₁ => Classical.choose_spec (hto_ex v₁)
  have hinvK : ∀ v₂, ι₁.toFun (invK v₂) = ι₂.toFun v₂ := fun v₂ => Classical.choose_spec (hinv_ex v₂)
  let isoK : QIso (V'₁ k) (V'₂ k) := {
    toFun := toK
    invFun := invK
    map_add := fun x y => hinj₂ _ _ (by rw [htoK, ι₁.map_add, ι₂.map_add, htoK, htoK])
    map_smul := fun c x => hinj₂ _ _ (by rw [htoK, ι₁.map_smul, ι₂.map_smul, htoK])
    left_inv := fun x => hinj₁ _ _ (by rw [hinvK, htoK])
    right_inv := fun y => hinj₂ _ _ (by rw [htoK, hinvK])
  }
  let φ : (ℓ : Fin Q.numVerts) → QIso (V'₁ ℓ) (V'₂ ℓ) := fun ℓ =>
    if hℓ : ℓ = k then
      { toFun := fun x => qTransport V'₂ hℓ.symm (isoK.toFun (qTransport V'₁ hℓ x))
        invFun := fun y => qTransport V'₁ hℓ.symm (isoK.invFun (qTransport V'₂ hℓ y))
        map_add := fun x y => by rw [qTransport_add, isoK.map_add, qTransport_add]
        map_smul := fun c x => by rw [qTransport_smul, isoK.map_smul, qTransport_smul]
        left_inv := fun x => by rw [qTransport_symm_right, isoK.left_inv, qTransport_symm_left]
        right_inv := fun y => by rw [qTransport_symm_right, isoK.right_inv, qTransport_symm_left] }
    else qiso_trans (qiso_symm (ψ₁ ℓ hℓ)) (ψ₂ ℓ hℓ)
  have hφ_k : ∀ x, (φ k).toFun x = isoK.toFun x := fun x => by simp [φ, qTransport_rfl]
  have hφ_ne : ∀ (ℓ : Fin Q.numVerts) (hℓ : ℓ ≠ k) (x : (V'₁ ℓ).Carrier),
      (φ ℓ).toFun x = (ψ₂ ℓ hℓ).toFun ((ψ₁ ℓ hℓ).invFun x) := fun ℓ hℓ x => by
    simp [φ, hℓ, qiso_trans, qiso_symm]
  refine ⟨{ φ := φ, comm_B := ?_, comm_i := ?_, comm_j := ?_ }⟩
  · intro h v
    by_cases hi : Q.inV h = k
    · have ho : Q.out h ≠ k := quiver_out_ne_of_inV_eq hi
      have h1 : qTransport V'₂ hi ((φ (Q.inV h)).toFun ((rep'₁.B h).toFun v)) =
          isoK.toFun (qTransport V'₁ hi ((rep'₁.B h).toFun v)) := by
        rw [← qTransport_map φ hi, hφ_k]
      have h2 : qTransport V'₂ hi ((rep'₂.B h).toFun ((φ (Q.out h)).toFun v)) =
          qTransport V'₂ hi ((rep'₂.B h).toFun ((ψ₂ (Q.out h) ho).toFun ((ψ₁ (Q.out h) ho).invFun v))) := by
        rw [hφ_ne (Q.out h) ho]
      apply (qTransport_symm_left V'₂ hi _).symm.trans
      rw [← qTransport_symm_left V'₂ hi ((rep'₂.B h).toFun _)]
      congr 1
      rw [h1, h2]
      apply hinj₂
      rw [htoK, haB₂ ⟨h, hi⟩ ho ((ψ₁ (Q.out h) ho).invFun v)]
      have hv_eq : (ψ₁ (Q.out h) ho).toFun ((ψ₁ (Q.out h) ho).invFun v) = v := (ψ₁ _ _).right_inv v
      have hha1 := haB₁ ⟨h, hi⟩ ho ((ψ₁ (Q.out h) ho).invFun v)
      rw [hv_eq] at hha1
      exact hha1
    · by_cases ho : Q.out h = k
      · have hopp_in : Q.inV (DirEdge.opp h) = k := by rw [quiver_inV_opp Q]; exact ho
        have hopp_out : Q.out (DirEdge.opp h) = Q.inV h := quiver_out_opp Q h
        let hbar : IncEdge Q k := ⟨DirEdge.opp h, hopp_in⟩
        have hbar_out : Q.out hbar.1 ≠ k := by rw [hopp_out]; exact hi
        have hrel : ∀ {V' : Fin Q.numVerts → QSpace} (r' : FramedRep Q V' W) (x : (V' (Q.out h)).Carrier),
            (r'.B h).toFun x = qTransport V' hopp_out (bMapCoord Q r' k hbar (qTransport V' ho x)) := by
          intro V' r' x
          unfold bMapCoord
          dsimp only
          have hopp2 : DirEdge.opp hbar.1 = h := dirEdge_opp_opp h
          have htrB : ∀ (e₁ e₂ : DirEdge Q.numEdges) (he : e₁ = e₂)
              (h1 : k = Q.out e₁) (h2 : Q.inV e₁ = Q.inV h)
              (h3 : k = Q.out e₂) (h4 : Q.inV e₂ = Q.inV h),
              qTransport V' h2 ((r'.B e₁).toFun (qTransport V' h1 (qTransport V' ho x))) =
              qTransport V' h4 ((r'.B e₂).toFun (qTransport V' h3 (qTransport V' ho x))) := by
            intro e₁ e₂ he; subst he; intro _ _ _ _; rfl
          rw [qTransport_trans]
          rw [htrB (DirEdge.opp hbar.1) h hopp2 _ _ ho.symm rfl]
          rw [qTransport_rfl, qTransport_symm_left]
        rw [hrel rep'₁ v, hrel rep'₂ ((φ (Q.out h)).toFun v)]
        rw [hb₁ hbar hbar_out, hb₂ hbar hbar_out]
        rw [← qTransport_map φ ho, hφ_k, htoK]
        rw [hφ_ne (Q.inV h) hi]
        have htr : ∀ (a b : Fin Q.numVerts) (hab : a = b) (ha : a ≠ k) (hb : b ≠ k)
            (u : (V₁ a).Carrier),
            (ψ₂ b hb).toFun ((ψ₁ b hb).invFun (qTransport V'₁ hab ((ψ₁ a ha).toFun u))) =
            qTransport V'₂ hab ((ψ₂ a ha).toFun u) := by
          intro a b hab ha hb u
          cases hab
          rw [qTransport_rfl, qTransport_rfl, (ψ₁ a ha).left_inv]
        exact htr (Q.out hbar.1) (Q.inV h) hopp_out hbar_out hi _
      · rw [hφ_ne (Q.inV h) hi, hφ_ne (Q.out h) ho]
        rw [← hB₂ h ho hi ((ψ₁ (Q.out h) ho).invFun v)]
        congr 1
        have h1 := hB₁ h ho hi ((ψ₁ (Q.out h) ho).invFun v)
        rw [(ψ₁ (Q.out h) ho).right_inv] at h1
        rw [← h1, (ψ₁ (Q.inV h) hi).left_inv]
  · intro ℓ w
    by_cases hℓ : ℓ = k
    · subst hℓ
      rw [hφ_k]
      apply hinj₂
      rw [htoK, hai₁ w, hai₂ w]
    · rw [hφ_ne ℓ hℓ, ← hi₁ ℓ hℓ w, (ψ₁ ℓ hℓ).left_inv, hi₂ ℓ hℓ w]
  · intro ℓ v
    by_cases hℓ : ℓ = k
    · subst hℓ
      rw [hφ_k, hj₁ v, hj₂ (isoK.toFun v), htoK]
    · rw [hφ_ne ℓ hℓ, ← hj'₂ ℓ hℓ, hj'₁ ℓ hℓ, (ψ₁ ℓ hℓ).right_inv]

/-- `GL(w)`-action preserves the moment map (same `ζ`). -/
private theorem framingAct_momentMap {Q : Quiver} {V W : Fin Q.numVerts → QSpace}
    (g : FramingAuto Q W) (rep : FramedRep Q V W) (k : Fin Q.numVerts) (v : (V k).Carrier) :
    momentMap Q (framingAct g rep) k v = momentMap Q rep k v := by
  unfold momentMap aMap bMap framingAct
  simp only [(g k).left_inv]
  rfl

/-- Single-step `GL(w)`-equivariance: `IsReflectionStep` commutes with `framingAct g`. -/
private theorem isReflectionStep_framingAct {Q : Quiver} {V V' W : Fin Q.numVerts → QSpace}
    {k : Fin Q.numVerts} {zeta : Fin Q.numVerts → ℚ}
    {rep : FramedRep Q V W} {rep' : FramedRep Q V' W}
    (g : FramingAuto Q W) (hstep : IsReflectionStep Q k zeta rep rep') :
    IsReflectionStep Q k zeta (framingAct g rep) (framingAct g rep') := by
  rcases hstep with ⟨ψ, ι, hinj, hker, hb, hj, haB, hai, hB, hi, hj'⟩
  let gU : (USpace Q V W k).Carrier → (USpace Q V W k).Carrier :=
    fun u => (u.1, (g k).toFun u.2)
  let gUinv : (USpace Q V W k).Carrier → (USpace Q V W k).Carrier :=
    fun u => (u.1, (g k).invFun u.2)
  have hgU_inv : ∀ u, gU (gUinv u) = u := fun u => Prod.ext rfl ((g k).right_inv u.2)
  have hinv_gU : ∀ u, gUinv (gU u) = u := fun u => Prod.ext rfl ((g k).left_inv u.2)
  have hgU_add : ∀ u₁ u₂, gU ((USpace Q V W k).add u₁ u₂) =
      (USpace Q V W k).add (gU u₁) (gU u₂) := fun _ _ => Prod.ext rfl ((g k).map_add _ _)
  have hgU_smul : ∀ c u, gU ((USpace Q V W k).smul c u) =
      (USpace Q V W k).smul c (gU u) := fun _ _ => Prod.ext rfl ((g k).map_smul _ _)
  have ha_g : ∀ u, aMap Q (framingAct g rep) k u = aMap Q rep k (gUinv u) := fun _ => rfl
  have hb_g : ∀ v, bMap Q (framingAct g rep) k v = gU (bMap Q rep k v) := fun _ => rfl
  have hinjEdge_g : ∀ h v, injEdge Q V W k h v = gU (injEdge Q V W k h v) := fun h v =>
    Prod.ext rfl (qiso_map_zero (g k)).symm
  have hinjFraming_g : ∀ w, injFraming Q V W k w = gU (injFraming Q V W k ((g k).invFun w)) :=
    fun w => Prod.ext rfl ((g k).right_inv w).symm
  refine ⟨ψ,
    { toFun := fun v' => gU (ι.toFun v')
      map_add := fun x y => by rw [ι.map_add, hgU_add]
      map_smul := fun c x => by rw [ι.map_smul, hgU_smul] },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ heq
    apply hinj
    have := congrArg gUinv heq
    rw [hinv_gU, hinv_gU] at this
    exact this
  · intro u
    rw [ha_g u, hker (gUinv u)]
    constructor
    · rintro ⟨v', hv'⟩
      exact ⟨v', by change gU (ι.toFun v') = u; rw [hv', hgU_inv]⟩
    · rintro ⟨v', hv'⟩
      change gU (ι.toFun v') = u at hv'
      exact ⟨v', by rw [← hv', hinv_gU]⟩
  · intro h hne v'; exact hb h hne v'
  · intro v'
    change (g k).toFun ((rep'.j k).toFun v') = (g k).toFun ((ι.toFun v').2)
    rw [hj v']
  · intro h hne v
    change gU (ι.toFun (qTransport V' h.2 ((rep'.B h.1).toFun ((ψ (Q.out h.1) hne).toFun v)))) = _
    rw [haB h hne v, hgU_smul, hgU_add, hgU_smul, ← hinjEdge_g h v, ← hb_g]
    have ha_inj : aMap Q (framingAct g rep) k (injEdge Q V W k h v) =
        aMap Q rep k (injEdge Q V W k h v) := by
      rw [ha_g]
      have h1 : gUinv (injEdge Q V W k h v) = injEdge Q V W k h v := by
        conv => lhs; rw [hinjEdge_g h v]
        exact hinv_gU _
      rw [h1]
    rw [ha_inj]
  · intro w
    change gU (ι.toFun ((rep'.i k).toFun ((g k).invFun w))) = _
    rw [hai ((g k).invFun w), hgU_add, hgU_smul, ← hinjFraming_g w, ← hb_g]
    have ha_fr : aMap Q (framingAct g rep) k (injFraming Q V W k w) =
        aMap Q rep k (injFraming Q V W k ((g k).invFun w)) := by
      rw [ha_g]
      have h1 : gUinv (injFraming Q V W k w) = injFraming Q V W k ((g k).invFun w) := by
        conv => lhs; rw [hinjFraming_g w]
        exact hinv_gU _
      rw [h1]
    rw [ha_fr]
  · intro h ho hi v; exact hB h ho hi v
  · intro ℓ hℓ w; exact hi ℓ hℓ ((g ℓ).invFun w)
  · intro ℓ hℓ v
    change (g ℓ).toFun ((rep.j ℓ).toFun v) = (g ℓ).toFun ((rep'.j ℓ).toFun ((ψ ℓ hℓ).toFun v))
    rw [hj' ℓ hℓ]

/-- Symmetric weight-1 `ℚˣ`-action scales `aMap` and `bMap` by `t`, hence `momentMap` by `t²`. -/
private theorem scaleAct_aMap {Q : Quiver} {V W : Fin Q.numVerts → QSpace}
    (t : ℚ) (rep : FramedRep Q V W) (k : Fin Q.numVerts) (u : (USpace Q V W k).Carrier) :
    aMap Q (scaleAct t rep) k u = (V k).smul t (aMap Q rep k u) := by
  unfold aMap scaleAct
  simp only
  rw [(V k).smul_add]
  congr 1
  rw [← foldr_smul_dist]
  apply foldr_congr
  intro h _
  unfold aMapTerm
  simp only
  rw [qTransport_smul, ← (V k).mul_smul, ← (V k).mul_smul, Rat.mul_comm]

private theorem scaleAct_bMap {Q : Quiver} {V W : Fin Q.numVerts → QSpace}
    (t : ℚ) (rep : FramedRep Q V W) (k : Fin Q.numVerts) (v : (V k).Carrier) :
    bMap Q (scaleAct t rep) k v = (USpace Q V W k).smul t (bMap Q rep k v) := by
  apply Prod.ext
  · funext h
    change bMapCoord Q (scaleAct t rep) k h v = (V (Q.out h.1)).smul t (bMapCoord Q rep k h v)
    unfold bMapCoord scaleAct
    dsimp only
    rw [qTransport_smul]
  · rfl

private theorem scaleAct_momentMap {Q : Quiver} {V W : Fin Q.numVerts → QSpace}
    (t : ℚ) (rep : FramedRep Q V W) (k : Fin Q.numVerts) (v : (V k).Carrier) :
    momentMap Q (scaleAct t rep) k v = (V k).smul (t * t) (momentMap Q rep k v) := by
  unfold momentMap
  rw [scaleAct_aMap, scaleAct_bMap, aMap_smul, ← (V k).mul_smul]

/-- Single-step symmetric weight-1 `ℚˣ`-equivariance via scalar gauge `t⁻¹ · id_{V'_k}`. -/
private theorem isReflectionStep_scaleAct {Q : Quiver} {V V' W : Fin Q.numVerts → QSpace}
    {k : Fin Q.numVerts} {zeta : Fin Q.numVerts → ℚ}
    {rep : FramedRep Q V W} {rep' : FramedRep Q V' W}
    (t : ℚ) (ht : t ≠ 0) (hstep : IsReflectionStep Q k zeta rep rep') :
    IsReflectionStep Q k (fun ℓ => (t * t) * zeta ℓ) (scaleAct t rep) (scaleAct t rep') := by
  rcases hstep with ⟨ψ, ι, hinj, hker, hb, hj, haB, hai, hB, hi, hj'⟩
  refine ⟨ψ,
    { toFun := fun v' => (USpace Q V W k).smul t (ι.toFun v')
      map_add := fun x y => by rw [ι.map_add, (USpace Q V W k).smul_add]
      map_smul := fun c x => by
        rw [ι.map_smul, ← (USpace Q V W k).mul_smul, ← (USpace Q V W k).mul_smul, Rat.mul_comm] },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ heq
    exact hinj _ _ (qs_smul_inj (USpace Q V W k) ht heq)
  · intro u
    rw [scaleAct_aMap]
    constructor
    · intro hu
      have hu0 : aMap Q rep k u = (V k).zero := qs_smul_eq_zero_of_ne (V k) ht hu
      rcases (hker u).mp hu0 with ⟨v', hv'⟩
      refine ⟨(V' k).smul t⁻¹ v', ?_⟩
      dsimp only
      rw [ι.map_smul, ← (USpace Q V W k).mul_smul, Rat.mul_inv_cancel t ht,
          (USpace Q V W k).one_smul, hv']
    · rintro ⟨v', hv'⟩
      dsimp only at hv'
      rw [← hv', aMap_smul, (hker (ι.toFun v')).mpr ⟨v', rfl⟩,
          qs_smul_zero (V k), qs_smul_zero (V k)]
  · intro h hne v'
    have h1 : bMapCoord Q (scaleAct t rep') k h v' =
        (V' (Q.out h.1)).smul t (bMapCoord Q rep' k h v') := by
      unfold bMapCoord scaleAct; dsimp only; rw [qTransport_smul]
    rw [h1, hb h hne v', ← (ψ (Q.out h.1) hne).map_smul]
    rfl
  · intro v'
    change (W k).smul t ((rep'.j k).toFun v') = (W k).smul t ((ι.toFun v').2)
    rw [hj v']
  · intro h hne v
    change (USpace Q V W k).smul t (ι.toFun (qTransport V' h.2 ((V' (Q.inV h.1)).smul t
      ((rep'.B h.1).toFun ((ψ (Q.out h.1) hne).toFun v))))) = _
    rw [qTransport_smul, ι.map_smul, haB h hne v]
    rw [scaleAct_aMap, scaleAct_bMap, bMap_smul, ← (USpace Q V W k).mul_smul,
        ← (USpace Q V W k).mul_smul, ← (USpace Q V W k).mul_smul]
    rw [Rat.mul_comm (t * t) (DirEdge.eps h.1),
        (USpace Q V W k).mul_smul (DirEdge.eps h.1) (t * t),
        (USpace Q V W k).smul_add, ← (USpace Q V W k).mul_smul]
    rw [Rat.mul_neg]
  · intro w
    change (USpace Q V W k).smul t (ι.toFun ((V' k).smul t ((rep'.i k).toFun w))) = _
    rw [ι.map_smul, hai w, scaleAct_aMap, scaleAct_bMap, bMap_smul,
        ← (USpace Q V W k).mul_smul, ← (USpace Q V W k).mul_smul,
        (USpace Q V W k).smul_add, ← (USpace Q V W k).mul_smul, Rat.mul_neg]
  · intro h ho hi v
    change (ψ (Q.inV h) hi).toFun ((V (Q.inV h)).smul t ((rep.B h).toFun v)) =
      (V' (Q.inV h)).smul t ((rep'.B h).toFun ((ψ (Q.out h) ho).toFun v))
    rw [(ψ (Q.inV h) hi).map_smul, hB h ho hi]
  · intro ℓ hℓ w
    change (ψ ℓ hℓ).toFun ((V ℓ).smul t ((rep.i ℓ).toFun w)) =
      (V' ℓ).smul t ((rep'.i ℓ).toFun w)
    rw [(ψ ℓ hℓ).map_smul, hi ℓ hℓ]
  · intro ℓ hℓ v
    change (W ℓ).smul t ((rep.j ℓ).toFun v) =
      (W ℓ).smul t ((rep'.j ℓ).toFun ((ψ ℓ hℓ).toFun v))
    rw [hj' ℓ hℓ]

/-- Scalar framing automorphism `t · id_W ∈ GL(w)`. -/
private def scalarFramingAuto (Q : Quiver) (W : Fin Q.numVerts → QSpace) (t : ℚ) (ht : t ≠ 0) :
    FramingAuto Q W := fun k =>
  { toFun := fun w => (W k).smul t w
    invFun := fun w => (W k).smul t⁻¹ w
    map_add := fun x y => (W k).smul_add t x y
    map_smul := fun a x => by rw [← (W k).mul_smul, ← (W k).mul_smul, Rat.mul_comm]
    left_inv := fun x => by rw [← (W k).mul_smul, Rat.inv_mul_cancel t ht, (W k).one_smul]
    right_inv := fun y => by rw [← (W k).mul_smul, Rat.mul_inv_cancel t ht, (W k).one_smul] }

/-- `asymScaleAct t rep` is literally `framingAct (t · id_W) (scaleAct t rep)`. -/
private theorem asymScaleAct_eq_framingAct_scaleAct {Q : Quiver} {V W : Fin Q.numVerts → QSpace}
    (t : ℚ) (ht : t ≠ 0) (rep : FramedRep Q V W) :
    asymScaleAct t rep = framingAct (scalarFramingAuto Q W t ht) (scaleAct t rep) := by
  cases rep with
  | mk B i j =>
    unfold asymScaleAct framingAct scaleAct scalarFramingAuto
    simp only [FramedRep.mk.injEq, true_and]
    have qlin_ext : ∀ {A B : QSpace} {f g : QLin A B}, f.toFun = g.toFun → f = g := by
      intro A B f g h
      cases f; cases g; cases h; rfl
    constructor
    · funext k
      apply qlin_ext
      funext w
      change (i k).toFun w = (V k).smul t ((i k).toFun ((W k).smul t⁻¹ w))
      rw [(i k).map_smul, ← (V k).mul_smul, Rat.mul_inv_cancel t ht, (V k).one_smul]
    · funext k
      apply qlin_ext
      funext v
      change (W k).smul (t * t) ((j k).toFun v) = (W k).smul t ((W k).smul t ((j k).toFun v))
      rw [← (W k).mul_smul]

/-- Single-step involution: if `rep` satisfies `μ = ζ` and `ζ_k ≠ 0`, then
    `IsReflectionStep Q k zeta rep rep'` implies `IsReflectionStep Q k (s_k · zeta) rep' rep`. -/
private theorem isReflectionStep_symm {Q : Quiver} {V V' W : Fin Q.numVerts → QSpace}
    {k : Fin Q.numVerts} {zeta : Fin Q.numVerts → ℚ}
    {rep : FramedRep Q V W} {rep' : FramedRep Q V' W}
    (hμ : SatisfiesMomentMap Q rep zeta) (hzk : zeta k ≠ 0)
    (hstep : IsReflectionStep Q k zeta rep rep') :
    IsReflectionStep Q k (weylReflectParam Q k zeta) rep' rep := by
  rcases hstep with ⟨ψ, ι, hinj, hker, hb, hj, haB, hai, hB, hi, hj'⟩
  let ψU : (USpace Q V W k).Carrier → (USpace Q V' W k).Carrier :=
    fun u => (fun h => (ψ (Q.out h.1) (quiver_out_ne_of_inV_eq h.2)).toFun (u.1 h), u.2)
  let ψUinv : (USpace Q V' W k).Carrier → (USpace Q V W k).Carrier :=
    fun u' => (fun h => (ψ (Q.out h.1) (quiver_out_ne_of_inV_eq h.2)).invFun (u'.1 h), u'.2)
  have hψU_inv : ∀ u', ψU (ψUinv u') = u' := fun u' =>
    Prod.ext (funext fun h => (ψ _ _).right_inv _) rfl
  have hinv_ψU : ∀ u, ψUinv (ψU u) = u := fun u =>
    Prod.ext (funext fun h => (ψ _ _).left_inv _) rfl
  have hψU_add : ∀ u₁ u₂, ψU ((USpace Q V W k).add u₁ u₂) =
      (USpace Q V' W k).add (ψU u₁) (ψU u₂) :=
    fun _ _ => Prod.ext (funext fun h => (ψ _ _).map_add _ _) rfl
  have hψU_smul : ∀ c u, ψU ((USpace Q V W k).smul c u) =
      (USpace Q V' W k).smul c (ψU u) :=
    fun _ _ => Prod.ext (funext fun h => (ψ _ _).map_smul _ _) rfl
  have hb'_eq : ∀ v', bMap Q rep' k v' = ψU (ι.toFun v') := fun v' =>
    Prod.ext (funext fun h => hb h (quiver_out_ne_of_inV_eq h.2) v') (hj v')
  have hinjEdge_ψ : ∀ (h : IncEdge Q k) (hne : Q.out h.1 ≠ k) (v' : (V' (Q.out h.1)).Carrier),
      injEdge Q V' W k h v' = ψU (injEdge Q V W k h ((ψ (Q.out h.1) hne).invFun v')) := by
    intro h hne v'
    apply Prod.ext
    · funext h'
      change (if heq : h' = h then qTransport V' _ v' else (V' (Q.out h'.1)).zero) =
        (ψ (Q.out h'.1) (quiver_out_ne_of_inV_eq h'.2)).toFun
          (if heq : h' = h then qTransport V _ ((ψ (Q.out h.1) hne).invFun v') else (V (Q.out h'.1)).zero)
      by_cases heq : h' = h
      · subst heq
        simp only [↓reduceDIte, qTransport_rfl]
        exact ((ψ (Q.out h'.1) hne).right_inv v').symm
      · simp only [heq, ↓reduceDIte]
        exact (qiso_map_zero (ψ (Q.out h'.1) (quiver_out_ne_of_inV_eq h'.2))).symm
    · rfl
  have hinjFraming_ψ : ∀ w, injFraming Q V' W k w = ψU (injFraming Q V W k w) := by
    intro w
    apply Prod.ext
    · funext h; exact (qiso_map_zero (ψ (Q.out h.1) (quiver_out_ne_of_inV_eq h.2))).symm
    · rfl
  have hsz : -weylReflectParam Q k zeta k = zeta k := by
    unfold weylReflectParam; simp
  refine ⟨fun ℓ hℓ => qiso_symm (ψ ℓ hℓ),
    { toFun := fun v => ψU (bMap Q rep k v)
      map_add := fun x y => by rw [bMap_add, hψU_add]
      map_smul := fun c x => by rw [bMap_smul, hψU_smul] },
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ heq
    have h1 := congrArg ψUinv heq
    rw [hinv_ψU, hinv_ψU] at h1
    have h2 := congrArg (aMap Q rep k) h1
    change momentMap Q rep k v₁ = momentMap Q rep k v₂ at h2
    rw [hμ k v₁, hμ k v₂] at h2
    exact qs_smul_inj (V k) hzk h2
  · intro u'
    let u := ψUinv u'
    have hu' : ψU u = u' := hψU_inv u'
    have hkey : ι.toFun (aMap Q rep' k u') =
        (USpace Q V W k).add ((USpace Q V W k).smul (-zeta k) u) (bMap Q rep k (aMap Q rep k u)) := by
      rw [← hu']
      exact isReflectionStep_iota_aMap ψ ι haB hai u
    constructor
    · intro ha0
      rw [ha0, qlin_map_zero ι] at hkey
      have hsub : (USpace Q V W k).smul (zeta k) u = bMap Q rep k (aMap Q rep k u) := by
        apply qs_add_left_cancel (USpace Q V W k) (x := (USpace Q V W k).smul (-zeta k) u)
        rw [← (USpace Q V W k).add_smul, Rat.neg_add_cancel, qs_zero_smul (USpace Q V W k)]
        exact hkey
      refine ⟨(V k).smul (zeta k)⁻¹ (aMap Q rep k u), ?_⟩
      dsimp only
      rw [← hu']
      congr 1
      rw [bMap_smul, ← hsub, ← (USpace Q V W k).mul_smul, Rat.inv_mul_cancel _ hzk,
          (USpace Q V W k).one_smul]
    · rintro ⟨v, hv⟩
      dsimp only at hv
      have hu_eq : u = bMap Q rep k v := by
        rw [← hinv_ψU (bMap Q rep k v), hv]
      apply hinj
      rw [qlin_map_zero ι, hkey, hu_eq]
      have hm : aMap Q rep k (bMap Q rep k v) = (V k).smul (zeta k) v := hμ k v
      rw [hm, bMap_smul, ← (USpace Q V W k).add_smul, Rat.neg_add_cancel,
          qs_zero_smul (USpace Q V W k)]
  · intro h hne v
    change bMapCoord Q rep k h v =
      (ψ (Q.out h.1) hne).invFun ((ψ (Q.out h.1) (quiver_out_ne_of_inV_eq h.2)).toFun (bMapCoord Q rep k h v))
    rw [(ψ (Q.out h.1) hne).left_inv]
  · intro v; rfl
  · intro h hne v'
    rw [hsz, hinjEdge_ψ h hne v', hb'_eq,
        isReflectionStep_iota_aMap ψ ι haB hai (injEdge Q V W k h ((ψ (Q.out h.1) hne).invFun v'))]
    rw [← hψU_smul, ← hψU_add, ← hψU_smul]
    change ψU _ = ψU _
    congr 1
    rw [← (USpace Q V W k).add_assoc, ← (USpace Q V W k).add_smul,
        Rat.add_neg_cancel, qs_zero_smul (USpace Q V W k), (USpace Q V W k).zero_add]
    rw [aMap_injEdge]
    unfold aMapTerm
    rw [bMap_smul, ← (USpace Q V W k).mul_smul, dirEdge_eps_sq, (USpace Q V W k).one_smul]
    rfl
  · intro w
    rw [hsz, hinjFraming_ψ w, hb'_eq,
        isReflectionStep_iota_aMap ψ ι haB hai (injFraming Q V W k w)]
    rw [← hψU_smul, ← hψU_add]
    change ψU _ = ψU _
    congr 1
    rw [← (USpace Q V W k).add_assoc, ← (USpace Q V W k).add_smul,
        Rat.add_neg_cancel, qs_zero_smul (USpace Q V W k), (USpace Q V W k).zero_add]
    rw [aMap_injFraming]
  · intro h ho hi v'
    change (ψ (Q.inV h) hi).invFun ((rep'.B h).toFun v') =
      (rep.B h).toFun ((ψ (Q.out h) ho).invFun v')
    have h1 := hB h ho hi ((ψ (Q.out h) ho).invFun v')
    rw [(ψ (Q.out h) ho).right_inv] at h1
    rw [← h1, (ψ (Q.inV h) hi).left_inv]
  · intro ℓ hℓ w
    change (ψ ℓ hℓ).invFun ((rep'.i ℓ).toFun w) = (rep.i ℓ).toFun w
    rw [← hi ℓ hℓ w, (ψ ℓ hℓ).left_inv]
  · intro ℓ hℓ v'
    change (rep'.j ℓ).toFun v' = (rep.j ℓ).toFun ((ψ ℓ hℓ).invFun v')
    rw [hj' ℓ hℓ, (ψ ℓ hℓ).right_inv]

/-! ## Section 5: Word-level theorems (Parts 1–6 of main) -/

private theorem part1_existence :
    ∀ (Q : Quiver) (V W : Fin Q.numVerts → QSpace) (rep : FramedRep Q V W)
      (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
      SatisfiesMomentMap Q rep zeta →
      ∃ (V' : Fin Q.numVerts → QSpace) (rep' : FramedRep Q V' W),
        ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ ∧
        SatisfiesMomentMap Q rep' (weylWordAct Q σ zeta) := by
  intro Q V W rep zeta σ hμ
  induction σ generalizing V rep zeta with
  | nil =>
    exact ⟨V, rep, ReflectedByWord.nil zeta ⟨V, rep⟩ ⟨V, rep⟩ ⟨gaugeIso_refl rep⟩, hμ⟩
  | cons k rest ih =>
    let V₁ := reflectSpace Q rep k
    let rep₁ := reflectRep Q rep k zeta hμ
    have hstep : IsReflectionStep Q k zeta rep rep₁ := reflectRep_isReflectionStep Q rep k zeta hμ
    have hμ₁ : SatisfiesMomentMap Q rep₁ (weylReflectParam Q k zeta) :=
      isReflectionStep_momentMap hstep hμ
    rcases ih V₁ rep₁ (weylReflectParam Q k zeta) hμ₁ with ⟨V', rep', hrest, hμ'⟩
    exact ⟨V', rep', ReflectedByWord.cons k rest zeta ⟨V, rep⟩ ⟨V₁, rep₁⟩ ⟨V', rep'⟩ hstep hrest, hμ'⟩

private theorem part2_uniqueness :
    ∀ (Q : Quiver) (V₁ V₂ V'₁ V'₂ W : Fin Q.numVerts → QSpace)
      (rep₁ : FramedRep Q V₁ W) (rep₂ : FramedRep Q V₂ W)
      (rep'₁ : FramedRep Q V'₁ W) (rep'₂ : FramedRep Q V'₂ W)
      (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
      Nonempty (GaugeIso rep₁ rep₂) →
      ReflectedByWord Q W σ zeta ⟨V₁, rep₁⟩ ⟨V'₁, rep'₁⟩ →
      ReflectedByWord Q W σ zeta ⟨V₂, rep₂⟩ ⟨V'₂, rep'₂⟩ →
      Nonempty (GaugeIso rep'₁ rep'₂) := by
  intro Q V₁ V₂ V'₁ V'₂ W rep₁ rep₂ rep'₁ rep'₂ zeta σ hg h1 h2
  induction σ generalizing V₁ V₂ rep₁ rep₂ zeta with
  | nil =>
    cases h1 with | nil _ _ _ hg1 =>
    cases h2 with | nil _ _ _ hg2 =>
    rcases hg with ⟨g⟩; rcases hg1 with ⟨g1⟩; rcases hg2 with ⟨g2⟩
    exact ⟨gaugeIso_trans (gaugeIso_trans (gaugeIso_symm g1) g) g2⟩
  | cons k rest ih =>
    cases h1 with | cons _ _ _ _ y₁ _ hstep₁ hrest₁ =>
    cases h2 with | cons _ _ _ _ y₂ _ hstep₂ hrest₂ =>
    rcases hg with ⟨g⟩
    have hgy := isReflectionStep_gauge_unique g hstep₁ hstep₂
    exact ih y₁.1 y₂.1 y₁.2 y₂.2 (weylReflectParam Q k zeta) hgy hrest₁ hrest₂

private theorem part3_framing_equivariance :
    ∀ (Q : Quiver) (V V' W : Fin Q.numVerts → QSpace)
      (rep : FramedRep Q V W) (rep' : FramedRep Q V' W)
      (g : FramingAuto Q W) (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
      (SatisfiesMomentMap Q rep zeta → SatisfiesMomentMap Q (framingAct g rep) zeta) ∧
      (ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ →
       ReflectedByWord Q W σ zeta ⟨V, framingAct g rep⟩ ⟨V', framingAct g rep'⟩) := by
  intro Q V V' W rep rep' g zeta σ
  constructor
  · intro hμ k v
    rw [framingAct_momentMap]
    exact hμ k v
  · have haux : ∀ (x y : Σ U, FramedRep Q U W),
        ReflectedByWord Q W σ zeta x y →
        ReflectedByWord Q W σ zeta ⟨x.1, framingAct g x.2⟩ ⟨y.1, framingAct g y.2⟩ := by
      intro x y href
      induction href with
      | nil zeta x y hg =>
        rcases hg with ⟨φ⟩
        refine ReflectedByWord.nil zeta ⟨x.1, framingAct g x.2⟩ ⟨y.1, framingAct g y.2⟩ ⟨?_⟩
        exact {
          φ := φ.φ
          comm_B := φ.comm_B
          comm_i := fun k w => φ.comm_i k ((g k).invFun w)
          comm_j := fun k v => congrArg (g k).toFun (φ.comm_j k v)
        }
      | cons k rest zeta x y z hstep _ ih =>
        exact ReflectedByWord.cons k rest zeta
          ⟨x.1, framingAct g x.2⟩ ⟨y.1, framingAct g y.2⟩ ⟨z.1, framingAct g z.2⟩
          (isReflectionStep_framingAct g hstep) ih
    exact haux ⟨V, rep⟩ ⟨V', rep'⟩

private theorem part4_scale_equivariance :
    ∀ (Q : Quiver) (V V' W : Fin Q.numVerts → QSpace)
      (rep : FramedRep Q V W) (rep' : FramedRep Q V' W)
      (t : ℚ), t ≠ 0 → ∀ (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
      (SatisfiesMomentMap Q rep zeta →
       SatisfiesMomentMap Q (scaleAct t rep) (fun k => (t * t) * zeta k)) ∧
      (ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ →
       ReflectedByWord Q W σ (fun k => (t * t) * zeta k)
         ⟨V, scaleAct t rep⟩ ⟨V', scaleAct t rep'⟩) := by
  intro Q V V' W rep rep' t ht zeta σ
  constructor
  · intro hμ k v
    rw [scaleAct_momentMap, hμ k v, ← (V k).mul_smul]
  · have haux : ∀ (x y : Σ U, FramedRep Q U W),
        ReflectedByWord Q W σ zeta x y →
        ReflectedByWord Q W σ (fun k => (t * t) * zeta k)
          ⟨x.1, scaleAct t x.2⟩ ⟨y.1, scaleAct t y.2⟩ := by
      intro x y href
      induction href with
      | nil zeta x y hg =>
        rcases hg with ⟨φ⟩
        refine ReflectedByWord.nil (fun k => (t * t) * zeta k)
          ⟨x.1, scaleAct t x.2⟩ ⟨y.1, scaleAct t y.2⟩ ⟨?_⟩
        exact {
          φ := φ.φ
          comm_B := fun h v => by
            change (φ.φ (Q.inV h)).toFun ((x.1 (Q.inV h)).smul t ((x.2.B h).toFun v)) =
              (y.1 (Q.inV h)).smul t ((y.2.B h).toFun ((φ.φ (Q.out h)).toFun v))
            rw [(φ.φ (Q.inV h)).map_smul, φ.comm_B]
          comm_i := fun k w => by
            change (φ.φ k).toFun ((x.1 k).smul t ((x.2.i k).toFun w)) =
              (y.1 k).smul t ((y.2.i k).toFun w)
            rw [(φ.φ k).map_smul, φ.comm_i]
          comm_j := fun k v => by
            change (W k).smul t ((x.2.j k).toFun v) = (W k).smul t ((y.2.j k).toFun ((φ.φ k).toFun v))
            rw [φ.comm_j]
        }
      | cons k rest zeta x y z hstep _ ih =>
        have hsc := weylReflectParam_scale Q k (t * t) zeta
        exact ReflectedByWord.cons k rest (fun ℓ => (t * t) * zeta ℓ)
          ⟨x.1, scaleAct t x.2⟩ ⟨y.1, scaleAct t y.2⟩ ⟨z.1, scaleAct t z.2⟩
          (isReflectionStep_scaleAct t ht hstep)
          (by rw [hsc]; exact ih)
    exact haux ⟨V, rep⟩ ⟨V', rep'⟩

private theorem part5_asymScale_equivariance :
    ∀ (Q : Quiver) (V V' W : Fin Q.numVerts → QSpace)
      (rep : FramedRep Q V W) (rep' : FramedRep Q V' W)
      (t : ℚ), t ≠ 0 → ∀ (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
      (SatisfiesMomentMap Q rep zeta →
       SatisfiesMomentMap Q (asymScaleAct t rep) (fun k => (t * t) * zeta k)) ∧
      (ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ →
       ReflectedByWord Q W σ (fun k => (t * t) * zeta k)
         ⟨V, asymScaleAct t rep⟩ ⟨V', asymScaleAct t rep'⟩) := by
  intro Q V V' W rep rep' t ht zeta σ
  rw [asymScaleAct_eq_framingAct_scaleAct t ht rep,
      asymScaleAct_eq_framingAct_scaleAct t ht rep']
  constructor
  · intro hμ
    exact (part3_framing_equivariance Q V V' W (scaleAct t rep) (scaleAct t rep')
      (scalarFramingAuto Q W t ht) (fun k => (t * t) * zeta k) σ).1
      ((part4_scale_equivariance Q V V' W rep rep' t ht zeta σ).1 hμ)
  · intro href
    exact (part3_framing_equivariance Q V V' W (scaleAct t rep) (scaleAct t rep')
      (scalarFramingAuto Q W t ht) (fun k => (t * t) * zeta k) σ).2
      ((part4_scale_equivariance Q V V' W rep rep' t ht zeta σ).2 href)

private theorem part6_involution :
    ∀ (Q : Quiver) (V V' W : Fin Q.numVerts → QSpace)
      (rep : FramedRep Q V W) (rep' : FramedRep Q V' W)
      (zeta : Fin Q.numVerts → ℚ) (σ : List (Fin Q.numVerts)),
      SatisfiesMomentMap Q rep zeta →
      ValidWord Q zeta σ →
      ReflectedByWord Q W σ zeta ⟨V, rep⟩ ⟨V', rep'⟩ →
      ReflectedByWord Q W σ.reverse (weylWordAct Q σ zeta) ⟨V', rep'⟩ ⟨V, rep⟩ := by
  intro Q V V' W rep rep' zeta σ
  have haux : ∀ (x y : Σ U, FramedRep Q U W),
      ReflectedByWord Q W σ zeta x y →
      SatisfiesMomentMap Q x.2 zeta →
      ValidWord Q zeta σ →
      ReflectedByWord Q W σ.reverse (weylWordAct Q σ zeta) y x := by
    intro x y href
    induction href with
    | nil zeta x y hg =>
      intro _ _
      rcases hg with ⟨g⟩
      exact ReflectedByWord.nil zeta y x ⟨gaugeIso_symm g⟩
    | cons k rest zeta x y z hstep _ ih =>
      intro hμx hvalx
      rcases hvalx with ⟨hzk, hval_rest⟩
      have hμy : SatisfiesMomentMap Q y.2 (weylReflectParam Q k zeta) :=
        isReflectionStep_momentMap hstep hμx
      have hrev : ReflectedByWord Q W rest.reverse
          (weylWordAct Q rest (weylReflectParam Q k zeta)) z y :=
        ih hμy hval_rest
      have hstep_back : IsReflectionStep Q k (weylReflectParam Q k zeta) y.2 x.2 :=
        isReflectionStep_symm hμx hzk hstep
      have hsingle : ReflectedByWord Q W [k] (weylReflectParam Q k zeta) y x :=
        ReflectedByWord.cons k [] (weylReflectParam Q k zeta) y x x hstep_back
          (ReflectedByWord.nil _ x x ⟨gaugeIso_refl x.2⟩)
      rw [List.reverse_cons]
      have hparam : weylWordAct Q rest.reverse (weylWordAct Q rest (weylReflectParam Q k zeta)) =
          weylReflectParam Q k zeta := weylWordAct_reverse Q rest (weylReflectParam Q k zeta)
      exact reflectedByWord_append hrev (by
        change ReflectedByWord Q W [k]
          (weylWordAct Q rest.reverse (weylWordAct Q rest (weylReflectParam Q k zeta))) y x
        rw [hparam]
        exact hsingle)
  intro hμ hval href
  exact haux ⟨V, rep⟩ ⟨V', rep'⟩ href hμ hval

/-! ## Section 6: Explicit finite-dimensional A₂ quiver witness (Part 7 of main) -/

private def a2V : Fin a2Quiver.numVerts → QSpace := fun _ => ratSpace
private def a2W : Fin a2Quiver.numVerts → QSpace := fun k => if k.1 = 0 then rat2Space else ratSpace
private def a2Zeta : Fin a2Quiver.numVerts → ℚ := fun _ => 1

/-- Non-trivial framed `A₂` quiver representation with `B_fwd = id`, `B_bwd = id`,
    `i_0(w₁, w₂) = w₁ + w₂`, `j_0(x) = (x, x)`, `i_1 = 0`, `j_1 = 0`. -/
private def a2Rep : FramedRep a2Quiver a2V a2W where
  B _ := {
    toFun := id
    map_add _ _ := rfl
    map_smul _ _ := rfl
  }
  i k :=
    match k with
    | ⟨0, _⟩ => {
        toFun := fun w => w.1 + w.2
        map_add := fun x y => by
          change (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2)
          rw [Rat.add_assoc, ← Rat.add_assoc y.1, Rat.add_comm y.1 x.2,
              Rat.add_assoc x.2, ← Rat.add_assoc]
        map_smul := fun c x => (Rat.mul_add c x.1 x.2).symm
      }
    | ⟨1, _⟩ => {
        toFun := fun _ => (0 : ℚ)
        map_add _ _ := (Rat.add_zero 0).symm
        map_smul a _ := (Rat.mul_zero a).symm
      }
  j k :=
    match k with
    | ⟨0, _⟩ => {
        toFun := fun x => (x, x)
        map_add _ _ := rfl
        map_smul _ _ := rfl
      }
    | ⟨1, _⟩ => {
        toFun := fun _ => (0 : ℚ)
        map_add _ _ := (Rat.add_zero 0).symm
        map_smul a _ := (Rat.mul_zero a).symm
      }

private theorem a2Rep_momentMap : SatisfiesMomentMap a2Quiver a2Rep a2Zeta := by
  intro k v
  cases k with
  | mk n hn =>
    match n, hn with
    | 0, _ =>
      let q : ℚ := v
      change ((-1 : ℚ) * q + 0) + (q + q) = 1 * q
      rw [Rat.add_zero, Rat.neg_mul, Rat.one_mul, ← Rat.add_assoc,
          Rat.neg_add_cancel, Rat.zero_add]
    | 1, _ =>
      let q : ℚ := v
      change ((1 : ℚ) * q + 0) + 0 = 1 * q
      rw [Rat.add_zero, Rat.add_zero]

private theorem part7_a2_witness :
    let V : Fin a2Quiver.numVerts → QSpace := fun _ => ratSpace
    let W : Fin a2Quiver.numVerts → QSpace := fun k => if k.1 = 0 then rat2Space else ratSpace
    let zeta : Fin a2Quiver.numVerts → ℚ := fun _ => 1
    ∃ (rep : FramedRep a2Quiver V W) (V' : Fin a2Quiver.numVerts → QSpace)
      (rep' : FramedRep a2Quiver V' W),
      SatisfiesMomentMap a2Quiver rep zeta ∧
      ReflectedByWord a2Quiver W [⟨0, by decide⟩] zeta ⟨V, rep⟩ ⟨V', rep'⟩ ∧
      SatisfiesMomentMap a2Quiver rep' (weylReflectParam a2Quiver ⟨0, by decide⟩ zeta) ∧
      weylReflectParam a2Quiver ⟨0, by decide⟩ zeta ⟨0, by decide⟩ = -1 ∧
      weylReflectParam a2Quiver ⟨0, by decide⟩ zeta ⟨1, by decide⟩ = 2 ∧
      Nonempty (QIso (V' ⟨0, by decide⟩) rat2Space) := by
  let k0 : Fin a2Quiver.numVerts := ⟨0, by decide⟩
  let k1 : Fin a2Quiver.numVerts := ⟨1, by decide⟩
  let V' := reflectSpace a2Quiver a2Rep k0
  let rep' := reflectRep a2Quiver a2Rep k0 a2Zeta a2Rep_momentMap
  have hstep : IsReflectionStep a2Quiver k0 a2Zeta a2Rep rep' :=
    reflectRep_isReflectionStep a2Quiver a2Rep k0 a2Zeta a2Rep_momentMap
  have hμ' : SatisfiesMomentMap a2Quiver rep' (weylReflectParam a2Quiver k0 a2Zeta) :=
    isReflectionStep_momentMap hstep a2Rep_momentMap
  have href : ReflectedByWord a2Quiver a2W [k0] a2Zeta ⟨a2V, a2Rep⟩ ⟨V', rep'⟩ :=
    ReflectedByWord.cons k0 [] a2Zeta ⟨a2V, a2Rep⟩ ⟨V', rep'⟩ ⟨V', rep'⟩ hstep
      (ReflectedByWord.nil _ _ _ ⟨gaugeIso_refl rep'⟩)
  have hz0 : weylReflectParam a2Quiver k0 a2Zeta k0 = -1 := by
    unfold weylReflectParam a2Zeta; simp
  have hz1 : weylReflectParam a2Quiver k0 a2Zeta k1 = 2 := by
    have hadj : adjCount a2Quiver k1 k0 = 1 := by decide
    unfold weylReflectParam a2Zeta
    rw [if_neg (by decide), hadj]
    change ((1 : Nat) : ℚ) + ((1 : Nat) : ℚ) * 1 = ((2 : Nat) : ℚ)
    rw [Rat.mul_one, ← Rat.natCast_add]
  have hinc_unique : ∀ (h : IncEdge a2Quiver k0), h.1 = (⟨0, by decide⟩, true) := by
    intro h
    rcases h with ⟨⟨⟨e, he⟩, b⟩, hin⟩
    change e < 1 at he
    have he0 : e = 0 := by omega
    subst he0
    cases b
    · exfalso
      have hne : (⟨1, by decide⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by decide
      exact hne hin
    · rfl
  let iso : QIso (kerSpace a2Quiver a2Rep k0) rat2Space := {
    toFun := fun x => x.1.2
    invFun := fun p =>
      ⟨(fun _ => p.1 + p.2, p), by
        change ((-1 : ℚ) * (p.1 + p.2) + 0) + (p.1 + p.2) = 0
        rw [Rat.add_zero, Rat.neg_mul, Rat.one_mul, Rat.neg_add_cancel]⟩
    map_add _ _ := rfl
    map_smul _ _ := rfl
    left_inv := fun x => by
      apply Subtype.ext
      apply Prod.ext
      · funext h
        let x0 : ℚ := x.1.1 ⟨(⟨0, by decide⟩, true), rfl⟩
        let w : ℚ × ℚ := x.1.2
        have ha : ((-1 : ℚ) * x0 + 0) + (w.1 + w.2) = 0 := x.2
        rw [Rat.add_zero, Rat.neg_mul, Rat.one_mul] at ha
        have hval : w.1 + w.2 = x0 := by
          have h1 := congrArg (fun y => x0 + y) ha
          rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add, Rat.add_zero] at h1
          exact h1
        have heq : h = ⟨(⟨0, by decide⟩, true), rfl⟩ := Subtype.ext (hinc_unique h)
        subst heq
        exact hval
      · rfl
    right_inv _ := rfl
  }
  have hiso : QIso (V' k0) rat2Space := qiso_trans (reflectSpaceIsoEq a2Quiver a2Rep k0) iso
  exact ⟨a2Rep, V', rep', a2Rep_momentMap, href, hμ', hz0, hz1, ⟨hiso⟩⟩

private theorem main_proved : type_of% @OMA.S_mo_362350.main :=
  ⟨part1_existence, part2_uniqueness, part3_framing_equivariance,
   part4_scale_equivariance, part5_asymScale_equivariance,
   part6_involution, part7_a2_witness⟩

end OMA.P_mo_362350

theorem OMA.solution : type_of% @OMA.S_mo_362350.main := OMA.P_mo_362350.main_proved
