import OMAStatements.S_mo_383070

/-!
MathOverflow 383070. The finite-diagram argument is a partial-operation
version of the separation argument for quasivarieties. A failed weak law
uses only a finite list of graph entries. Conversely, a failure of local
separation gives a weak law by applying equality guards to the two vertices.
The domain restrictions and the comparison on morphisms are unchanged.
Credit: @fallen-blossom
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_383070

namespace DiagramProof

universe u
variable {S : Type u} {L : Signature S} {A B : Alg L}
  {V : S → Type u} {s : S} {v : ∀ s, V s → Option (A.car s)}

/-- The finite trace of evaluating one term is enough to transport the
result to any structure realizing that trace. -/
private theorem trace {t : Term L V s} {x : A.car s} (h : Eval A v t x) :
    ∃ D : List (Fact A), ∀ (B : Alg L) (p : ∀ r, A.car r → Option (B.car r)),
      (∀ d ∈ D, Respects (B := B) p d) →
      ∃ b, p s x = some b ∧ Eval B (fun r i => (v r i).bind (p r)) t b := by
  induction h with
  | @var s i x hi =>
    refine ⟨[.point x], fun B p hp => ?_⟩
    obtain ⟨z, hz⟩ := hp (.point x) (List.mem_singleton_self _)
    exact ⟨z, hz, .var (by simp [hi, hz])⟩
  | @app o t x y args h ih =>
    choose D hD using ih
    refine ⟨.row o x y h :: (List.ofFn D).flatten, fun B p hp => ?_⟩
    obtain ⟨a, b, ha, hb, hg⟩ := hp (.row o x y h) (List.mem_cons_self ..)
    refine ⟨b, hb, .app (x := a) (fun i => ?_) hg⟩
    obtain ⟨z, hz, he⟩ := hD i B p (fun d hd =>
      hp d (List.mem_cons_of_mem _ (List.mem_flatten.mpr
        ⟨D i, List.mem_ofFn.mpr ⟨i, rfl⟩, hd⟩)))
    exact Option.some.inj (hz.symm.trans (ha i)) ▸ he
  | @guard s r a b t w z ha hb ht ia ib it =>
    obtain ⟨Da, ha'⟩ := ia
    obtain ⟨Db, hb'⟩ := ib
    obtain ⟨Dt, ht'⟩ := it
    refine ⟨Da ++ (Db ++ Dt), fun B p hp => ?_⟩
    obtain ⟨u, hu, eu⟩ := ha' B p (fun d hd => hp d (List.mem_append.mpr (.inl hd)))
    obtain ⟨q, hq, eq⟩ := hb' B p (fun d hd =>
      hp d (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hd)))))
    obtain ⟨y, hy, ey⟩ := ht' B p (fun d hd =>
      hp d (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hd)))))
    have he : q = u := Option.some.inj (hq.symm.trans hu)
    subst q
    exact ⟨y, hy, .guard eu eq ey⟩

private theorem sound {K : Alg L → Prop} (h : Separated K A)
    (e : Law L) (valid : ∀ B, K B → Satisfies B e) : Satisfies A e := by
  intro v x y hx hy
  by_contra hxy
  obtain ⟨D, hD⟩ := trace hx
  obtain ⟨E, hE⟩ := trace hy
  obtain ⟨B, hB, p, a, b, hp, ha, hb, hn⟩ := h (D ++ E) e.s x y hxy
  obtain ⟨u, hu, eu⟩ := hD B p (fun d hd => hp d (List.mem_append.mpr (.inl hd)))
  obtain ⟨w, hw, ew⟩ := hE B p (fun d hd => hp d (List.mem_append.mpr (.inr hd)))
  exact hn ((Option.some.inj (ha.symm.trans hu)).trans
    ((valid B hB _ u w eu ew).trans (Option.some.inj (hw.symm.trans hb))))

/-- Name elements by themselves and check one entry by a partial projection. -/
private def checkEntry (d : Fact A) (t : Term L A.car s) : Term L A.car s :=
  match d with
  | .point x => .guard (.var x) (.var x) t
  | .row o x y _ => .guard (.app o (fun i => .var (x i))) (.var y) t

private theorem readVar {p : ∀ r, A.car r → Option (B.car r)} {x : A.car s}
    {z : B.car s} (h : Eval B p (.var x) z) : p s x = some z := by
  cases h with
  | var he => exact he

private def appValues (p : ∀ r, A.car r → Option (B.car r)) :
    ∀ {r}, Term L A.car r → B.car r → Prop
  | _, .app o t, y => ∃ a, (∀ i, Eval B p (t i) (a i)) ∧ B.graph o a y
  | _, _, _ => True

private theorem readApp {p : ∀ r, A.car r → Option (B.car r)} {t : Term L A.car s}
    {z : B.car s} (h : Eval B p t z) : appValues (A := A) (B := B) p t z := by
  cases h with
  | app args hg => exact ⟨_, args, hg⟩
  | var => trivial
  | guard => trivial

private theorem check_iff (d : Fact A) (t : Term L A.car s)
    (p : ∀ r, A.car r → Option (B.car r)) (z : B.car s) :
    Eval B p (checkEntry d t) z ↔ Respects (B := B) p d ∧ Eval B p t z := by
  cases d with
  | point x =>
    constructor
    · intro he
      cases he with
      | guard hx _ ht => exact ⟨⟨_, readVar hx⟩, ht⟩
    · rintro ⟨⟨b, hb⟩, ht⟩
      exact .guard (.var hb) (.var hb) ht
  | row o x y h =>
    constructor
    · intro he
      cases he with
      | guard hx hy ht =>
        have hv := readApp hx
        rw [appValues] at hv
        obtain ⟨a, args, hg⟩ := hv
        exact ⟨⟨a, _, fun i => readVar (args i), readVar hy, hg⟩, ht⟩
    · rintro ⟨⟨a, b, ha, hb, hg⟩, ht⟩
      exact .guard (.app (fun i => .var (ha i)) hg) (.var hb) ht

private theorem encode (D : List (Fact A)) (x : A.car s)
    (p : ∀ r, A.car r → Option (B.car r)) (z : B.car s) :
    Eval B p (D.foldr checkEntry (.var x)) z ↔
      (∀ d ∈ D, Respects (B := B) p d) ∧ p s x = some z := by
  induction D with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, false_implies, implies_true, true_and]
    exact ⟨readVar, fun h => .var h⟩
  | cons d D ih =>
    rw [List.foldr_cons, check_iff, ih, List.forall_mem_cons, and_assoc]

private theorem named (d : Fact A) : Respects (B := A) (fun _ => some) d := by
  cases d with
  | point x => exact ⟨x, rfl⟩
  | row o x y h => exact ⟨x, y, fun _ => rfl, rfl, h⟩

private theorem complete {K : Alg L → Prop}
    (laws : ∀ e, (∀ B, K B → Satisfies B e) → Satisfies A e) : Separated K A := by
  intro D s x y hxy
  by_contra h
  let e : Law L := ⟨A.car, s, D.foldr checkEntry (.var x), .var y⟩
  have valid : ∀ B, K B → Satisfies B e := by
    intro B hB p a b ha hb
    obtain ⟨hD, hx⟩ := (encode (B := B) D x p a).mp ha
    by_contra hab
    exact h ⟨B, hB, p, a, b, hD, hx, readVar hb, hab⟩
  apply hxy
  exact laws e valid (fun _ => some) x y
    ((encode (B := A) D x (fun _ => some) x).mpr ⟨fun d _ => named d, rfl⟩) (.var rfl)

theorem characterize (K : Alg L → Prop) :
    (∃ E : Set (Law L), ∀ A, K A ↔ ∀ e ∈ E, Satisfies A e) ↔
      ∀ A, Separated K A → K A := by
  constructor
  · rintro ⟨E, hE⟩ A hA
    exact (hE A).mpr (fun e he => sound hA e (fun B hb => (hE B).mp hb e he))
  · intro closed
    refine ⟨{e | ∀ B, K B → Satisfies B e}, fun A => ⟨?_, ?_⟩⟩
    · intro ha e he
      exact he A ha
    · intro laws
      exact closed A (complete laws)

end DiagramProof

theorem OMA.solution : type_of% @OMA.S_mo_383070.main := by
  intro S C _ _ X
  constructor
  · rintro ⟨L, J, h⟩
    exact ⟨L, J, (DiagramProof.characterize (Image J)).mp h⟩
  · rintro ⟨L, J, h⟩
    exact ⟨L, J, (DiagramProof.characterize (Image J)).mpr h⟩
