import OMAStatements.S_mo_404764

open OMA.S_mo_404764 OMA.S_mo_404764.F

namespace MALLProof

private theorem arrange {g : List F} (m : M g) (d : List F)
    (h : g.Perm d := by
      apply Multiset.coe_eq_coe.mp
      simp only [← Multiset.coe_add,← Multiset.cons_coe,← Multiset.singleton_add,
        Multiset.coe_nil,add_zero,zero_add]
      <;> ac_rfl) : M d := M.ex h m

private theorem unpackM (g : List F) : M (neg (pack g)::g) := by
  induction g with
  | nil => exact M.unit
  | cons a g ih => exact M.tensor (M.id (a := a)) ih

private theorem packM (g k : List F) (m : M (g++k)) : M (pack g::k) := by
  induction g generalizing k with
  | nil => exact M.bottom m
  | cons a g ih =>
    have t := ih (a::k) (arrange m (g++a::k))
    exact M.parr (arrange t (a::pack g::k))

private theorem unary {g d : List F}
    (act : ∀ k, M (g++k) → M (d++k)) : M [neg (pack g),pack d] := by
  let k := [neg (pack g)]
  have u := act k (arrange (unpackM g) (g++[neg (pack g)]))
  exact arrange (packM d k u) [neg (pack g),pack d] (List.Perm.swap ..)

private theorem binary {g h d : List F}
    (act : ∀ k l, M (g++k) → M (h++l) → M (d++(k++l))) :
    M [neg (ten (pack g) (pack h)),pack d] := by
  have u := act [neg (pack g)] [neg (pack h)]
    (arrange (unpackM g) _) (arrange (unpackM h) _)
  have v := packM d _ u
  exact M.parr (arrange v [neg (pack g),neg (pack h),pack d])

private theorem axiomPack {g : List F} (h : M g) : M [neg one,pack g] := by
  have w := packM g [] (by simpa using h)
  exact M.bottom w

private theorem tensorLift {a b c d : F} (u : M [neg a,b]) (v : M [neg c,d]) :
    M [neg (ten a c),ten b d] := by
  have w := M.tensor (arrange u [b,neg a]) (arrange v [d,neg c])
  exact M.parr (arrange w [neg a,neg c,ten b d])

private theorem withLift {a b c d : F} (u : M [neg a,b]) (v : M [neg c,d]) :
    M [neg (conj a c),conj b d] := by
  have l := M.left (b := neg c) u
  have r := M.right (a := neg a) v
  have w := M.both (arrange l [b,plus (neg a) (neg c)]) (arrange r [d,plus (neg a) (neg c)])
  exact M.ex (List.Perm.swap ..) w

private theorem edgeSound {a b : F} (e : Edge a b) : M [neg a,b] := by
  induction e with
  | id => exact axiomPack M.id
  | unit => exact axiomPack M.unit
  | truth => exact axiomPack M.truth
  | bottom => exact unary (fun _ h => M.bottom h)
  | ex perm => exact unary (fun k h => M.ex (perm.append_right k) h)
  | parr => exact unary (fun _ h => M.parr h)
  | left => exact unary (fun _ h => M.left h)
  | right => exact unary (fun _ h => M.right h)
  | @both a b g =>
    let z := plus (neg (pack (a::g))) (neg (pack (b::g)))
    have u := M.left (b := neg (pack (b::g))) (unpackM (a::g))
    have v := M.right (a := neg (pack (a::g))) (unpackM (b::g))
    have w := M.both (arrange u (a::z::g) (List.Perm.swap ..))
      (arrange v (b::z::g) (List.Perm.swap ..))
    have o := packM (conj a b::g) [z] (arrange w ((conj a b::g)++[z]))
    exact M.ex (List.Perm.swap ..) o
  | @tensor a b g d =>
    apply binary
    intro k l u v
    exact arrange (M.tensor (g := g++k) (d := d++l) u v) ((ten a b::(g++d))++(k++l))
  | @cut a g d =>
    apply binary
    intro k l u v
    exact arrange (M.cut (g := g++k) (d := d++l) u v) ((g++d)++(k++l))
  | forkT => exact M.bottom (M.tensor M.unit M.unit)
  | forkW => exact M.bottom (M.both M.unit M.unit)
  | tl _ ih => exact tensorLift ih M.id
  | tr _ ih => exact tensorLift M.id ih
  | wl _ ih => exact withLift ih M.id
  | wr _ ih => exact withLift M.id ih

private theorem sound {g : List F} (s : S g) : M g := by
  induction s with
  | id => exact M.id
  | seed => exact M.unit
  | edge e => exact edgeSound e
  | unpack => exact unpackM _
  | cut _ _ l r => exact M.cut l r
  | ex p _ h => exact M.ex p h

private abbrev Path := Relation.ReflTransGen Edge

private theorem liftPath (f : F → F) (step : ∀ {a b}, Edge a b → Edge (f a) (f b))
    {a b : F} (p : Path a b) : Path (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (step e)

private theorem fork {u v : F} (op : F → F → F) (start : Edge one (op one one))
    (left : ∀ {a b c}, Edge a b → Edge (op a c) (op b c))
    (right : ∀ {a b c}, Edge a b → Edge (op c a) (op c b))
    (p : Path one u) (q : Path one v) : Path one (op u v) :=
  (Relation.ReflTransGen.single start).trans
    ((liftPath (op · one) left p).trans (liftPath (op u) right q))

private theorem build {g : List F} (h : M g) : Path one (pack g) := by
  induction h with
  | id => exact .single Edge.id
  | unit => exact .single Edge.unit
  | truth => exact .single Edge.truth
  | bottom _ h => exact h.tail Edge.bottom
  | ex e _ h => exact h.tail (Edge.ex e)
  | parr _ h => exact h.tail Edge.parr
  | left _ h => exact h.tail Edge.left
  | right _ h => exact h.tail Edge.right
  | both _ _ l r => exact (fork conj Edge.forkW Edge.wl Edge.wr l r).tail Edge.both
  | tensor _ _ l r => exact (fork ten Edge.forkT Edge.tl Edge.tr l r).tail Edge.tensor
  | cut _ _ l r => exact (fork ten Edge.forkT Edge.tl Edge.tr l r).tail Edge.cut

private theorem runPath {a b : F} (p : Path a b) (s : S [a]) : S [b] := by
  induction p with
  | refl => exact s
  | tail _ e ih => exact S.cut ih (S.edge e)

end MALLProof

open MALLProof in
theorem OMA.solution : type_of% @OMA.S_mo_404764.main := by
  intro g
  exact ⟨fun h => S.cut (runPath (build h) S.seed) S.unpack,sound⟩
