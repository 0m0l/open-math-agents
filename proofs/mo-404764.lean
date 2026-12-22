import OMAStatements.S_mo_404764

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_404764 OMA.S_mo_404764.F

private theorem bag_cons (x : F) (s : List F) :
    ((x :: s : List F) : Multiset F) = {x} + (s : Multiset F) := rfl
private theorem bag_append (s t : List F) :
    ((s ++ t : List F) : Multiset F) = (s : Multiset F) + (t : Multiset F) := rfl

private theorem arrange {s t : List F} (h : M s)
    (eq : (s : Multiset F) = (t : Multiset F) := by
      simp only [bag_cons, bag_append, Multiset.coe_nil, add_zero, zero_add] <;> ac_rfl) :
    M t := M.ex (Multiset.coe_eq_coe.mp eq) h

private theorem collect (g : List F) {d : List F} (h : M (g ++ d)) : M (pack g :: d) := by
  induction g generalizing d with
  | nil => exact M.bottom h
  | cons a g ih =>
    apply M.parr
    exact arrange (ih (d := a :: d) (arrange h))

private theorem unpackM (g : List F) : M (neg (pack g) :: g) := by
  induction g with
  | nil => exact M.unit
  | cons a g ih => exact M.tensor (M.id (a := a)) ih

private theorem unary {g d : List F} (rule : ∀ c, M (g ++ c) → M (d ++ c)) :
    M [neg (pack g), pack d] :=
  arrange (collect d (d := [neg (pack g)]) (rule _ (arrange (unpackM g))))

private theorem source_tensor {a b : F} {d : List F} (h : M (d ++ [neg a, neg b])) :
    M [neg (ten a b), pack d] :=
  M.parr (arrange (collect d h))

private theorem tensor_maps {a b c d : F} (f : M [neg a,b]) (g : M [neg c,d]) :
    M [neg (ten a c), ten b d] :=
  M.parr (arrange (M.tensor (show M [b,neg a] from arrange f)
    (show M [d,neg c] from arrange g)))

private theorem conj_maps {a b c d : F} (f : M [neg a,b]) (g : M [neg c,d]) :
    M [neg (conj a c), conj b d] := by
  change M [plus (neg a) (neg c), conj b d]
  exact arrange (show M [conj b d, plus (neg a) (neg c)] from
    M.both (arrange (M.left (b := neg c) f)) (arrange (M.right (a := neg a) g)))

private theorem edgeM {a b : F} (e : Edge a b) : M [neg a,b] := by
  induction e with
  | @id a => exact M.bottom (collect [neg a,a] (d := []) M.id)
  | unit => exact M.bottom (collect [one] (d := []) M.unit)
  | @truth g => exact M.bottom (collect (top::g) (d := []) M.truth)
  | bottom => exact unary (fun _ h => M.bottom h)
  | ex perm => exact unary (fun c h => M.ex (perm.append_right c) h)
  | parr => exact unary (fun _ h => M.parr h)
  | left => exact unary (fun _ h => M.left h)
  | right => exact unary (fun _ h => M.right h)
  | @both a b g =>
    let u := pack (a::g)
    let v := pack (b::g)
    let z := plus (neg u) (neg v)
    have l : M (a :: (g ++ [z])) := arrange (M.left (b := neg v) (unpackM (a::g)))
    have r : M (b :: (g ++ [z])) := arrange (M.right (a := neg u) (unpackM (b::g)))
    exact arrange (collect (conj a b :: g) (d := [z]) (M.both l r))
  | @tensor a b g d =>
    have l : M (a :: neg (pack (a::g)) :: g) := arrange (unpackM (a::g))
    have r : M (b :: neg (pack (b::d)) :: d) := arrange (unpackM (b::d))
    exact source_tensor (d := ten a b :: (g++d)) (arrange (M.tensor l r))
  | @cut a g d =>
    have l : M (a :: neg (pack (a::g)) :: g) := arrange (unpackM (a::g))
    have r : M (neg a :: neg (pack (neg a::d)) :: d) := arrange (unpackM (neg a::d))
    exact source_tensor (d := g++d) (arrange (M.cut l r))
  | forkT => exact M.bottom (M.tensor M.unit M.unit)
  | forkW => exact M.bottom (M.both M.unit M.unit)
  | tl _ ih => exact tensor_maps ih M.id
  | tr _ ih => exact tensor_maps M.id ih
  | wl _ ih => exact conj_maps ih M.id
  | wr _ ih => exact conj_maps M.id ih

private abbrev EdgePath := Relation.ReflTransGen Edge

private theorem tensor_paths {a b : F} (p : EdgePath one a) (q : EdgePath one b) : EdgePath one (ten a b) :=
  (Relation.ReflTransGen.single Edge.forkT).trans
    ((p.lift (fun t => ten t one) (fun _ _ e => Edge.tl e)).trans
      (q.lift (ten a) (fun _ _ e => Edge.tr e)))

private theorem conj_paths {a b : F} (p : EdgePath one a) (q : EdgePath one b) : EdgePath one (conj a b) :=
  (Relation.ReflTransGen.single Edge.forkW).trans
    ((p.lift (fun t => conj t one) (fun _ _ e => Edge.wl e)).trans
      (q.lift (conj a) (fun _ _ e => Edge.wr e)))

private theorem derivation_path {g} (h : M g) : EdgePath one (pack g) := by
  induction h with
  | id => exact .single Edge.id
  | unit => exact .single Edge.unit
  | truth => exact .single Edge.truth
  | bottom _ ih => exact ih.tail Edge.bottom
  | ex p _ ih => exact ih.tail (Edge.ex p)
  | parr _ ih => exact ih.tail Edge.parr
  | left _ ih => exact ih.tail Edge.left
  | right _ ih => exact ih.tail Edge.right
  | both _ _ l r => exact (conj_paths l r).tail Edge.both
  | tensor _ _ l r => exact (tensor_paths l r).tail Edge.tensor
  | cut _ _ l r => exact (tensor_paths l r).tail Edge.cut

private theorem follow {a : F} (p : EdgePath one a) : S [a] := by
  induction p with
  | refl => exact S.seed
  | tail _ e ih => exact S.cut ih (S.edge e)

theorem OMA.solution : type_of% @OMA.S_mo_404764.main := by
  intro g
  constructor
  · intro h
    exact S.cut (follow (derivation_path h)) S.unpack
  · intro h
    induction h with
    | id => exact M.id
    | seed => exact M.unit
    | edge e => exact edgeM e
    | unpack => exact unpackM _
    | cut _ _ l r => exact M.cut l r
    | ex p _ ih => exact M.ex p ih
