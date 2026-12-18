import OMAStatements.S_oeis_a197988
/- OEIS A197988. AI-assisted proof by OpenAI Codex. Apache-2.0.
   We first count oriented patches by rim contacts and handle the rotation
   quotient. For reflections, characterize the residual map by its surviving
   face darts. This makes row removal equivariant, including shared hexagons.
   The two single-contact recurrences then follow by splitting and welding. -/
/- Exterior, surgery, and directed patch counts -/
section
open OMA.S_oeis_a197988 Equiv.Perm
namespace Rim
abbrev Dart (M : MapData) := Fin M.size
variable {M : MapData} {w : List ℕ}
structure Local (M : MapData) : Prop where
  inv : ∀ d, M.flip (M.flip d) = d
  loop : ∀ d, ¬ M.turn.SameCycle d (M.flip d)
  simple : ∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e
  faceSimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e
  deg : ∀ d, degree M d = 3 ∨ degree M d = 2
theorem local_of_patch (h : IsPatch w M) : Local M := by
  obtain ⟨hf,hl,hs,_,_,_,_,ha,hd,_⟩ := h
  exact ⟨fun d => (hf d).1, hl, hs, ha, fun d => (hd d).imp_right And.left⟩
variable {x y z : Dart M}
@[simp] theorem orb {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
    b ∈ orbit r a ↔ r.SameCycle a b := by simp [orbit]
theorem sameOrb {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k}
    (h : r.SameCycle a b) : orbit r a = orbit r b := by
  ext c
  simp only [orb]
  exact ⟨h.symm.trans, h.trans⟩
theorem deg_eq (h : M.turn.SameCycle x y) : degree M x = degree M y :=
  congrArg Finset.card (sameOrb h)
theorem step {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) : r.SameCycle d (r d) :=
  sameCycle_apply_right.mpr SameCycle.rfl
theorem tailFlip (x : Dart M) : M.turn.SameCycle (M.flip x) (face M x) :=
  step M.turn (M.flip x)
theorem out_step (x : Dart M) : face M x ∈ outside M ↔ x ∈ outside M := by
  simp only [outside, orb, sameCycle_apply_right]
def OnRim (M : MapData) (x : Dart M) := ∃ y ∈ outside M, M.turn.SameCycle x y
def Shared (M : MapData) (x : Dart M) := M.flip x ∈ outside M
theorem Local.move (h : Local M) (x : Dart M) : M.turn x ≠ x := by
  intro e
  have sub : orbit M.turn x ⊆ {x} := by
    intro y hy
    exact Finset.mem_singleton.mpr ((orb.mp hy).eq_of_left e).symm
  have hh := Finset.card_le_card sub
  rw [Finset.card_singleton] at hh
  change degree M x ≤ 1 at hh
  have := h.deg x
  omega
theorem Local.next_ne (h : Local M) (x : Dart M) : face M x ≠ x := by
  intro e
  have t := tailFlip x
  rw [e] at t
  exact h.loop x t.symm
theorem Local.two_ne (h : Local M) (x : Dart M) : face M (face M x) ≠ x := by
  intro e
  have t := tailFlip (face M x)
  rw [e] at t
  have p := h.simple (face M x) (M.flip x) (tailFlip x).symm (by rw [h.inv]; exact t)
  exact h.move (M.flip x) p
theorem Local.pair (h : Local M) (xy : M.turn x = y) (yx : M.turn y = x) :
    degree M x = 2 := by
  have sub : orbit M.turn x ⊆ {x,y} := by
    intro z hz
    obtain ⟨n,rfl⟩ := (orb.mp hz).exists_nat_pow_eq
    clear hz
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      simp only [Finset.mem_insert, Finset.mem_singleton] at *
      rcases ih with a|a
      · exact Or.inr ((congrArg M.turn a).trans xy)
      · exact Or.inl ((congrArg M.turn a).trans yx)
  have hh : degree M x ≤ 2 := (Finset.card_le_card sub).trans Finset.card_le_two
  have := h.deg x
  omega
theorem Local.ofTwo (h : Local M) (d : degree M x = 2)
    (t : M.turn.SameCycle x y) (ne : x ≠ y) : M.turn x = y ∧ M.turn y = x := by
  have sub : ({x,y} : Finset _) ⊆ orbit M.turn x := by
    simp [Finset.insert_subset_iff, SameCycle.rfl,t]
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_pair ne]; exact d.le)
  have a : M.turn x ∈ orbit M.turn x := orb.mpr (step _ _)
  have b : M.turn y ∈ orbit M.turn x := orb.mpr (t.trans (step _ _))
  rw [← eq] at a b
  simp only [Finset.mem_insert, Finset.mem_singleton] at a b
  exact ⟨a.resolve_left (h.move x),b.resolve_right (h.move y)⟩
theorem Local.shared_iff (h : Local M) (x : Dart M) :
    Shared M x ↔ M.turn x ∈ outside M := by
  have e := out_step (M.flip x)
  rw [show face M (M.flip x) = M.turn x by change M.turn (M.flip (M.flip x)) = _; rw [h.inv]] at e
  exact e.symm
theorem Local.touch (h : Local M) (u : x ∉ outside M) (t : OnRim M x) :
    Shared M x ∨ Shared M ((face M).symm x) := by
  obtain ⟨y, hy, r⟩ := t
  have ne : x ≠ y := by rintro rfl; exact u hy
  have aux : M.turn x = y ∨ M.turn y = x := by
    by_cases e : M.turn x = y
    · exact Or.inl e
    right
    have s : ({M.turn x,x,y} : Finset _) ⊆ orbit M.turn x := by
      simp [Finset.insert_subset_iff, SameCycle.rfl,r]
    have eq := Finset.eq_of_subset_of_card_le s (by
      rw [Finset.card_insert_of_notMem (by simp [h.move x,e]), Finset.card_pair ne]
      change degree M x ≤ 3
      have := h.deg x
      omega)
    have a : M.turn y ∈ orbit M.turn x := orb.mpr (r.trans (step _ _))
    rw [← eq] at a
    simp only [Finset.mem_insert, Finset.mem_singleton] at a
    exact (a.resolve_left (fun g => ne (M.turn.injective g).symm)).resolve_right (h.move y)
  rcases aux with a|a
  · exact Or.inl ((h.shared_iff x).mpr (a.symm ▸ hy))
  · right
    have b : M.flip ((face M).symm x) = y := M.turn.injective
      (show face M ((face M).symm x) = M.turn y by rw [a,Equiv.apply_symm_apply])
    unfold Shared; rw [b]; exact hy
theorem Local.joint (h : Local M) (a : Shared M x) (b : Shared M (face M x)) :
    degree M (face M x) = 2 := by
  have t : M.turn.SameCycle (M.flip x) (M.turn (face M x)) :=
    (tailFlip x).trans (step _ _)
  have u := h.faceSimple _ _ ((orb.mp a).symm.trans (orb.mp ((h.shared_iff _).mp b))) t
  exact h.pair u.symm rfl
theorem Local.back (h : Local M) (a : Shared M x) (d : degree M x = 2) :
    Shared M ((face M).symm x) := by
  have p := (h.ofTwo d (step M.turn x) (h.move x).symm).2
  have e : M.flip ((face M).symm x) = M.turn x := M.turn.injective
    (show face M ((face M).symm x) = M.turn (M.turn x) by rw [p,Equiv.apply_symm_apply])
  unfold Shared
  rw [e]
  exact (h.shared_iff _).mp a
theorem Local.fwd (h : Local M) (a : Shared M x) (d : degree M (face M x) = 2) :
    Shared M (face M x) := by
  have t := tailFlip x
  have p := h.ofTwo d t.symm (h.move (M.flip x))
  rw [h.shared_iff, p.1]
  exact a
structure Arc (M : MapData) (f : Dart M) (A : Finset (Dart M)) : Prop where
  sub : A ⊆ orbit (face M) f
  shared : ∀ x ∈ A, Shared M x
  left : ∀ x ∈ A, degree M x = 2 → (face M).symm x ∈ A
  right : ∀ x ∈ A, degree M (face M x) = 2 → face M x ∈ A
  stop : ∃ x ∈ A, face M x ∉ A
def vertices (M : MapData) (A : Finset (Dart M)) := A ∪ A.image (face M)
variable {f : Dart M} {A : Finset (Dart M)}
theorem vert (x : Dart M) : x ∈ vertices M A ↔ x ∈ A ∨ (face M).symm x ∈ A := by
  simp only [vertices, Finset.mem_union, Finset.mem_image, ← Equiv.eq_symm_apply]
  simp
theorem Arc.room (a : Arc M f A) (big : 3 ≤ A.card)
    (lim : (orbit (face M) f).card ≤ 6) :
    (orbit (face M) f \ vertices M A).card ≤ 2 := by
  have sa : A ⊆ vertices M A := Finset.subset_union_left
  have sf : vertices M A ⊆ orbit (face M) f := by
    intro y hy
    rcases Finset.mem_union.mp hy with t|t
    · exact a.sub t
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp t
    exact orb.mpr ((orb.mp (a.sub hz)).trans (step _ _))
  obtain ⟨z,hz,out⟩ := a.stop
  have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sa).mpr
    ⟨face M z,(vert _).mpr (Or.inr (by simpa using hz)),out⟩)
  rw [Finset.card_sdiff_of_subset sf]
  omega
theorem Arc.free (a : Arc M f A) (h : Local M) (t : Shared M x) (u : x ∉ A) :
    x ∉ vertices M A ∧ face M x ∉ vertices M A := by
  constructor
  · intro hx
    have m := ((vert _).mp hx).resolve_left u
    have b := h.joint (a.shared _ m) (by simpa using t)
    exact u (by simpa using a.right _ m b)
  · intro hx
    have m := ((vert _).mp hx).resolve_right (by simpa using u)
    exact u (by simpa using a.left _ m (h.joint t (a.shared _ m)))
theorem Arc.exceptional (a : Arc M f A) (h : Local M) (big : 3 ≤ A.card)
    (lim : (orbit (face M) f).card ≤ 6) (hx : x ∈ orbit (face M) f)
    (t : Shared M x) (u : x ∉ A) :
    A.card = 3 ∧ (orbit (face M) f).card = 6 ∧
    orbit (face M) f \ vertices M A = {x,face M x} ∧
    degree M x = 3 ∧ degree M (face M x) = 3 := by
  have fx := orb.mpr ((orb.mp hx).trans (step _ _))
  obtain ⟨l,r⟩ := a.free h t u
  have sub : ({x, face M x} : Finset _) ⊆ orbit (face M) f \ vertices M A := by
    simp [Finset.insert_subset_iff,hx,fx,l,r]
  have eq := (Finset.eq_of_subset_of_card_le sub
    (by rw [Finset.card_pair (h.next_ne x).symm]; exact a.room big lim)).symm
  have pair := congrArg Finset.card eq
  rw [Finset.card_pair (h.next_ne x).symm, Finset.card_sdiff] at pair
  have sa : A ⊆ vertices M A ∩ orbit (face M) f :=
    Finset.subset_inter Finset.subset_union_left a.sub
  obtain ⟨z,hz,out⟩ := a.stop
  have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sa).mpr
    ⟨face M z,Finset.mem_inter.mpr ⟨(vert _).mpr (Or.inr (by simpa using hz)),
      orb.mpr ((orb.mp (a.sub hz)).trans (step _ _))⟩,out⟩)
  refine ⟨by omega,by omega,eq,?_,?_⟩
  · refine (h.deg x).resolve_right fun d => ?_
    have m := (a.free h (h.back t d) (fun v => l ((vert _).mpr (.inr v)))).1
    have j : (face M).symm x ∈ orbit (face M) f \ vertices M A :=
      Finset.mem_sdiff.mpr ⟨orb.mpr (sameCycle_symm_apply_right.mpr (orb.mp hx)),m⟩
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at j
    rcases j with p|p
    · exact h.next_ne x ((face M).symm_apply_eq.mp p).symm
    · exact h.two_ne x ((face M).symm_apply_eq.mp p).symm
  · refine (h.deg _).resolve_right fun d => ?_
    have m := (a.free h (h.fwd t d) (fun v => r ((vert _).mpr (.inl v)))).2
    have j := Finset.mem_sdiff.mpr ⟨orb.mpr ((orb.mp fx).trans (step _ _)),m⟩
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at j
    exact (j.resolve_left (h.two_ne x)) |> h.next_ne _
def Guard (M : MapData) (s : Dart M) :=
  ∀ y ∈ outside M, degree M y = 3 → degree M (face M y) = 3 →
    M.turn.SameCycle y s ∨ M.turn.SameCycle (face M y) s
theorem Arc.exact_edges (a : Arc M f A) (h : Local M) (big : 3 ≤ A.card)
    (lim : (orbit (face M) f).card ≤ 6)
    {s : Dart M} (hs : s ∈ vertices M A) (g : Guard M s)
    (hx : x ∈ orbit (face M) f) : Shared M x ↔ x ∈ A := by
  refine ⟨fun t => ?_,a.shared x⟩
  by_contra u
  obtain ⟨_,_,_,dx,dy⟩ := a.exceptional h big lim hx t u
  have p := tailFlip x
  have q := tailFlip (M.flip x)
  rw [h.inv] at q
  have hf : s ∈ orbit (face M) f := by
    rcases Finset.mem_union.mp hs with e|e
    · exact a.sub e
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp e
    exact orb.mpr ((orb.mp (a.sub hz)).trans (step _ _))
  rcases g (M.flip x) t ((deg_eq p).trans dy) ((deg_eq q).symm.trans dx) with j|j
  · have e := h.faceSimple _ _ (((orb.mp hx).trans (step _ _)).symm.trans (orb.mp hf))
      (p.symm.trans j)
    exact (a.free h t u).2 (e.symm ▸ hs)
  · have e := h.faceSimple _ _ ((orb.mp hx).symm.trans (orb.mp hf)) (q.trans j)
    exact (a.free h t u).1 (e.symm ▸ hs)
theorem Arc.exact_vertices (a : Arc M f A) (h : Local M) (big : 3 ≤ A.card)
    (lim : (orbit (face M) f).card ≤ 6) (inner : f ∉ outside M)
    {s : Dart M} (hs : s ∈ vertices M A) (g : Guard M s)
    (hx : x ∈ orbit (face M) f) : OnRim M x ↔ x ∈ vertices M A := by
  rw [vert]
  have back := a.exact_edges h big lim hs g
    (orb.mpr (sameCycle_symm_apply_right.mpr (orb.mp hx)))
  rw [← a.exact_edges h big lim hs g hx, ← back]
  constructor
  · exact h.touch (fun e => inner (orb.mpr ((orb.mp e).trans (orb.mp hx).symm)))
  · rintro (t|t)
    · exact ⟨_,(h.shared_iff _).mp t,step _ _⟩
    · exact ⟨_,t,by simpa using (tailFlip ((face M).symm x)).symm⟩
end Rim
open Equiv Equiv.Perm
namespace Trace
variable {α β : Type} {p : Perm α} {q : Perm β} {S : α → Prop} {T : β → Prop}
  {x y z : α}
inductive Jump (p : Perm α) (S : α → Prop) : α → α → Prop where
| hit {a} : S (p a) → Jump p S a (p a)
| skip {a b} : ¬ S (p a) → Jump p S (p a) b → Jump p S a b
theorem Jump.terminal (j : Jump p S x y) : S y := by
  induction j with
  | hit h => exact h
  | skip _ _ ih => exact ih
theorem Jump.unique (j : Jump p S x y) (k : Jump p S x z) : y = z := by
  induction j with
  | hit h =>
    cases k with
    | hit => rfl
    | skip e => exact (e h).elim
  | skip h _ ih =>
    cases k with
    | hit e => exact (h e).elim
    | skip _ k => exact ih k
theorem Jump.drop (j : Jump p S x y) (e : ¬ S (p x)) : Jump p S (p x) y := by
  cases j with
  | hit k => exact (e k).elim
  | skip _ k => exact k
theorem Jump.cycle (j : Jump p S x y) : p.SameCycle x y := by
  induction j with
  | hit => exact sameCycle_apply_right.mpr SameCycle.rfl
  | skip _ _ ih => exact sameCycle_apply_left.mp ih
theorem Jump.addLast (j : Jump p S x y) {U : α → Prop}
    (sub : ∀ a, U a → S a) (m : ¬ U y) (k : Jump p U y z) : Jump p U x z := by
  induction j with
  | hit => exact .skip m k
  | skip h _ ih => exact .skip (fun t => h (sub _ t)) (ih m k)
theorem Jump.restrict (j : Jump p S x y) {U : α → Prop}
    (sub : ∀ a, U a → S a) (m : U y) : Jump p U x y := by
  induction j with
  | hit => exact .hit m
  | skip h _ ih => exact .skip (fun t => h (sub _ t)) (ih m)
theorem Jump.reverse (j : Jump p S x y) (h : S x) : Jump p.symm S y x := by
  suffices aux : ∀ a b, Jump p S a b → ∀ c, Jump p.symm S a c → ¬ S a →
      Jump p.symm S b c by
    cases j with
    | hit => simpa using (Jump.hit (p := p.symm) (S := S) (a := p x) (by simpa))
    | skip e r =>
      exact aux _ _ r x (by simpa using (Jump.hit (p := p.symm) (S := S) (a := p x)
        (by simpa using h))) e
  intro a b r
  induction r with
  | hit =>
    intro c u v
    exact .skip (by simpa) (by simpa)
  | skip e _ ih =>
    intro c u v
    exact ih c (.skip (by simpa) (by simpa)) e
theorem Jump.map (j : Jump p S x y) (f : α → β)
    (c : ∀ a, f (p a) = q (f a)) (e : ∀ a, T (f a) ↔ S a) :
    Jump q T (f x) (f y) := by
  induction j with
  | hit h => rw [c]; exact .hit (by rw [← c]; exact (e _).mpr h)
  | skip h _ ih => exact .skip (by rw [← c,e]; exact h) (by rwa [← c])
variable [Finite α]
theorem exists_jump (p : Perm α) (s : S x) : ∃ y, Jump p S x y := by
  suffices aux : ∀ n : ℕ, ∀ a, S ((p ^ (n+1)) a) → ∃ y, Jump p S a y by
    apply aux (orderOf p - 1) x
    rw [Nat.sub_add_cancel (orderOf_pos p),pow_orderOf_eq_one]
    exact s
  intro n
  induction n with
  | zero =>
    intro a t
    rw [pow_one] at t
    exact ⟨_,.hit t⟩
  | succ n ih =>
    intro a t
    by_cases e : S (p a)
    · exact ⟨_,.hit e⟩
    rw [pow_succ,Equiv.Perm.mul_apply] at t
    obtain ⟨y,r⟩ := ih _ t
    exact ⟨_,.skip e r⟩
noncomputable def next (p : Perm α) (S : α → Prop) (u : Subtype S) : Subtype S :=
  ⟨(exists_jump p u.property).choose, (exists_jump p u.property).choose_spec.terminal⟩
theorem spec (p : Perm α) (S : α → Prop) (u : Subtype S) :
    Jump p S u.val (next p S u).val := (exists_jump p u.property).choose_spec
noncomputable def cut (p : Perm α) (S : α → Prop) : Perm (Subtype S) where
  toFun := next p S
  invFun := next p.symm S
  left_inv u := Subtype.ext ((spec p.symm S _).unique ((spec p S u).reverse u.property))
  right_inv u := Subtype.ext ((spec p S _).unique ((spec p.symm S u).reverse u.property))
theorem cut_spec (p : Perm α) (S : α → Prop) (u : Subtype S) :
    Jump p S u.val (cut p S u).val := spec _ _ _
theorem equivariant [Finite β] (f : α → β)
    (c : ∀ a, f (p a) = q (f a)) (e : ∀ a, T (f a) ↔ S a) (a : Subtype S) :
    f (cut p S a).val = (cut q T ⟨f a.val,(e a.val).mpr a.property⟩).val :=
  ((cut_spec _ _ _).map f c e).unique (cut_spec q T ⟨f a.val,(e a.val).mpr a.property⟩)
theorem cycles (a b : Subtype S) :
    (cut p S).SameCycle a b ↔ p.SameCycle a.val b.val := by
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact SameCycle.rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact ih.trans (cut_spec _ _ _).cycle
  · intro h
    have aux : ∀ n : ℕ, ∀ d : α, ∀ u : Subtype S, Jump p S d u.val →
        (p ^ (n+1)) d = b.val → (cut p S).SameCycle u b := by
      intro n
      induction n with
      | zero =>
        intro d u j t
        rw [pow_one] at t
        have e := j.unique (.hit (by rw [t]; exact b.property))
        exact (Subtype.ext (e.trans t)).sameCycle _
      | succ n ih =>
        intro d u j t
        rw [pow_succ,Equiv.Perm.mul_apply] at t
        by_cases e : S (p d)
        · have r := j.unique (.hit e)
          rw [← r] at t
          exact sameCycle_apply_left.mp (ih _ _ (cut_spec p S u) t)
        · exact ih _ _ (j.drop e) t
    obtain ⟨n,eq⟩ := h.exists_nat_pow_eq
    cases n with
    | zero => exact (Subtype.ext (show a.val = b.val from eq)).sameCycle _
    | succ n => exact sameCycle_apply_left.mp (aux n _ _ (cut_spec p S a) eq)
end Trace
open Equiv Equiv.Perm
namespace Trace
variable {α : Type} {p r : Perm α} {S : α → Prop} {x y z : α}
theorem Jump.transfer (j : Jump p S x y)
    (off : ∀ d, ¬ S d → p d = r d) (e : p x = r z) : Jump r S z y := by
  induction j generalizing z with
  | hit t =>
    rw [e] at t ⊢
    exact .hit t
  | skip h _ ih =>
    exact .skip (by rwa [← e]) (ih (by rw [← e]; exact off _ h))
variable [Finite α]
theorem unique_from_erased (same : cut p S = cut r S)
    (off : ∀ d, ¬ S d → p d = r d) : p = r := by
  ext d
  by_cases t : S d
  · obtain ⟨u,e⟩ := r.surjective (p d)
    have b : S u := by
      by_contra h
      exact h ((p.injective ((off _ h).trans e)).symm ▸ t)
    have a := ((cut_spec p S ⟨d,t⟩).transfer off e.symm).unique (cut_spec r S ⟨u,b⟩)
    rw [same] at a
    have k : d = u := congrArg Subtype.val ((cut r S).injective (Subtype.ext a))
    exact e.symm.trans (congrArg r k.symm)
  exact off d t
end Trace
open Equiv Equiv.Perm OMA.S_oeis_a197988 Rim
namespace Surgery
variable {α β : Type} [Finite α]
theorem transport {p : Perm α} {q : Perm β} (e : α → β)
    (h : ∀ x, e (p x) = q (e x)) {x y : α} (c : p.SameCycle x y) :
    q.SameCycle (e x) (e y) := by
  obtain ⟨n,rfl⟩ := c.exists_nat_pow_eq
  clear c
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih => rw [pow_succ',Perm.mul_apply,h]; exact sameCycle_apply_right.mpr ih
variable {M N : MapData} {w : List ℕ}
structure Keep (M : MapData) where
  S : Dart M → Prop
  stable : ∀ x, S (M.flip x) ↔ S x
  n : ℕ
  e : Subtype S ≃ Fin n
  root : Subtype S
noncomputable def number (M : MapData) (S : Dart M → Prop)
    (h : ∀ d, S (M.flip d) ↔ S d) (d : Subtype S) : Keep M :=
  by
    letI := Fintype.ofFinite (Subtype S)
    exact ⟨S,h,_,Fintype.equivFin _,d⟩
namespace Keep
variable (K : Keep M)
noncomputable def small : MapData where
  size := K.n
  flip := K.e.permCongr (M.flip.subtypePerm K.stable)
  turn := K.e.permCongr (Trace.cut M.turn K.S)
  root := K.e K.root
def old (x : Dart K.small) : Dart M := (K.e.symm x).val
theorem inj : Function.Injective K.old :=
  fun _ _ h => K.e.symm.injective (Subtype.ext h)
theorem flip (x : Dart K.small) :
    K.old (K.small.flip x) = M.flip (K.old x) := by
  change (K.e.symm (K.e ((M.flip.subtypePerm K.stable) (K.e.symm x)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl
theorem turn (x : Dart K.small) :
    K.e.symm (K.small.turn x) = Trace.cut M.turn K.S (K.e.symm x) :=
  K.e.symm_apply_apply _
theorem step_turn (x : Subtype K.S) :
    K.e (Trace.cut M.turn K.S x) = K.small.turn (K.e x) := by
  change _ = K.e (Trace.cut M.turn K.S (K.e.symm (K.e x)))
  rw [Equiv.symm_apply_apply]
theorem vertex (x y : Dart K.small) :
    K.small.turn.SameCycle x y ↔ M.turn.SameCycle (K.old x) (K.old y) := by
  change _ ↔ M.turn.SameCycle (K.e.symm x).val (K.e.symm y).val
  rw [← Trace.cycles]
  refine ⟨transport K.e.symm K.turn,fun h => ?_⟩
  have t := transport K.e K.step_turn h
  have ex : K.e (K.e.symm x) = x := K.e.apply_symm_apply x
  have ey : K.e (K.e.symm y) = y := K.e.apply_symm_apply y
  exact (ex.symm.sameCycle K.small.turn).trans (t.trans (ey.sameCycle _))
theorem follow (x : Dart K.small) (h : K.S (face M (K.old x))) :
    K.old (face K.small x) = face M (K.old x) := by
  change (K.e.symm (K.small.turn (K.small.flip x))).val = _
  rw [K.turn]
  have e : face M (K.old x) = M.turn (K.e.symm (K.small.flip x)).val :=
    congrArg M.turn (K.flip x).symm
  rw [e] at h ⊢
  exact (Trace.cut_spec _ _ _).unique (.hit h)
end Keep
namespace Keep
variable (K : Keep M) (L : Keep N) (h : Dart M ≃ Dart N)
    (a : ∀ x, K.S x ↔ L.S (h x))
theorem old_root : K.old K.small.root = K.root.val := congrArg Subtype.val
  (K.e.symm_apply_apply K.root)
end Keep
end Surgery
open Equiv Equiv.Perm OMA.S_oeis_a197988 Rim
namespace Surgery
variable {α : Type} {p q : Perm α} {xs : List α} {x : α}
variable {M : MapData} {f : Dart M} {A : Finset (Dart M)}
def ErasedDart (M : MapData) (A : Finset (Dart M)) (d : Dart M) := d ∈ A ∨ M.flip d ∈ A
theorem flip_closed (h : Local M) (A : Finset (Dart M)) (d : Dart M) :
    ¬ ErasedDart M A (M.flip d) ↔ ¬ ErasedDart M A d := by
  unfold ErasedDart
  rw [h.inv,or_comm]
theorem two_erased (h : Local M) (a : Arc M f A) (d : Dart M)
    (u : ErasedDart M A d) (v : ErasedDart M A (M.turn d)) :
    M.turn (M.turn d) = d := by
  have of1 : ∀ z ∈ A, z ∈ orbit (face M) f := fun _ m => a.sub m
  have of2 : ∀ z, M.flip z ∈ A → z ∈ outside M := by
    intro z hz
    have t := a.shared _ hz
    unfold Shared at t
    rwa [h.inv] at t
  rcases u with l|l <;> rcases v with r|r
  · exact (h.move d (h.faceSimple _ _
      ((orb.mp (of1 _ r)).symm.trans (orb.mp (of1 _ l))) (step _ _).symm)).elim
  · have j := orb.mp (of1 _ r)
    have b := j.trans (step _ _)
    rw [show face M (M.flip (M.turn d)) = M.turn (M.turn d) by
      change M.turn (M.flip (M.flip _)) = _; rw [h.inv]] at b
    exact h.faceSimple _ _ (b.symm.trans (orb.mp (of1 _ l)))
      ((step _ _).trans (step _ _)).symm
  · have b := (h.shared_iff _).mp (a.shared _ r)
    exact h.faceSimple _ _ ((orb.mp b).symm.trans (orb.mp (of2 _ l)))
      ((step _ _).trans (step _ _)).symm
  · exact (h.move d (h.faceSimple _ _
      ((orb.mp (of2 _ r)).symm.trans (orb.mp (of2 _ l))) (step _ _).symm)).elim
theorem splice (h : Local M) (a : Arc M f A) (K : Keep M)
    (kept : ∀ d, K.S d ↔ ¬ ErasedDart M A d) (x : Dart K.small)
    (hit : ErasedDart M A (face M (K.old x))) :
    K.old (face K.small x) = face M (M.flip (face M (K.old x))) := by
  let z := K.e.symm (K.small.flip x)
  have e : face M (K.old x) = M.turn z.val := congrArg M.turn (K.flip x).symm
  rw [e] at hit ⊢
  have ok : K.S (M.turn (M.turn z.val)) := by
    apply (kept _).mpr
    intro bad
    have c := M.turn.injective (two_erased h a (M.turn z.val) hit bad)
    exact (kept _).mp z.property (c ▸ bad)
  have eq : face M (M.flip (M.turn z.val)) = M.turn (M.turn z.val) := by
    change M.turn (M.flip (M.flip _)) = _
    rw [h.inv]
  rw [eq]
  change (K.e.symm (K.small.turn (K.small.flip x))).val = _
  rw [K.turn]
  exact (Trace.cut_spec _ _ z).unique
    (.skip (fun m => (kept _).mp m hit) (.hit ok))
end Surgery
open Equiv Equiv.Perm OMA.S_oeis_a197988 Rim
namespace Surgery
variable {α : Type} {p : Perm α} {a b x z : α} {l : List α}
end Surgery
end
section
open OMA.S_oeis_a197988 Equiv.Perm Relation
namespace Disk
abbrev D (M : MapData) := Fin M.size
abbrev Connected (M : MapData) := ∀ d e, ReflTransGen (adjacent M) d e
abbrev Stable (M : MapData) := ∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
    ReflTransGen (avoiding M v) d e
abbrev SimpleFaces (M : MapData) :=
  ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d=e
variable {M : MapData}
theorem next (x : D M) : M.turn.SameCycle (M.flip x) (face M x) :=
  sameCycle_apply_right.mpr SameCycle.rfl
theorem bypass (simple : SimpleFaces M)
    {v a x : D M} (va : M.turn.SameCycle v a) (f : (face M).SameCycle a x)
    (vx : ¬ M.turn.SameCycle v x) :
    ReflTransGen (avoiding M v) (M.flip a) x := by
  obtain ⟨i,lo,hi,rfl⟩ := SameCycle.exists_pow_eq _ f
  clear f lo hi
  induction i with
  | zero => exact (vx va).elim
  | succ i ih =>
    rw [pow_succ',mul_apply] at vx ⊢
    let y := ((face M)^i) a
    have step : M.turn.SameCycle (M.flip y) (face M y) := next y
    have hy : ¬ M.turn.SameCycle v (M.flip y) := fun h => vx (h.trans step)
    refine ReflTransGen.tail ?_ ⟨hy,vx,.inl step⟩
    by_cases vy : M.turn.SameCycle v y
    · have e : a=y := simple a y (sameCycle_pow_right.mpr SameCycle.rfl) (va.symm.trans vy)
      rw [e]
    · exact (ih vy).tail ⟨vy,hy,.inr rfl⟩
theorem around (iv : ∀ x, M.flip (M.flip x)=x) (simple : SimpleFaces M)
    (loop : ∀ x, ¬ M.turn.SameCycle x (M.flip x)) {v a x : D M}
    (va : M.turn.SameCycle v a) (vx : M.turn.SameCycle v x) :
    ReflTransGen (avoiding M v) (M.flip a) (M.flip x) := by
  obtain ⟨i,lo,hi,rfl⟩ := SameCycle.exists_pow_eq _ (vx.symm.trans va)
  clear va lo hi
  induction i with
  | zero => exact .refl
  | succ i ih =>
    rw [pow_succ',mul_apply]
    let y := (M.turn^i) x
    have h : M.turn.SameCycle v y := sameCycle_pow_right.mpr vx
    have e : face M (M.flip y) = M.turn y := by rw [face,mul_apply,iv]
    have f : (face M).SameCycle (M.turn y) (M.flip y) := by
      rw [←e]; exact (sameCycle_apply_right.mpr SameCycle.rfl).symm
    exact (bypass simple (sameCycle_apply_right.mpr h) f
      (fun k => loop y (h.symm.trans k))).trans ih
theorem twoConnected (iv : ∀ x, M.flip (M.flip x)=x)
    (loop : ∀ x, ¬ M.turn.SameCycle x (M.flip x))
    (conn : Connected M) (simple : SimpleFaces M) : Stable M := by
  classical
  intro v d e hd he
  let q (x : D M) := if M.turn.SameCycle v x then M.flip x else x
  have run {x y : D M} (w : ReflTransGen (adjacent M) x y) :
      ReflTransGen (avoiding M v) (q x) (q y) := by
    induction w with
    | refl => exact .refl
    | @tail s t _ st ih =>
      apply ih.trans
      dsimp only [q]
      rcases st with k|rfl
      · by_cases a : M.turn.SameCycle v s
        · rw [if_pos a,if_pos (a.trans k)]
          exact around iv simple loop a (a.trans k)
        · have b : ¬ M.turn.SameCycle v t := fun h => a (h.trans k.symm)
          rw [if_neg a,if_neg b]
          exact .single ⟨a,b,.inl k⟩
      · rw [iv]
        by_cases a : M.turn.SameCycle v s
        · have b : ¬ M.turn.SameCycle v (M.flip s) := fun h => loop s (a.symm.trans h)
          rw [if_pos a,if_neg b]
        · rw [if_neg a]
          split
          · exact .refl
          · rename_i h; exact .single ⟨a,h,.inr rfl⟩
  simpa only [q,if_neg hd,if_neg he] using run (conn d e)
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Relation
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
structure Bare (M : MapData) (K : Keep M) (f : D M) (A : Finset (D M)) : Prop where
  localData : Local M
  arc : Arc M f A
  inner : f ∉ outside M
  keep : ∀ d, K.S d ↔ ¬ ErasedDart M A d
structure Cut (M : MapData) (K : Keep M) (f : D M) (A : Finset (D M)) : Prop extends Bare M K f A where
  contact : ∀ x ∈ orbit (face M) f, OnRim M x → x ∈ vertices M A
def zone (M : MapData) (f x : D M) :=
  (face M).SameCycle f x ∨ (face M).SameCycle M.root x
variable {x y z : D M}
theorem zone_right (e : (face M).SameCycle x y) (a : zone M f x) : zone M f y :=
  a.imp (fun h => h.trans e) (fun h => h.trans e)
theorem atEdge (c : Bare M K f A) (h : ErasedDart M A x) : zone M f x := by
  rcases h with h|h
  · exact .inl (orb.mp (c.arc.sub h))
  · have k := c.arc.shared _ h
    unfold Shared at k; rw [c.localData.inv] at k
    exact .inr (orb.mp k)
theorem paired (c : Bare M K f A) (h : ErasedDart M A x) : ErasedDart M A (M.flip x) := by
  unfold ErasedDart; rw [c.localData.inv]; exact Or.symm h
theorem smallToOld (c : Bare M K f A) {u v : D K.small} (h : (face K.small).SameCycle u v) :
    (face M).SameCycle (K.old u) (K.old v) ∨ (zone M f (K.old u) ∧ zone M f (K.old v)) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact .inl SameCycle.rfl
  | succ n ih =>
    rw [pow_succ',mul_apply]
    let w := ((face K.small)^n) u
    by_cases g : ErasedDart M A (face M (K.old w))
    · have g₁ := zone_right (step _ _).symm (atEdge c g)
      have g₂ := zone_right (step _ _) (atEdge c (paired c g))
      change _ ∨ (_ ∧ zone M f (K.old (face K.small w)))
      right
      rw [splice c.localData c.arc K c.keep w g]
      exact ⟨ih.elim (fun h => zone_right h.symm g₁) And.left,g₂⟩
    · have e := K.follow w ((c.keep _).mpr g)
      have v : (face M).SameCycle (K.old w) (K.old (face K.small w)) := by
        rw [e]; exact step _ _
      exact ih.imp (fun h => h.trans v) (fun h => ⟨h.1,zone_right v h.2⟩)
theorem safe (c : Bare M K f A) (u : D K.small) : ¬ ErasedDart M A (K.old u) :=
  (c.keep _).mp (K.e.symm u).property
theorem disjoint (c : Cut M K f A) {u v : D K.small}
    (hu : (face M).SameCycle f (K.old u)) (hv : (face M).SameCycle M.root (K.old v))
    (h : M.turn.SameCycle (K.old u) (K.old v)) : False := by
  have k := c.contact _ (orb.mpr hu) ⟨_,orb.mpr hv,h⟩
  rcases (vert _).mp k with a|a
  · exact safe c.toBare u (.inl a)
  · let d := (face M).symm (K.old u)
    have he : (face M).SameCycle M.root (M.flip d) := orb.mp (c.arc.shared _ a)
    have he' : M.turn.SameCycle (M.flip d) (K.old u) := by
      simpa only [d,Equiv.apply_symm_apply] using tailFlip d
    have eq := c.localData.faceSimple _ _ (he.symm.trans hv) (he'.trans h)
    exact safe c.toBare v (.inr (by rw [← eq,c.localData.inv]; exact a))
theorem simpleAfter (c : Cut M K f A) : SimpleFaces K.small := by
  intro u v h k
  rw [K.vertex] at k
  apply K.inj
  rcases smallToOld c.toBare h with e|⟨a|a,b|b⟩
  · exact c.localData.faceSimple _ _ e k
  · exact c.localData.faceSimple _ _ (a.symm.trans b) k
  · exact (disjoint c a b k).elim
  · exact (disjoint c b a k.symm).elim
  · exact c.localData.faceSimple _ _ (a.symm.trans b) k
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Relation
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
structure Interval (M : MapData) (A : Finset (D M)) : Prop where
  first : ∀ x ∈ A, (face M).symm x ∉ A → ∀ y ∈ A, (face M).symm y ∉ A → x=y
  last : ∀ x ∈ A, face M x ∉ A → ∀ y ∈ A, face M y ∉ A → x=y
def Bad (K : Keep M) (x : D K.small) := ¬ K.S (face M (K.old x))
variable {x y : D K.small}
theorem fromOut (c : Bare M K f A) {u : D M} (h : M.flip u ∈ A) :
    (face M).SameCycle M.root u := by
  have g := c.arc.shared _ h
  unfold Shared at g
  rw [c.localData.inv] at g
  exact orb.mp g
theorem separate (c : Bare M K f A) {u v : D M} (a : u ∈ A) (b : M.flip v ∈ A)
    (k : (face M).SameCycle u v) : False :=
  c.inner (orb.mpr ((fromOut c b).trans ((orb.mp (c.arc.sub a)).trans k).symm))
theorem endOutside (c : Bare M K f A)
    (b : M.flip (face M (K.old x)) ∈ A) :
    face M (M.flip (face M (K.old x))) ∉ A := by
  intro h
  let u := M.flip (face M (K.old x))
  have t : M.turn.SameCycle (M.flip u) (M.turn (face M u)) :=
    (tailFlip u).trans (step _ _)
  have k := c.localData.faceSimple _ _ ((orb.mp (c.arc.shared _ b)).symm.trans
    (orb.mp ((c.localData.shared_iff _).mp (c.arc.shared _ h)))) t
  have e : K.old x = M.flip (face M u) := by
    apply (face M).injective
    rw [face,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,c.localData.inv]
    have d : M.flip u = face M (K.old x) := c.localData.inv _
    exact d.symm.trans k
  exact safe c x (.inr (by rw [e,c.localData.inv]; exact h))
theorem uniqueBad (c : Bare M K f A) (a : Interval M A)
    (h : (face M).SameCycle (K.old x) (K.old y)) (bx : Bad K x) (by' : Bad K y) : x=y := by
  have p : ErasedDart M A (face M (K.old x)) := by
    by_contra k; exact bx ((c.keep _).mpr k)
  have q : ErasedDart M A (face M (K.old y)) := by
    by_contra k; exact by' ((c.keep _).mpr k)
  have k := (step _ _).symm.trans (h.trans (step _ _))
  apply K.inj; apply (face M).injective
  rcases p with p|p <;> rcases q with q|q
  · apply a.first _ p _ _ q
    · rw [Equiv.symm_apply_apply]; exact fun e => safe c y (.inl e)
    · rw [Equiv.symm_apply_apply]; exact fun e => safe c x (.inl e)
  · exact (separate c p q k).elim
  · exact (separate c q p k.symm).elim
  · exact M.flip.injective (a.last _ p (endOutside c p) _ q (endOutside c q))
theorem followUntil {d : D M} (h : (face M).SameCycle (K.old x) d) :
    ∃ y, (face K.small).SameCycle x y ∧ (face M).SameCycle (K.old x) (K.old y) ∧
       (K.old y=d ∨ Bad K y) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ⟨x,SameCycle.rfl,SameCycle.rfl,.inl rfl⟩
  | succ n ih =>
    rw [pow_succ',mul_apply]
    obtain ⟨y,e,p,t⟩ := ih
    by_cases b : Bad K y
    · exact ⟨y,e,p,.inr b⟩
    have u := K.follow y (not_not.mp b)
    refine ⟨face K.small y,e.trans (step _ _),?_, .inl ?_⟩
    · rw [u]; exact p.trans (step _ _)
    · rw [u,t.resolve_right b]
theorem oldToSmall (c : Bare M K f A) (a : Interval M A)
    (h : (face M).SameCycle (K.old x) (K.old y)) : (face K.small).SameCycle x y := by
  obtain ⟨u,ex,fx,eu|bu⟩ := followUntil h
  · exact (K.inj eu) ▸ ex
  obtain ⟨v,ey,fy,ev|bv⟩ := followUntil h.symm
  · exact ((K.inj ev) ▸ ey.symm : (face K.small).SameCycle x y)
  have eq := uniqueBad c a (fx.symm.trans (h.trans fy)) bu bv
  exact ex.trans (eq ▸ ey.symm)
theorem oldExists {d : D M} (s : K.S d) : ∃ x, K.old x=d := by
  refine ⟨K.e ⟨d,s⟩,?_⟩
  change (K.e.symm (K.e ⟨d,s⟩)).val=d
  rw [Equiv.symm_apply_apply]
theorem cross (c : Bare M K f A) :
    ∃ x, (face M).SameCycle f (K.old x) ∧
      (face M).SameCycle M.root (K.old (face K.small x)) := by
  obtain ⟨z,hz,e⟩ := c.arc.stop
  have h := (orb.mp (c.arc.sub hz)).trans (step _ _)
  have ks : K.S (face M z) := (c.keep _).mpr (by
    rintro (l|l)
    · exact e l
    · exact separate c hz l (step _ _))
  obtain ⟨v,hv⟩ := oldExists ks
  have j := h.trans (hv.symm.sameCycle _)
  obtain ⟨u,_,r,t⟩ := followUntil (j.symm.trans (orb.mp (c.arc.sub hz)))
  have bb : Bad K u := t.resolve_left (fun b => safe c u (.inl (b.symm ▸ hz)))
  have g : ErasedDart M A (face M (K.old u)) := by by_contra k; exact bb ((c.keep _).mpr k)
  refine ⟨u,j.trans r,?_⟩
  rw [splice c.localData c.arc K c.keep u g]
  rcases g with g|g
  · exact (orb.mp (c.arc.shared _ g)).trans (step _ _)
  · exact (separate c hz g ((orb.mp (c.arc.sub hz)).symm.trans
      ((j.trans r).trans (step _ _)))).elim
theorem merged (c : Bare M K f A) (a : Interval M A)
    (p : zone M f (K.old x)) (q : zone M f (K.old y)) :
    (face K.small).SameCycle x y := by
  obtain ⟨u,i,o⟩ := cross c
  have all {v : D K.small} (k : zone M f (K.old v)) : (face K.small).SameCycle u v := by
    rcases k with k|k
    · exact oldToSmall c a (i.symm.trans k)
    · exact (step _ _).trans (oldToSmall c a (o.symm.trans k))
  exact (all p).symm.trans (all q)
theorem faceCriterion (c : Bare M K f A) (a : Interval M A) :
    (face K.small).SameCycle x y ↔ (face M).SameCycle (K.old x) (K.old y) ∨
      (zone M f (K.old x) ∧ zone M f (K.old y)) :=
  ⟨smallToOld c,fun h => h.elim (oldToSmall c a) (fun t => merged c a t.1 t.2)⟩
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Relation
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
theorem facialWalk {x y : D M} (h : (face M).SameCycle x y) :
    ReflTransGen (adjacent M) x y := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [pow_succ',mul_apply]
    exact (ih.tail (.inr rfl)).tail (.inl (tailFlip _))
theorem connectedAfter (c : Cut M K f A) (a : Interval M A)
    (conn : Connected M) : Connected K.small := by
  classical
  obtain ⟨u,g,_⟩ := cross c.toBare
  let q (d : D M) := if e : K.S d then (oldExists e).choose else u
  have keep {d : D M} (e : K.S d) : K.old (q d)=d := by
    unfold q; rw [dif_pos e]; exact (oldExists e).choose_spec
  have drop {d : D M} (e : ¬K.S d) : q d=u := by unfold q; rw [dif_neg e]
  have bad {d : D M} (e : ¬K.S d) : zone M f d := by
    apply atEdge c.toBare
    by_contra h; exact e ((c.keep d).mpr h)
  have carry {d : D M} (h : zone M f d) : zone M f (K.old (q d)) := by
    by_cases e : K.S d
    · rwa [keep e]
    · rw [drop e]; exact .inl g
  have facewalk {d e : D M} (h : (face M).SameCycle d e) :
      ReflTransGen (adjacent K.small) (q d) (q e) := by
    apply facialWalk
    by_cases j : K.S d ∧ K.S e
    · apply oldToSmall c.toBare a; rwa [keep j.1,keep j.2]
    · have v : zone M f d := by
        by_cases k : K.S d
        · exact zone_right h.symm (bad (fun l => j ⟨k,l⟩))
        · exact bad k
      exact merged c.toBare a (carry v) (carry (zone_right h v))
  have edgewalk (d : D M) : ReflTransGen (adjacent K.small) (q d) (q (M.flip d)) := by
    by_cases e : K.S d
    · refine .single (.inr (K.inj ?_))
      rw [K.flip,keep e,keep ((K.stable _).mpr e)]
    · rw [drop e,drop (fun m => e ((K.stable d).mp m))]
  have vertexwalk {d e : D M} (h : M.turn.SameCycle d e) :
      ReflTransGen (adjacent K.small) (q d) (q e) := by
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact .refl
    | succ n ih =>
      rw [pow_succ',mul_apply]
      refine (ih.trans (edgewalk _)).trans (facewalk ?_)
      have e := step (face M) (M.flip ((M.turn^n) d))
      rwa [face,mul_apply,c.localData.inv] at e
  have walk {d e : D M} (h : ReflTransGen (adjacent M) d e) :
      ReflTransGen (adjacent K.small) (q d) (q e) := by
    induction h with
    | refl => exact .refl
    | tail _ k ih =>
      rcases k with k|rfl
      · exact ih.trans (vertexwalk k)
      · exact ih.trans (edgewalk _)
  have fixed (x : D K.small) : q (K.old x)=x := K.inj (keep (K.e.symm x).property)
  intro x y
  simpa only [fixed] using walk (conn (K.old x) (K.old y))
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : Equiv.Perm (D M)} {x y : D M}
theorem memOrb {k : ℕ} (r : Equiv.Perm (Fin k)) (x : Fin k) : x ∈ orbit r x :=
  orb.mpr SameCycle.rfl
theorem eqOrb {k : ℕ} {r : Equiv.Perm (Fin k)} {u v : Fin k} :
    orbit r u = orbit r v ↔ r.SameCycle u v :=
  ⟨fun e => orb.mp (e.symm ▸ memOrb r v : v ∈ orbit r u),sameOrb⟩
theorem memOrbs {k : ℕ} (r : Equiv.Perm (Fin k)) (x : Fin k) :
    orbit r x ∈ orbits r := mem_image.mpr ⟨x,mem_univ _,rfl⟩
theorem interior (M : MapData) (x : D M) :
    orbit (face M) x ∈ inside M ↔ x ∉ outside M := by
  rw [inside,mem_erase,and_iff_left (memOrbs _ _),ne_eq,eq_comm,outside,eqOrb,orb]
theorem inZone (x : D M) :
    orbit (face M) x ∈ (inside M).erase (orbit (face M) f) ↔ ¬zone M f x := by
  rw [mem_erase,interior,ne_eq,eq_comm,eqOrb,outside,orb,zone,not_or]
def Rooted (K : Keep M) (f : D M) := zone M f (K.old K.small.root)
theorem outsideAfter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (d : D K.small) : d ∈ outside K.small ↔ zone M f (K.old d) := by
  rw [outside,orb,faceCriterion c.toBare i]
  exact ⟨fun h => h.elim (fun k => zone_right k r) And.right,fun k => .inr ⟨r,k⟩⟩
theorem free (c : Cut M K f A) (e : ¬zone M f x) : K.S x := by
  exact (c.keep _).mpr (fun v => e (atEdge c.toBare v))
theorem imageFace (c : Cut M K f A) (i : Interval M A)
    {d : D K.small} (h : ¬zone M f (K.old d)) :
    (orbit (face K.small) d).image K.old = orbit (face M) (K.old d) := by
  ext y
  rw [mem_image,orb]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (smallToOld c.toBare (orb.mp hu)).resolve_right (fun k => h k.1)
  · intro k
    obtain ⟨u,rfl⟩ := oldExists (free c (fun e => h (zone_right k.symm e)))
    exact ⟨u,orb.mpr (oldToSmall c.toBare i k),rfl⟩
theorem mapInside (c : Cut M K f A) (i : Interval M A) (r : Rooted K f) :
    (inside K.small).image (Finset.image K.old) = (inside M).erase (orbit (face M) f) := by
  ext B
  rw [mem_image]
  constructor
  · rintro ⟨C,h,rfl⟩
    obtain ⟨d,_,rfl⟩ := mem_image.mp (mem_erase.mp h).2
    have g := (interior _ _).mp h
    rw [outsideAfter c i r] at g
    rw [imageFace c i g,inZone]
    exact g
  · intro h
    obtain ⟨d,_,rfl⟩ := mem_image.mp (mem_erase.mp (mem_erase.mp h).2).2
    have g := (inZone _).mp h
    obtain ⟨u,rfl⟩ := oldExists (free c g)
    refine ⟨orbit (face K.small) u,?_,imageFace c i g⟩
    rwa [interior,outsideAfter c i r]
theorem cardPush (K : Keep M) (s : Finset (Finset (D K.small))) :
    (s.image (Finset.image K.old)).card=s.card :=
  card_image_of_injective _ (Finset.image_injective K.inj)
theorem faceCount (c : Cut M K f A) (i : Interval M A) (r : Rooted K f) :
    (orbits (face K.small)).card + 1 = (orbits (face M)).card := by
  have e := cardPush K (inside K.small)
  rw [mapInside c i r] at e
  have h := card_erase_add_one ((interior M f).mpr c.inner)
  have a : (inside M).card+1=(orbits (face M)).card := card_erase_add_one (memOrbs _ _)
  have b : (inside K.small).card+1=(orbits (face K.small)).card := card_erase_add_one (memOrbs _ _)
  omega
theorem insideSizes (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (h : ∀ s ∈ inside M, s.card=5 ∨ s.card=6) :
    ∀ s ∈ inside K.small, s.card=5 ∨ s.card=6 := by
  intro s hs
  have e := mem_image_of_mem (Finset.image K.old) hs
  rw [mapInside c i r] at e
  have v := h _ (mem_erase.mp e).2
  rwa [card_image_of_injective _ K.inj] at v
theorem pentCount (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (hex : (orbit (face M) f).card=6) :
    ((inside K.small).filter (fun s => s.card=5)).card =
    ((inside M).filter (fun s => s.card=5)).card := by
  have e : ((inside K.small).filter (fun s => s.card=5)).image (Finset.image K.old) =
      (inside M).filter (fun s => s.card=5) := by
    ext s
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨a,b⟩ := mem_filter.mp ht
      have k := mem_image_of_mem (Finset.image K.old) a
      rw [mapInside c i r] at k
      exact ⟨(mem_erase.mp k).2,(card_image_of_injective _ K.inj).trans b⟩
    · rintro ⟨a,b⟩
      have k : s ∈ (inside M).erase (orbit (face M) f) :=
        mem_erase.mpr ⟨by intro t; rw [t,hex] at b; contradiction,a⟩
      rw [←mapInside c i r] at k
      obtain ⟨t,ht,rfl⟩ := mem_image.mp k
      rw [card_image_of_injective _ K.inj] at b
      exact ⟨t,mem_filter.mpr ⟨ht,b⟩,rfl⟩
  rw [←e,cardPush]
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
theorem darts (c : Cut M K f A) : K.small.size+2*A.card=M.size := by
  let U := A ∪ A.image M.flip
  have mem (x : D M) : x ∈ U ↔ ErasedDart M A x := by
    simp only [U,mem_union,mem_image,ErasedDart]
    exact or_congr_right ( ⟨by rintro ⟨y,h,rfl⟩; rwa [c.localData.inv],
      fun h => ⟨_,h,c.localData.inv _⟩⟩)
  have dis : Disjoint A (A.image M.flip) := by
    apply disjoint_left.mpr
    intro x h k
    obtain ⟨y,g,rfl⟩ := mem_image.mp k
    exact separate c.toBare h (by rw [c.localData.inv]; exact g) SameCycle.rfl
  have hu : U.card=2*A.card := by
    unfold U; rw [card_union_of_disjoint dis,card_image_of_injective _ M.flip.injective,two_mul]
  have h : (univ.image K.old) = univ \ U := by
    ext x
    rw [mem_image,mem_sdiff,and_iff_right (mem_univ _),mem]
    constructor
    · rintro ⟨d,_,rfl⟩; exact safe c.toBare d
    · intro a
      obtain ⟨d,g⟩ := oldExists ((c.keep _).mpr a)
      exact ⟨d,mem_univ _,g⟩
  have result := card_sdiff_add_card_eq_card (subset_univ U)
  rw [←h,hu,card_image_of_injective _ K.inj,card_univ,card_univ,Fintype.card_fin,
    Fintype.card_fin] at result
  exact result
def lost (M : MapData) (A : Finset (D M)) (b : D M) :=
  (A.erase b).image (fun x => orbit M.turn (M.flip x))
noncomputable def live (K : Keep M) := univ.image (fun x => orbit M.turn (K.old x))
variable {b : D M}
theorem liveCount (K : Keep M) : (live K).card = (orbits K.small.turn).card := by
  classical
  let trim (s : Finset (D M)) := univ.filter (fun d => K.old d ∈ s)
  have h (d : D K.small) : trim (orbit M.turn (K.old d)) = orbit K.small.turn d := by
    ext u
    simp only [trim,mem_filter,mem_univ,true_and,orb,K.vertex]
  have im : (live K).image trim = orbits K.small.turn := by
    unfold live orbits
    rw [image_image]; exact image_congr (fun d _ => h d)
  rw [←im,card_image_of_injOn]
  intro u a v b e
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  obtain ⟨y,_,rfl⟩ := mem_image.mp b
  rw [h,h,eqOrb,K.vertex] at e
  exact sameOrb e
theorem lostCount (c : Cut M K f A) (hb : b ∈ A) : (lost M A b).card + 1=A.card := by
  unfold lost
  rw [card_image_of_injOn]
  · exact card_erase_add_one hb
  intro x hx y hy e
  have h := (tailFlip x).symm.trans ((eqOrb.mp e).trans (tailFlip y))
  apply (face M).injective
  exact c.localData.faceSimple _ _
    (((orb.mp (c.arc.sub (mem_erase.mp hx).2)).trans (step _ _)).symm.trans
      ((orb.mp (c.arc.sub (mem_erase.mp hy).2)).trans (step _ _))) h
theorem offArc (c : Cut M K f A) {x : D M}
    (hx : (face M).SameCycle f x) (h : x ∉ A) : K.S x := by
  apply (c.keep _).mpr
  rintro (g|g)
  · exact h g
  · exact c.inner (orb.mpr ((fromOut c.toBare g).trans hx.symm))
theorem verticesSplit (c : Cut M K f A) (endB : face M b ∉ A) :
    orbits M.turn=live K ∪ lost M A b := by
  have live_of {x y : D M} (h : K.S y) (e : M.turn.SameCycle x y) :
      orbit M.turn x ∈ live K := by
    obtain ⟨d,rfl⟩ := oldExists h
    exact mem_image.mpr ⟨d,mem_univ _,sameOrb e.symm⟩
  ext s
  rw [mem_union]
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    by_cases k : K.S x
    · exact .inl (live_of k SameCycle.rfl)
    have a : ErasedDart M A x := by by_contra e; exact k ((c.keep _).mpr e)
    rcases a with a|a
    · let y := (face M).symm x
      have e : M.turn.SameCycle (M.flip y) x := by
        simpa only [y,Equiv.apply_symm_apply] using tailFlip y
      by_cases hy : y ∈ A
      · have ne : y≠b := by
          intro g; apply endB; rw [←g]; simpa only [y,Equiv.apply_symm_apply] using a
        exact .inr (mem_image.mpr ⟨y,mem_erase.mpr ⟨ne,hy⟩,sameOrb e⟩)
      · exact .inl (live_of ((K.stable _).mpr (offArc c
          (sameCycle_symm_apply_right.mpr (orb.mp (c.arc.sub a))) hy)) e.symm)
    · by_cases h : face M (M.flip x) ∈ A
      · have ne : M.flip x≠b := fun g => endB (g ▸ h)
        exact .inr (mem_image.mpr ⟨M.flip x,mem_erase.mpr ⟨ne,a⟩,by rw [c.localData.inv]⟩)
      · have e := tailFlip (M.flip x)
        rw [c.localData.inv] at e
        exact .inl (live_of (offArc c ((orb.mp (c.arc.sub a)).trans (step _ _)) h) e)
  · rintro (h|h) <;> obtain ⟨x,_,rfl⟩ := mem_image.mp h <;> exact memOrbs _ _
theorem noLiveLost (c : Cut M K f A) (i : Interval M A) (hb : b ∈ A)
    (endB : face M b ∉ A) : Disjoint (live K) (lost M A b) := by
  apply disjoint_left.mpr
  intro s h g
  obtain ⟨d,_,rfl⟩ := mem_image.mp h
  obtain ⟨x,hx,e⟩ := mem_image.mp g
  obtain ⟨ne,ha⟩ := mem_erase.mp hx
  have t : face M x ∈ A := by by_contra l; exact ne (i.last _ ha l _ hb endB)
  have j := c.localData.joint (c.arc.shared _ ha) (c.arc.shared _ t)
  have k : orbit M.turn (M.flip x) = {M.flip x,face M x} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset (memOrb _ _) (singleton_subset_iff.mpr (orb.mpr (tailFlip _)))
    · have d2 : degree M (M.flip x) = 2 := (deg_eq (tailFlip x)).trans j
      rw [card_pair (show M.flip x ≠ face M x from (c.localData.move (M.flip x)).symm)]
      exact le_of_eq d2
  have m := orb.mpr (eqOrb.mp e)
  rw [k,mem_insert,mem_singleton] at m
  apply safe c.toBare d
  rcases m with v|v
  · right; rw [v,c.localData.inv]; exact ha
  · exact .inl (v.symm ▸ t)
theorem vertexCount (c : Cut M K f A) (i : Interval M A) :
    (orbits K.small.turn).card + A.card = (orbits M.turn).card + 1 := by
  obtain ⟨b,hb,v⟩ := c.arc.stop
  rw [verticesSplit c v,card_union_of_disjoint (noLiveLost c i hb v),liveCount,
    Nat.add_assoc,lostCount c hb]
abbrev Euler (M : MapData) :=
  (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2
theorem eulerAfter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (e : Euler M) : Euler K.small := by
  have dv := vertexCount c i
  have df := faceCount c i r
  have de := darts c
  unfold Euler at *
  omega
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {x y : D M} {d : D K.small}
abbrev Valence (M : MapData) :=
  ∀ v, degree M v = 3 ∨ (degree M v = 2 ∧ OnRim M v)
theorem bivalent (c : Cut M K f A) (e : ErasedDart M A x) (h : degree M x=2) :
    ErasedDart M A (M.turn x) := by
  rcases e with a|a
  · have p := (c.localData.ofTwo h (step M.turn x) (c.localData.move x).symm).2
    have k : M.flip (M.turn x) = (face M).symm x := by
      apply (face M).injective
      rw [Equiv.apply_symm_apply,face,mul_apply,c.localData.inv,p]
    right; rw [k]; exact c.arc.left _ a h
  · have g : face M (M.flip x) = M.turn x := by rw [face,mul_apply,c.localData.inv]
    left; rw [←g]
    exact c.arc.right _ a (by rw [g,←deg_eq (step _ _)]; exact h)
theorem cubic (c : Cut M K f A) (e : ErasedDart M A x) (k : M.turn.SameCycle x (K.old d)) :
    degree M x=3 := by
  rcases c.localData.deg x with h|h
  · exact h
  have ne : x ≠ K.old d := fun g => safe c.toBare d (g ▸ e)
  have u := (c.localData.ofTwo h k ne).1
  exact (safe c.toBare d (u ▸ bivalent c e h)).elim
theorem onlyOne (c : Cut M K f A) (e : ErasedDart M A x) (g : ErasedDart M A y)
    (k : M.turn.SameCycle x (K.old d)) (t : M.turn.SameCycle x y) : x=y := by
  have three := cubic c e k
  have both {u v : D M} (a : u ∈ A) (b : M.flip v ∈ A) (j : M.turn.SameCycle u v) :
      degree M u=2 := by
    have w := (orb.mp (c.arc.sub b)).trans (step _ _)
    have h : face M (M.flip v) = M.turn v := by rw [face,mul_apply,c.localData.inv]
    rw [h] at w
    have r := c.localData.faceSimple _ _ (w.symm.trans (orb.mp (c.arc.sub a)))
        ((step _ _).symm.trans j.symm)
    have s : face M (M.flip v) = u := h.trans r
    rw [←s]
    exact c.localData.joint (c.arc.shared _ b) (c.arc.shared _ (s.symm ▸ a))
  rcases e with e|e <;> rcases g with g|g
  · exact c.localData.faceSimple _ _ ((orb.mp (c.arc.sub e)).symm.trans (orb.mp (c.arc.sub g))) t
  · have := both e g t; omega
  · have := both g e t.symm; have := deg_eq t; omega
  · exact c.localData.faceSimple _ _ ((fromOut c.toBare e).symm.trans (fromOut c.toBare g)) t
theorem vertexImage (K : Keep M) (d : D K.small) (x : D M) :
    x ∈ (orbit K.small.turn d).image K.old ↔ M.turn.SameCycle (K.old d) x ∧ K.S x := by
  rw [mem_image]
  constructor
  · rintro ⟨u,h,rfl⟩
    exact ⟨(K.vertex _ _).mp (orb.mp h),(K.e.symm u).property⟩
  · rintro ⟨h,g⟩
    obtain ⟨u,rfl⟩ := oldExists g
    exact ⟨u,orb.mpr ((K.vertex _ _).mpr h),rfl⟩
theorem atEnd (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (e : ErasedDart M A x) (k : M.turn.SameCycle x (K.old d)) :
    degree M (K.old d)=3 ∧ degree K.small d=2 ∧ OnRim K.small d := by
  have h := cubic c e k
  have k3 := (deg_eq k).symm.trans h
  refine ⟨k3,?_,?_⟩
  · have a : (orbit K.small.turn d).image K.old = (orbit M.turn (K.old d)).erase x := by
      ext y
      rw [vertexImage,mem_erase,orb]
      constructor
      · rintro ⟨t,g⟩
        exact ⟨fun eq => (c.keep _).mp g (eq.symm ▸ e),t⟩
      · rintro ⟨ne,t⟩
        exact ⟨t,(c.keep _).mpr (fun v => ne (onlyOne c e v k (k.trans t)).symm)⟩
    have p := card_erase_add_one (orb.mpr k.symm)
    rw [←a,card_image_of_injective _ K.inj] at p
    unfold degree at *
    omega
  · have u : K.S (M.turn x) := (c.keep _).mpr (fun g =>
      c.localData.move _ (onlyOne c e g k (step _ _)).symm)
    obtain ⟨v,hv⟩ := oldExists u
    refine ⟨v,(outsideAfter c i r _).mpr ?_,(K.vertex _ _).mpr ?_⟩
    · rw [hv]
      have h' := zone_right (step _ _) (atEdge c.toBare (paired c.toBare e))
      rwa [face,mul_apply,c.localData.inv] at h'
    · rw [hv]; exact k.symm.trans (step _ _)
theorem valenceAfter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (v : Valence M) : Valence K.small := by
  intro d
  by_cases a : ∃ x, ErasedDart M A x ∧ M.turn.SameCycle x (K.old d)
  · obtain ⟨x,e,k⟩ := a
    exact .inr (atEnd c i r e k).2
  have all {x : D M} (t : M.turn.SameCycle (K.old d) x) : K.S x :=
    (c.keep _).mpr (fun g => a ⟨x,g,t.symm⟩)
  have s : (orbit K.small.turn d).image K.old = orbit M.turn (K.old d) := by
    ext x
    rw [vertexImage,orb]; exact ⟨And.left,fun t => ⟨t,all t⟩⟩
  have k := congrArg Finset.card s
  rw [card_image_of_injective _ K.inj] at k
  change degree K.small d = degree M (K.old d) at k
  rw [k]
  rcases v (K.old d) with h|⟨h,y,e,t⟩
  · exact .inl h
  obtain ⟨u,rfl⟩ := oldExists (all t)
  exact .inr ⟨h,u,(outsideAfter c i r u).mpr (.inr (orb.mp e)),(K.vertex _ _).mpr t⟩
theorem enough (h : Local M) : 3 ≤ (orbits M.turn).card := by
  let x := M.root
  let y := M.turn x
  have a : orbit M.turn x ≠ orbit M.turn (M.flip x) := fun e => h.loop _ (eqOrb.mp e)
  have b : orbit M.turn x ≠ orbit M.turn (M.flip y) :=
    fun e => h.loop y ((step _ _).symm.trans (eqOrb.mp e))
  have d : orbit M.turn (M.flip x) ≠ orbit M.turn (M.flip y) :=
    fun e => h.move x (h.simple _ _ (step _ _) (eqOrb.mp e)).symm
  have u := card_le_card (show {orbit M.turn x,orbit M.turn (M.flip x),orbit M.turn (M.flip y)}
      ⊆ orbits M.turn from by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨memOrbs _ _,memOrbs _ _,memOrbs _ _⟩)
  rw [card_insert_of_notMem (by simp [a,b]),card_pair d] at u
  exact u
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)} {p : ℕ} {w : List ℕ}
structure Proper (p : ℕ) (M : MapData) : Prop where
  basic : Local M
  conn : Connected M
  euler : Euler M
  valence : Valence M
  sizes : ∀ F ∈ inside M, F.card=5 ∨ F.card=6
  count : ((inside M).filter (fun F => F.card=5)).card=p
def Hit (M : MapData) :=
  ∃ d ∈ outside M, ∃ F ∈ inside M, F.card=5 ∧ M.flip d ∈ F
theorem fromPatch (h : IsPatch w M) : Proper 3 M ∧ Hit M := by
  have b := local_of_patch h
  obtain ⟨_,_,_,g,_,_,e,_,v,t,n,r,_⟩ := h
  exact ⟨⟨b,g,e,v,t,n⟩,r⟩
theorem toPatch (h : Proper 3 M) (r : Hit M) :
    IsPatch (boundaryWord M M.root) M := by
  have b := h.basic
  refine ⟨fun d => ⟨b.inv _,?_⟩,b.loop,b.simple,h.conn,enough b,
    twoConnected b.inv b.loop h.conn b.faceSimple,h.euler,b.faceSimple,
    h.valence,h.sizes,h.count,r,M.root,memOrb _ _,.inl rfl⟩
  intro e; exact b.loop d (e.symm.sameCycle _)
theorem properAfter (h : Proper p M) (c : Cut M K f A) (i : Interval M A)
    (r : Rooted K f) (hex : (orbit (face M) f).card=6) : Proper p K.small := by
  have v := valenceAfter c i r h.valence
  refine ⟨⟨?_,?_,?_,simpleAfter c,fun d => (v d).imp_right And.left⟩,
    connectedAfter c i h.conn,eulerAfter c i r h.euler,v,insideSizes c i r h.sizes,
    (pentCount c i r hex).trans h.count⟩
  · intro d; apply K.inj; rw [K.flip,K.flip,h.basic.inv]
  · intro d; rw [K.vertex,K.flip]; exact h.basic.loop _
  · intro d e j k; rw [K.vertex,K.flip,K.flip] at k
    exact K.inj (h.basic.simple _ _ ((K.vertex d e).mp j) k)
theorem hitAfter (hit : Hit M) (c : Cut M K f A) (i : Interval M A)
    (r : Rooted K f) (hex : (orbit (face M) f).card=6) : Hit K.small := by
  obtain ⟨d,hd,F,g,k,z⟩ := hit
  have v : F ∈ (inside M).erase (orbit (face M) f) :=
    mem_erase.mpr ⟨fun t => by rw [t,hex] at k; contradiction,g⟩
  rw [←mapInside c i r] at v
  obtain ⟨G,hG,rfl⟩ := mem_image.mp v
  rw [card_image_of_injective _ K.inj] at k
  obtain ⟨x,hx,ex⟩ := mem_image.mp z
  refine ⟨K.small.flip x,(outsideAfter c i r _).mpr (.inr ?_),G,hG,k,?_⟩
  · rw [K.flip,ex,c.localData.inv]; exact orb.mp hd
  · have eq : K.small.flip (K.small.flip x) = x := by
      apply K.inj; rw [K.flip,K.flip,c.localData.inv]
    rwa [eq]
theorem construct (h : Proper p M) (a : Arc M f A) (inner : f ∉ outside M)
    (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card)
    {s : D M} (hs : s ∈ vertices M A) (g : Guard M s) :
    ∃ K : Keep M, Cut M K f A ∧ Rooted K f := by
  obtain ⟨x,hx,k⟩ := a.stop
  have z := (orb.mp (a.sub hx)).trans (step _ _)
  have u : ¬ ErasedDart M A (face M x) := by
    rintro (l|l)
    · exact k l
    · have t := a.shared _ l
      unfold Shared at t; rw [h.basic.inv] at t
      exact inner (orb.mpr ((orb.mp t).trans z.symm))
  let K := number M (fun d => ¬ ErasedDart M A d) (flip_closed h.basic A) ⟨face M x,u⟩
  refine ⟨K,⟨⟨h.basic,a,inner,fun _ => Iff.rfl⟩,?_⟩,?_⟩
  · intro y hy
    exact (a.exact_vertices h.basic big hex.le inner hs g hy).mp
  · unfold Rooted; rw [K.old_root]; exact .inl z
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : ℕ} {d : D K.small}
theorem perimeter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f) :
    (outside K.small).card + 2*A.card = (outside M).card + (orbit (face M) f).card := by
  let U := (outside K.small).image K.old
  let V := A ∪ A.image M.flip
  have mem (x : D M) : x ∈ V ↔ ErasedDart M A x := by
    simp only [V,mem_union,mem_image,ErasedDart]
    exact or_congr_right ⟨by rintro ⟨y,h,rfl⟩; rwa [c.localData.inv],
      fun h => ⟨_,h,c.localData.inv _⟩⟩
  have duv : Disjoint U V := by
    apply disjoint_left.mpr
    intro x h e
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact safe c.toBare y ((mem _).mp e)
  have dv : Disjoint A (A.image M.flip) := by
    apply disjoint_left.mpr
    intro x h e
    obtain ⟨y,g,rfl⟩ := mem_image.mp e
    exact separate c.toBare h (by rw [c.localData.inv]; exact g) SameCycle.rfl
  have dz : Disjoint (outside M) (orbit (face M) f) := by
    exact disjoint_left.mpr fun x h k => c.inner (orb.mpr ((orb.mp h).trans (orb.mp k).symm))
  have e : U ∪ V = outside M ∪ orbit (face M) f := by
    ext x
    rw [mem_union,mem,mem_union,or_comm (a := x ∈ outside M),outside,orb,orb]
    change _ ↔ zone M f x
    constructor
    · rintro (k|k)
      · obtain ⟨y,h,rfl⟩ := mem_image.mp k
        exact (outsideAfter c i r y).mp h
      · exact atEdge c.toBare k
    · intro g
      by_cases h : ErasedDart M A x
      · exact .inr h
      obtain ⟨y,rfl⟩ := oldExists ((c.keep _).mpr h)
      exact .inl (mem_image.mpr ⟨_,(outsideAfter c i r y).mpr g,rfl⟩)
  have b := congrArg Finset.card e
  rw [card_union_of_disjoint duv,card_union_of_disjoint dz] at b
  unfold U V at b
  rw [card_image_of_injective _ K.inj,card_union_of_disjoint dv,
      card_image_of_injective _ M.flip.injective,←two_mul] at b
  exact b
theorem previous (c : Cut M K f A) (h : zone M f (K.old d)) :
    ErasedDart M A ((face M).symm (K.old d)) ↔
      ∃ x, ErasedDart M A x ∧ M.turn.SameCycle x (K.old d) := by
  constructor
  · intro e
    exact ⟨_,paired c.toBare e,by simpa using tailFlip ((face M).symm (K.old d))⟩
  · rintro ⟨x,a,t⟩
    rcases h with h|h
    · have b : OnRim M x := by
        rcases a with a|a
        · exact ⟨_,(c.localData.shared_iff _).mp (c.arc.shared _ a),step _ _⟩
        · exact ⟨_,orb.mpr (fromOut c.toBare a),SameCycle.rfl⟩
      obtain ⟨y,j,k⟩ := b
      have e := c.contact _ (orb.mpr h) ⟨_,j,t.symm.trans k⟩
      exact .inl (((vert _).mp e).resolve_left (fun u => safe c.toBare d (.inl u)))
    · rcases a with a|a
      · have u := orb.mp ((c.localData.shared_iff _).mp (c.arc.shared _ a))
        have e := c.localData.faceSimple _ _ (u.symm.trans h) ((step _ _).symm.trans t)
        have k : (face M).symm (K.old d) = M.flip x := by
          apply (face M).injective; rw [Equiv.apply_symm_apply,face,mul_apply,c.localData.inv,e]
        rw [k]; exact paired c.toBare (.inl a)
      · have e := c.localData.faceSimple _ _ ((fromOut c.toBare a).symm.trans h) t
        exact (safe c.toBare d (.inr (e ▸ a))).elim
open scoped Classical in
noncomputable def label (M : MapData) (A : Finset (D M)) (x : D M) :=
  if ErasedDart M A ((face M).symm x) then 2 else degree M x
open scoped Classical in
noncomputable def advance (M : MapData) (A : Finset (D M)) (x : D M) :=
  if ErasedDart M A (face M x) then face M (M.flip (face M x)) else face M x
theorem labelRule (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (h : d ∈ outside K.small) : degree K.small d = label M A (K.old d) := by
  unfold label
  split
  · rename_i k
    obtain ⟨x,e,t⟩ := (previous c ((outsideAfter c i r _).mp h)).mp k
    exact (atEnd c i r e t).2.1
  · rename_i k
    have a : (orbit K.small.turn d).image K.old = orbit M.turn (K.old d) := by
      ext x
      rw [vertexImage,orb]
      exact ⟨And.left,fun t => ⟨t,(c.keep _).mpr fun g =>
        k ((previous c ((outsideAfter c i r _).mp h)).mpr ⟨x,g,t.symm⟩)⟩⟩
    have t := congrArg Finset.card a
    rwa [card_image_of_injective _ K.inj] at t
theorem advanceRule (c : Cut M K f A) (d : D K.small) :
    K.old (face K.small d) = advance M A (K.old d) := by
  unfold advance; split
  · exact splice c.localData c.arc K c.keep d (by assumption)
  · exact K.follow d ((c.keep _).mpr (by assumption))
noncomputable def scan (M : MapData) (A : Finset (D M)) (d : D M) : List ℕ :=
  (List.range ((outside M).card+6-2*A.card)).map fun j =>
    label M A ((advance M A)^[j] d)
theorem wordAfter (c : Cut M K f A) (i : Interval M A) (r : Rooted K f)
    (hex : (orbit (face M) f).card=6) (h : d ∈ outside K.small) :
    boundaryWord K.small d = scan M A (K.old d) := by
  have e := perimeter c i r
  rw [hex] at e
  have l : (outside M).card+6-2*A.card=(outside K.small).card := by omega
  unfold boundaryWord scan; rw [l]
  apply List.map_congr_left
  intro j _
  have m : ((face K.small)^j) d ∈ outside K.small :=
    orb.mpr (sameCycle_pow_right.mpr (orb.mp h))
  rw [labelRule c i r m]
  apply congrArg (label M A)
  clear m
  have g (k : ℕ) : K.old (((face K.small)^k) d) = (advance M A)^[k] (K.old d) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',mul_apply,advanceRule c,ih,Function.iterate_succ_apply']
  exact g j
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : ℕ} {x y : D M}
structure Stretches (M : MapData) (A : Finset (D M)) (f x y : D M) : Prop where
  short : A.card<6
  room : A.card<(outside M).card
  here : (face M).SameCycle f x
  back : (face M).symm x ∈ A
  inner : ∀ j < 6-A.card, ¬ ErasedDart M A (((face M)^j) x)
  front : ((face M)^(6-A.card)) x ∈ A
  across : face M (M.flip (((face M)^(6-A.card)) x)) = y
  outer : ∀ j < (outside M).card-A.card, ¬ ErasedDart M A (((face M)^j) y)
theorem straight {l : ℕ} (h : ∀ j < l, ¬ ErasedDart M A (((face M)^j) x))
    (j : ℕ) (hj : j < l) : (advance M A)^[j] x = ((face M)^j) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have g := h _ hj
    rw [pow_succ',mul_apply] at g
    rw [Function.iterate_succ_apply',ih (by omega),pow_succ',mul_apply,advance,if_neg g]
theorem crossStep (t : Stretches M A f x y) :
    (advance M A)^[6-A.card] x = y := by
  have h := t.short
  have e : 6-A.card=5-A.card+1 := by omega
  have g := t.front
  have a := t.across
  rw [e,pow_succ',mul_apply] at g a
  rw [e,Function.iterate_succ_apply',straight t.inner _ (by omega),advance]
  split
  · exact a
  · rename_i hh; exact (hh (.inl g)).elim
theorem stretchLabel (t : Stretches M A f x y) (h : Proper p M)
    (c : Cut M K f A) (j : ℕ) (hj : j+1<6-A.card) :
    label M A ((advance M A)^[j+1] x) = 3 := by
  have g := t.inner _ hj
  have v := t.inner j (by omega)
  rw [straight t.inner _ hj]
  have d : (face M).SameCycle f (((face M)^(j+1)) x) := sameCycle_pow_right.mpr t.here
  have b : ¬ ErasedDart M A ((face M).symm (((face M)^(j+1)) x)) := by
    rwa [pow_succ',mul_apply,Equiv.symm_apply_apply]
  rw [label,if_neg b]
  rcases h.valence (((face M)^(j+1)) x) with a|a
  · exact a
  have u := c.contact _ (orb.mpr d) a.2
  exact (b (.inl (((vert _).mp u).resolve_left (fun k => g (.inl k))))).elim
theorem outsideLabel (t : Stretches M A f x y)
    (j : ℕ) (hj : j+1<(outside M).card-A.card) :
    label M A ((advance M A)^[j+1] y) = degree M (((face M)^(j+1)) y) := by
  rw [straight t.outer _ hj,label,if_neg]
  rw [pow_succ',mul_apply,Equiv.symm_apply_apply]
  exact t.outer j (by omega)
def replacement (M : MapData) (k : ℕ) (y : D M) :=
  (2 :: List.replicate (5-k) 3) ++
    (2 :: ((boundaryWord M y).take ((outside M).card-k)).drop 1)
theorem readStrip (t : Stretches M A f x y) (h : Proper p M) (c : Cut M K f A) :
    scan M A x = replacement M A.card y := by
  have h₁ := t.short
  have h₂ := t.room
  have e : (outside M).card+6-2*A.card=(6-A.card)+((outside M).card-A.card) := by omega
  have u : 6-A.card=5-A.card+1 := by omega
  have v : (outside M).card-A.card=((outside M).card-A.card-1)+1 := by omega
  unfold scan replacement boundaryWord
  rw [e,List.range_add,List.map_append,List.map_map,←List.map_take,List.take_range,
    Nat.min_eq_left (Nat.sub_le _ _)]
  apply congrArg₂ List.append
  · rw [u,List.range_succ_eq_map,List.map_cons,List.map_map]
    apply congrArg₂ List.cons
    · exact if_pos (.inl t.back : ErasedDart M A _)
    · have eq : (fun j => label M A ((advance M A)^[j] x)) ∘ Nat.succ =
          (fun j : ℕ => label M A ((advance M A)^[j+1] x)) := rfl
      rw [eq]
      calc
        _ = (List.range (5-A.card)).map (fun _ => 3) := by
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range] at hj
          exact stretchLabel t h c _ (by omega)
        _ = _ := by rw [List.map_const',List.length_range]
  · rw [v,List.range_succ_eq_map,List.map_cons,List.map_cons,List.drop_one,List.tail_cons,
        List.map_map,List.map_map]
    apply congrArg₂ List.cons
    · simp only [Function.comp_apply,add_zero,crossStep t]
      have a : M.flip ((face M).symm y) ∈ A := by
        rw [←t.across,Equiv.symm_apply_apply,c.localData.inv]; exact t.front
      exact if_pos (.inr a : ErasedDart M A _)
    · apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [Function.comp_apply,add_comm (6-A.card),Function.iterate_add_apply,crossStep t]
      exact outsideLabel t j (by omega)
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
theorem gap {k : ℕ} {P : Equiv.Perm (Fin k)} {d x : Fin k} {S : Finset (Fin k)}
    (u : S ⊆ orbit P d) (v : P.SameCycle d x) (b : P.symm x ∈ S)
    (h : x ∉ S) (w : ∀ y ∈ S, P y ∉ S → P y=x) :
    S.card < (orbit P d).card ∧
    (∀ j < (orbit P d).card-S.card, ((P^j) x) ∉ S) ∧
    (P^((orbit P d).card-S.card)) x ∈ S := by
  have ex : ∃ i : ℕ, (P^i) x ∈ S := by
    obtain ⟨i,e⟩ := (v.symm.trans (orb.mp (u b))).exists_nat_pow_eq
    exact ⟨i,e.symm ▸ b⟩
  let n := Nat.find ex
  have hit : (P^n) x ∈ S := Nat.find_spec ex
  have min' {j : ℕ} (hj : j < n) : (P^j) x ∉ S := Nat.find_min ex hj
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => by rw [e,pow_zero,one_apply] at hit; contradiction
  have cover (i : ℕ) (g : (P^i) x ∉ S) : ∃ j, j < n ∧ (P^j) x=(P^i) x := by
    induction i with
    | zero => exact ⟨0,pos,rfl⟩
    | succ i ih =>
      rw [pow_succ',mul_apply] at g ⊢
      by_cases a : (P^i) x ∈ S
      · exact ⟨0,pos,(w _ a g).symm⟩
      obtain ⟨j,hj,e⟩ := ih a
      have ne : j+1≠n := by
        intro t
        rw [←t,pow_succ',mul_apply,e] at hit
        contradiction
      exact ⟨j+1,by omega,by rw [pow_succ',mul_apply,e]⟩
  have inj {i j : ℕ} (eq : (P^i) x=(P^j) x) (hj : j < n) (q : i < j) : False := by
    obtain ⟨l,el⟩ := Nat.exists_eq_add_of_le' hj.le
    rw [el,pow_add,mul_apply,←eq,←mul_apply,←pow_add] at hit
    exact min' (by omega) hit
  have count : ((orbit P d) \ S).card=n := by
    apply card_eq_of_bijective (fun i _ => (P^i) x)
    · intro y hy
      obtain ⟨a,g⟩ := mem_sdiff.mp hy
      obtain ⟨i,rfl⟩ := (v.symm.trans (orb.mp a)).exists_nat_pow_eq
      obtain ⟨j,t,e⟩ := cover i g; exact ⟨j,t,e⟩
    · exact fun j t => mem_sdiff.mpr ⟨orb.mpr (sameCycle_pow_right.mpr v),min' t⟩
    · intro i j a b e
      exact le_antisymm (le_of_not_gt (inj e.symm a)) (le_of_not_gt (inj e b))
  rw [card_sdiff_of_subset u] at count
  rw [count]
  exact ⟨by omega,fun _ t => min' t,hit⟩
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : ℕ} {x y z : D M}
theorem reverseBlock (c : Cut M K f A) (a : z ∈ A) :
    face M (M.flip z) ∈ A.image M.flip ↔ (face M).symm z ∈ A := by
  rw [mem_image]
  have g : face M (M.flip z)=M.turn z := by rw [face,mul_apply,c.localData.inv]
  rw [g]
  constructor
  · rintro ⟨u,h,k⟩
    have v : M.turn.SameCycle (face M u) z := by
      have l := tailFlip u
      rw [k] at l
      exact l.symm.trans (step _ _).symm
    have e := c.localData.faceSimple _ _
      (((orb.mp (c.arc.sub h)).trans (step _ _)).symm.trans (orb.mp (c.arc.sub a))) v
    rwa [←e,Equiv.symm_apply_apply]
  · intro e
    have t := tailFlip ((face M).symm z)
    rw [Equiv.apply_symm_apply] at t
    exact ⟨_,e,c.localData.faceSimple _ _
      ((orb.mp (c.arc.shared _ e)).symm.trans (orb.mp ((c.localData.shared_iff _).mp
        (c.arc.shared _ a)))) (t.trans (step _ _))⟩
theorem stretches (c : Cut M K f A) (i : Interval M A) (hex : (orbit (face M) f).card=6) :
    ∃ x y, Stretches M A f x y := by
  obtain ⟨b,hb,hx⟩ := c.arc.stop
  let x := face M b
  have vx := (orb.mp (c.arc.sub hb)).trans (step _ _)
  have back : (face M).symm x ∈ A := by simpa [x]
  have gi := gap c.arc.sub vx back hx (fun z a e => congrArg _ (i.last _ a e _ hb hx))
  rw [hex] at gi
  obtain ⟨lt,front,ha⟩ := gi
  let a := ((face M)^(6-A.card)) x
  let y := face M (M.flip a)
  have ha' : (face M).symm a ∉ A := by
    have g := front (5-A.card) (by omega)
    unfold a
    rw [show 6-A.card=5-A.card+1 by omega,pow_succ',mul_apply,Equiv.symm_apply_apply]
    exact g
  have vy : (face M).SameCycle M.root y := (orb.mp (c.arc.shared _ ha)).trans (step _ _)
  have by' : (face M).symm y ∈ A.image M.flip := by
    unfold y
    rw [Equiv.symm_apply_apply]
    exact mem_image_of_mem M.flip ha
  have sub : A.image M.flip ⊆ orbit (face M) M.root := by
    intro d e; obtain ⟨u,k,rfl⟩ := mem_image.mp e; exact c.arc.shared _ k
  have go := gap sub vy by' (fun u => ha' ((reverseBlock c ha).mp u)) (by
    intro d e m
    obtain ⟨u,k,rfl⟩ := mem_image.mp e
    have eq := i.first _ k (fun k' => m ((reverseBlock c k).mpr k')) _ ha ha'
    exact congrArg (fun z => face M (M.flip z)) eq)
  rw [card_image_of_injective _ M.flip.injective] at go
  refine ⟨x,y,lt,go.1,vx,back,?_,ha,rfl,?_⟩
  · intro j hj
    exact (c.keep _).mp (offArc c (sameCycle_pow_right.mpr vx) (front j hj))
  · intro j hj
    rintro (e|e)
    · exact c.inner (orb.mpr ((sameCycle_pow_right.mpr vy).trans (orb.mp (c.arc.sub e)).symm))
    · apply go.2.1 _ hj
      exact mem_image.mpr ⟨_,e,c.localData.inv _⟩
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)} {k : ℕ}
structure Frame (M : MapData) (K : Keep M) (f : D M) (A : Finset (D M)) (k : ℕ) where
  cut : Cut M K f A
  line : Interval M A
  hex : (orbit (face M) f).card=6
  len : A.card=k
  mark : D K.small
  y : D M
  stretch : Stretches M A f (K.old mark) y
theorem framed (c : Cut M K f A) (i : Interval M A) (hex : (orbit (face M) f).card=6)
    (h : A.card=k) : Nonempty (Frame M K f A k) := by
  obtain ⟨x,y,t⟩ := stretches c i hex
  obtain ⟨d,rfl⟩ := oldExists ((c.keep x).mpr (t.inner 0 (by have := t.short; omega)))
  exact ⟨⟨c,i,hex,h,d,y,t⟩⟩
namespace Frame
variable (T : Frame M K f A k)
include T in
theorem positive : 0 < k := by
  obtain ⟨x,h,_⟩ := T.cut.arc.stop
  rw [←T.len]; exact card_pos.mpr ⟨x,h⟩
noncomputable def base := ((face M)^(6-A.card)) (K.old T.mark)
noncomputable def point (j : ℕ) := ((face M)^j) T.base
theorem first : T.base ∈ A := T.stretch.front
theorem pred : (face M).symm T.base ∉ A := by
  have e := T.stretch.short
  unfold base
  rw [show 6-A.card=5-A.card+1 by omega,pow_succ',mul_apply,Equiv.symm_apply_apply]
  exact fun g => T.stretch.inner _ (by omega : 5-A.card<6-A.card) (.inl g)
theorem run : (∀ j < k, T.point j ∈ A) ∧ T.point k = K.old T.mark := by
  let I := orbit (face M) f
  let S := I \ A
  have u : S ⊆ I := sdiff_subset
  have v := orb.mp (T.cut.arc.sub T.first)
  have g : (face M).symm T.base ∈ S :=
    mem_sdiff.mpr ⟨orb.mpr (sameCycle_symm_apply_right.mpr v),T.pred⟩
  have ng : T.base ∉ S := fun h => (mem_sdiff.mp h).2 T.first
  have w (y : D M) (a : y ∈ S) (b : face M y ∉ S) : face M y = T.base := by
    have t : face M y ∈ A := by
      by_contra e
      exact b (mem_sdiff.mpr ⟨orb.mpr ((orb.mp (u a)).trans (step _ _)),e⟩)
    apply T.line.first _ t _ _ T.first T.pred
    rw [Equiv.symm_apply_apply]; exact (mem_sdiff.mp a).2
  have z := gap u v g ng w
  have h : I.card-S.card=k := by
    have a : S.card+A.card=I.card := card_sdiff_add_card_eq_card T.cut.arc.sub
    rw [←T.len]; omega
  change S.card < I.card ∧ (∀ j < I.card-S.card, T.point j ∉ S) ∧ T.point (I.card-S.card) ∈ S at z
  rw [h] at z
  have ok (j : ℕ) (hj : j < k) : T.point j ∈ A := by
    by_contra n
    exact z.2.1 j hj (mem_sdiff.mpr ⟨orb.mpr (sameCycle_pow_right.mpr v),n⟩)
  refine ⟨ok,?_⟩
  have endA := (mem_sdiff.mp z.2.2).2
  have r : (face M).symm (T.point k) ∈ A := by
    have e : ((face M).symm (T.point k))=T.point (k-1) := by
      have h' : k-1+1=k := by have := T.positive; omega
      have a : face M (T.point (k-1))=T.point k := by
        unfold point; rw [←mul_apply,←pow_succ',h']
      exact (Equiv.symm_apply_eq _).mpr a.symm
    rw [e]; exact ok _ (by have := T.positive; omega)
  have eq := T.line.last _ r (by rwa [Equiv.apply_symm_apply]) _ T.stretch.back
    (by rw [Equiv.apply_symm_apply]; exact fun e => safe T.cut.toBare T.mark (.inl e))
  exact (face M).symm.injective eq
theorem distinct {i j : ℕ} (hi : i < k) (hj : j < k) (e : T.point i=T.point j) : i=j := by
  have aux {a b : ℕ} (v : T.point a=T.point b) (l : b < k) (g : a < b) : False := by
    have p := T.run.2
    have t : T.point k ∉ A := fun g => safe T.cut.toBare T.mark (.inl (p ▸ g))
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' l.le
    have eq : T.point k=T.point (m+a) := by
      unfold point at *
      rw [congrArg (fun j : ℕ => (face M)^j) hm,pow_add,pow_add,mul_apply,mul_apply,v]
    exact t (eq.symm ▸ T.run.1 _ (by omega))
  exact le_antisymm (le_of_not_gt (aux e.symm hi)) (le_of_not_gt (aux e hj))
theorem endMark : T.y = K.old (((face K.small)^(6-k)) T.mark) := by
  have h (j : ℕ) : K.old (((face K.small)^j) T.mark) =
      (advance M A)^[j] (K.old T.mark) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ',mul_apply,advanceRule T.cut,ih,Function.iterate_succ_apply']
  rw [h]; exact (crossStep T.stretch).symm.trans (congrArg (fun j : ℕ => (advance M A)^[6-j] (K.old T.mark)) T.len)
abbrev Slots (K : Keep M) (k : ℕ) := D K.small ⊕ Fin k ⊕ Fin k
noncomputable def place : Slots K k → D M
  | .inl d => K.old d
  | .inr (.inl j) => T.point j.val
  | .inr (.inr j) => M.flip (T.point j.val)
theorem separated (i j : Fin k) : T.point i.val ≠ M.flip (T.point j.val) := by
  intro e
  have g := T.run.1 i.val i.isLt
  rw [e] at g
  exact separate T.cut.toBare g (by rw [T.cut.localData.inv]; exact T.run.1 j.val j.isLt) SameCycle.rfl
theorem differs (d : D K.small) (i : Fin k) :
    K.old d ≠ T.point i.val ∧ K.old d ≠ M.flip (T.point i.val) := by
  constructor
  · exact fun e => safe T.cut.toBare d (.inl (e.symm ▸ T.run.1 i.val i.isLt))
  · intro e; apply safe T.cut.toBare d; right
    rw [e,T.cut.localData.inv]; exact T.run.1 i.val i.isLt
noncomputable def coords : Slots K k ≃ D M := Equiv.ofBijective T.place (by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro (d|i|i) (e|j|j) h
    · exact congrArg Sum.inl (K.inj h)
    · exact ((T.differs d j).1 h).elim
    · exact ((T.differs d j).2 h).elim
    · exact ((T.differs e i).1 h.symm).elim
    · have eq := Fin.ext (T.distinct i.isLt j.isLt h)
      rw [eq]
    · exact (T.separated i j h).elim
    · exact ((T.differs e i).2 h.symm).elim
    · exact (T.separated j i h.symm).elim
    · have eq := Fin.ext (T.distinct i.isLt j.isLt (M.flip.injective h))
      rw [eq]
  · simp only [Slots,D,Fintype.card_sum,Fintype.card_fin]
    have e := darts T.cut; rw [T.len,two_mul] at e; exact e)
end Frame
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
namespace Frame
variable {M N : MapData} {K : Keep M} {L : Keep N}
  {f : D M} {g : D N} {A : Finset (D M)} {B : Finset (D N)} {k : ℕ}
variable (T : Frame M K f A k) (U : Frame N L g B k)
    (e : D K.small ≃ D L.small)
noncomputable def lift : D M ≃ D N :=
  T.coords.symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans U.coords)
theorem old (d : D K.small) : T.lift U e (K.old d) = L.old (e d) := by
  change U.coords ((Equiv.sumCongr e (Equiv.refl _)) (T.coords.symm (T.coords (.inl d)))) = _
  rw [Equiv.symm_apply_apply]; rfl
theorem along {i : ℕ} (hi : i < k) : T.lift U e (T.point i) = U.point i := by
  change U.coords ((Equiv.sumCongr e (Equiv.refl _))
    (T.coords.symm (T.coords (.inr (.inl ⟨i,hi⟩))))) = _
  rw [Equiv.symm_apply_apply]; rfl
theorem back {i : ℕ} (hi : i < k) :
    T.lift U e (M.flip (T.point i)) = N.flip (U.point i) := by
  change U.coords ((Equiv.sumCongr e (Equiv.refl _))
    (T.coords.symm (T.coords (.inr (.inr ⟨i,hi⟩))))) = _
  rw [Equiv.symm_apply_apply]; rfl
theorem sideStep (i : ℕ) : face M (T.point i)=T.point (i+1) := by
  rw [point,point,pow_succ',mul_apply]
theorem reverseStep (i : ℕ) (hi : i+1 < k) :
    face M (M.flip (T.point (i+1))) = M.flip (T.point i) := by
  have z := T.cut.arc.shared _ (T.run.1 _ hi)
  have y := T.cut.arc.shared _ (T.run.1 i (by omega))
  apply T.cut.localData.faceSimple
  · exact ((orb.mp z).trans (step _ _)).symm.trans (orb.mp y)
  · rw [face,mul_apply,T.cut.localData.inv,←T.sideStep]
    exact ((tailFlip _).trans (step _ _)).symm
variable (ef : ∀ d, e (K.small.flip d)=L.small.flip (e d))
  (er : ∀ d, e (K.small.turn d)=L.small.turn (e d)) (em : e T.mark=U.mark)
include ef in
theorem liftFlip (d : D M) : T.lift U e (M.flip d)=N.flip (T.lift U e d) := by
  obtain ⟨(d|i|i),rfl⟩ := T.coords.surjective d
  · change T.lift U e (M.flip (K.old d)) = N.flip (T.lift U e (K.old d))
    rw [←K.flip,old,old,ef,L.flip]
  · change T.lift U e (M.flip (T.point i.val))=N.flip (T.lift U e (T.point i.val))
    rw [along T U e i.isLt,back T U e i.isLt]
  · change T.lift U e (M.flip (M.flip (T.point i.val)))=N.flip (T.lift U e (M.flip (T.point i.val)))
    rw [T.cut.localData.inv,back T U e i.isLt,U.cut.localData.inv,along T U e i.isLt]
include ef er em in
theorem liftY : T.lift U e T.y = U.y := by
  have h (j : ℕ) : e (((face K.small)^j) T.mark) = ((face L.small)^j) U.mark := by
    induction j with
    | zero => exact em
    | succ j ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,face,face,mul_apply,
        mul_apply,er,ef]; rw [face,face] at ih; rw [ih]
  rw [T.endMark,U.endMark,old,h]
include ef er em in
theorem offFace (d : D M) (hd : ¬ K.S d) :
    T.lift U e (face M d)=face N (T.lift U e d) := by
  obtain ⟨(x|i|i),rfl⟩ := T.coords.surjective d
  · exact (hd (K.e.symm x).property).elim
  · change T.lift U e (face M (T.point i.val))=face N (T.lift U e (T.point i.val))
    rw [along T U e i.isLt,sideStep,sideStep]
    by_cases h : i.val+1 < k
    · exact T.along U e h
    · have m : i.val+1=k := by omega
      rw [m,T.run.2,U.run.2,old,em]
  · change T.lift U e (face M (M.flip (T.point i.val)))=face N (T.lift U e (M.flip (T.point i.val)))
    rw [back T U e i.isLt]
    obtain ⟨j,hj⟩ := i
    cases j with
    | zero =>
      change T.lift U e (face M (M.flip T.base))=face N (N.flip U.base)
      rw [show face M (M.flip T.base)=T.y from T.stretch.across,
          show face N (N.flip U.base)=U.y from U.stretch.across,liftY T U e ef er em]
    | succ j =>
      dsimp
      rw [T.reverseStep j hj,U.reverseStep j hj,back T U e (by omega : j < k)]
include ef er em in
theorem liftTurn (d : D M) : T.lift U e (M.turn d)=N.turn (T.lift U e d) := by
  let H := T.lift U e
  let r := H.symm.permCongr N.turn
  have comm (x : D M) : H (r x)=N.turn (H x) := by
    simp only [r,Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
  have pres (x : D M) : L.S (H x) ↔ K.S x := by
    constructor
    · intro h
      obtain ⟨u,hu⟩ := oldExists h
      have t : K.old (e.symm u)=x := by
        apply H.injective
        change T.lift U e (K.old (e.symm u)) = _
        rw [old,Equiv.apply_symm_apply]; exact hu
      rw [←t]; exact (K.e.symm _).property
    · intro h; obtain ⟨u,rfl⟩ := oldExists h
      unfold H; rw [old]; exact (L.e.symm _).property
  have cutEq : Trace.cut M.turn K.S=Trace.cut r K.S := by
    apply Equiv.ext; intro x; apply Subtype.ext
    apply H.injective
    rw [Trace.equivariant H comm pres]
    obtain ⟨u,rfl⟩ := K.e.symm.surjective x
    have t : (⟨H (K.e.symm u).val,(pres _).mpr (K.e.symm u).property⟩ : Subtype L.S) =
        L.e.symm (e u) := Subtype.ext (T.old U e u)
    rw [t]
    exact (congrArg (fun a : Subtype K.S => H a.val) (K.turn u).symm).trans
      ((T.old U e (K.small.turn u)).trans ((congrArg L.old (er u)).trans
        (congrArg Subtype.val (L.turn (e u)))))
  have off (x : D M) (a : ¬K.S x) : M.turn x=r x := by
    apply H.injective; rw [comm]
    have t := T.offFace U e ef er em (M.flip x) (fun h => a ((K.stable x).mp h))
    rw [liftFlip T U e ef,face,face,mul_apply,mul_apply,T.cut.localData.inv,
      U.cut.localData.inv] at t
    exact t
  have eq := Trace.unique_from_erased cutEq off
  exact (congrArg H (congrArg (fun s : Equiv.Perm (D M) => s d) eq)).trans (comm d)
end Frame
end Disk
end
section
open OMA.S_oeis_a197988 PowerSeries
namespace Peel
def axis (n a : ℕ) := a=0 ∨ 2*a=n
def down (n a : ℕ) := if a=0 then n-3 else n-2
abbrev Stop (n : ℕ) (b : Prop) := {y : ℕ // y < n ∧ (b → 2*y ≤ n)}
variable {n a : ℕ} {b : Prop}
end Peel
end
section
namespace Peel
def folded {X Y : Type} (R : X → X → Prop) (f : X → Y) (g : Y → X)
    (h : ∀ x y, R x y → f x = f y) (l : ∀ x, g (f x) = x ∨ R x (g (f x)))
    (r : ∀ y, f (g y) = y) : Quot R ≃ Y where
  toFun := Quot.lift f h
  invFun y := Quot.mk R (g y)
  left_inv := by
    intro q; induction q using Quot.inductionOn with
    | _ x =>
      change Quot.mk R (g (f x)) = Quot.mk R x
      rcases l x with e|e
      · rw [e]
      · exact (Quot.sound e).symm
  right_inv := r
end Peel
end
section
open OMA.S_oeis_a197988 PowerSeries
namespace Peel
noncomputable section
abbrev Quad := ℕ → ℕ → ℕ → ℕ → Prop → Type
def full (Q : Quad) (n a : ℕ) (b : Prop) := Q (n-a) a n n b
def outer (Q : Quad) (n a : ℕ) (b : Prop) :=
  if a=0 then Q (n-1) 0 (n-1) (n+1) b else Q (n-a-1) (a-1) n n b
def allowed (n a : ℕ) (b : Prop) := 2*a ≤ n ∧ (b → axis n a)
structure Rows (Q : Quad) where
  zeros : ∀ m s b, IsEmpty (Q 0 0 m s b)
  tiny : ∀ s b, 1 < s → IsEmpty (Q 1 0 1 s b)
  parallel : ∀ u v s b, 0 < u → v ≤ u → u+v < s → (b → u=v) →
    Q u v s s b ≃ Q u v (s-1) (s-1) b
  center : ∀ t s b, 2 ≤ t → t < s →
    Q t 0 t s b ≃ Q (t-1) 1 (t-1) s b
  arms : ∀ t s b, 2 ≤ t → t < s →
    Q (t-1) 1 (t-1) s b ≃ Q (t-1) 0 (t-1) (s-2) b
variable {Q : Quad}
def nilIso (A B : Type) (ha : IsEmpty A) (hb : IsEmpty B) : A ≃ B where
  toFun a := (ha.false a).elim
  invFun b := (hb.false b).elim
  left_inv a := (ha.false a).elim
  right_inv b := (hb.false b).elim
def corner (L : Rows Q) (t s : ℕ) (b : Prop) (ht : 2 ≤ t) (hs : t < s) :
    Q t 0 t s b ≃ Q (t-1) 0 (t-1) (s-2) b :=
  (L.center t s b ht hs).trans (L.arms t s b ht hs)
def shrink (L : Rows Q) (n a : ℕ) (b : Prop) (hn : 0 < n) (ha : allowed n a b) :
    outer Q n a b ≃ full Q (down n a) (a-1) b := by
  unfold outer full down
  by_cases h : a=0
  · subst a; simp only [if_true,Nat.zero_sub,Nat.sub_zero]
    by_cases h4 : 4 ≤ n
    · have e := (corner L (n-1) (n+1) b (by omega) (by omega)).trans
        (corner L (n-1-1) (n+1-2) b (by omega) (by omega))
      rw [show n-1-1-1=n-3 by omega,show n+1-2-2=n-3 by omega] at e
      exact e
    · rw [show n-3=0 by omega]
      apply nilIso _ _ _ (L.zeros 0 0 b)
      by_cases h1 : n=1
      · subst n; exact L.zeros 0 2 b
      by_cases h2 : n=2
      · subst n; exact L.tiny 3 b (by decide)
      have e : n=3 := by omega
      subst n
      exact ⟨fun x => (L.tiny 2 b (by decide)).false
        (corner L 2 4 b (by decide) (by decide) x)⟩
  · simp only [if_neg h]
    obtain ⟨ha,hb⟩ := ha
    by_cases h2 : n≤2
    · have e : n=2 := by omega
      have f : a=1 := by omega
      subst a; subst n
      exact nilIso _ _ (L.zeros 2 2 b) (L.zeros 0 0 b)
    have p : b → n-a-1=a-1 := by unfold axis at hb; grind
    rw [show n-2-(a-1)=n-a-1 by omega]
    exact (L.parallel (n-a-1) (a-1) n b (by omega) (by omega) (by omega) p).trans
      (L.parallel (n-a-1) (a-1) (n-1) b (by omega) (by omega) (by omega) p)
theorem less {n a : ℕ} (h : 0 < n) : down n a < n := by unfold down; split <;> omega
end
end Peel
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm
namespace Disk
def SameMarked (M N : MapData) (x : D M) (y : D N) :=
  ∃ e : D M ≃ D N, (∀ d, e (M.flip d)=N.flip (e d)) ∧
    (∀ d, e (M.turn d)=N.turn (e d)) ∧ e x=y
structure Output (M : MapData) (f : D M) (A : Finset (D M)) (p k : ℕ) where
  K : Keep M
  frame : Frame M K f A k
  proper : Proper p K.small
  marked : frame.mark ∈ outside K.small
  word : boundaryWord K.small frame.mark = replacement M k frame.y
  size : K.small.size + 2*k=M.size
  rim : Hit M → Hit K.small
variable {M N : MapData} {f : D M} {g : D N} {A : Finset (D M)} {B : Finset (D N)}
  {p q k : ℕ}
theorem lossless (h : Proper p M) (a : Arc M f A) (inner : f ∉ outside M)
    (hex : (orbit (face M) f).card=6) (big : 3 ≤ A.card) (i : Interval M A)
    {s : D M} (hs : s ∈ vertices M A) (g : Guard M s) :
    Nonempty (Output M f A p A.card) := by
  obtain ⟨K,c,r⟩ := construct h a inner hex big hs g
  obtain ⟨T⟩ := framed c i hex rfl
  have m := (outsideAfter c i r T.mark).mpr (.inl T.stretch.here)
  exact ⟨⟨K,T,properAfter h c i r hex,m,
     (wordAfter c i r hex m).trans (readStrip T.stretch h c),darts c,
     fun k => hitAfter k c i r hex⟩⟩
end Disk
end
section
open OMA.S_oeis_a197988 Rim Surgery Equiv.Perm Finset
namespace Disk
variable {M : MapData} {K : Keep M} {f : D M} {A : Finset (D M)}
variable {p : ℕ} {w : List ℕ}
def ExactContact (M : MapData) (f : D M) (A : Finset (D M)) :=
  ∀ x ∈ orbit (face M) f, Shared M x → x ∈ A
theorem cleanOfExact (b : Bare M K f A) (e : ExactContact M f A) : Cut M K f A := by
  refine ⟨b,?_⟩
  intro x hx h
  have u : x ∉ outside M := fun t => b.inner (orb.mpr ((orb.mp t).trans (orb.mp hx).symm))
  rw [vert]
  rcases b.localData.touch u h with g|g
  · exact .inl (e _ hx g)
  · exact .inr (e _ (orb.mpr (sameCycle_symm_apply_right.mpr (orb.mp hx))) g)
end Disk
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm
namespace AddHex
variable {M : MapData} {k : ℕ}
structure Site (M : MapData) (k : ℕ) where
  lo : 3 ≤ k
  hi : k ≤ 5
  x : D M
  rim : x ∈ outside M
  short : 6-k < (outside M).card
  ends : degree M x = 2 ∧ degree M (((face M)^(6-k)) x) = 2
  mid : ∀ j : ℕ, 0 < j → j < 6-k → degree M (((face M)^j) x) = 3
  fresh : ∀ i j : ℕ, i ≤ 6-k → j ≤ 6-k → ((face M)^i) x = ((face M)^j) x → i=j
namespace Site
variable (s : Site M k)
def y := ((face M)^(6-k)) s.x
theorem ne : s.x ≠ s.y := fun h => by
  have e := s.fresh 0 (6-k) (by omega) le_rfl h
  have := s.hi; omega
abbrev Flags (M : MapData) (k : ℕ) := D M ⊕ Fin k ⊕ Fin k
def o (d : D M) : Flags M k := .inl d
def a (i : Fin k) : Flags M k := .inr (.inl i)
def b (i : Fin k) : Flags M k := .inr (.inr i)
def J (M : MapData) (k : ℕ) : Flags M k → Flags M k
  | .inl d => o (M.flip d)
  | .inr (.inl i) => b i
  | .inr (.inr i) => a i
def first (s : Site M k) : Fin k := ⟨0,by have := s.lo; omega⟩
def last (s : Site M k) : Fin k := ⟨k-1,by have := s.lo; omega⟩
def enter (u : D M) : Flags M k :=
  if u=s.x then b s.last else if u=s.y then a s.first else o u
def R : Flags M k → Flags M k
  | .inl d => s.enter (M.turn d)
  | .inr (.inl i) => if h : i.val=0 then o s.y else b ⟨i.val-1,by omega⟩
  | .inr (.inr i) => if h : i.val+1 < k then a ⟨i.val+1,h⟩ else o s.x
theorem onto : Function.Surjective s.R := by
  rintro (d|i|i)
  · by_cases hx : d=s.x
    · subst d; exact ⟨b s.last,by simp [R,b,last,o]; intro h; omega⟩
    by_cases hy : d=s.y
    · subst d; exact ⟨a s.first,by simp [R,a,first,o]⟩
    exact ⟨o (M.turn.symm d),by simp [R,o,enter,hx,hy]⟩
  · by_cases h : i.val=0
    · have t : i=s.first := Fin.ext h
      subst i; exact ⟨o (M.turn.symm s.y),by simp [o,R,enter,s.ne.symm,a]⟩
    refine ⟨b ⟨i.val-1,by omega⟩,?_⟩
    simp [b,R,a]
    rw [dif_pos (by omega)]; congr; omega
  · by_cases h : i.val+1 < k
    · refine ⟨a ⟨i.val+1,h⟩,?_⟩
      simp [a,b,R]
    have t : i=s.last := Fin.ext (by simp [last];omega)
    subst i; exact ⟨o (M.turn.symm s.x),by simp [o,R,enter,b]⟩
noncomputable def rot : Equiv.Perm (Flags M k) :=
  Equiv.ofBijective s.R ⟨Finite.injective_iff_surjective.mpr s.onto,s.onto⟩
noncomputable def name (M : MapData) (k : ℕ) := Fintype.equivFin (Flags M k)
noncomputable def big : MapData where
  size := Fintype.card (Flags M k)
  flip := (name M k).permCongr (Equiv.Perm.sumCongr M.flip (Equiv.sumComm _ _))
  turn := (name M k).permCongr s.rot
  root := name M k (b s.last)
noncomputable def put : Flags M k ≃ D s.big := name M k
theorem turn (d : Flags M k) : s.big.turn (s.put d)=s.put (s.R d) := by
  change name M k (s.rot ((name M k).symm (name M k d))) = _
  rw [Equiv.symm_apply_apply]; rfl
theorem flip (d : Flags M k) : s.big.flip (s.put d)=s.put (J M k d) := by
  change name M k ((Equiv.Perm.sumCongr M.flip (Equiv.sumComm _ _)) ((name M k).symm (name M k d))) = _
  rw [Equiv.symm_apply_apply]
  rcases d with d|i|i <;> rfl
theorem faceStep (d : Flags M k) : face s.big (s.put d)=s.put (s.R (J M k d)) := by
  rw [face,mul_apply,flip,turn]
end Site
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
def saved (x : D s.big) := ∃ u, s.put (o u)=x
theorem saved_iff (x : Flags M k) : s.saved (s.put x) ↔ ∃ u : D M, (o u : Flags M k)=x := by
  simp [saved]
theorem keepFlip (x : D s.big) : s.saved (s.big.flip x) ↔ s.saved x := by
  obtain ⟨(d|i|i),rfl⟩ := s.put.surjective x <;> simp [flip,saved_iff,J,o,a,b]
noncomputable def emb : D M ≃ Subtype s.saved := Equiv.ofBijective
  (fun u => ⟨s.put (o u),u,rfl⟩) (by
    constructor
    · intro x y h; exact Sum.inl.inj (s.put.injective (congrArg Subtype.val h))
    · rintro ⟨x,u,rfl⟩; exact ⟨u,rfl⟩)
noncomputable def keep : Keep s.big where
  S := s.saved
  stable := s.keepFlip
  n := M.size
  e := s.emb.symm
  root := s.emb M.root
theorem skip (u : D M) :
    Trace.Jump s.big.turn s.saved (s.put (o u)) (s.put (o (M.turn u))) := by
  by_cases x : M.turn u=s.x
  · have g : s.big.turn (s.put (o u))=s.put (b s.last) := by
      rw [turn]; simp [o,R,enter,x]
    have t : s.big.turn (s.big.turn (s.put (o u))) = s.put (o (M.turn u)) := by
      rw [g,turn]; simp [R,b,last,x]; intro h; omega
    refine .skip (by rw [g,saved_iff];simp [b,o]) ?_
    rw [←t]; exact .hit (by rw [t]; exact ⟨_,rfl⟩)
  by_cases y : M.turn u=s.y
  · have g : s.big.turn (s.put (o u))=s.put (a s.first) := by
      rw [turn]; simp [o,R,enter,y,s.ne.symm]
    have t : s.big.turn (s.big.turn (s.put (o u))) = s.put (o (M.turn u)) := by
      rw [g,turn]; simp [R,a,first,y]
    refine .skip (by rw [g,saved_iff];simp [a,o]) ?_
    rw [←t]; exact .hit (by rw [t]; exact ⟨_,rfl⟩)
  have g : s.big.turn (s.put (o u))=s.put (o (M.turn u)) := by
    rw [turn]; simp [R,o,enter,x,y]
  rw [←g]; exact .hit (by rw [g]; exact ⟨_,rfl⟩)
theorem backTurn : s.keep.small.turn = M.turn := by
  ext u : 1
  apply s.put.injective.comp (show Function.Injective (o (k:=k) (M:=M)) from Sum.inl_injective)
  change s.keep.old (s.keep.small.turn u) = _
  unfold Keep.old
  rw [Keep.turn]
  exact (Trace.cut_spec _ _ _).unique (s.skip u)
theorem backFlip : s.keep.small.flip=M.flip := by
  apply Equiv.ext; intro u
  apply Sum.inl.inj (β:=Fin k ⊕ Fin k)
  apply s.put.injective
  change s.keep.old (s.keep.small.flip u) = s.put (o (M.flip u))
  rw [Keep.flip]
  exact s.flip (o u)
theorem recovery : s.keep.small=M := by
  have r : s.keep.small.root=M.root := s.emb.symm_apply_apply _
  change MapData.mk M.size s.keep.small.flip s.keep.small.turn s.keep.small.root = M
  rw [s.backFlip,s.backTurn,r]
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
abbrev Key (M : MapData) := Finset (D M) ⊕ ℕ
def vk (d : D M) : Key M := .inl (orbit M.turn d)
def path (j : ℕ) : Key M :=
  if j=0 then vk s.y else if j=k then vk s.x else .inr j
def vertex : Flags M k → Key M
  | .inl u => vk u
  | .inr (.inl i) => s.path i.val
  | .inr (.inr i) => s.path (i.val+1)
theorem path_inj (h : Proper p M) {i j : ℕ} (_hi : i ≤ k) (_hj : j ≤ k)
    (e : s.path i=s.path j) : i=j := by
  have hx := orb.mp s.rim
  have hy : (face M).SameCycle M.root s.y := sameCycle_pow_right.mpr hx
  have ne : orbit M.turn s.x ≠ orbit M.turn s.y :=
    fun t => s.ne (h.basic.faceSimple _ _ (hx.symm.trans hy) (eqOrb.mp t))
  unfold path vk at e
  split_ifs at e <;> simp_all only [Sum.inl.injEq,Sum.inr.injEq]; grind
theorem vstep (d : Flags M k) : s.vertex (s.R d) = s.vertex d := by
  have l := s.lo
  rcases d with u|i|i
  · have e := sameOrb (step M.turn u)
    simp only [R,enter]
    split_ifs <;> simp only [a,b,o,first,last,vertex,path,vk] <;> grind
  · simp only [R]; split
    · rename_i h; simp [o,vertex,path,h]
    · rename_i h; simp [b,vertex,show i.val-1+1=i.val by omega]
  · simp only [R]; split
    · rfl
    · rename_i h; simp [o,vertex,path,show i.val+1=k by omega,show k≠0 by omega]
theorem veq {u v : Flags M k} (e : s.big.turn.SameCycle (s.put u) (s.put v)) :
    s.vertex u=s.vertex v := by
  obtain ⟨j,t⟩ := e.exists_nat_pow_eq
  suffices ∀ n : ℕ, ∀ w, ((s.big.turn)^n) (s.put u)=s.put w → s.vertex u=s.vertex w from this j v t
  intro n
  induction n with
  | zero => exact fun w g => congrArg s.vertex (s.put.injective g)
  | succ n ih =>
    intro w g
    obtain ⟨q,hq⟩ := s.put.surjective (((s.big.turn)^n) (s.put u))
    rw [pow_succ',mul_apply,←hq,turn] at g
    rw [←s.put.injective g,s.vstep]; exact ih q hq.symm
theorem inv (h : Proper p M) (d : D s.big) : s.big.flip (s.big.flip d)=d := by
  obtain ⟨(x|i|i),rfl⟩ := s.put.surjective d <;> simp [flip,J,a,b,o,h.basic.inv]
theorem loopless (h : Proper p M) (d : D s.big) : ¬ s.big.turn.SameCycle d (s.big.flip d) := by
  obtain ⟨u,rfl⟩ := s.put.surjective d
  rw [flip]; intro t
  have v := s.veq t
  rcases u with x|i|i
  · exact h.basic.loop x (eqOrb.mp (Sum.inl.inj v))
  · have := s.path_inj h (i.isLt.le) i.isLt v; omega
  · have := s.path_inj h i.isLt i.isLt.le v; omega
theorem simple (h : Proper p M) (u v : D s.big) (g : s.big.turn.SameCycle u v)
    (r : s.big.turn.SameCycle (s.big.flip u) (s.big.flip v)) : u=v := by
  obtain ⟨d,rfl⟩ := s.put.surjective u
  obtain ⟨e,rfl⟩ := s.put.surjective v
  rw [flip,flip] at r
  have z := s.veq g; have w := s.veq r
  have l := s.lo
  have mixed (x y : D M) (i : Fin k) (u : vk x = s.path i.val)
      (v : vk y=s.path (i.val+1)) : False := by
    unfold vk path at *
    split_ifs at * <;> grind
  apply congrArg s.put
  rcases d with x|i|i <;> rcases e with y|j|j
  · exact congrArg Sum.inl (h.basic.simple x y (eqOrb.mp (Sum.inl.inj z)) (eqOrb.mp (Sum.inl.inj w)))
  · exact (mixed x _ j z w).elim
  · exact (mixed _ x j w z).elim
  · exact (mixed y _ i z.symm w.symm).elim
  · rw [Fin.ext (s.path_inj h i.isLt.le j.isLt.le z)]
  · have := s.path_inj h i.isLt.le j.isLt z
    have := s.path_inj h i.isLt j.isLt.le w; omega
  · exact (mixed _ y i w.symm z.symm).elim
  · have := s.path_inj h i.isLt j.isLt.le z
    have := s.path_inj h i.isLt.le j.isLt w; omega
  · rw [Fin.ext (s.path_inj h i.isLt.le j.isLt.le w)]
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
def part (d : D M) := ∃ j : ℕ, j<6-k ∧ ((face M)^j) s.x=d
theorem partX : s.part s.x := ⟨0,by have := s.hi;omega,rfl⟩
theorem partY : ¬ s.part s.y := by
  rintro ⟨j,h,e⟩
  exact h.ne (s.fresh _ _ h.le le_rfl e)
theorem partNext (d : D M) :
    s.part d ↔ face M d=s.y ∨ (face M d≠s.x ∧ s.part (face M d)) := by
  constructor
  · rintro ⟨j,h,rfl⟩
    have e : face M (((face M)^j) s.x)=((face M)^(j+1)) s.x := by rw [pow_succ',mul_apply]
    rw [e]
    by_cases a : j+1=6-k
    · left; rw [a];rfl
    right; exact ⟨fun t => by have := s.fresh (j+1) 0 h (by omega) t;omega,
      j+1,by omega,rfl⟩
  · rintro (e|⟨n,j,h,e⟩)
    · have t := s.hi
      refine ⟨5-k,by omega,(face M).injective ?_⟩
      rw [e,y,show 6-k=5-k+1 by omega,pow_succ',mul_apply]
    cases j with
    | zero => exact (n e.symm).elim
    | succ j =>
      rw [pow_succ',mul_apply] at e
      exact ⟨j,by omega,(face M).injective e⟩
def tag : Flags M k → Finset (D M) × Prop
  | .inl d => (orbit (face M) d,s.part d)
  | .inr (.inl _) => (outside M,True)
  | .inr (.inr _) => (outside M,False)
theorem tagY : orbit (face M) s.y=outside M :=
  (sameOrb (sameCycle_pow_right.mpr (orb.mp s.rim))).symm
theorem tagX : orbit (face M) s.x=outside M := (sameOrb (orb.mp s.rim)).symm
theorem tagStep (d : Flags M k) : s.tag (s.R (J M k d))=s.tag d := by
  rcases d with u|i|i
  · change s.tag (s.enter (face M u))=(orbit (face M) u,s.part u)
    rw [s.partNext, sameOrb (step (face M) u)]
    unfold enter
    split
    · rename_i v; simp [v,b,tag,s.ne,s.tagX]
    · split
      · rename_i v; simp [v,a,tag,s.tagY]
      · rename_i v w; simp [o,tag,v,w]
  · simp only [J,R,b]; split
    · rfl
    · simp [o,tag,s.tagX,s.partX]
  · simp only [J,R,a]; split
    · simp [o,tag,s.tagY,s.partY]
    · rfl
theorem feq {u v : Flags M k} (e : (face s.big).SameCycle (s.put u) (s.put v)) :
    s.tag u=s.tag v := by
  obtain ⟨j,t⟩ := e.exists_nat_pow_eq
  suffices ∀ n : ℕ, ∀ w, ((face s.big)^n) (s.put u)=s.put w → s.tag u=s.tag w from this j v t
  intro n
  induction n with
  | zero => exact fun w g => congrArg s.tag (s.put.injective g)
  | succ n ih =>
    intro w g
    obtain ⟨q,hq⟩ := s.put.surjective (((face s.big)^n) (s.put u))
    rw [pow_succ',mul_apply,←hq,faceStep] at g
    rw [←s.put.injective g,s.tagStep]; exact ih q hq.symm
theorem faceSimple (h : Proper p M) : SimpleFaces s.big := by
  intro d e f v
  obtain ⟨u,rfl⟩ := s.put.surjective d
  obtain ⟨w,rfl⟩ := s.put.surjective e
  have g := s.feq f
  have t := s.veq v
  have left (x : D M) (i : Fin k) (j : vk x=s.path i.val)
      (z : s.tag (o x)=s.tag (a i)) : False := by
    have eq : vk x=vk s.y := by unfold path at j;split at j;exact j; rw [if_neg i.isLt.ne] at j; contradiction
    have r : x=s.y := h.basic.faceSimple _ _ (eqOrb.mp
      ((congrArg Prod.fst z).trans s.tagY.symm)) (eqOrb.mp (Sum.inl.inj eq))
    subst x; simp [tag,o,a,s.partY] at z
  have right (x : D M) (i : Fin k) (j : vk x=s.path (i.val+1))
      (z : s.tag (o x)=s.tag (b i)) : False := by
    have eq : vk x=vk s.x := by
      unfold path at j;rw [if_neg (by omega : i.val+1≠0)] at j
      split at j;exact j;contradiction
    have r : x=s.x := h.basic.faceSimple _ _ (eqOrb.mp
      ((congrArg Prod.fst z).trans s.tagX.symm)) (eqOrb.mp (Sum.inl.inj eq))
    subst x; simp [tag,o,b,s.partX] at z
  apply congrArg s.put
  rcases u with x|i|i <;> rcases w with y|j|j
  · exact congrArg Sum.inl (h.basic.faceSimple x y (eqOrb.mp (congrArg Prod.fst g))
      (eqOrb.mp (Sum.inl.inj t)))
  · exact (left x j t g).elim
  · exact (right x j t g).elim
  · exact (left y i t.symm g.symm).elim
  · rw [Fin.ext (s.path_inj h i.isLt.le j.isLt.le t)]
  · simp [tag] at g
  · exact (right y i t.symm g.symm).elim
  · simp [tag] at g
  · have := s.path_inj h i.isLt j.isLt t; rw [Fin.ext (by omega : i.val=j.val)]
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
noncomputable def f := s.put (o s.x)
noncomputable def A := univ.image (fun i : Fin k => s.put (a i))
theorem ain (i : Fin k) : s.put (a i) ∈ s.A := mem_image_of_mem _ (mem_univ i)
theorem memA {d : Flags M k} : s.put d ∈ s.A ↔ ∃ i, a i=d := by simp [A]
theorem ac : s.A.card=k := by
  rw [A,card_image_of_injective,card_univ,Fintype.card_fin]
  intro i j h
  exact Sum.inl.inj (Sum.inr.inj (s.put.injective h))
theorem astep (i : Fin k) :
    face s.big (s.put (a i))=if t : i.val+1 < k then s.put (a ⟨i.val+1,t⟩) else s.f := by
  rw [faceStep]; simp only [J,a,b,R];split <;> rfl
theorem bstep (i : Fin k) :
    face s.big (s.put (b i))=if i.val=0 then s.put (o s.y) else
      s.put (b ⟨i.val-1,by omega⟩) := by
  rw [faceStep];simp only [J,a,b,R];split_ifs <;> try rfl
theorem astop : face s.big (s.put (a s.last))=s.f := by
  rw [astep,dif_neg (by simp [last];omega)]
theorem ainFace (i : Fin k) : (face s.big).SameCycle s.f (s.put (a i)) := by
  suffices ∀ n : ℕ, ∀ j : Fin k, j.val+n+1=k → (face s.big).SameCycle s.f (s.put (a j)) from
    this (k-i.val-1) i (by omega)
  intro n
  induction n with
  | zero =>
    intro j h
    rw [show j=s.last by apply Fin.ext; simp [last];omega]
    exact ((step _ _).trans (s.astop.sameCycle _)).symm
  | succ n ih =>
    intro j h
    have l : j.val+1 < k := by omega
    apply sameCycle_apply_right.mp
    rw [s.astep,dif_pos l]; exact ih _ (by simp;omega)
theorem bout (i : Fin k) : s.put (b i) ∈ outside s.big := by
  suffices ∀ n : ℕ, ∀ j : Fin k, j.val+n+1=k → s.put (b j) ∈ outside s.big from
    this (k-i.val-1) i (by omega)
  intro n
  induction n with
  | zero =>
    intro j h
    rw [show j=s.last by apply Fin.ext; simp [last];omega]
    exact memOrb _ _
  | succ n ih =>
    intro j h
    let m : Fin k := ⟨j.val+1,by omega⟩
    have e := (out_step _).mpr (ih m (by simp [m];omega))
    rw [s.bstep,if_neg (by simp [m])] at e
    simpa [m] using e
theorem yout : s.put (o s.y) ∈ outside s.big := by
  have e := (out_step _).mpr (s.bout s.first)
  rwa [s.bstep,if_pos (show s.first.val=0 from rfl)] at e
theorem inner : s.f ∉ outside s.big := by
  intro t
  have g : s.tag (b s.last)=s.tag (o s.x) := s.feq (orb.mp t)
  simp [b,o,tag,s.partX] at g
theorem oldStep (d : D M) : face s.big (s.put (o d))=s.put (s.enter (face M d)) := s.faceStep _
theorem dichotomy {d : D M} (m : d ∈ outside M) :
    zone s.big s.f (s.put (o d)) := by
  obtain ⟨j,rfl⟩ := ((orb.mp s.rim).symm.trans (orb.mp m)).exists_nat_pow_eq
  clear m
  induction j with
  | zero => exact .inl SameCycle.rfl
  | succ j ih =>
    rw [pow_succ',mul_apply]
    have v := zone_right (step _ _) ih
    rw [s.oldStep,enter] at v
    split at v
    · rename_i h; rw [h];exact .inl SameCycle.rfl
    · split at v
      · rename_i h; rw [h];exact .inr (orb.mp s.yout)
      · exact v
theorem oldOutside {d : D M} (m : d ∈ outside M) (n : ¬s.part d) :
    s.put (o d) ∈ outside s.big := by
  rcases s.dichotomy m with e|e
  · have t : s.tag (o s.x)=s.tag (o d) := s.feq e
    simp [o,tag,s.partX,n] at t
  · exact orb.mpr e
theorem onHex (d : D M) : (face s.big).SameCycle s.f (s.put (o d)) ↔ s.part d := by
  constructor
  · intro e
    have t : s.tag (o s.x)=s.tag (o d) := s.feq e
    exact Eq.mp (congrArg Prod.snd t : s.part s.x=s.part d) s.partX
  intro g
  have v : d ∈ outside M := by
    obtain ⟨i,_,rfl⟩ := g
    exact orb.mpr (sameCycle_pow_right.mpr (orb.mp s.rim))
  rcases s.dichotomy v with e|e
  · exact e
  · have t : s.tag (b s.last)=s.tag (o d) := s.feq e
    simp [o,b,tag,g] at t
theorem hex : (orbit (face s.big) s.f).card=6 := by
  let t (i : Fin (6-k)) := s.put (o (((face M)^i.val) s.x))
  have inj : Function.Injective t := by
    intro i j e
    exact Fin.ext (s.fresh i.val j.val i.isLt.le j.isLt.le (Sum.inl.inj (s.put.injective e)))
  have dis : Disjoint s.A (univ.image t) := by
    apply disjoint_left.mpr
    intro x h g; obtain ⟨i,_,rfl⟩ := mem_image.mp g
    simp [t,memA,o,a] at h
  have eq : orbit (face s.big) s.f = s.A ∪ univ.image t := by
    ext d
    rw [orb,mem_union,mem_image (f:=t)]
    constructor
    · intro e
      obtain ⟨(d|i|i),rfl⟩ := s.put.surjective d
      · obtain ⟨j,h,rfl⟩ := (s.onHex d).mp e
        exact .inr ⟨⟨j,h⟩,mem_univ _,rfl⟩
      · exact .inl (s.ain i)
      · exact (s.inner (orb.mpr ((orb.mp (s.bout i)).trans e.symm))).elim
    · rintro (h|⟨i,_,rfl⟩)
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact s.ainFace _
      · exact (s.onHex _).mpr ⟨_,i.isLt,rfl⟩
  rw [eq,card_union_of_disjoint dis,s.ac,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have := s.hi;omega
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
theorem same (d u : D M) :
    s.big.turn.SameCycle (s.put (o d)) (s.put (o u)) ↔ M.turn.SameCycle d u := by
  have g := s.keep.vertex d u
  change s.keep.small.turn.SameCycle d u ↔ _ at g
  rw [s.backTurn] at g
  exact g.symm
theorem a0 : s.big.turn (s.put (a s.first))=s.put (o s.y) := by
  rw [turn]; simp [a,first,R]
theorem bk : s.big.turn (s.put (b s.last))=s.put (o s.x) := by
  rw [turn];simp [b,last,R]; intro h;omega
open scoped Classical in
theorem vertexOld (d : D M) :
    orbit s.big.turn (s.put (o d)) =
      ((orbit M.turn d).image (fun u => s.put (o u))) ∪
      ((if M.turn.SameCycle d s.x then {s.put (b s.last)} else ∅) ∪
       (if M.turn.SameCycle d s.y then {s.put (a s.first)} else ∅)) := by
  classical
  ext v; rw [orb,mem_union,mem_union]
  constructor
  · intro g
    obtain ⟨(u|i|i),rfl⟩ := s.put.surjective v
    · exact .inl (mem_image.mpr ⟨u,orb.mpr ((s.same _ _).mp g),rfl⟩)
    · have e : vk d=s.path i.val := s.veq g
      have z : i=s.first := by
        unfold path at e
        rw [if_neg i.isLt.ne] at e
        split at e
        · exact Fin.ext (by assumption)
        · contradiction
      subst i
      have j := (s.same d s.y).mp (g.trans ((step _ _).trans (s.a0.sameCycle _)))
      right;right;rw [if_pos j];exact mem_singleton_self _
    · have e : vk d=s.path (i.val+1) := s.veq g
      have z : i=s.last := by
        unfold path at e
        rw [if_neg (by omega : i.val+1≠0)] at e
        split at e
        · apply Fin.ext;simp [last];omega
        · contradiction
      subst i
      have j := (s.same d s.x).mp (g.trans ((step _ _).trans (s.bk.sameCycle _)))
      right;left;rw [if_pos j];exact mem_singleton_self _
  · rintro (h|h|h)
    · obtain ⟨u,j,rfl⟩ := mem_image.mp h; exact (s.same _ _).mpr (orb.mp j)
    · split at h
      · rename_i e;rw [mem_singleton.mp h];apply sameCycle_apply_right.mp;rw [s.bk];exact (s.same _ _).mpr e
      · simp at h
    · split at h
      · rename_i e;rw [mem_singleton.mp h];apply sameCycle_apply_right.mp;rw [s.a0];exact (s.same _ _).mpr e
      · simp at h
theorem youtOld : s.y ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp s.rim))
open scoped Classical in
theorem oldD (h : Proper p M) (d : D M) :
    degree s.big (s.put (o d))=if M.turn.SameCycle d s.x ∨ M.turn.SameCycle d s.y then 3 else degree M d := by
  have ne : ¬M.turn.SameCycle s.x s.y :=
    fun v => s.ne (h.basic.faceSimple _ _ ((orb.mp s.rim).symm.trans (orb.mp s.youtOld)) v)
  have j : Function.Injective (fun u => s.put (o u)) := fun _ _ t => Sum.inl.inj (s.put.injective t)
  unfold degree; rw [s.vertexOld]
  by_cases a' : M.turn.SameCycle d s.x
  · have ny : ¬ M.turn.SameCycle d s.y := fun v => ne (a'.symm.trans v)
    have z : (orbit M.turn d).card=2 := (deg_eq a').trans s.ends.1
    simp only [if_pos a',if_neg ny,union_empty,if_pos (Or.inl a' : M.turn.SameCycle d s.x ∨ _)]
    rw [union_comm,singleton_union,card_insert_of_notMem,card_image_of_injective _ j,z]
    simp [b,o]
  by_cases y' : M.turn.SameCycle d s.y
  · have z : (orbit M.turn d).card=2 := (deg_eq y').trans s.ends.2
    simp only [if_neg a',if_pos y',empty_union,if_pos (Or.inr y' : M.turn.SameCycle d s.x ∨ _)]
    rw [union_comm,singleton_union,card_insert_of_notMem,card_image_of_injective _ j,z]
    simp [a,o]
  simp [a',y',card_image_of_injective _ j]
theorem two {N : MapData} {u v : D N} (ne : u≠v) (g : N.turn u=v) (t : N.turn v=u) :
    degree N u=2 := by
  have e : orbit N.turn u={u,v} := by
    ext d;rw [orb,mem_insert,mem_singleton]
    constructor
    · intro k
      obtain ⟨n,rfl⟩ := k.exists_nat_pow_eq
      clear k
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [pow_succ',mul_apply]
        rcases ih with i|i <;> simp [i,g,t]
    · rintro (rfl|rfl)
      · exact SameCycle.rfl
      · exact (step _ _).trans (g.sameCycle _)
  rw [degree,e,card_pair ne]
theorem joint (i j : Fin k) (e : i.val+1=j.val) :
    s.big.turn (s.put (b i))=s.put (a j) ∧ s.big.turn (s.put (a j))=s.put (b i) := by
  rw [turn,turn]
  simp only [b,a,R,dif_pos (show i.val+1 < k by omega),dif_neg (show j.val≠0 by omega)]
  rw [show (⟨i.val+1,by omega⟩ : Fin k) = j from Fin.ext e,show (⟨j.val-1,by omega⟩ : Fin k)=i from Fin.ext (by simp; omega)]; exact ⟨rfl,rfl⟩
theorem newD (i j : Fin k) (e : i.val+1=j.val) :
    degree s.big (s.put (b i))=2 ∧ degree s.big (s.put (a j))=2 := by
  obtain ⟨u,v⟩ := s.joint i j e
  exact ⟨two (by simp [a,b]) u v,two (by simp [a,b]) v u⟩
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
theorem degY (h : Proper p M) : degree s.big (s.put (a s.first))=3 := by
  have t := deg_eq ((step _ _).trans (s.a0.sameCycle _))
  rw [t,s.oldD h,if_pos (Or.inr SameCycle.rfl)]
theorem degX (h : Proper p M) : degree s.big (s.put (b s.last))=3 := by
  have t := deg_eq ((step _ _).trans (s.bk.sameCycle _))
  rw [t,s.oldD h,if_pos (Or.inl SameCycle.rfl)]
theorem valence (h : Proper p M) : Valence s.big := by
  intro d
  obtain ⟨(u|i|i),rfl⟩ := s.put.surjective d
  · change degree s.big (s.put (o u))=3 ∨ _
    rw [s.oldD h]; split
    · exact .inl rfl
    · rename_i t
      rcases h.valence u with l|⟨l,z,m,g⟩
      · exact .inl l
      have n : ¬s.part z := by
        rintro ⟨j,hj,rfl⟩
        by_cases e : j=0
        · subst j; exact t (.inl g)
        have r := s.mid j (by omega) hj
        have p' := deg_eq g; omega
      exact .inr ⟨by change degree s.big (s.put (o u))=2; rw [s.oldD h,if_neg t];exact l,_,s.oldOutside m n,(s.same _ _).mpr g⟩
  · by_cases e : i.val=0
    · rw [show i=s.first from Fin.ext e]; exact .inl (s.degY h)
    let j : Fin k := ⟨i.val-1,by omega⟩
    have q : j.val+1=i.val := by simp [j]; omega
    exact .inr ⟨(s.newD j i q).2,_,s.bout j,
      ((step _ _).trans ((s.joint j i q).1.sameCycle _)).symm⟩
  · by_cases e : i.val+1 < k
    · exact .inr ⟨(s.newD i ⟨_,e⟩ rfl).1,_,s.bout i,SameCycle.rfl⟩
    rw [show i=s.last from Fin.ext (by simp [last];omega)]
    exact .inl (s.degX h)
theorem basic (h : Proper p M) : Local s.big :=
  ⟨s.inv h,s.loopless h,s.simple h,s.faceSimple h,fun d => (s.valence h d).imp_right And.left⟩
theorem starts (i : Fin k) (h : (face s.big).symm (s.put (a i)) ∉ s.A) : i=s.first := by
  apply Fin.ext
  change i.val=0
  by_contra e
  let j : Fin k := ⟨i.val-1,by omega⟩
  have g : face s.big (s.put (a j))=s.put (a i) := by
    rw [astep,dif_pos (by simp [j];omega),show (⟨j.val+1,by simp [j];omega⟩ : Fin k)=i
      from Fin.ext (by simp [j];omega)]
  apply h; rw [←g,Equiv.symm_apply_apply]; exact s.ain _
theorem endsAt (i : Fin k) (h : face s.big (s.put (a i)) ∉ s.A) : i=s.last := by
  apply Fin.ext;change i.val=k-1
  rw [astep] at h
  split at h
  · exact (h (s.ain _)).elim
  · omega
theorem line : Interval s.big s.A := by
  constructor <;> intro x hx h y hy g <;>
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx <;> obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  · rw [s.starts u h,s.starts v g]
  · rw [s.endsAt u h,s.endsAt v g]
theorem arc (h : Proper p M) : Arc s.big s.f s.A := by
  refine ⟨?_,?_,?_,?_,s.put (a s.last),s.ain _,?_⟩
  · intro d hd; obtain ⟨i,_,rfl⟩ := mem_image.mp hd;exact orb.mpr (s.ainFace _)
  · intro d hd; obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    unfold Shared;rw [flip];exact s.bout _
  · intro d hd hd';obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    by_contra g
    rw [s.starts _ g,s.degY h] at hd'; contradiction
  · intro d hd hd';obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    by_contra g
    rw [s.endsAt _ g,s.astop,f,s.oldD h,if_pos (Or.inl SameCycle.rfl)] at hd';contradiction
  · rw [s.astop,f,s.memA]; simp [o,a]
theorem kept (d : D s.big) : s.keep.S d ↔ ¬ErasedDart s.big s.A d := by
  obtain ⟨(x|i|i),rfl⟩ := s.put.surjective d <;> change s.saved _ ↔ _ <;>
    simp [ErasedDart,flip,saved_iff,memA,J,a,b,o]
theorem bare (h : Proper p M) : Bare s.big s.keep s.f s.A :=
  ⟨s.basic h,s.arc h,s.inner,s.kept⟩
theorem clean (h : Proper p M) : ExactContact s.big s.f s.A := by
  intro d t g
  obtain ⟨(x|i|i),rfl⟩ := s.put.surjective d
  · have m : s.tag (o s.x)=s.tag (o x) := s.feq (orb.mp t)
    unfold Shared at g; rw [flip] at g
    have r : s.tag (b s.last)=s.tag (o (M.flip x)) := s.feq (orb.mp g)
    have j : (face M).SameCycle x (M.flip x) := eqOrb.mp
      (((congrArg Prod.fst m).symm.trans s.tagX).trans (congrArg Prod.fst r))
    have u := j.trans (step _ _)
    have v : face M (M.flip x)=M.turn x := by rw [face,mul_apply,h.basic.inv]
    rw [v] at u
    exact (h.basic.move _ (h.basic.faceSimple _ _ u (step _ _)).symm).elim
  · exact s.ain _
  · exact (s.inner (orb.mpr ((orb.mp (s.bout i)).trans (orb.mp t).symm))).elim
theorem cut (h : Proper p M) : Cut s.big s.keep s.f s.A :=
  cleanOfExact (s.bare h) (s.clean h)
theorem root : Rooted s.keep s.f := by
  unfold Rooted; rw [Keep.old_root]
  exact s.dichotomy (memOrb _ _)
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
open Relation
theorem reach (d : D s.big) : ∃ u : D M,
    ReflTransGen (adjacent s.big) d (s.put (o u)) ∧ ReflTransGen (adjacent s.big) (s.put (o u)) d := by
  obtain ⟨(x|i|i),rfl⟩ := s.put.surjective d
  · exact ⟨x,.refl,.refl⟩
  · exact ⟨_,facialWalk (s.ainFace i).symm,facialWalk (s.ainFace i)⟩
  · have t := (orb.mp (s.bout i)).symm.trans (orb.mp s.yout)
    exact ⟨_,facialWalk t,facialWalk t.symm⟩
theorem conn (h : Proper p M) : Connected s.big := by
  intro d e
  obtain ⟨x,hx,_⟩ := s.reach d
  obtain ⟨y,_,hy⟩ := s.reach e
  suffices ∀ u v, ReflTransGen (adjacent M) u v →
      ReflTransGen (adjacent s.big) (s.put (o u)) (s.put (o v)) from
    hx.trans ((this x y (h.conn _ _)).trans hy)
  intro u v t
  induction t with
  | refl => exact .refl
  | tail _ g ih =>
    apply ih.tail
    rcases g with e|rfl
    · exact .inl ((s.same _ _).mpr e)
    · exact .inr (s.flip _)
theorem baseProper (h : Proper p M) : Proper p s.keep.small := by rw [s.recovery]; exact h
theorem proper (h : Proper p M) : Proper p s.big := by
  have c := s.cut h
  have q := s.baseProper h
  refine ⟨s.basic h,s.conn h,?_,s.valence h,?_,?_⟩
  · have a := vertexCount c s.line
    have b := faceCount c s.line s.root
    have d := darts c
    have u := q.euler
    unfold Euler at *
    omega
  · intro t e
    by_cases g : t=orbit (face s.big) s.f
    · exact .inr (g.symm ▸ s.hex)
    have u := mem_erase.mpr ⟨g,e⟩
    rw [←mapInside c s.line s.root] at u
    obtain ⟨v,j,rfl⟩ := mem_image.mp u
    rw [card_image_of_injective _ s.keep.inj]; exact q.sizes _ j
  · rw [←pentCount c s.line s.root s.hex]; exact q.count
theorem passage (j : ℕ) (hj : j<6-k) :
    ((face s.big)^j) s.f=s.put (o (((face M)^j) s.x)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have n : ((face M)^(j+1)) s.x ≠ s.x := fun e =>
      by have := s.fresh (j+1) 0 hj.le (by omega) e; omega
    have m : ((face M)^(j+1)) s.x ≠ s.y := fun e =>
      by have := s.fresh (j+1) _ hj.le le_rfl e; omega
    rw [pow_succ',mul_apply,ih (by omega),oldStep,←mul_apply,←pow_succ',enter,if_neg n,if_neg m]
theorem atLast : ((face s.big)^(6-k)) s.f=s.put (a s.first) := by
  have l := s.hi
  have q : 6-k=5-k+1 := by omega
  have v : face M (((face M)^(5-k)) s.x) = s.y := by rw [y,q,pow_succ',mul_apply]
  rw [q,pow_succ',mul_apply,passage _ _ (by omega),oldStep,v,enter,if_neg s.ne.symm,if_pos rfl]
theorem trace (h : Proper p M) : Stretches s.big s.A s.f s.f (s.put (o s.y)) := by
  obtain ⟨x,y,t⟩ := stretches (s.cut h) s.line s.hex
  have v : x∉s.A := fun g => t.inner 0 (by have:=t.short;omega) (.inl g)
  obtain ⟨i,_,e⟩ := mem_image.mp t.back
  change s.put (a i)=(face s.big).symm x at e
  have g : face s.big (s.put (a i))=x := by rw [e, Equiv.apply_symm_apply]
  have z := s.endsAt i (by rw [g]; exact v)
  rw [z,s.astop] at g
  subst x
  have r := t.across
  rw [s.ac,s.atLast,s.flip] at r
  change face s.big (s.put (b s.first))=y at r
  rw [s.bstep,if_pos (show s.first.val=0 from rfl)] at r
  rw [r];exact t
noncomputable def frame (h : Proper p M) : Frame s.big s.keep s.f s.A k :=
  ⟨s.cut h,s.line,s.hex,s.ac,s.x,s.put (o s.y),s.trace h⟩
noncomputable def output (h : Proper p M) : Output s.big s.f s.A p k := by
  let T := s.frame h
  have m := (outsideAfter T.cut s.line s.root T.mark).mpr (.inl T.stretch.here)
  refine ⟨s.keep,T,s.baseProper h,m,?_,?_,fun g => hitAfter g T.cut s.line s.root s.hex⟩
  · have a := (wordAfter T.cut s.line s.root s.hex m).trans (readStrip T.stretch (s.proper h) T.cut)
    rwa [T.len] at a
  · have a := darts T.cut; rwa [T.len] at a
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
theorem rightInverse (h : Proper p M) :
    Proper p s.big ∧ ExactContact s.big s.f s.A ∧
    ∃ X : Output s.big s.f s.A p k, X.K.small=M ∧
      SameMarked X.K.small M X.frame.mark s.x := by
  refine ⟨s.proper h,s.clean h,s.output h,s.recovery,Equiv.refl _,?_,?_,rfl⟩
  · exact fun d => DFunLike.congr_fun s.backFlip d
  · exact fun d => DFunLike.congr_fun s.backTurn d
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
variable {N : MapData} (t : Site N k) (e : D M ≃ D N)
variable (rev : ∀ d, N.turn (e (M.turn d))=e d)
  (left : N.turn (e s.x)=t.y) (right : N.turn (e s.y)=t.x)
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
variable {N : MapData} (t : Site N k) (e : D M ≃ D N)
  (flipE : ∀ d, e (M.flip d)=N.flip (e d))
  (rev : ∀ d, N.turn (e (M.turn d))=e d)
  (right : N.turn (e s.y)=t.x)
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
structure Track (M : MapData) (n : ℕ) where
  d : ℕ → D M
  exposed : ∀ i ≤ n, d i ∈ outside M
  stepF : ∀ i < n, face M (d i)=d (i+1)
  distinct : ∀ i j, i ≤ n → j ≤ n → d i=d j → i=j
namespace Track
variable (u : Track M n)
include u in
theorem length : n < (outside M).card := by
  have z : (range (n+1)).image u.d ⊆ outside M := by
    intro d e
    obtain ⟨i,g,rfl⟩ := mem_image.mp e
    exact u.exposed i (Nat.le_of_lt_succ (mem_range.mp g))
  have a := card_le_card z
  rw [card_image_iff.mpr (by
    intro i g j f
    exact u.distinct i j (Nat.le_of_lt_succ (mem_range.mp g)) (Nat.le_of_lt_succ (mem_range.mp f))),
    card_range] at a
  exact a
theorem walk (q j : ℕ) (e : q+j ≤ n) : ((face M)^j) (u.d q)=u.d (q+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ',mul_apply,ih (by omega),u.stepF _ (by omega),Nat.add_assoc]
def block (u : Track M n) (q : ℕ) : Prop :=
  degree M (u.d q)=2 ∧ degree M (u.d n)=2 ∧ ∀ i, q < i → i < n → degree M (u.d i)=3
def site (a : 3 ≤ k) (b : k≤5) (l : q+(6-k)=n) (w : u.block q) : Site M k where
  lo := a
  hi := b
  x := u.d q
  rim := u.exposed q (by omega)
  short := by have := u.length; omega
  ends := ⟨w.1,by rw [u.walk _ _ l.le,l];exact w.2.1⟩
  mid := by intro j g f; rw [u.walk _ _ (by omega)]; exact w.2.2 _ (by omega) (by omega)
  fresh := by
    intro i j g f t
    rw [u.walk _ _ (by omega),u.walk _ _ (by omega)] at t
    exact Nat.add_left_cancel (u.distinct _ _ (by omega) (by omega) t)
variable (s : Site M k) (l : q+(6-k)=n) (x : s.x=u.d q)
include l x in
theorem lastOld : s.y=u.d n := by rw [y,x,u.walk _ _ l.le,l]
include l x in
theorem untouched (i : ℕ) (e : i < q) : ¬ s.part (u.d i) := by
  rintro ⟨j,h,g⟩
  rw [x,u.walk _ _ (by omega)] at g
  have := u.distinct _ _ (by omega) (by omega) g
  omega
end Track
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
namespace Track
variable (u : Track M n) (s : Site M k)
def penult (s : Site M k) : Fin k := ⟨k-2,by have := s.lo;omega⟩
theorem diff : penult s ≠ s.last := by
  intro g; have a := congrArg Fin.val g; have := s.lo
  simp only [penult,last] at a; omega
noncomputable def follow (q i : ℕ) :=
  if i < q then s.put (o (u.d i)) else if i=q then s.put (b s.last) else s.put (b (penult s))
section
variable (l : q+(6-k)=n) (x : s.x=u.d q)
include l x in
theorem advance (i : ℕ) (e : i < q+1) :
    face s.big (u.follow s q i)=u.follow s q (i+1) := by
  have v := s.hi
  by_cases f : i < q
  · have m : u.d (i+1)≠s.y := by
      rw [u.lastOld s l x]
      intro g;have := u.distinct _ _ (by omega) le_rfl g;omega
    rw [follow,if_pos f,oldStep,u.stepF _ (by omega),enter,if_neg m,follow,x]
    by_cases t : i+1=q
    · rw [t,if_pos rfl,if_neg (lt_irrefl _),if_pos rfl]
    have g : u.d (i+1)≠u.d q := fun a => t (u.distinct _ _ (by omega) (by omega) a)
    rw [if_neg g,if_pos (by omega)]
  rw [show i=q by omega]
  simp [follow,bstep,last,penult,show k-1≠0 by have:=s.lo;omega]
  exact congrArg b (Fin.ext (by simp [Nat.sub_sub]))
end
noncomputable def feed (l : q+(6-k)=n) (x : s.x=u.d q) : Track s.big (q+1) where
  d := u.follow s q
  exposed := by
    intro i _
    unfold follow
    split
    · rename_i g
      exact s.oldOutside (u.exposed _ (by omega)) (u.untouched s l x i g)
    split <;> exact s.bout _
  stepF := u.advance s l x
  distinct := by
    intro i j g f m
    unfold follow at m
    split_ifs at m <;> simp only [Equiv.apply_eq_iff_eq,o,b,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq,diff,Ne.symm (diff s)] at m
    all_goals first | contradiction | omega | exact u.distinct _ _ (by omega) (by omega) m
end Track
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
namespace Track
variable (u : Track M n) (s : Site M k) (l : q+(6-k)=n) (x : s.x=u.d q)
def deg (u : Track M n) (i : ℕ) := degree M (u.d i)
theorem feedEnd (h : Proper p M) :
    (u.feed s l x).deg q=3 ∧ (u.feed s l x).deg (q+1)=2 := by
  have m := s.lo
  have g := (s.newD (penult s) s.last (by simp [penult,last];omega)).1
  simp [deg,feed,follow,s.degX h,g]
theorem feedOld (h : Proper p M) (i : ℕ) (e : i < q) :
    (u.feed s l x).deg i=u.deg i := by
  have m := s.hi
  have dis (j : ℕ) (l' : q ≤ j) (l'' : j ≤ n) : ¬ M.turn.SameCycle (u.d i) (u.d j) := by
    intro r
    have t := h.basic.faceSimple _ _ ((orb.mp (u.exposed i (by omega))).symm.trans
      (orb.mp (u.exposed j l''))) r
    have := u.distinct i j (by omega) l'' t
    omega
  have a : ¬M.turn.SameCycle (u.d i) s.x := by rw [x];exact dis q le_rfl (by omega)
  have b : ¬M.turn.SameCycle (u.d i) s.y := by rw [u.lastOld s l x];exact dis n (by omega) le_rfl
  simp [deg,feed,follow,e,s.oldD h,a,b]
end Track
def Fits (w : ℕ → ℕ) : ℕ → List ℕ → Prop
  | q, [] => q=0
  | q, k::ks => 3 ≤ k ∧ k≤4 ∧ ∃ r, r+(5-k)=q ∧ w r=2 ∧
    (∀ i, r < i → i < q → w i=3) ∧ Fits w r ks
theorem fits_transport {w z : ℕ → ℕ} {ks : List ℕ} (f : Fits w q ks)
    (g : ∀ i, i < q → z i=w i) : Fits z q ks := by
  induction ks generalizing q with
  | nil => exact f
  | cons k ks ih =>
    obtain ⟨a,b,r,l,h,t,v⟩ := f
    exact ⟨a,b,r,l,(g r (by omega)).trans h,fun i u e => (g i e).trans (t i u e),
      ih v (fun i e => g i (by omega))⟩
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
inductive Builds (p : ℕ) : {M : MapData} → {n : ℕ} → Track M n → List ℕ → MapData → Prop
| done {M : MapData} {n : ℕ} (u : Track M n) (h : Proper p M) : Builds p u [] M
| add {M : MapData} {n q k : ℕ} {ks : List ℕ} {N : MapData} (u : Track M n) (s : Site M k)
    (l : q+(6-k)=n) (x : s.x=u.d q)
    (h : Proper p M) (g : Proper p s.big)
    (c : ExactContact s.big s.f s.A)
    (X : Output s.big s.f s.A p k)
    (back : X.K.small=M) (mark : SameMarked X.K.small M X.frame.mark s.x)
    (tail : Builds p (u.feed s l x) ks N) : Builds p u (k::ks) N
theorem buildRow (h : Proper p M) (u : Track M n) (a : 3 ≤ k) (b : k≤5)
    (l : q+(6-k)=n) (w : u.block q) {ks : List ℕ} (v : Fits u.deg q ks) :
    ∃ N, Builds p u (k::ks) N ∧ Proper p N ∧ N.size=M.size+2*(k::ks).sum := by
  induction ks generalizing M n q k with
  | nil =>
    let s := u.site a b l w
    obtain ⟨g,c,X,r,m⟩ := s.rightInverse h
    refine ⟨s.big,.add u s l rfl h g c X r m (.done _ g),g,?_⟩
    have t := X.size
    rw [r] at t
    simpa using t.symm
  | cons j js ih =>
    let s := u.site a b l w
    obtain ⟨g,c,X,r,m⟩ := s.rightInverse h
    let z := u.feed s l rfl
    obtain ⟨aj,bj,f,eq,st,mid,rem⟩ := v
    have deg : ∀ i, i < q → z.deg i=u.deg i := u.feedOld s l rfl h
    have e : z.deg q=3 ∧ z.deg (q+1)=2 := u.feedEnd s l rfl h
    have nextB : z.block f := by
      refine ⟨(deg f (by omega)).trans st,e.2,?_⟩
      intro i t y
      by_cases o : i=q
      · subst i;exact e.1
      exact (deg i (by omega)).trans (mid i t (by omega))
    obtain ⟨N,B,G,L⟩ := ih g z aj (by omega) (by omega : f+(6-j)=q+1)
      nextB (fits_transport rem (fun i t => deg i (by omega)))
    refine ⟨N,.add u s l rfl h g c X r m B,G,?_⟩
    have t := X.size
    rw [r] at t
    rw [List.sum_cons];omega
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
theorem powersDistinct {x : D M} (d : x ∈ outside M) {i j : ℕ}
    (b : j < (outside M).card) (a : i < j) (e : ((face M)^i) x=((face M)^j) x) : False := by
  let S := (range j).image (fun r => ((face M)^r) x)
  have cover (m : ℕ) : ((face M)^m) x ∈ S := by
    induction m with
    | zero => exact mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    | succ m ih =>
      obtain ⟨r,t,g⟩ := mem_image.mp ih
      change ((face M)^r) x=((face M)^m) x at g
      rw [pow_succ',mul_apply,←g,←mul_apply,←pow_succ']
      by_cases v : r+1=j
      · rw [v];exact mem_image.mpr ⟨i,mem_range.mpr a,e⟩
      exact mem_image.mpr ⟨r+1,mem_range.mpr (by have := mem_range.mp t;omega),rfl⟩
  have u : outside M ⊆ S := by
    intro y m
    obtain ⟨r,rfl⟩ := ((orb.mp d).symm.trans (orb.mp m)).exists_nat_pow_eq
    exact cover r
  have z := (card_le_card u).trans (show S.card ≤ j from card_image_le.trans (card_range j).le)
  omega
def path {x : D M} (d : x ∈ outside M) (l : n < (outside M).card) : Track M n where
  d := fun i => ((face M)^i) x
  exposed := fun _ _ => orb.mpr (sameCycle_pow_right.mpr (orb.mp d))
  stepF := by intro i _; rw [pow_succ',mul_apply]
  distinct := by
    intro i j t m e
    exact le_antisymm (le_of_not_gt fun a => powersDistinct d (t.trans_lt l) a e.symm)
      (le_of_not_gt fun a => powersDistinct d (m.trans_lt l) a e)
theorem atWord (x : D M) (i : ℕ) (m : i < (outside M).card) :
    (boundaryWord M x)[i]?=some (degree M (((face M)^i) x)) := by
  simp [boundaryWord,m]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
variable {A : Finset (D M)} {f : D M} (X : Output M f A p k)
theorem admissible (a : 3 ≤ k) (b : k≤5) :
    ∃ s : Site X.K.small k, s.x=X.frame.mark := by
  let x := X.frame.mark
  let L := ((boundaryWord M X.frame.y).take ((outside M).card-k)).drop 1
  have w : boundaryWord X.K.small x=(2 :: List.replicate (5-k) 3) ++ (2::L) := X.word
  have v := congrArg List.length w
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append,
    List.length_cons,List.length_replicate] at v
  have l : 6-k < (outside X.K.small).card := by omega
  have atD (i : ℕ) (t : i≤6-k) :
      some (degree X.K.small (((face X.K.small)^i) x)) =
      ((2 :: List.replicate (5-k) 3) ++ (2::L))[i]? := by
    rw [←w,atWord _ _ (t.trans_lt l)]
  refine ⟨⟨a,b,x,X.marked,l,⟨?_,?_⟩,?_,(path X.marked l).distinct⟩,rfl⟩
  · simpa using atD 0 (by omega)
  · have z := atD (6-k) le_rfl
    rw [List.getElem?_append_right (by simp;omega),show 6-k-(2 :: List.replicate (5-k) 3).length=0
      by simp;omega] at z
    simpa using z
  · intro i g m
    have z := atD i m.le
    rw [List.getElem?_append_left (by simp;omega)] at z
    cases i with
    | zero => omega
    | succ j => simpa [show j<5-k by omega] using z
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)
theorem reroot : Rooted X.K f := by
  rcases (faceCriterion X.frame.cut.toBare X.frame.line).mp (orb.mp X.marked) with t|t
  · exact .inl (X.frame.stretch.here.trans t.symm)
  · exact t.1
theorem live {d : D X.K.small} (m : d ∈ outside X.K.small) (h : degree X.K.small d=3) :
    degree M (X.K.old d)=3 ∧ (∀ z, ErasedDart M A z → ¬ M.turn.SameCycle (X.K.old d) z) := by
  have c := X.frame.cut
  have e (z : D M) (r : ErasedDart M A z) (t : M.turn.SameCycle (X.K.old d) z) : False := by
    have u := (atEnd c X.frame.line X.reroot r t.symm).2.1
    omega
  refine ⟨?_,e⟩
  · rw [labelRule c X.frame.line X.reroot m,label] at h
    split at h <;> first | contradiction | exact h
theorem pairStep {d : D X.K.small} (h₂ : degree X.K.small (face X.K.small d)=3) :
    X.K.old (face X.K.small d)=face M (X.K.old d) := by
  have c := X.frame.cut
  · rw [advanceRule c,advance]
    split
    · rename_i v
      have z := (advanceRule c d)
      rw [advance,if_pos v] at z
      have g : M.turn.SameCycle (face M (X.K.old d)) (X.K.old (face X.K.small d)) := by
        rw [z,show ∀ u, face M (M.flip u)=M.turn u from fun u => by rw [face,mul_apply,c.localData.inv]]
        exact step _ _
      exact False.elim (by
        have u := (atEnd c X.frame.line X.reroot v g).2.1
        omega)
    · rfl
end Disk.Output
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)
theorem newArc (a : 3 ≤ k) (b : k≤5) {d : D X.K.small}
    (u : (face M).SameCycle f (X.K.old d)) :
    ∃ j : ℕ, j<6-k ∧ ((face X.K.small)^j) X.frame.mark=d := by
  obtain ⟨s,g⟩ := admissible X a b
  let F := fun i : ℕ => X.K.old (((face X.K.small)^i) X.frame.mark)
  have t := X.frame.stretch
  have v : (range (6-k)).image F ⊆ orbit (face M) f \ A := by
    intro z h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    have w : i<6-A.card := by rw [X.frame.len];exact mem_range.mp m
    have h (j : ℕ) : F j=(advance M A)^[j] (X.K.old X.frame.mark) := by
      unfold F
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ',mul_apply,advanceRule X.frame.cut,ih,Function.iterate_succ_apply']
    rw [h,straight t.inner i w]
    exact mem_sdiff.mpr ⟨orb.mpr (sameCycle_pow_right.mpr t.here),fun r => t.inner i w (.inl r)⟩
  have e := eq_of_subset_of_card_le v (by
    rw [card_sdiff_of_subset X.frame.cut.arc.sub,X.frame.hex,X.frame.len,
      card_image_iff.mpr (by
        intro i m j n r
        have l := X.K.inj r
        exact s.fresh i j (mem_range.mp m).le (mem_range.mp n).le (by rw [g];exact l)),card_range])
  have l : X.K.old d ∈ orbit (face M) f \ A :=
    mem_sdiff.mpr ⟨orb.mpr u,fun r => safe X.frame.cut.toBare d (.inl r)⟩
  rw [←e] at l
  obtain ⟨j,z,r⟩ := mem_image.mp l
  exact ⟨j,mem_range.mp z,X.K.inj r⟩
theorem disjointGuard {z : D M} (hz : z ∈ vertices M A) {d : D X.K.small}
    (m : d ∈ outside X.K.small) (h : degree X.K.small d=3) :
    ¬M.turn.SameCycle (X.K.old d) z := by
  intro v
  have e := (X.live m h).2
  rcases (vert _).mp hz with r|r
  · exact e _ (.inl r) v
  have t := tailFlip ((face M).symm z)
  rw [Equiv.apply_symm_apply] at t
  exact e _ (.inr (by rw [X.frame.cut.localData.inv];exact r)) (v.trans t.symm)
end Disk.Output
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)
variable (a : 3 ≤ k) (b : k≤5) {z : D M} (m : z ∈ vertices M A) (guard : Guard M z)
include a b m guard in
theorem badIff (d : D X.K.small) :
    (d ∈ outside X.K.small ∧ degree X.K.small d=3 ∧
      degree X.K.small (face X.K.small d)=3) ↔ k=3 ∧ d=face X.K.small X.frame.mark := by
  obtain ⟨s,g⟩ := admissible X a b
  constructor
  · rintro ⟨r,h,h'⟩
    have r' := (out_step _).mpr r
    have u := (outsideAfter X.frame.cut X.frame.line X.reroot d).mp r
    have v : (face M).SameCycle f (X.K.old d) := by
      rcases u with t|t
      · exact t
      have e := X.pairStep h'
      have q := (X.live r' h').1
      rw [e] at q
      rcases guard _ (orb.mpr t) (X.live r h).1 q with j|j
      · exact (X.disjointGuard m r h j).elim
      · rw [←e] at j
        exact (X.disjointGuard m r' h' j).elim
    obtain ⟨i,t,rfl⟩ := X.newArc a b v
    have n : i≠0 := by
      intro c; rw [c,pow_zero,one_apply,←g,s.ends.1] at h;contradiction
    have u' : i+1≠6-k := by
      intro c
      rw [←mul_apply,←pow_succ',c,←g,s.ends.2] at h'
      contradiction
    exact ⟨by omega,by rw [show i=1 by omega,pow_one]⟩
  · rintro ⟨e,rfl⟩
    rw [←g]
    refine ⟨(out_step _).mpr s.rim,?_,?_⟩
    · simpa using s.mid 1 (by omega) (by omega)
    · simpa [pow_succ',mul_apply] using s.mid 2 (by omega) (by omega)
include a b m guard in
theorem passGuard :
    Guard X.K.small (((face X.K.small)^(5-k)) X.frame.mark) := by
  intro d r h h'
  obtain ⟨e,t⟩ := (X.badIff a b m guard d).mp ⟨r,h,h'⟩
  right
  rw [t,show 5-k=1+1 by omega,pow_succ',mul_apply,pow_one]
end Disk.Output
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)
theorem otherFace {N : MapData} (h : Local N) {d : D N} (m : d ∈ outside N) :
    N.flip d ∉ outside N := by
  intro u
  have t := (out_step _).mpr u
  have v : face N (N.flip d)=N.turn d := by rw [face,mul_apply,h.inv]
  rw [v] at t
  exact h.move _ (h.faceSimple _ _ ((orb.mp t).symm.trans (orb.mp m)) (step _ _).symm)
theorem oldFace {d : D X.K.small} (h : d ∈ outside X.K.small) :
    (orbit (face X.K.small) (X.K.small.flip d)).image X.K.old =
      orbit (face M) (M.flip (X.K.old d)) := by
  have t := mt (outsideAfter X.frame.cut X.frame.line X.reroot (X.K.small.flip d)).mpr
    (otherFace X.proper.basic h)
  rw [imageFace X.frame.cut X.frame.line t,X.K.flip]
noncomputable def nextD := ((face X.K.small)^(5-k)) X.frame.mark
theorem nextRim : X.nextD ∈ outside X.K.small :=
  orb.mpr (sameCycle_pow_right.mpr (orb.mp X.marked))
theorem nextFace (a : 3 ≤ k) (b : k≤5) :
    (orbit (face X.K.small) (X.K.small.flip X.nextD)).image X.K.old =
      orbit (face M) (M.flip X.frame.y) := by
  obtain ⟨s,g⟩ := admissible X a b
  have r : face X.K.small X.nextD = s.y := by
    rw [nextD,←g,Site.y,show 6-k=5-k+1 by omega,pow_succ',mul_apply]
  have h : degree X.K.small (face X.K.small X.nextD)=2 := by rw [r];exact s.ends.2
  have z := X.proper.basic
  have t : face X.K.small (X.K.small.flip (face X.K.small X.nextD))=X.K.small.flip X.nextD := by
    rw [face,mul_apply,z.inv]
    exact (z.ofTwo h (tailFlip _).symm (z.move _)).1
  have e := sameOrb (step (face X.K.small) (X.K.small.flip (face X.K.small X.nextD)))
  rw [t] at e
  rw [←e, X.oldFace ((out_step _).mpr X.nextRim),X.frame.endMark, r,Site.y,g]
end Disk.Output
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
structure Slot (M : MapData) (d : D M) (k : ℕ) : Prop where
  outer : d ∈ outside M
  pos : 0 < k
  left : degree M d=3
  right : degree M (((face M)^k) d)=3
  mid : ∀ i : ℕ, 0 < i → i < k → degree M (((face M)^i) d)=2
namespace Slot
variable {d : D M} (w : Slot M d k) (h : Local M)
def rev (M : MapData) (d : D M) (i : ℕ) := M.flip (((face M)^i) d)
def block (M : MapData) (d : D M) (k : ℕ) := (range k).image (rev M d)
theorem mem {i : ℕ} (l : i < k) : rev M d i ∈ block M d k :=
  mem_image.mpr ⟨_,mem_range.mpr l,rfl⟩
include w h in
theorem share {x : D M} (v : x ∈ block M d k) : Shared M x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp v
  rw [Shared,rev,h.inv]
  exact orb.mpr (sameCycle_pow_right.mpr (orb.mp w.outer))
include w h in
theorem link (i : ℕ) (l : i+1 < k) : face M (rev M d (i+1))=rev M d i := by
  have a := w.mid (i+1) (by omega) l
  rw [pow_succ',mul_apply] at a
  unfold rev
  rw [pow_succ',mul_apply,show ∀ t, face M (M.flip t)=M.turn t by
    intro t; rw [face,mul_apply,h.inv]]
  exact (h.ofTwo a (tailFlip _).symm (h.move _)).1
include w h in
theorem noNext : face M (M.flip d) ∉ block M d k := by
  intro t
  have a := h.joint (w.share h (mem w.pos)) (w.share h t)
  change degree M (face M (M.flip d))=2 at a
  rw [face,mul_apply,h.inv,←deg_eq (step _ _),w.left] at a
  contradiction
include w in
theorem stopBack {i : ℕ} (l : i+1=k) : degree M (rev M d i)=3 := by
  have t := w.right
  rw [←l,pow_succ',mul_apply] at t
  exact (deg_eq (tailFlip _)).trans t
include w h in
theorem sub : block M d k ⊆ orbit (face M) (M.flip d) := by
  intro x m
  obtain ⟨i,r,rfl⟩ := mem_image.mp m
  have l := mem_range.mp r
  clear r m
  induction i with
  | zero => exact memOrb _ _
  | succ i ih =>
    rw [orb,←sameCycle_apply_right (f:=face M),w.link h i l]
    exact orb.mp (ih (by omega))
end Slot
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
namespace Slot
variable {d : D M} (w : Slot M d k) (h : Local M)
include w in
theorem count : (block M d k).card=k := by
  have sep (i j : ℕ) (a : i < j) (b : j < k) (e : rev M d i = rev M d j) : False := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le a.le
    unfold rev at e
    rw [pow_add,mul_apply] at e
    have eq := ((face M)^i).injective (M.flip.injective e)
    have z := w.mid t (by omega) (by omega)
    rw [←eq,w.left] at z
    contradiction
  rw [block,card_image_iff.mpr (by
    intro i a j b e
    exact le_antisymm (le_of_not_gt fun t => sep j i t (mem_range.mp a) e.symm)
      (le_of_not_gt fun t => sep i j t (mem_range.mp b) e)),card_range]
include w h in
theorem before {x : D M} (m : x ∈ block M d k) (t : (face M).symm x ∉ block M d k) :
    x=rev M d (k-1) := by
  obtain ⟨i,r,rfl⟩ := mem_image.mp m
  have l := mem_range.mp r
  by_cases a : i+1 < k
  · exfalso;apply t;rw [←w.link h i a,Equiv.symm_apply_apply];exact mem a
  rw [show k-1=i by omega]
include w h in
theorem after {x : D M} (m : x ∈ block M d k) (t : face M x ∉ block M d k) :
    x=M.flip d := by
  obtain ⟨i,r,rfl⟩ := mem_image.mp m
  have l := mem_range.mp r
  cases i with
  | zero => rfl
  | succ i =>
    exfalso;apply t;rw [w.link h i l];exact mem (by omega)
include w h in
theorem interval : Interval M (block M d k) :=
  ⟨fun _ m t _ n u => (w.before h m t).trans (w.before h n u).symm,
   fun _ m t _ n u => (w.after h m t).trans (w.after h n u).symm⟩
include w h in
theorem arc : Arc M (M.flip d) (block M d k) := by
  refine ⟨w.sub h,fun _ m => w.share h m,?_,?_,_,mem w.pos,w.noNext h⟩
  · intro x m t
    by_contra u
    rw [w.before h m u,w.stopBack (by have := w.pos;omega)] at t
    contradiction
  · intro x m t
    by_contra u
    rw [w.after h m u,face,mul_apply,h.inv,←deg_eq (step _ _),w.left] at t
    contradiction
end Slot
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
namespace Slot
variable {d : D M} (w : Slot M d k) (h : Local M)
theorem atStart (l : 0 < k) : M.flip d ∈ block M d k := mem l
include w in
theorem cut (g : Proper p M) (a : 3 ≤ k)
    (guard : Guard M d) (hex : (orbit (face M) (M.flip d)).card=6) :
    Nonempty (Output M (M.flip d) (block M d k) p k) := by
  have u := g.basic
  have t : M.turn.SameCycle d (face M (M.flip d)) := by
    rw [face,mul_apply,u.inv];exact step _ _
  have m : face M (M.flip d) ∈ vertices M (block M d k) :=
    mem_union_right _ (mem_image_of_mem _ (atStart w.pos))
  have G : Guard M (face M (M.flip d)) := fun j v l r =>
    (guard j v l r).imp (fun i => i.trans t) (fun i => i.trans t)
  have r := lossless g (w.arc u) (Disk.Output.otherFace u w.outer) hex
    (by rw [w.count];exact a) (w.interval u) m G
  rwa [w.count] at r
variable (X : Output M (M.flip d) (block M d k) p k)
include w in
theorem end_eq : X.frame.y=((face M)^k) d := by
  have z := X.frame.stretch.across
  change face M (M.flip X.frame.base)=X.frame.y at z
  have q := w.before X.frame.cut.localData X.frame.first X.frame.pred
  rw [q,rev,X.frame.cut.localData.inv,←mul_apply,←pow_succ',show k-1+1=k by have:=w.pos;omega] at z
  exact z.symm
include w in
theorem passes (a : 3 ≤ k) (b : k≤5) (guard : Guard M d) : Guard X.K.small X.nextD := by
  have u := X.frame.cut.localData
  have t : M.turn.SameCycle d (face M (M.flip d)) := by
    rw [face,mul_apply,u.inv];exact step _ _
  have m : face M (M.flip d) ∈ vertices M (block M d k) :=
    mem_union_right _ (mem_image_of_mem _ (atStart w.pos))
  exact X.passGuard a b m (fun j v l r => (guard j v l r).imp (fun i => i.trans t) (fun i => i.trans t))
end Slot
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex
namespace Disk.Output
variable {M : MapData} {k p : ℕ} {A : Finset (D M)} {f : D M} (X : Output M f A p k)
noncomputable def behind (j : ℕ) := ((face X.K.small)^j) (face X.K.small X.nextD)
theorem behindOut (j : ℕ) : X.behind j ∈ outside X.K.small :=
  orb.mpr (sameCycle_pow_right.mpr (orb.mp ((out_step _).mpr X.nextRim)))
theorem walkTail (j : ℕ) :
    X.K.old (X.behind j)=(advance M A)^[j] X.frame.y := by
  have b := X.frame.stretch.short
  rw [X.frame.len] at b
  induction j with
  | zero =>
    rw [behind,pow_zero,one_apply,nextD,←mul_apply,←pow_succ',
      show 5-k+1=6-k by omega,←X.frame.endMark,Function.iterate_zero_apply]
  | succ j ih =>
    unfold behind at *
    rw [pow_succ',mul_apply,advanceRule X.frame.cut,ih,Function.iterate_succ_apply']
theorem tailDeg (i : ℕ) (a : 0 < i) (b : i < (outside M).card-k) :
    degree X.K.small (X.behind i)=degree M (((face M)^i) X.frame.y) := by
  rw [labelRule X.frame.cut X.frame.line X.reroot (X.behindOut i),X.walkTail]
  cases i with
  | zero => omega
  | succ i => exact outsideLabel X.frame.stretch i (by rw [X.frame.len];exact b)
theorem tailSize (i : ℕ) (b : i < (outside M).card-k) :
    (orbit (face X.K.small) (X.K.small.flip (X.behind i))).card =
      (orbit (face M) (M.flip (((face M)^i) X.frame.y))).card := by
  have e := congrArg Finset.card (X.oldFace (X.behindOut i))
  rw [card_image_of_injective _ X.K.inj,X.walkTail,
    straight X.frame.stretch.outer i (by rw [X.frame.len];exact b)] at e
  exact e
theorem headDeg (a : 3 ≤ k) (b : k≤4) :
    degree X.K.small X.nextD=3 ∧ degree X.K.small (X.behind 0)=2 := by
  obtain ⟨s,e⟩ := admissible X a (by omega)
  rw [behind,pow_zero,one_apply,nextD,←e,←mul_apply,←pow_succ',show 5-k+1=6-k by omega]
  exact ⟨s.mid _ (by omega) (by omega),s.ends.2⟩
end Disk.Output
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
def six (M : MapData) (d : D M) := (orbit (face M) (M.flip d)).card=6
def along (M : MapData) (d : D M) (j : ℕ) := ((face M)^j) d
def Runs (M : MapData) (v : ℕ → D M) : ℕ → List ℕ → Prop
| _, [] => True
| j, t::ts => (t=2 ∨ t=3) ∧ six M (v j) ∧ degree M (v (j+t))=3 ∧
   (∀ i, j < i → i < j+t → degree M (v i)=2) ∧ Runs M v (j+t) ts
structure Line (M : MapData) (d : D M) (k : ℕ) (ts : List ℕ) : Prop where
  lo : 3 ≤ k
  hi : k≤4
  room : k+ts.sum < (outside M).card
  slot : Slot M d k
  size : six M d
  tail : Runs M (along M (along M d k)) 0 ts
variable {A : Finset (D M)} {f : D M} (X : Output M f A p k)
theorem transfer {j : ℕ} {ts : List ℕ} (h : Runs M (along M X.frame.y) j ts)
    (l : j+ts.sum < (outside M).card-k) : Runs X.K.small X.behind j ts := by
  induction ts generalizing j with
  | nil => trivial
  | cons t ts ih =>
    rw [List.sum_cons] at l
    obtain ⟨e,g,u,v,w⟩ := h
    refine ⟨e,?_,?_,?_,ih w (by omega)⟩
    · unfold six;rw [X.tailSize _ (by omega)];exact g
    · rw [X.tailDeg _ (by omega) (by omega)];exact u
    · intro i a b;rw [X.tailDeg _ (by omega) (by omega)];exact v i a b
theorem runsShift {v z : ℕ → D M} {j r : ℕ} {ts : List ℕ}
    (e : ∀ i, z i=v (r+i)) (h : Runs M v (r+j) ts) : Runs M z j ts := by
  induction ts generalizing j with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b,c,d,g⟩ := h
    refine ⟨a,by rwa [e],by rwa [e,←Nat.add_assoc],?_,ih ?_⟩
    · intro i l u;rw [e];exact d _ (by omega) (by omega)
    · rwa [←Nat.add_assoc]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
variable {d : D M} {t : ℕ} {ts : List ℕ}
theorem shiftLine (r : Line M d k (t::ts))
    (X : Output M (M.flip d) (Slot.block M d k) p k) :
    Line X.K.small X.nextD (t+1) ts := by
  have v := r.tail
  unfold along at v
  rw [←r.slot.end_eq X] at v
  have a := r.lo
  have b := r.hi
  have len := r.room
  rw [List.sum_cons] at len
  obtain ⟨e,_,u,w,h⟩ := transfer X (j:=0) (ts:=t::ts) v (by rw [List.sum_cons];omega)
  have eq (j : ℕ) : ((face X.K.small)^(j+1)) X.nextD=X.behind j := by
    rw [pow_succ,mul_apply];rfl
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · have g := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at g
    omega
  · refine ⟨X.nextRim,by omega,(X.headDeg a b).1,?_,?_⟩
    · rw [eq];simpa using u
    · intro j l m
      cases j with
      | zero => omega
      | succ j =>
        rw [eq]
        by_cases n : j=0
        · rw [n];exact (X.headDeg a b).2
        exact w _ (by omega) (by omega)
  · have y := congrArg Finset.card (X.nextFace a (by omega))
    rw [card_image_of_injective _ X.K.inj] at y
    have q := r.tail
    obtain ⟨_,g,_⟩ := q
    rw [r.slot.end_eq X] at y
    exact y.trans g
  · rw [Nat.zero_add] at h
    apply runsShift (v:=X.behind) (r:=t)
    · intro i
      unfold along
      rw [eq,Disk.Output.behind,Disk.Output.behind,←mul_apply,←pow_add,Nat.add_comm i]
    · simpa using h
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
inductive Peels (p : ℕ) : {M : MapData} → D M → ℕ → List ℕ → MapData → Prop
| last {M : MapData} {d : D M} {k : ℕ}
    (X : Output M (M.flip d) (Slot.block M d k) p k) : Peels p d k [] X.K.small
| next {M N : MapData} {d : D M} {k t : ℕ} {ts : List ℕ}
    (X : Output M (M.flip d) (Slot.block M d k) p k)
    (tail : Peels p X.nextD (t+1) ts N) : Peels p d k (t::ts) N
theorem peelLine {d : D M} {ts : List ℕ} (h : Proper p M)
    (r : Line M d k ts) (g : Guard M d) :
    ∃ N, Peels p d k ts N ∧ Proper p N ∧ (Hit M → Hit N) ∧
      N.size+2*(k+ts.sum+ts.length)=M.size := by
  induction ts generalizing M d k with
  | nil =>
    obtain ⟨X⟩ := r.slot.cut h r.lo g r.size
    exact ⟨_,.last X,X.proper,X.rim,by simpa using X.size⟩
  | cons t ts ih =>
    obtain ⟨X⟩ := r.slot.cut h r.lo g r.size
    obtain ⟨N,u,v,w,z⟩ := ih X.proper (shiftLine r X) (r.slot.passes X r.lo (by have:=r.hi;omega) g)
    refine ⟨N,.next X u,v,fun a => w (X.rim a),?_⟩
    have l := X.size
    rw [List.sum_cons,List.length_cons]
    omega
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
variable {N : MapData} {d : D M} {e : D N}
theorem rootPoint (w : Slot M d k) (X : Output M (M.flip d) (Slot.block M d k) p k) :
    M.flip (X.frame.point (k-1))=d := by
  have a := w.pos
  have g : face M (X.frame.point (k-1))=X.K.old X.frame.mark := by
    rw [←X.frame.run.2,Frame.point,Frame.point,←mul_apply,←pow_succ',
      show k-1+1=k by omega]
  have m : face M (X.frame.point (k-1)) ∉ Slot.block M d k := by
    rw [g]; exact fun v => safe X.frame.cut.toBare _ (.inl v)
  rw [w.after X.frame.cut.localData (X.frame.run.1 _ (by omega)) m,X.frame.cut.localData.inv]
theorem oneLift (u : Slot M d k) (v : Slot N e k)
    (X : Output M (M.flip d) (Slot.block M d k) p k)
    (Y : Output N (N.flip e) (Slot.block N e k) p k)
    (m : SameMarked X.K.small Y.K.small X.frame.mark Y.frame.mark) : SameMarked M N d e := by
  obtain ⟨E,i,r,g⟩ := m
  have a := u.pos
  have t := X.frame.back Y.frame E (i:=k-1) (by omega)
  rw [rootPoint u X,rootPoint v Y] at t
  exact ⟨_,X.frame.liftFlip Y.frame E i,X.frame.liftTurn Y.frame E i r g,t⟩
theorem pullMark (n : ℕ) (h : SameMarked M N (((face M)^n) d) (((face N)^n) e)) :
    SameMarked M N d e := by
  obtain ⟨E,i,r,g⟩ := h
  have v (j : ℕ) : E (((face M)^j) d)=((face N)^j) (E d) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply,mul_apply,←ih]
      exact (r _).trans (congrArg N.turn (i _))
  rw [v] at g
  exact ⟨E,i,r,((face N)^n).injective g⟩
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
inductive Records (p : ℕ) : {M : MapData} → D M → ℕ → List ℕ → {N : MapData} → D N → Prop
| last {M : MapData} {d : D M} {k : ℕ} (w : Slot M d k)
    (X : Output M (M.flip d) (Slot.block M d k) p k) : Records p d k [] X.frame.mark
| next {M N : MapData} {d : D M} {e : D N} {k t : ℕ} {ts : List ℕ}
    (w : Slot M d k) (X : Output M (M.flip d) (Slot.block M d k) p k)
    (tail : Records p X.nextD (t+1) ts e) : Records p d k (t::ts) e
variable {d : D M} {ts : List ℕ} {N : MapData} {v : D N}
theorem finalMark (r : Line M d k ts) (a : Peels p d k ts N) :
    ∃ v : D N, v ∈ outside N ∧ Records p d k ts v := by
  induction a with
  | last X => exact ⟨_,X.marked,.last r.slot X⟩
  | next X _ ih =>
    obtain ⟨y,g,l⟩ := ih (shiftLine r X)
    exact ⟨y,g,.next r.slot X l⟩
theorem reflectRow {M' N' : MapData} {d' : D M'} {v' : D N'}
    (a : Records p d k ts v) (b : Records p d' k ts v') (e : SameMarked N N' v v') :
    SameMarked M M' d d' := by
  induction a generalizing M' N' with
  | last w X =>
    cases b with
    | last w' Y => exact oneLift w w' X Y e
  | @next _ _ _ _ k t ts w X _ ih =>
    cases b with
    | next w' Y h =>
      exact oneLift w w' X Y (pullMark (5-k) (ih h e))
theorem markedPeel (h : Proper p M) (r : Line M d k ts) (g : Guard M d) :
    ∃ (N : MapData) (v : D N), v ∈ outside N ∧ Records p d k ts v ∧ Proper p N ∧
      (Hit M → Hit N) ∧ N.size + 2*(k+ts.sum+ts.length)=M.size ∧
      ∀ (M' N' : MapData) (d' : D M') (v' : D N'),
        Records p d' k ts v' → SameMarked N N' v v' → SameMarked M M' d d' := by
  obtain ⟨N,u,j,w,l⟩ := peelLine h r g
  obtain ⟨x,a,b⟩ := finalMark r u
  exact ⟨_,_,a,b,j,w,l,fun _ _ _ _ c e => reflectRow b c e⟩
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex.Site
variable {M : MapData} {k p : ℕ} (s : Site M k)
theorem backRun (j : ℕ) (l : j < k) :
    ((face s.big)^j) s.big.root=s.put (b ⟨k-1-j,by omega⟩) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',mul_apply,ih (by omega),bstep,if_neg (by simp;omega)]
    exact congrArg (fun i => s.put (b i)) (Fin.ext (by simp [Nat.sub_sub,Nat.add_assoc]))
theorem outerSlot (h : Proper p M) : Slot s.big s.big.root k := by
  have a := s.lo
  refine ⟨memOrb _ _,by omega,s.degX h,?_,?_⟩
  · have r := s.backRun (k-1) (by omega)
    rw [show (face s.big)^k=(face s.big)^(k-1+1) by rw [Nat.sub_add_cancel (by omega)],
      pow_succ',mul_apply,r,bstep,if_pos (by simp),s.oldD h,if_pos (Or.inr SameCycle.rfl)]
  · intro j m l
    rw [s.backRun j l]
    exact (s.newD _ ⟨k-j,by omega⟩ (by simp;omega)).1
theorem full (h : Proper p M) : Slot.block s.big s.big.root k=s.A := by
  apply eq_of_subset_of_card_le _ (by rw [s.ac,(s.outerSlot h).count])
  intro u v
  obtain ⟨j,m,rfl⟩ := mem_image.mp v
  rw [Slot.rev,s.backRun j (mem_range.mp m),s.flip]
  exact s.ain _
theorem reset {N : MapData} {K : Keep N} {u v : D N} {B : Finset (D N)}
    (c : Cut N K u B) (e : (face N).SameCycle u v) : Cut N K v B := by
  obtain ⟨⟨l,a,i,m⟩,r⟩ := c
  have j := sameOrb e
  refine ⟨⟨l,?_,fun g => i (orb.mpr ((orb.mp g).trans e.symm)),m⟩,?_⟩
  · exact ⟨by rw [←j];exact a.sub,a.shared,a.left,a.right,a.stop⟩
  · rw [←j];exact r
theorem standard (h : Proper p M) :
    ∃ X : Output s.big (s.big.flip s.big.root) (Slot.block s.big s.big.root k) p k,
    X.K.small=M ∧ HEq X.frame.mark s.x := by
  have v : (face s.big).SameCycle s.f (s.big.flip s.big.root) := by
    change (face s.big).SameCycle s.f (s.big.flip (s.put (b s.last)))
    rw [s.flip];exact s.ainFace _
  rw [s.full h]
  have c := reset (s.cut h) v
  have t := s.trace h
  let T : Frame s.big s.keep (s.big.flip s.big.root) s.A k :=
    ⟨c,s.line,by rw [←sameOrb v];exact s.hex,s.ac,s.x,s.put (o s.y),
      ⟨t.short,t.room,v.symm,t.back,t.inner,t.front,t.across,t.outer⟩⟩
  refine ⟨⟨s.keep,T,s.baseProper h,(s.output h).marked,(s.output h).word,
    (s.output h).size,(s.output h).rim⟩,s.recovery,?_⟩
  exact HEq.rfl
end AddHex.Site
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
variable {N : MapData} {d : D M} {v : D N} {ts : List ℕ} {j t : ℕ}
theorem recordsCast {P : MapData} {y : D P} (a : Records p d j ts v)
    (g : N=P) (m : HEq v y) : Records p d j ts y := by
  subst P
  rw [←eq_of_heq m];exact a
def lastK (j : ℕ) (ts : List ℕ) := ((ts.reverse.head?).map (·+1)).getD j
theorem lastK_cons (l : ℕ) : lastK j (l::ts)=lastK (l+1) ts := by
  unfold lastK;rw [List.reverse_cons]
  cases ts.reverse <;> rfl
theorem recordMore {z : D N} (a : Records p d j ts v)
    (pos : 0 < k) (w : Slot N z k) (Y : Output N (N.flip z) (Slot.block N z k) p k)
    (e : ((face N)^(5-lastK j ts)) v=z) :
    Records p d j (ts++[k-1]) Y.frame.mark := by
  induction a with
  | @last M d j u X =>
    change X.nextD=z at e
    subst z
    apply Records.next u X
    rw [Nat.sub_add_cancel pos]
    exact .last w Y
  | @next M N d v j l ts u X a ih =>
    rw [List.cons_append]
    rw [lastK_cons] at e
    exact .next u X (ih w Y e)
def Packed (p : ℕ) {M : MapData} (d : D M) (ks : List ℕ) {N : MapData} (v : D N) :=
  ∃ j ts, ks.reverse=j::ts ∧ Records p d j (ts.map (·-1)) v
theorem tailLast {ks : List ℕ} (a : 0 < t) (e : (t::ks).reverse=j::ts) :
    lastK j (ts.map (·-1))=t := by
  have v := congrArg List.reverse e
  rw [List.reverse_reverse,List.reverse_cons] at v
  unfold lastK
  rw [←List.map_reverse]
  cases t' : ts.reverse with
  | nil =>
    simp [t'] at v
    simp [v.1.symm]
  | cons x xs =>
    simp [t'] at v
    simp [←v.1,Nat.sub_add_cancel a]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
theorem roundTrip {N : MapData} {u : Track M n} {ks : List ℕ}
    (b : Builds p u (k::ks) N) (l : q+(6-k)=n) :
    ∃ d : D N, Packed p d (k::ks) (u.d q) := by
  induction ks generalizing k M n N q with
  | nil =>
    cases b with
    | @add _ _ r _ _ _ _ s f x h _ _ _ _ _ tail =>
      cases tail
      have z : r=q := by omega
      subst r
      obtain ⟨Y,E,H⟩ := s.standard h
      rw [x] at H
      exact ⟨s.big.root,k,[],rfl,recordsCast (Records.last (s.outerSlot h) Y) E H⟩
  | cons t ts ih =>
    cases b with
    | @add _ _ r _ _ _ _ s f x h _ _ _ _ _ tail =>
      have z : r=q := by omega
      subst r
      obtain ⟨Y,E,H⟩ := s.standard h
      rw [x] at H
      have len : 3 ≤ t ∧ t≤5 := by
        cases tail with
        | add _ v _ _ _ _ _ _ _ _ _ => exact ⟨v.lo,v.hi⟩
      have room : 6-t ≤ q+1 := by
        cases tail with
        | add _ _ l' _ _ _ _ _ _ _ _ => omega
      let r := q+1-(6-t)
      obtain ⟨d,j,L,e,g⟩ := ih tail (by dsimp [r];omega : r+(6-t)=q+1)
      have endAt : ((face s.big)^(5-lastK j (L.map (·-1)))) ((u.feed s f x).d r)=s.big.root := by
        rw [tailLast (by omega) e,(u.feed s f x).walk _ _ (by dsimp [r];omega),
          show r+(5-t)=q by dsimp [r];omega]
        simp [Track.feed,Track.follow];rfl
      have y := recordMore g (by have:=s.lo;omega) (s.outerSlot h) Y endAt
      refine ⟨d,j,L++[k],by rw [List.reverse_cons,e,List.cons_append],?_⟩
      rw [List.map_append,List.map_singleton]
      exact recordsCast y E H
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex.Site
namespace AddHex
variable {M : MapData} {n q k p : ℕ}
theorem packedUnique {N M' N' : MapData} {ks : List ℕ}
    {x : D M} {y : D N} {x' : D M'} {y' : D N'}
    (r : Packed p x ks y) (s : Packed p x' ks y') (e : SameMarked N N' y y') :
    SameMarked M M' x x' := by
  obtain ⟨j,L,u,g⟩ := r
  obtain ⟨i,T,v,h⟩ := s
  rw [u] at v
  obtain ⟨rfl,rfl⟩ := List.cons.inj v
  exact reflectRow g h e
theorem inverseRow {x : D M} (h : Proper p M) (d : x ∈ outside M)
    (length : n < (outside M).card) (a : 3 ≤ k) (b : k ≤ 5)
    (l : q+(6-k)=n)
    (w : (path d length).block q) {ks : List ℕ} (v : Fits (path d length).deg q ks) :
    ∃ (N : MapData) (y : D N), Proper p N ∧ N.size=M.size+2*(k::ks).sum ∧
      Packed p y (k::ks) (((face M)^q) x) ∧
      ∀ (N' M' : MapData) (y' : D N') (z : D M'),
        Packed p y' (k::ks) z → SameMarked M M' (((face M)^q) x) z → SameMarked N N' y y' := by
  obtain ⟨N,B,g,C⟩ := buildRow h _ a b l w v
  obtain ⟨y,r⟩ := roundTrip B l
  exact ⟨N,y,g,C,r,fun _ _ _ _ u e => packedUnique r u e⟩
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
theorem lap (a : d ∈ outside M) : along M d (outside M).card=d := by
  let L := (outside M).card
  have pos : 0 < L := card_pos.mpr ⟨d,a⟩
  have v : (range L).image (along M d) ⊆ outside M := by
    intro y b; obtain ⟨j,_,rfl⟩ := mem_image.mp b
    exact orb.mpr (sameCycle_pow_right.mpr (orb.mp a))
  have t := eq_of_subset_of_card_le v (by
    rw [card_image_iff.mpr (by
      intro i hi j hj e
      exact le_antisymm (le_of_not_gt fun g => powersDistinct a (mem_range.mp hi) g e.symm)
        (le_of_not_gt fun g => powersDistinct a (mem_range.mp hj) g e)),card_range])
  have h : along M d L ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp a))
  rw [←t] at h
  obtain ⟨i,b,e⟩ := mem_image.mp h
  have j := mem_range.mp b
  cases i with
  | zero => exact e.symm
  | succ i =>
    unfold along at e
    rw [show (face M)^L=(face M)^(L-1+1) by rw [Nat.sub_add_cancel pos],
      pow_succ',pow_succ',mul_apply,mul_apply] at e
    exact (powersDistinct a (show L-1 < L by omega) (by omega : i < L-1)
      ((face M).injective e)).elim
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def levels (M : MapData) (x : D M) (i : ℕ) := degree M (along M x i)
theorem chain (x : D M) (i j : ℕ) :
    along M (along M x i) j=along M x (i+j) := by
  unfold along;rw [←mul_apply,←pow_add,Nat.add_comm]
variable (X : Output M (M.flip d) (Slot.block M d k) p k)
noncomputable def leftEnd (q : ℕ) := X.behind ((outside M).card-k-q)
theorem leftOut (q : ℕ) : leftEnd X q ∈ outside X.K.small := X.behindOut _
theorem toMark (l : q+k < (outside M).card) :
    along X.K.small (leftEnd X q) q=X.frame.mark := by
  have b := X.frame.stretch.short
  rw [X.frame.len] at b
  have f := perimeter X.frame.cut X.frame.line X.reroot
  rw [X.frame.hex,X.frame.len] at f
  unfold leftEnd Disk.Output.behind Disk.Output.nextD along
  rw [←mul_apply,←pow_add,←mul_apply,←pow_succ,←mul_apply,←pow_add,
    show q+((outside M).card-k-q)+1+(5-k)=(outside X.K.small).card by omega]
  exact lap X.marked
theorem prefixEq (s : Slot M d k) (a : x ∈ outside M) (e : along M x q=d)
    (l : q+k < (outside M).card) (i : ℕ) (m : i < q) :
    levels X.K.small (leftEnd X q) i=levels M x i := by
  let j := (outside M).card-k-q
  have z : along X.K.small (leftEnd X q) i=X.behind (j+i) := by
    exact chain (face X.K.small X.nextD) j i
  unfold levels
  rw [z,X.tailDeg _ (by dsimp [j];omega) (by dsimp [j];omega),s.end_eq X]
  change degree M (along M (along M d k) (j+i))=_
  rw [←e,chain,chain,show q+(k+(j+i))=(outside M).card+i by dsimp [j];omega,←chain,lap a]
theorem markEq (l : q+k < (outside M).card) (i : ℕ) :
    along X.K.small (leftEnd X q) (q+i) = along X.K.small X.frame.mark i := by
  rw [←chain,toMark X l]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def Profile (M : MapData) (v : D M) (codes : List ℕ) : Prop :=
  ∃ (k : ℕ) (ks : List ℕ) (q : ℕ) (x : D M) (a : x ∈ outside M)
    (l : q+(6-k)<(outside M).card),
    codes=k::ks ∧ 3 ≤ k ∧ k≤4 ∧ along M x q=v ∧
    (path a l).block q ∧ Fits (levels M x) q ks
variable (X : Output M (M.flip d) (Slot.block M d k) p k)
theorem fitNext (r : Line M d k ts) (a : x ∈ outside M) (e : along M x q=d)
    (l : q+k+ts.sum < (outside M).card) (v : Fits (levels M x) q ks) :
    Fits (levels X.K.small (leftEnd X q)) (q+(5-k)) (k::ks) := by
  obtain ⟨s,g⟩ := admissible X r.lo (by have:=r.hi;omega)
  refine ⟨r.lo,r.hi,q,rfl,?_,?_,fits_transport v (prefixEq X r.slot a e (by omega))⟩
  · rw [levels,toMark X (by omega),←g];exact s.ends.1
  · intro i u j
    rw [levels,show i=q+(i-q) by omega,markEq X (by omega),←g]
    exact s.mid _ (by omega) (by omega)
theorem endBlock (r : Line M d k ts) (l : q+k < (outside M).card)
    (b : q+(6-k)<(outside X.K.small).card) :
    (path (leftOut X q) b).block q := by
  obtain ⟨s,g⟩ := admissible X r.lo (by have:=r.hi;omega)
  change levels X.K.small (leftEnd X q) q=2 ∧
    levels X.K.small (leftEnd X q) (q+(6-k))=2 ∧
    ∀ i, q < i → i < q+(6-k) → levels X.K.small (leftEnd X q) i=3
  refine ⟨?_,?_,?_⟩
  · rw [levels,toMark X l,←g];exact s.ends.1
  · rw [levels,markEq X l,←g];exact s.ends.2
  · intro i u j
    rw [levels,show i=q+(i-q) by omega,markEq X l,←g]
    exact s.mid _ (by omega) (by omega)
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
theorem afterRow {z : D N} (u : Records p d k ts z) (r : Line M d k ts)
    (a : x ∈ outside M) (e : along M x q=d)
    (l : q+k+ts.sum < (outside M).card) (v : Fits (levels M x) q ks) :
    Profile N z ((ts.map (·+1)).reverse ++ k::ks) := by
  induction u generalizing q ks with
  | @last M d k w X =>
    have b := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.hex,X.frame.len] at b
    have h := r.hi
    have j : q+k < (outside M).card := by simpa using l
    have f : q+(6-k)<(outside X.K.small).card := by omega
    exact ⟨k,ks,q,leftEnd X q,leftOut X q,f,rfl,r.lo,r.hi,toMark X j,endBlock X r j f,
      fits_transport v (prefixEq X w a e j)⟩
  | @next M N d z k t ts w X _ ih =>
    have b := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.hex,X.frame.len] at b
    have h := r.hi
    rw [List.sum_cons] at l
    have j : q+k < (outside M).card := by omega
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (shiftLine r X) (leftOut X q) (markEq X j (5-k)) (by omega)
      (fitNext X r a e (by rw [List.sum_cons];omega) v)
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
variable (X : Output M (M.flip d) (Slot.block M d k) p k)
theorem takeBack {v : ℕ → D X.K.small} {t j : ℕ}
    (e : ∀ i, v i=X.behind (t+i))
    (h : Runs X.K.small v j ts) (b : t+j+ts.sum < (outside M).card-k) :
    Runs M (along M X.frame.y) (t+j) ts := by
  induction ts generalizing j with
  | nil => trivial
  | cons u us ih =>
    rw [List.sum_cons] at b
    obtain ⟨r,f,l,m,w⟩ := h
    refine ⟨r,?_,?_,?_,?_⟩
    · unfold six at *
      rw [e,X.tailSize _ (by omega)] at f
      exact f
    · rw [e,X.tailDeg _ (by omega) (by omega),←Nat.add_assoc] at l
      exact l
    · intro i a c
      have z := m (i-t) (by omega) (by omega)
      rw [e,show t+(i-t)=i by omega,X.tailDeg _ (by omega) (by omega)] at z
      exact z
    · rw [Nat.add_assoc];exact ih w (by omega)
theorem unshift {t : ℕ} (a : 3 ≤ k) (b : k≤4) (w : Slot M d k)
    (l : k+(t::ts).sum < (outside M).card)
    (r : Line X.K.small X.nextD (t+1) ts) : Line M d k (t::ts) := by
  have g := r.lo
  have h := r.hi
  refine ⟨a,b,l,w,X.frame.hex,?_⟩
  rw [List.sum_cons] at l
  change Runs M (along M (((face M)^k) d)) 0 (t::ts)
  rw [←w.end_eq X]
  have eq (j : ℕ) : ((face X.K.small)^(j+1)) X.nextD=X.behind j := by rw [pow_succ,mul_apply];rfl
  refine ⟨by omega,?_,?_,?_,?_⟩
  · have z := congrArg Finset.card (X.nextFace a (by omega))
    rw [card_image_of_injective _ X.K.inj] at z
    exact z.symm.trans r.size
  · have z := r.slot.right
    rw [eq,X.tailDeg _ (by omega) (by omega)] at z
    rw [Nat.zero_add];exact z
  · intro i m n
    have z := r.slot.mid (i+1) (by omega) (by omega)
    rw [eq,X.tailDeg _ m (by omega)] at z
    exact z
  · rw [Nat.zero_add,←Nat.add_zero t]
    apply takeBack X _ r.tail (by omega)
    intro i
    unfold along
    rw [eq,Disk.Output.behind,Disk.Output.behind,←mul_apply,←pow_add,Nat.add_comm i]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def codes (k : ℕ) (ts : List ℕ) := (ts.map (·+1)).reverse ++ [k]
def Width (ks : List ℕ) := (ks.map (fun i => 5-i)).sum
def legal (k : ℕ) (ts : List ℕ) := 3 ≤ k ∧ k≤4 ∧ ∀ t ∈ ts, t=2 ∨ t=3
theorem width_eq {w : ℕ → ℕ} (h : Fits w q ks) : Width ks=q := by
  induction ks generalizing q with
  | nil => exact (show q=0 from h).symm
  | cons t ts ih =>
    obtain ⟨_,_,r,g,_,_,u⟩ := h
    simp only [Width,List.map_cons,List.sum_cons]
    change 5-t+Width ts=q
    rw [ih u];omega
theorem profileRoom {z : D N} (h : Profile N z ks) : Width ks+1 < (outside N).card := by
  obtain ⟨j,L,r,y,_,l,rfl,_,b,_,_,u⟩ := h
  change 5-j+Width L+1 < _
  rw [width_eq u];omega
theorem widthStep (t : ℕ) :
    Width (codes k (t::ts))=Width (codes (t+1) ts)+(5-k) := by
  simp [codes,Width,Nat.add_assoc]
variable {z : D N}
theorem perimeterRow (r : Records p d k ts z) (l : legal k ts) :
    (outside N).card+k+ts.sum=(outside M).card+Width (codes k ts)+1 := by
  induction r with
  | last w X =>
    have e := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at e
    have a := l.2.1
    simp [codes,Width];omega
  | @next M N d z k t ts w X u ih =>
    have e := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at e
    have a := l.2.1
    have b := l.2.2 t (by simp)
    have q := ih ⟨by omega,by omega,fun i j => l.2.2 i (List.mem_cons_of_mem _ j)⟩
    rw [widthStep,List.sum_cons];omega
theorem recognize (r : Records p d k ts z) (l : legal k ts)
    (room : k+ts.sum < (outside M).card) : Line M d k ts := by
  induction r with
  | last w X => exact ⟨l.1,l.2.1,room,w,X.frame.hex,trivial⟩
  | @next M N d z k t ts w X u ih =>
    have e := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at e
    have a := l.2.1
    have b := l.2.2 t (by simp)
    rw [List.sum_cons] at room
    exact unshift X l.1 a w (by rw [List.sum_cons];omega)
      (ih ⟨by omega,by omega,fun i j => l.2.2 i (List.mem_cons_of_mem _ j)⟩ (by omega))
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
variable {e : D N} (E : D M ≃ D N) (a : ∀ u, E (M.flip u)=N.flip (E u))
    (b : ∀ u, E (M.turn u)=N.turn (E u))
include a b in
theorem walkIso (d : D M) (i : ℕ) : E (along M d i)=along N (E d) i := by
  unfold along
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply,mul_apply,←ih]
    exact (b _).trans (congrArg N.turn (a _))
theorem markOld (s : Slot M d k)
    (X : Output M (M.flip d) (Slot.block M d k) p k) :
    X.K.old X.frame.mark=face M (M.flip d) := by
  have l := s.pos
  have g := congrArg M.flip (rootPoint s X)
  rw [X.frame.cut.localData.inv] at g
  refine Eq.trans ?_ (congrArg (face M) g)
  rw [←X.frame.run.2,Frame.point,Frame.point,←mul_apply,←pow_succ',
    show k-1+1=k by omega]
theorem jumpOld (K : Keep M) (d : D K.small) :
    Trace.Jump M.turn K.S (K.old d) (K.old (K.small.turn d)) := by
  unfold Keep.old;rw [K.turn];exact Trace.cut_spec _ _ _
theorem descend (s : Slot M d k) (t : Slot N e k)
    (X : Output M (M.flip d) (Slot.block M d k) p k)
    (Y : Output N (N.flip e) (Slot.block N e k) p k)
    (h : SameMarked M N d e) : SameMarked X.K.small Y.K.small X.frame.mark Y.frame.mark := by
  obtain ⟨f,j,r,g⟩ := h
  have B (u : D M) : f u ∈ Slot.block N e k ↔ u ∈ Slot.block M d k := by
    have w (i : ℕ) : Slot.rev N e i=f (Slot.rev M d i) := by
      rw [←g];exact ((j _).trans (congrArg N.flip (walkIso f j r d i))).symm
    simp only [Slot.block,mem_image,w,Equiv.apply_eq_iff_eq]
  have C (u : D M) : Y.K.S (f u) ↔ X.K.S u := by
    rw [X.frame.cut.keep,Y.frame.cut.keep,ErasedDart,ErasedDart,←j,B,B]
  let U : D X.K.small ≃ D Y.K.small :=
    X.K.e.symm.trans ((f.subtypeEquiv (fun i => (C i).symm)).trans Y.K.e)
  have H (u : D X.K.small) : Y.K.old (U u)=f (X.K.old u) := by
    exact congrArg Subtype.val (Y.K.e.symm_apply_apply (⟨f (X.K.old u),(C _).mpr (X.K.e.symm u).property⟩ : Subtype Y.K.S))
  refine ⟨U,?_,?_,?_⟩
  · intro u;apply Y.K.inj;rw [H,X.K.flip,j,Y.K.flip,H]
  · intro u
    apply Y.K.inj
    rw [H]
    have l := (jumpOld X.K u).map f r C
    rw [←H] at l
    exact l.unique (jumpOld Y.K _)
  · apply Y.K.inj
    rw [H,markOld s X,markOld t Y,←g]
    exact (r _).trans (congrArg N.turn ((j _).trans (congrArg N.flip (j _))))
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
variable {z : D N}
theorem isoRow {P Q : MapData} {e : D P} {v : D Q}
    (r : Records p d k ts z) (s : Records p e k ts v) :
    SameMarked M P d e ↔ SameMarked N Q z v := by
  refine ⟨?_,reflectRow r s⟩
  intro h
  induction r generalizing P Q with
  | last w X =>
    cases s with
    | last w' Y => exact descend w w' X Y h
  | @next _ _ _ _ k _ _ w X _ ih =>
    cases s with
    | next w' Y t =>
      obtain ⟨f,j,b,g⟩ := descend w w' X Y h
      exact ih t ⟨f,j,b,(walkIso f j b X.frame.mark (5-k)).trans
        (congrArg (fun v => along Y.K.small v (5-k)) g)⟩
theorem unpack (r : Packed p d (codes k ts) z) : Records p d k ts z := by
  obtain ⟨j,u,e,h⟩ := r
  simp [codes] at e
  obtain ⟨rfl,rfl⟩ := e
  simpa [List.map_map,Function.comp_def] using h
theorem fromProfile (l : legal k ts) (h : Proper p N) (g : Profile N z (codes k ts)) :
    ∃ (M : MapData) (d : D M), Proper p M ∧ Line M d k ts ∧ Records p d k ts z := by
  have b := profileRoom g
  obtain ⟨j,L,r,y,a,m,e,u,v,w,f,t⟩ := g
  obtain ⟨M,d,i,_,R,_⟩ := inverseRow h a m u (by omega) rfl f (ks:=L) t
  rw [←e] at R
  have A := unpack R
  change Records p d k ts (along N y r) at A
  rw [w] at A
  have E := perimeterRow A l
  exact ⟨M,d,i,recognize A l (by omega),A⟩
theorem toProfile (h : Proper p M) (r : Line M d k ts) (g : Guard M d) :
    ∃ (N : MapData) (z : D N), Proper p N ∧ Profile N z (codes k ts) ∧ Records p d k ts z := by
  obtain ⟨N,z,_,u,v,_⟩ := markedPeel h r g
  exact ⟨N,z,v,afterRow u r r.slot.outer (q:=0) (ks:=[]) rfl
    (by simpa using r.room) rfl,u⟩
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
variable {z : D N}
theorem sameRest (r : Records p d k ts z) (u : Line M d k ts) (i : ℕ)
    (a : 0 < i) (b : k+ts.sum+i < (outside M).card) :
    levels N z (6-lastK k ts+i)=levels M d (k+ts.sum+i) := by
  induction r with
  | @last M d k w X =>
    have j := u.hi
    have e : X.behind i = along X.K.small X.frame.mark (6-k+i) := by
      have g : face X.K.small X.nextD=along X.K.small X.frame.mark (6-k) := by
        rw [Disk.Output.nextD,along,←mul_apply,←pow_succ',show 5-k+1=6-k by omega]
      change along _ (face _ _) i=_
      rw [g,chain]
    change levels _ _ (6-k+i)=_
    unfold levels
    rw [←e,X.tailDeg i a (by omega),w.end_eq X,List.sum_nil,Nat.add_zero,←chain]
    rfl
  | @next M N d z k t ts w X _ ih =>
    have j := u.hi
    have c := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at c
    rw [List.sum_cons] at b
    rw [lastK_cons,ih (shiftLine u X) (by omega),List.sum_cons]
    have g : along X.K.small X.nextD (t+1+ts.sum+i)=X.behind (t+ts.sum+i) := by
      rw [show t+1+ts.sum+i=t+ts.sum+i+1 by omega,along,pow_succ,mul_apply];rfl
    unfold levels
    rw [g,X.tailDeg _ (by omega) (by omega),w.end_eq X,
      show k+(t+ts.sum)+i=k+(t+ts.sum+i) by omega,←chain]
    rfl
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def HexSafe (m : ℕ) (w : ℕ → ℕ) :=
  ∀ i, i < m → (0 < i ∧ w i=2) ∨ (i+1 < m ∧ w (i+1)=2)
def Rest (M : MapData) (d : D M) (j m : ℕ) (w : ℕ → ℕ) :=
  ∀ i, 0 < i → i < m → levels M d (j+i)=w i
theorem safeRuns {v : ℕ → D M} {j : ℕ} (h : Runs M v j ts) (i : ℕ)
    (a : j ≤ i) (b : i < j+ts.sum) :
    degree M (v i)=2 ∨ degree M (v (i+1))=2 := by
  induction ts generalizing j with
  | nil => simp at b;omega
  | cons t ts ih =>
    obtain ⟨l,_,_,mid,u⟩ := h
    rw [List.sum_cons] at b
    by_cases m : i < j+t
    · by_cases r : i=j
      · exact .inr (mid _ (by omega) (by omega))
      exact .inl (mid _ (by omega) m)
    exact ih u (by omega) (by omega)
theorem cleanInside (u : Line M d k ts) (i : ℕ) (b : i < k+ts.sum) :
    levels M d i=2 ∨ levels M d (i+1)=2 := by
  have g := u.lo
  by_cases l : i < k
  · by_cases z : i=0
    · exact .inr (u.slot.mid _ (by omega) (by omega))
    exact .inl (u.slot.mid i (by omega) l)
  have t := safeRuns u.tail (i-k) (by omega) (by omega)
  rw [chain,chain,show k+(i-k)=i by omega,show k+(i-k+1)=i+1 by omega] at t
  exact t
theorem safeGuard {m : ℕ} {w : ℕ → ℕ} (s : HexSafe m w) (u : Line M d k ts)
    (l : (outside M).card=k+ts.sum+m) (r : Rest M d (k+ts.sum) m w) : Guard M d := by
  intro y h a b
  obtain ⟨j,e⟩ := ((orb.mp u.slot.outer).symm.trans (orb.mp h)).exists_nat_pow_eq
  have ex : ∃ j : ℕ, along M d j=y := ⟨j,e⟩
  let i := Nat.find ex
  have g : along M d i=y := Nat.find_spec ex
  have f : i < (outside M).card := by
    by_contra v
    have p := u.room
    have t : along M d (i-(outside M).card)=y := by
      rw [←lap u.slot.outer,chain,Nat.add_sub_of_le (by omega)]
      exact g
    exact Nat.find_min ex (by change i-(outside M).card < i;omega) t
  have z : levels M d i=2 ∨ levels M d (i+1)=2 := by
    by_cases c : i < k+ts.sum
    · exact cleanInside u i c
    rcases s (i-(k+ts.sum)) (by omega) with ⟨v,t⟩|⟨v,t⟩
    · left;have q := (r _ v (by omega)).trans t
      rwa [Nat.add_sub_of_le (by omega)] at q
    · right;have q := (r _ (by omega) v).trans t
      rwa [←Nat.add_assoc,Nat.add_sub_of_le (by omega)] at q
  have v : along M d (i+1)=face M y := by rw [←g,along,along,pow_succ',mul_apply]
  unfold levels at z
  rw [v,g,a,b] at z
  simp at z
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
structure Mark where
  map : MapData
  dart : D map
variable (p k : ℕ) (ts : List ℕ) (m : ℕ) (w : ℕ → ℕ)
def HexLarge (x : Mark) :=
  Proper p x.map ∧ Line x.map x.dart k ts ∧
  (outside x.map).card=k+ts.sum+m ∧ Rest x.map x.dart (k+ts.sum) m w
def HexSmall (x : Mark) :=
  Proper p x.map ∧ Profile x.map x.dart (codes k ts) ∧
  (outside x.map).card=Width (codes k ts)+1+m ∧ Rest x.map x.dart (6-lastK k ts) m w
variable {p k ts m w}
theorem down (l : legal k ts) (s : HexSafe m w) {x : Mark} (a : HexLarge p k ts m w x) :
    ∃ y : Mark, HexSmall p k ts m w y ∧ Records p x.dart k ts y.dart := by
  obtain ⟨h,r,c,u⟩ := a
  obtain ⟨N,z,g,f,t⟩ := toProfile h r (safeGuard s r c u)
  have b := perimeterRow t l
  refine ⟨⟨N,z⟩,⟨g,f,?_,?_⟩,t⟩
  · change (outside N).card=_;omega
  · intro i j v
    exact (sameRest t r i j (by omega)).trans (u i j v)
theorem up (l : legal k ts) {y : Mark} (a : HexSmall p k ts m w y) :
    ∃ x : Mark, HexLarge p k ts m w x ∧ Records p x.dart k ts y.dart := by
  obtain ⟨h,f,c,u⟩ := a
  obtain ⟨M,d,g,r,t⟩ := fromProfile l h f
  have b := perimeterRow t l
  refine ⟨⟨M,d⟩,⟨g,r,?_,?_⟩,t⟩
  · change (outside M).card=_;omega
  · intro i j v
    exact (sameRest t r i j (by omega)).symm.trans (u i j v)
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def rel (P : Mark → Prop) (x y : Subtype P) :=
  SameMarked x.val.map y.val.map x.val.dart y.val.dart
def MarkedClasses (P : Mark → Prop) := Quot (rel P)
theorem sameSelf (a : Mark) : SameMarked a.map a.map a.dart a.dart :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,rfl⟩
noncomputable def rowEquiv {m : ℕ} {w : ℕ → ℕ} (p : ℕ) (l : legal k ts) (s : HexSafe m w) :
    MarkedClasses (HexLarge p k ts m w) ≃ MarkedClasses (HexSmall p k ts m w) := by
  let A := HexLarge p k ts m w
  let B := HexSmall p k ts m w
  have f (x : Subtype A) : ∃ y : Subtype B, Records p x.val.dart k ts y.val.dart := by
    obtain ⟨y,a,b⟩ := down l s x.property
    exact ⟨⟨y,a⟩,b⟩
  have g (y : Subtype B) : ∃ x : Subtype A, Records p x.val.dart k ts y.val.dart := by
    obtain ⟨x,a,b⟩ := up l y.property
    exact ⟨⟨x,a⟩,b⟩
  let F (x : Subtype A) := (f x).choose
  let G (y : Subtype B) := (g y).choose
  have h (x : Subtype A) : Records p x.val.dart k ts (F x).val.dart := (f x).choose_spec
  have j (y : Subtype B) : Records p (G y).val.dart k ts y.val.dart := (g y).choose_spec
  refine ⟨Quot.lift (fun x => Quot.mk (rel B) (F x)) (fun x y e =>
    Quot.sound ((isoRow (h x) (h y)).mp e)),
    Quot.lift (fun y => Quot.mk (rel A) (G y)) (fun x y e =>
    Quot.sound ((isoRow (j x) (j y)).mpr e)),?_,?_⟩
  · intro x
    refine Quot.inductionOn x fun u => ?_
    exact Quot.sound (r:=rel A) (a:=G (F u)) (b:=u)
      ((isoRow (j (F u)) (h u)).mpr (sameSelf (F u).val))
  · intro y
    refine Quot.inductionOn y fun u => ?_
    exact Quot.sound (r:=rel B) (a:=F (G u)) (b:=u)
      ((isoRow (h (G u)) (j u)).mp (sameSelf (G u).val))
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def readAt (w : ℕ → ℕ) (j n : ℕ) := (List.range n).map (fun i => w (j+i))
theorem splitRead (w : ℕ → ℕ) (j a b : ℕ) :
    readAt w j (a+b)=readAt w j a ++ readAt w (j+a) b := by
  simp [readAt,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]
theorem equalRead {u v : ℕ → ℕ} {i j : ℕ}
    (h : ∀ r < n, u (i+r)=v (j+r)) : readAt u i n=readAt v j n :=
  List.map_congr_left fun r a => h r (List.mem_range.mp a)
theorem oneRead (w : ℕ → ℕ) (j : ℕ) : readAt w j 1=[w j] := by simp [readAt]
theorem pieceRead {w : ℕ → ℕ} {j a b : ℕ} (l : 0 < k) (e : w (j+k)=b)
    (h : ∀ i, j < i → i < j+k → w i=a) :
    readAt w (j+1) k=List.replicate (k-1) a ++ [b] := by
  have t := splitRead w (j+1) (k-1) 1
  rw [Nat.sub_add_cancel l,show j+1+(k-1)=j+k by omega,oneRead,e] at t
  rw [t]
  have u : readAt w (j+1) (k-1) = readAt (fun _ => a) 0 (k-1) :=
    equalRead fun _ g => h _ (by omega) (by omega)
  rw [u];simp [readAt]
def strips (ts : List ℕ) := ts.flatMap fun t => List.replicate (t-1) 2 ++ [3]
theorem readRuns {v : ℕ → D M} {j : ℕ} (r : Runs M v j ts) :
    readAt (fun i => degree M (v i)) (j+1) ts.sum = strips ts := by
  induction ts generalizing j with
  | nil => simp [readAt,strips]
  | cons t ts ih =>
    obtain ⟨a,_,e,u,g⟩ := r
    rw [List.sum_cons,splitRead,pieceRead (a:=2) (b:=3) (by omega) e u,
      show j+1+t=j+t+1 by omega,ih g]
    simp [strips]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def joints (ks : List ℕ) := ks.reverse.flatMap fun i => List.replicate (4-i) 3 ++ [2]
theorem fitRead {w : ℕ → ℕ} (u : Fits w q ks) (b : w q=2) :
    readAt w 0 (q+1)=[2] ++ joints ks := by
  induction ks generalizing q with
  | nil =>
    have z : q=0 := u
    subst q;rw [oneRead,b];rfl
  | cons k ks ih =>
    obtain ⟨a,c,r,t,f,m,g⟩ := u
    subst q
    rw [show r+(5-k)+1=(r+1)+(5-k) by omega,splitRead,ih g f,Nat.zero_add,
      pieceRead (a:=3) (by omega) b m,show 5-k-1=4-k by omega]
    simp [joints]
theorem fullRead (d : D M) : boundaryWord M d=readAt (levels M d) 0 (outside M).card := by
  simp [boundaryWord,readAt,levels,along]
variable {m : ℕ} {w : ℕ → ℕ}
theorem outsideWord (u : Line M d k ts) (c : (outside M).card=k+ts.sum+m)
    (v : Rest M d (k+ts.sum) m w) :
    boundaryWord M d=[3] ++ strips (k::ts) ++ readAt w 1 (m-1) := by
  have j := u.lo
  have g := u.room
  have r : readAt (levels M d) (1+k) ts.sum=strips ts := by
    rw [←readRuns u.tail]
    apply equalRead
    intro i _
    rw [chain,show 1+k+i=k+(0+1+i) by omega];rfl
  have t : readAt (levels M d) (1+k+ts.sum) (m-1)=readAt w 1 (m-1) := by
    apply equalRead;intro i l
    rw [show 1+k+ts.sum+i=k+ts.sum+(1+i) by omega]
    exact v _ (by omega) (by omega)
  have a : levels M d (0+k)=3 := by rw [Nat.zero_add];exact u.slot.right
  have b : levels M d 0=3 := u.slot.left
  rw [fullRead,show (outside M).card=1+k+ts.sum+(m-1) by omega,splitRead,splitRead,splitRead,
    Nat.zero_add,Nat.zero_add,Nat.zero_add,t,r,oneRead,b,
    pieceRead (j:=0) (a:=2) (by omega) a (fun i h l => u.slot.mid i h (by omega))]
  simp [strips]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
theorem firstCode {j : ℕ} (e : codes k ts=j::ks) : lastK k ts=j := by
  unfold codes at e
  rw [←List.map_reverse] at e
  unfold lastK
  cases g : ts.reverse with
  | nil => simp [g] at e;exact e.1
  | cons x xs => simp [g] at e;exact e.1
variable {m : ℕ} {w : ℕ → ℕ}
theorem innerWord (u : Profile M d (codes k ts)) (b : 0 < m)
    (c : (outside M).card=Width (codes k ts)+1+m)
    (v : Rest M d (6-lastK k ts) m w) :
    ∃ (x : D M) (j : ℕ) (L : List ℕ), codes k ts=j::L ∧ x ∈ outside M ∧
    along M x (Width L)=d ∧
    boundaryWord M x=[2] ++ joints L ++ (List.replicate (5-j) 3 ++ [2]) ++ readAt w 1 (m-1) := by
  obtain ⟨j,L,r,y,a,l,e,_,hi,z,f,g⟩ := u
  have q := width_eq g
  have t := firstCode e
  rw [t] at v
  rw [e] at c
  change (outside M).card=5-j+Width L+1+m at c
  refine ⟨y,j,L,e,a,by rw [q,z],?_⟩
  have h : readAt (levels M y) (r+1+(6-j)) (m-1)=readAt w 1 (m-1) := by
    apply equalRead
    intro i b'
    rw [levels,show r+1+(6-j)+i=r+(6-j+(1+i)) by omega,←chain,z]
    exact v _ (by omega) (by omega)
  have p' : levels M y r=2 := f.1
  have end' : levels M y (r+(6-j))=2 := f.2.1
  rw [fullRead,show (outside M).card=r+1+(6-j)+(m-1) by omega,splitRead,splitRead,
    Nat.zero_add,Nat.zero_add,h,fitRead g p',
    pieceRead (a:=3) (by omega) end' f.2.2,show 6-j-1=5-j by omega]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
variable {w : ℕ → ℕ}
theorem parsePiece (a b : ℕ) (t : 0 < k)
    (e : readAt w (q+1) k=List.replicate (k-1) a ++ [b]) :
    w (q+k)=b ∧ ∀ i, q < i → i < q+k → w i=a := by
  have g (j : ℕ) (l : j < k) :
      (List.replicate (k-1) a ++ [b])[j]?=some (w (q+1+j)) := by
    rw [←e];simp [readAt,l]
  constructor
  · have h := g (k-1) (by omega)
    rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self,
      show q+1+(k-1)=q+k by omega] at h
    exact (Option.some.inj h).symm
  · intro i u v
    have h := g (i-(q+1)) (by omega)
    rw [List.getElem?_append_left (by simp;omega),List.getElem?_replicate,if_pos (by omega),
      Nat.add_sub_of_le (by omega)] at h
    exact (Option.some.inj h).symm
def Bounds (ks : List ℕ) := ∀ j ∈ ks, 3 ≤ j ∧ j≤4
theorem bounded (l : legal k ts) : Bounds (codes k ts) := by
  intro j m
  simp [codes] at m
  rcases m with ⟨i,a,rfl⟩|rfl
  · have h := l.2.2 i a;omega
  · exact ⟨l.1,l.2.1⟩
theorem parseFit (h : Bounds ks) (e : readAt w 0 (Width ks+1)=[2] ++ joints ks) :
    Fits w (Width ks) ks ∧ w (Width ks)=2 := by
  induction ks with
  | nil =>
    change readAt w 0 1=[2] at e
    rw [oneRead] at e
    exact ⟨rfl,(List.cons.inj e).1⟩
  | cons j js ih =>
    obtain ⟨a,b⟩ := h j (by simp)
    have l : Width (j::js)=Width js+(5-j) := Nat.add_comm _ _
    have z : joints (j::js)=joints js ++ (List.replicate (4-j) 3 ++ [2]) := by simp [joints]
    rw [l,show Width js+(5-j)+1=Width js+1+(5-j) by omega,splitRead,Nat.zero_add,z,
      ←List.append_assoc] at e
    have r : (readAt w 0 (Width js+1)).length=([2] ++ joints js).length := by
      have t := congrArg List.length e
      simp only [List.length_append,readAt,List.length_map,List.length_range,List.length_replicate,
        List.length_cons,List.length_nil] at t ⊢
      omega
    obtain ⟨u,v⟩ := ih (fun i m => h i (List.mem_cons_of_mem _ m)) (List.append_inj_left e r)
    have y := List.append_inj_right e r
    rw [show 4-j=5-j-1 by omega] at y
    obtain ⟨i,f⟩ := parsePiece 3 2 (by omega) y
    rw [l];exact ⟨⟨a,b,_,rfl,v,f,u⟩,i⟩
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
theorem jointsLen (h : Bounds ks) : (joints ks).length=Width ks := by
  induction ks with
  | nil => rfl
  | cons j js ih =>
    have b := (h j (by simp)).2
    have u := ih (fun i m => h i (List.mem_cons_of_mem _ m))
    have e : joints (j::js)=joints js ++ (List.replicate (4-j) 3 ++ [2]) := by simp [joints]
    rw [e,List.length_append,u]
    change Width js+_=5-j+Width js
    simp;omega
variable {m : ℕ} {w : ℕ → ℕ}
def Shape (p k : ℕ) (ts : List ℕ) (m : ℕ) (w : ℕ → ℕ) (y : Mark) :=
  Proper p y.map ∧ ∃ (x : D y.map) (j : ℕ) (L : List ℕ), codes k ts=j::L ∧ x ∈ outside y.map ∧
    along y.map x (Width L)=y.dart ∧
    boundaryWord y.map x=[2] ++ joints L ++ (List.replicate (5-j) 3 ++ [2]) ++ readAt w 1 (m-1)
theorem hexShapeTarget (l : legal k ts) (b : 0 < m) : HexSmall p k ts m w=Shape p k ts m w := by
  funext y
  apply propext
  constructor
  · rintro ⟨h,g,c,u⟩
    exact ⟨h,innerWord g b c u⟩
  rintro ⟨h,x,j,L,e,a,z,u⟩
  have v := bounded l
  rw [e] at v
  obtain ⟨lo,hi⟩ := v j (by simp)
  have f : Bounds L := fun i t => v i (List.mem_cons_of_mem _ t)
  have len := jointsLen f
  have c := congrArg List.length u
  simp only [List.length_append,List.length_cons,List.length_nil,readAt,List.length_map,
    List.length_range,List.length_replicate,boundaryWord,len] at c
  rw [fullRead,show (outside y.map).card=Width L+1+(6-j)+(m-1) by omega,
    splitRead,splitRead,Nat.zero_add,Nat.zero_add] at u
  have p₁ : (readAt (levels y.map x) 0 (Width L+1) ++
      readAt (levels y.map x) (Width L+1) (6-j)).length =
      ([2] ++ joints L ++ (List.replicate (5-j) 3 ++ [2])).length := by
    simp [readAt,len];omega
  have p₂ : (readAt (levels y.map x) 0 (Width L+1)).length=([2] ++ joints L).length := by
    simp [readAt,len]
  have g := List.append_inj_left u p₁
  obtain ⟨t,i⟩ := parseFit f (List.append_inj_left g p₂)
  have o := List.append_inj_right g p₂
  rw [show 5-j=6-j-1 by omega] at o
  obtain ⟨r,s⟩ := parsePiece 3 2 (by omega) o
  have room : Width L+(6-j)<(outside y.map).card := by omega
  refine ⟨h,⟨j,L,Width L,x,a,room,e,lo,hi,z,⟨i,r,s⟩,t⟩,?_,?_⟩
  · rw [e];change _=5-j+Width L+1+m;omega
  · intro n an bn
    have D := congrArg (fun L : List ℕ => L[n-1]?) (List.append_inj_right u p₁)
    simp [readAt,show n-1 < m-1 by omega] at D
    rw [firstCode e,←z,levels,chain]
    rw [show Width L+(6-j+n)=Width L+1+(6-j)+(n-1) by omega]
    rw [show 1+(n-1)=n by omega] at D
    exact D
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def leg (n : ℕ) := List.replicate (n-1) 2 ++ [3]
theorem legMem {i : ℕ} (h : i ∈ leg n) : i=2 ∨ i=3 := by
  simp [leg] at h
  aesop
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def pairs (n : ℕ) := (List.replicate n [2,3]).flatten
theorem pairSucc : pairs (n+1)=pairs n ++ [2,3] := by simp [pairs,List.replicate_succ']
theorem frontSucc : pairs (n+1)=[2,3] ++ pairs n := by simp [pairs,List.replicate_succ]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
theorem stripAdd : strips (ts++ks) = strips ts ++ strips ks := by simp [strips]
theorem pairStrip : strips (List.replicate n 2)=pairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',stripAdd,ih,pairSucc];rfl
theorem triple (a : 0 < n) : [2,2,3] ++ pairs (n-1)=side n := by
  have t := (frontSucc (n:=n-1)).symm.trans (congrArg pairs (Nat.sub_add_cancel a))
  exact congrArg (List.cons 2) t
theorem legStrips : strips (leg n)=pairs (n-1) ++ [2,2,3] := by
  rw [leg,stripAdd,pairStrip];rfl
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def revPairs (n : ℕ) := (List.replicate n [3,2]).flatten
theorem switch : [2] ++ revPairs n = pairs n ++ [2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t : revPairs (n+1)=revPairs n ++ [3,2] := by simp [revPairs,List.replicate_succ']
    rw [t,←List.append_assoc,ih,pairSucc,List.append_assoc,List.append_assoc]
    rfl
def run3 (n : ℕ) := List.replicate n 3
theorem codeOne (a : 0 < n) : codes 3 (leg n)=4::run3 n := by
  have t : run3 n=List.replicate (n-1) 3 ++ [3] := by
    rw [←List.replicate_succ',Nat.sub_add_cancel a];rfl
  rw [t];simp [codes,leg]
theorem codeTwo (a : 0 < n) :
    codes 3 (leg n ++ leg n)=4::(run3 (n-1) ++ [4] ++ run3 n) := by
  have t : codes 3 (leg n ++ leg n) = (List.map (·+1) (leg n)).reverse ++ codes 3 (leg n) :=
    by simp [codes]
  rw [t,codeOne a];simp [leg,run3]
theorem joint3 : joints (run3 n)=revPairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have u : run3 (n+1)=3::run3 n := List.replicate_succ
    have t : revPairs (n+1)=revPairs n ++ [3,2] := by simp [revPairs,List.replicate_succ']
    rw [u,t,←ih];simp [joints]
theorem jointAdd : joints (ts++ks)=joints ks ++ joints ts := by simp [joints]
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
def edgeSize (M : MapData) (d : D M) (j : ℕ) := (orbit (face M) (M.flip (along M d j))).card
variable {z : D N}
theorem sameEdge (r : Records p d k ts z) (u : Line M d k ts) (i : ℕ)
    (b : k+ts.sum+i < (outside M).card) :
    edgeSize N z (6-lastK k ts+i)=edgeSize M d (k+ts.sum+i) := by
  induction r with
  | @last M d k w X =>
    have j := u.hi
    have e : X.behind i = along X.K.small X.frame.mark (6-k+i) := by
      have g : face X.K.small X.nextD=along X.K.small X.frame.mark (6-k) := by
        rw [Disk.Output.nextD,along,←mul_apply,←pow_succ',show 5-k+1=6-k by omega]
      change along _ (face _ _) i=_
      rw [g,chain]
    change edgeSize _ _ (6-k+i)=_
    unfold edgeSize
    rw [←e,X.tailSize i (by omega),w.end_eq X,List.sum_nil,Nat.add_zero,←chain]
    rfl
  | @next M N d z k t ts w X _ ih =>
    have j := u.hi
    have c := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at c
    rw [List.sum_cons] at b
    rw [lastK_cons,ih (shiftLine u X) (by omega),List.sum_cons]
    have g : along X.K.small X.nextD (t+1+ts.sum+i)=X.behind (t+ts.sum+i) := by
      rw [show t+1+ts.sum+i=t+ts.sum+i+1 by omega,along,pow_succ,mul_apply];rfl
    unfold edgeSize
    rw [g,X.tailSize _ (by omega),w.end_eq X,
      show k+(t+ts.sum)+i=k+(t+ts.sum+i) by omega,←chain]
    rfl
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset
namespace AddHex
variable {M N : MapData} {d x : D M} {k p q n : ℕ} {ts ks : List ℕ}
variable {z : D N}
theorem selected (r : Records p d k ts z) (u : Line M d k ts)
    (i : ℕ) (b : i < k+ts.sum) : edgeSize M d i=6 := by
  induction r generalizing i with
  | last w X =>
    have a := sameOrb (orb.mp (w.sub X.frame.cut.localData (Slot.mem (i:=i) (by simpa using b))))
    exact (congrArg Finset.card a).symm.trans u.size
  | @next M N d z k t ts w X _ ih =>
    by_cases j : i < k
    · have a := sameOrb (orb.mp (w.sub X.frame.cut.localData (Slot.mem j)))
      exact (congrArg Finset.card a).symm.trans u.size
    rw [List.sum_cons] at b
    have l := u.room
    rw [List.sum_cons] at l
    have a := ih (shiftLine u X) (i-k+1) (by omega)
    have g : along X.K.small X.nextD (i-k+1)=X.behind (i-k) := by
      rw [along,pow_succ,mul_apply];rfl
    unfold edgeSize at a
    rw [g,X.tailSize _ (by omega),w.end_eq X] at a
    change edgeSize M d i=6
    have y : along M (along M d k) (i-k)=along M d i := by rw [chain,Nat.add_sub_of_le (by omega)]
    unfold edgeSize
    rw [←y];exact a
theorem enumerate (a : d ∈ outside M) (h : x ∈ outside M) :
    ∃ i < (outside M).card, along M d i=x := by
  let L := (outside M).card
  have v : (range L).image (along M d) ⊆ outside M := by
    intro y b; obtain ⟨j,_,rfl⟩ := mem_image.mp b
    exact orb.mpr (sameCycle_pow_right.mpr (orb.mp a))
  have t := eq_of_subset_of_card_le v (by
    rw [card_image_iff.mpr (by
      intro i hi j hj e
      exact le_antisymm (le_of_not_gt fun g => powersDistinct a (mem_range.mp hi) g e.symm)
        (le_of_not_gt fun g => powersDistinct a (mem_range.mp hj) g e)),card_range])
  rw [←t] at h
  obtain ⟨i,b,e⟩ := mem_image.mp h
  exact ⟨i,mem_range.mp b,e⟩
end AddHex
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
structure Cut2 (M N : MapData) (a b : D M) where
  i : D M → D N
  u : D N
  v : D N
  inj : Function.Injective i
  iu : ∀ x, i x ≠ u
  iv : ∀ x, i x ≠ v
  uv : u≠v
  cover : ∀ d, (∃ x, i x=d) ∨ d=u ∨ d=v
  ja : M.flip a=b
  jb : M.flip b=a
  out : a ∈ outside M
  inn : b ∉ outside M
  mark : i a ∈ outside N
  turn : ∀ x, N.turn (i x)=i (M.turn x)
  tu : N.turn u=v
  tv : N.turn v=u
  fa : N.flip (i a)=v
  fb : N.flip (i b)=u
  fu : N.flip u=i b
  fv : N.flip v=i a
  flip : ∀ x, x≠a → x≠b → N.flip (i x)=i (M.flip x)
namespace Cut2
variable (s : Cut2 M N a b)
include s in
theorem ne : a≠b := fun e => s.inn (e ▸ s.out)
theorem stepA : face N (s.i a)=s.u := by rw [face,mul_apply,s.fa,s.tv]
theorem stepB : face N (s.i b)=s.v := by rw [face,mul_apply,s.fb,s.tu]
theorem stepU : face N s.u=s.i (face M a) := by rw [face,mul_apply,s.fu,s.turn,face,mul_apply,s.ja]
theorem stepV : face N s.v=s.i (face M b) := by rw [face,mul_apply,s.fv,s.turn,face,mul_apply,s.jb]
theorem plain (d : D M) (h : d≠a) (g : d≠b) : face N (s.i d)=s.i (face M d) := by
  rw [face,mul_apply,s.flip _ h g,s.turn];rfl
theorem fwd (h : (face M).SameCycle x y) : (face N).SameCycle (s.i x) (s.i y) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih =>
    rw [pow_succ',mul_apply]
    apply ih.trans
    generalize ((face M)^n) x=d
    by_cases h : d=a
    · rw [h,←s.stepU,←s.stepA];exact (step _ _).trans (step _ _)
    by_cases g : d=b
    · rw [g,←s.stepV,←s.stepB];exact (step _ _).trans (step _ _)
    rw [←s.plain d h g];exact step _ _
theorem uc : (face N).SameCycle (s.i a) s.u := by rw [←s.stepA];exact step _ _
theorem vc : (face N).SameCycle (s.i b) s.v := by rw [←s.stepB];exact step _ _
theorem sameF : (face N).SameCycle (s.i x) (s.i y) ↔ (face M).SameCycle x y := by
  refine ⟨fun h => ?_,s.fwd⟩
  let P (d : D N) := (∃ z, s.i z=d ∧ (face M).SameCycle x z) ∨
    (d=s.u ∧ (face M).SameCycle x a) ∨ (d=s.v ∧ (face M).SameCycle x b)
  have go (d) : P d → P (face N d) := by
    rintro (⟨z,rfl,c⟩|⟨rfl,c⟩|⟨rfl,c⟩)
    · by_cases t : z=a
      · subst z;exact .inr (.inl ⟨s.stepA,c⟩)
      by_cases l : z=b
      · subst z;exact .inr (.inr ⟨s.stepB,c⟩)
      exact .inl ⟨_,(s.plain z t l).symm,c.trans (step _ _)⟩
    · exact .inl ⟨_,s.stepU.symm,c.trans (step _ _)⟩
    · exact .inl ⟨_,s.stepV.symm,c.trans (step _ _)⟩
  have all (n : ℕ) : P (((face N)^n) (s.i x)) := by
    induction n with
    | zero => exact .inl ⟨_,rfl,SameCycle.rfl⟩
    | succ n ih => rw [pow_succ',mul_apply];exact go _ ih
  obtain ⟨n,e⟩ := h.exists_nat_pow_eq
  have t := all n;rw [e] at t
  rcases t with ⟨z,f,c⟩|⟨f,_⟩|⟨f,_⟩
  · rwa [←s.inj f]
  · exact (s.iu _ f).elim
  · exact (s.iv _ f).elim
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
theorem oldR (d : D M) (n : ℕ) : (N.turn^n) (s.i d)=s.i ((M.turn^n) d) := by
  induction n with
  | zero => rfl
  | succ n h => rw [pow_succ',pow_succ',mul_apply,mul_apply,h,s.turn]
theorem vo (d : D M) : orbit N.turn (s.i d)=(orbit M.turn d).image s.i := by
  ext z;rw [orb,mem_image]
  constructor
  · intro h;obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    exact ⟨_,orb.mpr (sameCycle_pow_right.mpr SameCycle.rfl),(s.oldR d n).symm⟩
  · rintro ⟨x,g,rfl⟩;exact transport s.i (fun z => (s.turn z).symm) (orb.mp g)
theorem vt : N.turn.SameCycle (s.i x) (s.i y) ↔ M.turn.SameCycle x y := by
  rw [←orb,s.vo];simp [mem_image,s.inj.eq_iff]
theorem nu (d : D M) : ¬ N.turn.SameCycle (s.i d) s.u := by
  rw [←orb,s.vo];rintro h;obtain ⟨z,_,g⟩ := mem_image.mp h;exact s.iu z g
theorem nv (d : D M) : ¬ N.turn.SameCycle (s.i d) s.v := by
  rw [←orb,s.vo];rintro h;obtain ⟨z,_,g⟩ := mem_image.mp h;exact s.iv z g
theorem uvR : N.turn.SameCycle s.u s.v := (step _ _).trans (s.tu.sameCycle _)
theorem sep : ¬ (face N).SameCycle s.u s.v := by
  intro h;exact s.inn (orb.mpr ((orb.mp s.out).trans (s.sameF.mp (s.uc.trans (h.trans s.vc.symm)))))
theorem rim : s.i x ∈ outside N ↔ x ∈ outside M := by
  constructor
  · intro h;exact orb.mpr ((orb.mp s.out).trans (s.sameF.mp ((orb.mp s.mark).symm.trans (orb.mp h))))
  · intro h;exact orb.mpr ((orb.mp s.mark).trans (s.fwd ((orb.mp s.out).symm.trans (orb.mp h))))
include s in
theorem val (h : Proper p M) : Valence N := by
  intro d
  rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
  · have g : degree N (s.i x)=degree M x := by rw [degree,s.vo,card_image_of_injective _ s.inj];rfl
    rw [g]
    rcases h.valence x with e|⟨e,y,m,v⟩
    · exact .inl e
    exact .inr ⟨e,_,s.rim.mpr m,s.vt.mpr v⟩
  · exact .inr ⟨AddHex.Site.two s.uv s.tu s.tv,_,orb.mpr ((orb.mp s.mark).trans s.uc),SameCycle.rfl⟩
  · exact .inr ⟨AddHex.Site.two s.uv.symm s.tv s.tu,_,orb.mpr ((orb.mp s.mark).trans s.uc),s.uvR.symm⟩
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
theorem ab (h : Local M) : ¬ N.turn.SameCycle (s.i a) (s.i b) := by
  rw [s.vt,←s.ja];exact h.loop _
theorem fromA (h : Local M) (g : N.turn.SameCycle (s.i a) (s.i x))
    (t : N.turn.SameCycle (N.flip (s.i a)) (N.flip (s.i x))) : a=x := by
  by_cases j : x=a
  · exact j.symm
  by_cases k : x=b
  · subst x;exact (s.ab h g).elim
  rw [s.fa,s.flip x j k] at t;exact (s.nv _ t.symm).elim
theorem fromB (h : Local M) (g : N.turn.SameCycle (s.i b) (s.i x))
    (t : N.turn.SameCycle (N.flip (s.i b)) (N.flip (s.i x))) : b=x := by
  by_cases j : x=b
  · exact j.symm
  by_cases k : x=a
  · subst x;exact (s.ab h g.symm).elim
  rw [s.fb,s.flip x k j] at t;exact (s.nu _ t.symm).elim
theorem simpleOld (h : Local M) (g : N.turn.SameCycle (s.i x) (s.i y))
    (t : N.turn.SameCycle (N.flip (s.i x)) (N.flip (s.i y))) : x=y := by
  by_cases i : x=a
  · subst x;exact s.fromA h g t
  by_cases j : x=b
  · subst x;exact s.fromB h g t
  by_cases k : y=a
  · subst y;exact (s.fromA h g.symm t.symm).symm
  by_cases l : y=b
  · subst y;exact (s.fromB h g.symm t.symm).symm
  rw [s.flip _ i j,s.flip _ k l] at t
  exact h.simple _ _ (s.vt.mp g) (s.vt.mp t)
include s in
theorem basic (h : Proper p M) : Local N := by
  have l := h.basic
  constructor
  · intro d
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
    · by_cases i : x=a
      · rw [i,s.fa,s.fv]
      by_cases j : x=b
      · rw [j,s.fb,s.fu]
      rw [s.flip _ i j,s.flip _ (fun t => j (M.flip.injective (t.trans s.jb.symm)))
        (fun t => i (M.flip.injective (t.trans s.ja.symm))),l.inv]
    · rw [s.fu,s.fb]
    · rw [s.fv,s.fa]
  · intro d
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
    · by_cases i : x=a
      · rw [i,s.fa];exact s.nv _
      by_cases j : x=b
      · rw [j,s.fb];exact s.nu _
      rw [s.flip _ i j,s.vt];exact l.loop _
    · rw [s.fu];exact fun g => s.nu _ g.symm
    · rw [s.fv];exact fun g => s.nv _ g.symm
  · intro d e g t
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl <;> rcases s.cover e with ⟨y,rfl⟩|rfl|rfl
    · exact congrArg s.i (s.simpleOld l g t)
    · exact (s.nu _ g).elim
    · exact (s.nv _ g).elim
    · exact (s.nu _ g.symm).elim
    · rfl
    · rw [s.fu,s.fv] at t;exact (s.ab l t.symm).elim
    · exact (s.nv _ g.symm).elim
    · rw [s.fu,s.fv] at t;exact (s.ab l t).elim
    · rfl
  · intro d e t g
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl <;> rcases s.cover e with ⟨y,rfl⟩|rfl|rfl
    · exact congrArg s.i (l.faceSimple _ _ (s.sameF.mp t) (s.vt.mp g))
    · exact (s.nu _ g).elim
    · exact (s.nv _ g).elim
    · exact (s.nu _ g.symm).elim
    · rfl
    · exact (s.sep t).elim
    · exact (s.nv _ g.symm).elim
    · exact (s.sep t.symm).elim
    · rfl
  · exact fun d => (s.val h d).imp_right And.left
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
def lift (F : Finset (D M)) :=
  (F.image s.i ∪ (if a ∈ F then {s.u} else ∅)) ∪ (if b ∈ F then {s.v} else ∅)
theorem mem (F : Finset (D M)) (z : D M) : s.i z ∈ s.lift F ↔ z ∈ F := by
  unfold lift;split_ifs <;> simp [mem_image,s.inj.eq_iff,s.iu,s.iv]
theorem inject : Function.Injective s.lift := by
  intro F G e;ext z;rw [←s.mem,←s.mem G,e]
theorem liftF (z : D M) : s.lift (orbit (face M) z)=orbit (face N) (s.i z) := by
  ext d
  rcases s.cover d with ⟨y,rfl⟩|rfl|rfl
  · rw [s.mem,orb,orb,s.sameF]
  · have t : s.u ∈ orbit (face N) (s.i z) ↔ a ∈ orbit (face M) z := by
      rw [orb,orb,←s.sameF];exact ⟨fun h => h.trans s.uc.symm,fun h => h.trans s.uc⟩
    rw [t];unfold lift;split_ifs <;> simp_all [mem_image,s.iu,s.uv]
  · have t : s.v ∈ orbit (face N) (s.i z) ↔ b ∈ orbit (face M) z := by
      rw [orb,orb,←s.sameF];exact ⟨fun h => h.trans s.vc.symm,fun h => h.trans s.vc⟩
    rw [t];unfold lift;split_ifs <;> simp_all [mem_image,s.iv,s.uv.symm]
theorem outer : s.lift (outside M)=outside N := by
  rw [show outside M=orbit (face M) a from sameOrb (orb.mp s.out),s.liftF]
  exact (sameOrb (orb.mp s.mark)).symm
theorem faces : (orbits (face M)).image s.lift=orbits (face N) := by
  ext F
  constructor
  · intro h;obtain ⟨G,m,rfl⟩ := mem_image.mp h
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    rw [s.liftF];exact memOrbs _ _
  · intro h;obtain ⟨d,_,rfl⟩ := mem_image.mp h
    rcases s.cover d with ⟨y,rfl⟩|rfl|rfl
    · exact mem_image.mpr ⟨_,memOrbs _ y,s.liftF y⟩
    · exact mem_image.mpr ⟨_,memOrbs _ a,(s.liftF a).trans (sameOrb s.uc)⟩
    · exact mem_image.mpr ⟨_,memOrbs _ b,(s.liftF b).trans (sameOrb s.vc)⟩
theorem insideEq : (inside M).image s.lift=inside N := by
  rw [inside,inside,←s.faces,←s.outer ]
  ext F;rw [mem_image,mem_erase,mem_image]
  constructor
  · rintro ⟨G,m,rfl⟩;exact ⟨fun e => (mem_erase.mp m).1 (s.inject e),G,(mem_erase.mp m).2,rfl⟩
  · rintro ⟨e,G,m,rfl⟩;exact ⟨G,mem_erase.mpr ⟨fun j => e (congrArg s.lift j),m⟩,rfl⟩
theorem changed {F : Finset (D M)} (m : F ∈ inside M) :
    (s.lift F).card=if F=orbit (face M) b then F.card+1 else F.card := by
  obtain ⟨n,g⟩ := mem_erase.mp m
  obtain ⟨z,_,rfl⟩ := mem_image.mp g
  have j : a ∉ orbit (face M) z := fun h => n ((sameOrb (orb.mp h)).trans (sameOrb (orb.mp s.out)).symm)
  have u : s.v ∉ (orbit (face M) z).image s.i := by simp [mem_image,s.iv]
  rw [lift,if_neg j,union_empty];simp only [orb,eqOrb]
  split
  · rw [union_comm,singleton_union,card_insert_of_notMem u,card_image_of_injective _ s.inj]
  · rw [union_empty,card_image_of_injective _ s.inj]
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
include s in
theorem sizes : N.size=M.size+2 := by
  have e : (univ : Finset (D N))=insert s.u (insert s.v (univ.image s.i)) := by
    ext d; simp only [mem_univ,mem_insert,mem_image,true_and,true_iff]
    rcases s.cover d with t|t|t
    · exact .inr (.inr t)
    · exact .inl t
    · exact .inr (.inl t)
  have z := congrArg Finset.card e
  rw [card_insert_of_notMem (by simp [s.uv,mem_image,s.iu]),card_insert_of_notMem
    (by simp [mem_image,s.iv]),card_image_of_injective _ s.inj,card_univ,card_univ,
    Fintype.card_fin,Fintype.card_fin] at z
  exact z
include s in
theorem vertices : (orbits N.turn).card=(orbits M.turn).card+1 := by
  have e : orbits N.turn=insert (orbit N.turn s.u) ((orbits M.turn).image (image s.i)) := by
    ext F;rw [mem_insert]
    constructor
    · intro h;obtain ⟨d,_,rfl⟩ := mem_image.mp h
      rcases s.cover d with ⟨z,rfl⟩|rfl|rfl
      · exact .inr (mem_image.mpr ⟨_,memOrbs _ z,(s.vo z).symm⟩)
      · exact .inl rfl
      · exact .inl (sameOrb s.uvR.symm)
    · rintro (rfl|g)
      · exact memOrbs _ _
      obtain ⟨F,h,rfl⟩ := mem_image.mp g
      obtain ⟨z,_,rfl⟩ := mem_image.mp h
      rw [←s.vo];exact memOrbs _ _
  have t : Function.Injective (image s.i) := by
    intro F G g;ext x
    have v := congrArg (fun U : Finset (D N) => s.i x ∈ U) g
    simpa [mem_image,s.inj.eq_iff] using v
  have m : orbit N.turn s.u ∉ (orbits M.turn).image (image s.i) := by
    intro g;obtain ⟨F,_,h⟩ := mem_image.mp g
    have v := memOrb N.turn s.u
    rw [←h] at v;obtain ⟨x,_,u⟩ := mem_image.mp v
    exact s.iu x u
  rw [e,card_insert_of_notMem m,card_image_of_injective _ t]
include s in
theorem euler : Euler M ↔ Euler N := by
  have t := congrArg Finset.card s.faces
  rw [card_image_of_injective _ s.inject] at t
  have z := s.sizes
  have v := s.vertices
  unfold Euler;omega
include s in
theorem pent (l : (orbit (face M) b).card=5) :
    ((inside N).filter (fun F => F.card=5)).card+1=
    ((inside M).filter (fun F => F.card=5)).card := by
  let U := (inside M).filter (fun F => F.card=5)
  have m : orbit (face M) b ∈ U := mem_filter.mpr ⟨(interior _ _).mpr s.inn,l⟩
  have e : (inside N).filter (fun F => F.card=5)=(U.erase (orbit (face M) b)).image s.lift := by
    ext F;rw [mem_filter,←s.insideEq]
    constructor
    · rintro ⟨h,c⟩
      obtain ⟨G,g,rfl⟩ := mem_image.mp h
      rw [s.changed g] at c
      split at c
      · rename_i t;rw [t,l] at c;contradiction
      · rename_i t;exact mem_image.mpr ⟨G,mem_erase.mpr ⟨t,mem_filter.mpr ⟨g,c⟩⟩,rfl⟩
    · intro h
      obtain ⟨G,g,rfl⟩ := mem_image.mp h
      obtain ⟨t,r⟩ := mem_erase.mp g
      obtain ⟨v,c⟩ := mem_filter.mp r
      exact ⟨mem_image_of_mem _ v,by rw [s.changed v,if_neg t,c]⟩
  rw [e,card_image_of_injective _ s.inject,card_erase_add_one m]
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
include s in
theorem conn (h : Proper p M) : Connected N := by
  let R := ReflTransGen (adjacent N)
  have reach (d : D N) : ∃ x, R d (s.i x) ∧ R (s.i x) d := by
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
    · exact ⟨x,.refl,.refl⟩
    · exact ⟨b,.single (.inr s.fu),.single (.inr s.fb)⟩
    · exact ⟨a,.single (.inr s.fv),.single (.inr s.fa)⟩
  intro d e
  obtain ⟨x,hx,_⟩ := reach d
  obtain ⟨y,_,hy⟩ := reach e
  suffices ∀ u v, ReflTransGen (adjacent M) u v → R (s.i u) (s.i v) from
    hx.trans ((this x y (h.conn _ _)).trans hy)
  intro u v t
  induction t with
  | refl => exact .refl
  | @tail z w _ g ih =>
    apply ih.trans
    rcases g with e|rfl
    · exact .single (.inl (s.vt.mpr e))
    by_cases l : z=a
    · subst z;rw [s.ja]
      exact .tail (.tail (.single (.inr s.fa)) (.inl s.uvR.symm)) (.inr s.fu)
    by_cases q : z=b
    · subst z;rw [s.jb]
      exact .tail (.tail (.single (.inr s.fb)) (.inl s.uvR)) (.inr s.fv)
    exact .single (.inr (s.flip _ l q))
include s in
theorem promote (h : Proper (p+1) M) (l : (orbit (face M) b).card=5) : Proper p N := by
  refine ⟨s.basic h,s.conn h,s.euler.mp h.euler,s.val h,?_,Nat.succ.inj ((s.pent l).trans h.count)⟩
  intro F m
  rw [←s.insideEq] at m
  obtain ⟨G,g,rfl⟩ := mem_image.mp m
  rw [s.changed g]
  split
  · subst G;rw [l];exact .inr rfl
  exact h.sizes _ g
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
abbrev Flags (M : MapData) := D M ⊕ Bool
def J (a b : D M) : Flags M → Flags M
  | .inl z => if z=a then .inr true else if z=b then .inr false else .inl (M.flip z)
  | .inr false => .inl b
  | .inr true => .inl a
theorem build (h : Local M) (m : a ∈ outside M) :
    ∃ N, Nonempty (Cut2 M N a (M.flip a)) := by
  let b := M.flip a
  have n : b ∉ outside M := Disk.Output.otherFace h m
  have t : b≠a := fun e => n (e.symm ▸ m)
  have inv : Function.Involutive (J a b) := by
    rintro (z|(_|_))
    · by_cases q : z=a
      · simp [J,q]
      by_cases w : z=b
      · simp [J,w,t]
      have r : M.flip z ≠ a := fun e => w ((h.inv z).symm.trans (congrArg M.flip e))
      have u : M.flip z ≠ b := fun e => q (M.flip.injective e)
      simp [J,q,w,r,u,h.inv]
    · simp [J,t]
    · simp [J]
  let e := Fintype.equivFin (Flags M)
  let R := Equiv.Perm.sumCongr M.turn (Equiv.swap false true)
  let N : MapData := ⟨_,e.permCongr (Function.Involutive.toPerm _ inv),e.permCongr R,e (.inl a)⟩
  have jf (z : Flags M) : N.flip (e z)=e (J a b z) := by
    change e (J a b (e.symm (e z)))=_
    rw [Equiv.symm_apply_apply]
  have tr (z : Flags M) : N.turn (e z)=e (R z) := by
    change e (R (e.symm (e z)))=_
    rw [Equiv.symm_apply_apply]
  refine ⟨N,⟨⟨fun x => e (.inl x),e (.inr false),e (.inr true),
    fun _ _ q => Sum.inl.inj (e.injective q),by simp,by simp,by simp,?_,rfl,h.inv _,m,n,
    memOrb (face N) N.root,fun x => tr (.inl x),tr (.inr false),tr (.inr true),
    ?_,?_,jf (.inr false),jf (.inr true),?_⟩⟩⟩
  · intro d;obtain ⟨z|(_|_),rfl⟩ := e.surjective d
    · exact .inl ⟨_,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rw [jf];simp [J]
  · change N.flip (e (.inl b))=_
    rw [jf];simp [J,t]
  · intro x g l;rw [jf];simp [J,g,show x≠b from l]
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
def splice (N : MapData) (d z : D N) :=
  if z=d then N.flip (face N d) else if z=N.flip (face N d) then d else N.flip z
theorem recover (z : D M) : splice N (s.i a) (s.i z)=s.i (M.flip z) := by
  rw [splice,s.stepA,s.fu]
  by_cases h : z=a
  · simp [h,s.ja]
  by_cases g : z=b
  · simp [g,s.jb,s.ne.symm,s.inj.eq_iff]
  simp [s.inj.eq_iff,h,g,s.flip _ h g]
theorem kept (z : D N) : (∃ x, s.i x=z) ↔ z≠face N (s.i a) ∧ z≠N.flip (s.i a) := by
  rw [s.stepA,s.fa]
  constructor
  · rintro ⟨x,rfl⟩;exact ⟨s.iu _,s.iv _⟩
  · rintro ⟨h,g⟩;exact (s.cover z).resolve_right (not_or.mpr ⟨h,g⟩)
variable {P Q : MapData} {c d : D P} (t : Cut2 P Q c d)
include s t in
theorem undo (h : SameMarked N Q (s.i a) (t.i c)) : SameMarked M P a c := by
  obtain ⟨e,f,r,m⟩ := h
  have u : e s.u=t.u := by rw [←s.stepA,face,mul_apply,r,f,m];exact t.stepA
  have v : e s.v=t.v := by rw [←s.fa,f,m,t.fa]
  have b' : e (s.i b)=t.i d := by rw [←s.fu,f,u,t.fu]
  have ex (x : D M) : ∃ y, t.i y=e (s.i x) := by
    rw [t.kept,t.stepA,t.fa,←u,←v]
    exact ⟨fun g => s.iu _ (e.injective g),fun g => s.iv _ (e.injective g)⟩
  choose g l using ex
  have bij : Function.Bijective g := by
    constructor
    · intro x y h;apply s.inj;apply e.injective;rw [←l,←l,h]
    intro y
    obtain ⟨z,hz⟩ := e.surjective (t.i y)
    rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · exact ⟨x,t.inj ((l x).trans hz)⟩
    · exact (t.iu _ (hz.symm.trans u)).elim
    · exact (t.iv _ (hz.symm.trans v)).elim
  refine ⟨Equiv.ofBijective g bij,?_,?_,t.inj ((l a).trans m)⟩
  · intro x;apply t.inj
    change t.i (g _) = t.i (P.flip (g x))
    rw [l,←s.recover,←t.recover,l,splice,splice,s.stepA,t.stepA,s.fu,t.fu,
      ←m,←b']
    simp only [apply_ite e,Equiv.apply_eq_iff_eq,f]
  · intro x;apply t.inj
    change t.i (g _) = t.i (P.turn (g x))
    rw [l,←s.turn,r,←t.turn,l]
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
def label : Flags M → D N
  | .inl x => s.i x
  | .inr false => s.u
  | .inr true => s.v
noncomputable def coords : Flags M ≃ D N := Equiv.ofBijective s.label (by
  constructor
  · rintro (x|(_|_)) (y|(_|_)) <;>
      simp [label,s.inj.eq_iff,s.iu,s.iv,s.uv,s.uv.symm,Ne.symm (s.iu _),Ne.symm (s.iv _)]
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr false,rfl⟩
    · exact ⟨.inr true,rfl⟩)
variable {P Q : MapData} {c d : D P} (t : Cut2 P Q c d)
theorem mirror (e : D M ≃ D P) (f : ∀ z, e (M.flip z)=P.flip (e z))
    (g : ∀ z, P.turn (e (M.turn z))=e z) (m : e a=d) :
    ∃ E : D N ≃ D Q, (∀ z, E (N.flip z)=Q.flip (E z)) ∧
    (∀ z, Q.turn (E (N.turn z))=E z) ∧ E (s.i a)=t.i d ∧ E s.u=t.v := by
  let E := s.coords.symm.trans ((Equiv.sumCongr e (Equiv.swap false true)).trans t.coords)
  have old (z : D M) : E (s.i z)=t.i (e z) := by
    change E (s.coords (.inl z))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have U : E s.u=t.v := by
    change E (s.coords (.inr false))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have V : E s.v=t.u := by
    change E (s.coords (.inr true))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have l : e b=c := by rw [←s.ja,f,m,t.jb]
  refine ⟨E,?_,?_,by rw [old,m],U⟩
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · by_cases h : x=a
      · subst x;rw [s.fa,V,old,m,t.fb]
      by_cases j : x=b
      · subst x;rw [s.fb,U,old,l,t.fa]
      rw [s.flip _ h j,old,old,f,t.flip _ (fun q => j (e.injective (q.trans l.symm)))
        (fun q => h (e.injective (q.trans m.symm)))]
    · rw [s.fu,old,l,U,t.fv]
    · rw [s.fv,old,m,V,t.fu]
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · rw [s.turn,old,old,t.turn,g]
    · rw [s.tu,U,V,t.tu]
    · rw [s.tv,U,V,t.tv]
theorem direct (e : D M ≃ D P) (f : ∀ z, e (M.flip z)=P.flip (e z))
    (g : ∀ z, e (M.turn z)=P.turn (e z)) (m : e a=c) :
    ∃ E : D N ≃ D Q, (∀ z, E (N.flip z)=Q.flip (E z)) ∧
    (∀ z, E (N.turn z)=Q.turn (E z)) ∧ E (s.i a)=t.i c ∧ E s.u=t.u := by
  let E := s.coords.symm.trans ((Equiv.sumCongr e (Equiv.refl Bool)).trans t.coords)
  have old (z : D M) : E (s.i z)=t.i (e z) := by
    change E (s.coords (.inl z))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have U : E s.u=t.u := by
    change E (s.coords (.inr false))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have V : E s.v=t.v := by
    change E (s.coords (.inr true))=_
    simp only [E,Equiv.trans_apply,Equiv.symm_apply_apply];rfl
  have l : e b=d := by rw [←s.ja,f,m,t.ja]
  refine ⟨E,?_,?_,by rw [old,m],U⟩
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · by_cases h : x=a
      · subst x;rw [s.fa,V,old,m,t.fa]
      by_cases j : x=b
      · subst x;rw [s.fb,U,old,l,t.fb]
      rw [s.flip _ h j,old,old,f,t.flip _ (fun q => h (e.injective (q.trans m.symm)))
        (fun q => j (e.injective (q.trans l.symm)))]
    · rw [s.fu,old,l,U,t.fu]
    · rw [s.fv,old,m,V,t.fv]
  · intro z;rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · rw [s.turn,old,old,t.turn,g]
    · rw [s.tu,U,V,t.tu]
    · rw [s.tv,U,V,t.tv]
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
open AddHex
include s in
theorem perimeter : (outside N).card=(outside M).card+1 := by
  rw [←s.outer,lift,if_pos s.out,if_neg s.inn,union_empty,union_comm,singleton_union,
    card_insert_of_notMem (by simp [mem_image,s.iu]),card_image_of_injective _ s.inj]
theorem insertWord {k n : ℕ} (o : x ∈ outside M) (m : ((face M)^k) x=a)
    (l : (outside M).card=k+1+n) :
    boundaryWord N (s.i x)=readAt (levels M x) 0 (k+1) ++ [2] ++ readAt (levels M x) (k+1) n := by
  have out (j : ℕ) : ((face M)^j) x≠b := fun e =>
    s.inn (e ▸ (show ((face M)^j) x ∈ outside M from orb.mpr (sameCycle_pow_right.mpr (orb.mp o))))
  have pre (j : ℕ) (g : j ≤ k) : ((face N)^j) (s.i x)=s.i (((face M)^j) x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply,mul_apply,ih (by omega),
        s.plain _ (fun e => powersDistinct o (by omega : k < (outside M).card)
          (by omega : j < k) (e.trans m.symm)) (out j)]
  have mid : ((face N)^(k+1)) (s.i x)=s.u := by
    rw [pow_succ',mul_apply,pre k le_rfl,m,s.stepA]
  have post (j : ℕ) (g : j ≤ n) :
      ((face N)^(k+1+1+j)) (s.i x)=s.i (((face M)^(k+1+j)) x) := by
    induction j with
    | zero => rw [Nat.add_zero,Nat.add_zero,pow_succ',mul_apply,mid,s.stepU,pow_succ',mul_apply,m]
    | succ j ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc (k+1) j,pow_succ',pow_succ',mul_apply,mul_apply,
        ih (by omega),s.plain _ (fun e => powersDistinct o (by omega : k+1+j < (outside M).card)
          (by omega : k < k+1+j) (m.trans e.symm)) (out _)]
  have deg (z : D M) : degree N (s.i z)=degree M z := by
    rw [degree,s.vo,card_image_of_injective _ s.inj];rfl
  have A : readAt (levels N (s.i x)) 0 (k+1)=readAt (levels M x) 0 (k+1) := by
    apply equalRead;intro j g;simp only [levels,along,Nat.zero_add,pre j (by omega),deg]
  have B : readAt (levels N (s.i x)) (k+1+1) n=readAt (levels M x) (k+1) n := by
    apply equalRead;intro j g;simp only [levels,along,post j (by omega),deg]
  have C : levels N (s.i x) (k+1)=2 := by
    rw [levels,along,mid];exact Site.two s.uv s.tu s.tv
  rw [fullRead,s.perimeter,l,show k+1+n+1=k+1+1+n by omega,splitRead _ 0 (k+1+1) n,
    splitRead _ 0 (k+1) 1,Nat.zero_add,Nat.zero_add,A,B,oneRead,C]
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
open AddHex
theorem splitSide {j k : ℕ} {w : List ℕ} (o : x ∈ outside M) (m : ((face M)^(2*j)) x=a)
    (u : boundaryWord M x=side (j+k) ++ w) :
    boundaryWord N (s.i x)=side j ++ side k ++ w := by
  have L : (side j).length=2*j+1 := by
    clear m u
    induction j with
    | zero => rfl
    | succ j ih =>
      have e : side (j+1)=side j ++ [2,3] := by simp [side,List.replicate_succ']
      rw [e,List.length_append,ih];simp;omega
  have E : side (j+k) = side j ++ pairs k := by
    simp only [side,pairs,List.replicate_add,List.flatten_append,List.cons_append]
  rw [E,List.append_assoc] at u
  have l := congrArg List.length u
  rw [boundaryWord,List.length_map,List.length_range,List.length_append,L] at l
  rw [fullRead,l,splitRead,Nat.zero_add] at u
  have z : (readAt (levels M x) 0 (2*j+1)).length=(side j).length := by simp [readAt,L]
  rw [s.insertWord o m l,List.append_inj_left u z,List.append_inj_right u z]
  simp [side,pairs]
theorem triangle {j k : ℕ} (o : x ∈ outside M) (m : ((face M)^(2*j)) x=a)
    (u : boundaryWord M x=boundary (j+k)) :
    boundaryWord N (s.i x)=side j ++ side k ++ side (j+k) ++ side (j+k) := by
  rw [boundary,List.append_assoc] at u
  rw [s.splitSide o m u,List.append_assoc (side j ++ side k)]
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
open Cut2
theorem contract (h : Local N) (d : D N) (o : d ∈ outside N)
    (deg : degree N (face N d)=2) :
    ∃ (M : MapData) (a b : D M) (s : Cut2 M N a b), s.i a=d := by
  let u := face N d
  let v := N.flip d
  let w := N.flip u
  have uv : u≠v := h.move _
  have du : d≠u := (h.next_ne _).symm
  have dv : d≠v := fun e => h.loop d (e.sameCycle _)
  have wu : w≠u := fun e => h.loop u (e.symm.sameCycle _)
  have wv : w≠v := fun e => du (N.flip.injective e.symm)
  have vd : N.flip v=d := h.inv _
  have uw : N.flip w=u := h.inv _
  have dw : d≠w := fun e => uv (by rw [show v=N.flip d from rfl,e,uw])
  have tv : N.turn v=u := rfl
  have tu : N.turn u=v := (h.ofTwo deg (tailFlip d).symm uv).1
  let K := {z : D N // z≠u ∧ z≠v}
  let A : K := ⟨d,du,dv⟩
  let B : K := ⟨w,wu,wv⟩
  let R (z : K) : K := ⟨N.turn z.val,
    fun e => z.property.2 (N.turn.injective (e.trans tv.symm)),
    fun e => z.property.1 (N.turn.injective (e.trans tu.symm))⟩
  have ir : Function.Injective R := fun _ _ e => Subtype.ext (N.turn.injective (congrArg Subtype.val e))
  have keep (z : K) : Cut2.splice N d z.val≠u ∧ Cut2.splice N d z.val≠v := by
    change (if z.val=d then w else if z.val=w then d else N.flip z.val)≠u ∧
      (if z.val=d then w else if z.val=w then d else N.flip z.val)≠v
    split_ifs
    · exact ⟨wu,wv⟩
    · exact ⟨du,dv⟩
    · rename_i a b
      exact ⟨fun e => b (N.flip.injective (e.trans uw.symm)),fun e => a (N.flip.injective e)⟩
  let J (z : K) : K := ⟨_,keep z⟩
  have ja : J A=B := by apply Subtype.ext;change Cut2.splice N d d=w;simp [Cut2.splice,w,u]
  have jb : J B=A := by apply Subtype.ext;change Cut2.splice N d w=d;rw [Cut2.splice,if_neg dw.symm,if_pos rfl]
  have jt (z : K) (a : z≠A) (b : z≠B) : (J z).val=N.flip z.val := by
    change Cut2.splice N d z.val=_
    rw [Cut2.splice,if_neg (fun e => a (Subtype.ext e)),if_neg (fun e => b (Subtype.ext e))]
  have ij : Function.Involutive J := by
    intro z
    by_cases a : z=A
    · rw [a,ja,jb]
    by_cases b : z=B
    · rw [b,jb,ja]
    have f := jt z a b
    have q : J z≠A := fun e => z.property.2 (N.flip.injective (f.symm.trans ((congrArg Subtype.val e).trans vd.symm)))
    have t : J z≠B := fun e => z.property.1 (N.flip.injective (f.symm.trans (congrArg Subtype.val e)))
    exact Subtype.ext ((jt _ q t).trans ((congrArg N.flip f).trans (h.inv _)))
  let e := Fintype.equivFin K
  let M : MapData := ⟨_,e.permCongr (Function.Involutive.toPerm _ ij),
    e.permCongr (Equiv.ofBijective R (Finite.injective_iff_bijective.mp ir)),e A⟩
  let i (x : D M) := (e.symm x).val
  have I (z : K) : i (e z)=z.val := by simp [i]
  have F (z : K) : M.flip (e z)=e (J z) := by
    change e (J (e.symm (e z)))=_
    rw [Equiv.symm_apply_apply]
  have T (x : D M) : N.turn (i x)=i (M.turn x) := by
    change _=i (e (R (e.symm x)));rw [I]
  have f (x : D M) (a : x≠e A) (b : x≠e B) : N.flip (i x)=i (M.flip x) := by
    obtain ⟨z,rfl⟩ := e.surjective x
    rw [F,I,I,jt _ (fun h => a (congrArg e h)) (fun h => b (congrArg e h))]
  have ia : i (e A)=d := I A
  have ib : i (e B)=w := I B
  have g (x : D M) : (face N).SameCycle (i x) (i (face M x)) := by
    change (face N).SameCycle (i x) (i (M.turn (M.flip x)))
    rw [←T]
    by_cases a : x=e A
    · rw [a,F,ja,ia,ib];exact (step _ d).trans (step (face N) u)
    by_cases b : x=e B
    · rw [b,F,jb,ia,ib]
      have r : face N w=v := by rw [face,mul_apply,uw,tu]
      rw [←vd]
      exact ((step _ w).trans (r.sameCycle _)).trans (step (face N) v)
    rw [←f _ a b];exact step _ _
  have inn : e B ∉ outside M := by
    intro m
    have walk (n : ℕ) : i (((face M)^n) M.root) ∈ outside N := by
      induction n with
      | zero => exact (show i (e A) ∈ outside N by rw [ia];exact o)
      | succ n t => rw [pow_succ',mul_apply];exact orb.mpr ((orb.mp t).trans (g _))
    obtain ⟨n,hn⟩ := (orb.mp m).exists_nat_pow_eq
    have z := walk n
    rw [hn,ib] at z
    exact Disk.Output.otherFace h ((out_step d).mpr o) z
  refine ⟨M,e A,e B,⟨i,u,v,fun _ _ h => e.symm.injective (Subtype.ext h),
    fun x => (e.symm x).property.1,fun x => (e.symm x).property.2,uv,?_,by rw [F,ja],
    by rw [F,jb],memOrb _ _,inn,by rw [ia];exact o,T,tu,tv,by rw [ia],
    by rw [ib,uw],ib.symm,vd.trans ia.symm,f⟩,ia⟩
  intro z
  by_cases q : z=u ∨ z=v
  · exact .inr q
  exact .inl ⟨_,I ⟨z,not_or.mp q⟩⟩
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
theorem deg (z : D M) : degree N (s.i z)=degree M z := by
  rw [degree,s.vo,card_image_of_injective _ s.inj];rfl
include s in
theorem inv (h : Local N) (x : D M) : M.flip (M.flip x)=x := by
  by_cases l : x=a
  · rw [l,s.ja,s.jb]
  by_cases k : x=b
  · rw [k,s.jb,s.ja]
  have r : M.flip x≠a := fun e => k (M.flip.injective (e.trans s.jb.symm))
  have t : M.flip x≠b := fun e => l (M.flip.injective (e.trans s.ja.symm))
  apply s.inj;rw [←s.flip _ r t,←s.flip x l k,h.inv]
include s in
theorem fs (h : Local N) : SimpleFaces M :=
  fun _ _ g v => s.inj (h.faceSimple _ _ (s.fwd g) (s.vt.mpr v))
include s in
theorem loops (h : Local N) (x : D M) : ¬ M.turn.SameCycle x (M.flip x) := by
  have ab : ¬ M.turn.SameCycle a b := by
    intro v
    have g := (step (face M) a)
    have t := (tailFlip a).symm
    rw [s.ja] at t
    have E := s.fs h _ _ g (v.trans t.symm)
    have z := h.two_ne (s.i a)
    rw [s.stepA,s.stepU,←E] at z;exact z rfl
  by_cases l : x=a
  · rw [l,s.ja];exact ab
  by_cases k : x=b
  · rw [k,s.jb];exact fun e => ab e.symm
  intro g;apply h.loop (s.i x);rw [s.flip _ l k];exact s.vt.mpr g
include s in
theorem valBack (h : Proper p N) : Valence M := by
  intro x
  have t := h.valence (s.i x)
  rw [s.deg] at t
  rcases t with g|⟨g,z,m,r⟩
  · exact .inl g
  rcases s.cover z with ⟨y,rfl⟩|rfl|rfl
  · exact .inr ⟨g,y,s.rim.mp m,s.vt.mp r⟩
  · exact (s.nu _ r).elim
  · exact (s.nv _ r).elim
theorem shortCycle {z : D M} (e : face M (face M z)=z) :
    (orbit (face M) z).card ≤ 2 := by
  refine le_trans (b := ({z,face M z} : Finset _).card) ?_ card_le_two
  apply card_le_card
  intro x m;obtain ⟨n,rfl⟩ := (orb.mp m).exists_nat_pow_eq
  clear m
  induction n with
  | zero => exact mem_insert_self _ _
  | succ n ih =>
    rw [pow_succ',mul_apply];simp only [mem_insert,mem_singleton] at *
    rcases ih with g|g
    · rw [g];exact .inr rfl
    · rw [g,e];exact .inl rfl
include s in
theorem parallel (h : Local N) (l : 2<(orbit (face M) x).card)
    (d : degree M (M.flip x)=2) (g : M.turn.SameCycle x y)
    (v : M.turn.SameCycle (M.flip x) (M.flip y)) : x=y := by
  by_contra ne
  have t := (h.ofTwo ((s.deg _).trans d) (s.vt.mpr v)
    (fun e => ne (M.flip.injective (s.inj e)))).1
  rw [s.turn] at t
  have e : face M x=M.flip y := s.inj t
  have f := (step (face M) x).trans (step _ _)
  have r := tailFlip (face M x)
  rw [e,s.inv h] at r;rw [←e] at r
  apply Nat.not_lt.mpr (shortCycle (s.fs h _ _ f (g.trans r)).symm) l
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
include s in
theorem connBack (h : Connected N) : Connected M := by
  let f (z : D N) : D M := Sum.elim id (fun _ => a) (s.coords.symm z)
  have L (z : Flags M) : f (s.coords z)=Sum.elim id (fun _ => a) z := by simp [f]
  have I (z : D M) : f (s.i z)=z := L (.inl z)
  have U : f s.u=a := L (.inr false)
  have V : f s.v=a := L (.inr true)
  have T (d e : D N) (t : adjacent N d e) : adjacent M (f d) (f e) := by
    rcases t with g|rfl
    · left
      rcases s.cover d with ⟨x,rfl⟩|rfl|rfl <;> rcases s.cover e with ⟨y,rfl⟩|rfl|rfl
      · rw [I,I];exact s.vt.mp g
      · exact (s.nu _ g).elim
      · exact (s.nv _ g).elim
      · exact (s.nu _ g.symm).elim
      · exact SameCycle.rfl
      · rw [U,V]
      · exact (s.nv _ g.symm).elim
      · rw [V,U]
      · exact SameCycle.rfl
    rcases s.cover d with ⟨x,rfl⟩|rfl|rfl
    · by_cases m : x=a
      · rw [m,s.fa,V,I];exact .inl SameCycle.rfl
      by_cases n : x=b
      · rw [n,s.fb,U,I];exact .inr s.jb
      rw [s.flip _ m n,I,I];exact .inr rfl
    · rw [s.fu,U,I];exact .inr s.ja
    · rw [s.fv,V,I];exact .inl SameCycle.rfl
  intro d e
  rw [←I d,←I e]
  exact (h _ _).lift f T
include s in
theorem basicBack (h : Proper p N) (l : (orbit (face M) b).card=5)
    (m : 2<(outside M).card) (d : degree M a=2 ∨ degree M b=2) : Local M := by
  have A {z : D M} (g : M.turn.SameCycle a z)
      (v : M.turn.SameCycle (M.flip a) (M.flip z)) : a=z := by
    rcases d with t|t
    · apply M.flip.injective
      rw [←s.ja] at l
      apply s.parallel h.basic (by omega) (by rw [s.inv h.basic];exact t) v
      rw [s.inv h.basic,s.inv h.basic];exact g
    · apply s.parallel h.basic _ (by rw [s.ja];exact t) g v
      rw [←sameOrb (orb.mp s.out)];exact m
  have B {z : D M} (g : M.turn.SameCycle b z)
      (v : M.turn.SameCycle (M.flip b) (M.flip z)) : b=z := by
    rw [s.jb] at v
    have t := A v (by rw [s.ja,s.inv h.basic];exact g)
    exact M.flip.injective (s.jb.trans t)
  refine ⟨s.inv h.basic,s.loops h.basic,?_,s.fs h.basic,fun x => (s.deg x) ▸ h.basic.deg (s.i x)⟩
  intro x y g v
  by_cases i : x=a
  · subst x;exact A g v
  by_cases j : x=b
  · subst x;exact B g v
  by_cases k : y=a
  · subst y;exact (A g.symm v.symm).symm
  by_cases r : y=b
  · subst y;exact (B g.symm v.symm).symm
  exact s.inj (h.basic.simple _ _ (s.vt.mpr g) (by
    rw [s.flip x i j,s.flip y k r];exact s.vt.mpr v))
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
open AddHex
theorem hexagon : six N (s.i a) ↔ (orbit (face M) b).card=5 := by
  have m := (interior _ _).mpr s.inn
  rw [six,s.fa,←sameOrb s.vc,←s.liftF,s.changed m,if_pos rfl]
  omega
theorem neighbor : degree N (s.i a)=2 ∨ degree N (face N (face N (s.i a)))=2 ↔
    degree M a=2 ∨ degree M b=2 := by
  rw [s.stepA,s.stepU,s.deg,s.deg];unfold degree;rw [←sameOrb (tailFlip a),s.ja]
include s in
theorem demote (h : Proper p N) (l : (orbit (face M) b).card=5)
    (m : 2<(outside M).card) (d : degree M a=2 ∨ degree M b=2) :
    Proper (p+1) M ∧ Hit M := by
  have i := (interior _ _).mpr s.inn
  refine ⟨⟨s.basicBack h l m d,s.connBack h.conn,s.euler.mpr h.euler,s.valBack h,?_,
    (s.pent l).symm.trans (congrArg Nat.succ h.count)⟩,a,s.out,_,i,l,by rw [s.ja];exact memOrb _ _⟩
  intro F g
  by_cases r : F=orbit (face M) b
  · exact .inl (r ▸ l)
  have t := h.sizes (s.lift F) (by rw [←s.insideEq];exact mem_image_of_mem _ g)
  rw [s.changed g,if_neg r] at t
  exact t
theorem reverseSplit (h : Proper p N) {z : D N} (o : z ∈ outside N)
    (deg : degree N (face N z)=2) (hex : six N z) (m : 3<(outside N).card)
    (near : degree N z=2 ∨ degree N (face N (face N z))=2) :
    ∃ (M : MapData) (a b : D M) (s : Cut2 M N a b), s.i a=z ∧
      Proper (p+1) M ∧ Hit M ∧ (orbit (face M) b).card=5 := by
  obtain ⟨M,a,b,s,rfl⟩ := contract h.basic z o deg
  have l := s.hexagon.mp hex
  rw [s.perimeter] at m
  have t := s.demote h l (by omega) (s.neighbor.mp near)
  exact ⟨M,a,b,s,rfl,t.1,t.2,l⟩
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
namespace Cut2
variable (s : Cut2 M N a b)
def Rev (M P : MapData) (x : D M) (y : D P) :=
  ∃ e : D M ≃ D P, (∀ z, e (M.flip z)=P.flip (e z)) ∧
    (∀ z, P.turn (e (M.turn z))=e z) ∧ e x=y
variable {P Q : MapData} {c d : D P} (t : Cut2 P Q c d)
include s t in
theorem undoMirror (h : Rev N Q (s.i a) (t.i d)) : Rev M P a d := by
  obtain ⟨e,f,r,m⟩ := h
  have u : e s.v=t.u := by rw [←s.fa,f,m,t.fb]
  have v : e s.u=t.v := by apply Q.turn.injective;rw [←s.tv,r,u,t.tv]
  have b' : e (s.i b)=t.i c := by rw [←s.fu,f,v,t.fv]
  have ex (x : D M) : ∃ y, t.i y=e (s.i x) := by
    rw [t.kept,t.stepA,t.fa,←u,←v]
    exact ⟨fun g => s.iv _ (e.injective g),fun g => s.iu _ (e.injective g)⟩
  choose g l using ex
  have bij : Function.Bijective g := by
    constructor
    · intro x y h;apply s.inj;apply e.injective;rw [←l,←l,h]
    intro y
    obtain ⟨z,hz⟩ := e.surjective (t.i y)
    rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · exact ⟨x,t.inj ((l x).trans hz)⟩
    · exact (t.iv _ (hz.symm.trans v)).elim
    · exact (t.iu _ (hz.symm.trans u)).elim
  refine ⟨Equiv.ofBijective g bij,?_,?_,t.inj ((l a).trans m)⟩
  · intro x;apply t.inj
    change t.i (g _) = t.i (P.flip (g x))
    rw [l,←s.recover,←t.recover,l,splice,splice,s.stepA,t.stepA,s.fu,t.fu,
      ←m,←b']
    by_cases j : x=a
    · subst x;simp [s.inj.eq_iff,s.ne]
    by_cases k : x=b
    · subst x;simp [s.inj.eq_iff,s.ne.symm]
    simp [s.inj.eq_iff,j,k,f]
  · intro x;apply t.inj
    change t.i (P.turn (g (M.turn x)))=t.i (g x)
    rw [←t.turn,l,l,←s.turn,r]
end Cut2
end Bisect
end
section
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset Relation
namespace Bisect
variable {M N : MapData} {p : ℕ} {a b x y : D M}
open AddHex Cut2
def Five (p : ℕ) (x : Mark) :=
  Proper (p+1) x.map ∧ x.dart ∈ outside x.map ∧
  (orbit (face x.map) (x.map.flip x.dart)).card=5 ∧ 2<(outside x.map).card ∧
  (degree x.map x.dart=2 ∨ degree x.map (x.map.flip x.dart)=2)
def Six (p : ℕ) (x : Mark) :=
  Proper p x.map ∧ x.dart ∈ outside x.map ∧ six x.map x.dart ∧ 3<(outside x.map).card ∧
  degree x.map (face x.map x.dart)=2 ∧
  (degree x.map x.dart=2 ∨ degree x.map (face x.map (face x.map x.dart))=2)
def Link (x y : Mark) := ∃ s : Cut2 x.map y.map x.dart (x.map.flip x.dart), s.i x.dart=y.dart
theorem back (y : Mark) (h : Six p y) : ∃ x : Mark, Five p x ∧ Link x y := by
  obtain ⟨h,o,l,m,g,r⟩ := h
  obtain ⟨M,a,b,s,e,t,_,v⟩ := reverseSplit h o g l m r
  have j := s.ja
  subst b
  rw [←e] at r
  rw [s.perimeter] at m
  exact ⟨⟨M,a⟩,⟨t,s.out,v,Nat.lt_of_succ_lt_succ m,s.neighbor.mp r⟩,s,e⟩
def BisectionRel (mirror after : Bool) (x y : Mark) :=
  SameMarked x.map y.map x.dart y.dart ∨
  (mirror=true ∧ Rev x.map y.map x.dart (y.map.flip (if after then face y.map y.dart else y.dart)))
theorem compat (mirror : Bool) {x y z w : Mark} (h : Link x y) (g : Link z w) :
    BisectionRel mirror false x z ↔ BisectionRel mirror true y w := by
  obtain ⟨s,m⟩ := h
  obtain ⟨t,n⟩ := g
  unfold BisectionRel
  simp only [←m,←n,Bool.false_eq_true,if_false,if_true,t.stepA,t.fu]
  constructor
  · rintro (⟨e,f,r,i⟩|⟨b,e,f,r,i⟩)
    · obtain ⟨E,F,R,I,_⟩ := s.direct t e f r i
      exact .inl ⟨E,F,R,I⟩
    · obtain ⟨E,F,R,I,_⟩ := s.mirror t e f r i
      exact .inr ⟨b,E,F,R,I⟩
  · rintro (a|⟨b,c⟩)
    · exact .inl (s.undo t a)
    · exact .inr ⟨b,s.undoMirror t c⟩
end Bisect
end
section
open Peel
namespace Census
def count (n a : ℕ) := ((n+1)*(n+2)+2*a*(n-a))/6
theorem stepCount {n a : ℕ} (h : 0 < n) (l : 2*a ≤ n) :
    count n a = n + count (down n a) (a-1) := by
  unfold count down
  split
  · subst a
    by_cases s : 3 ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le s
      simp only [Nat.add_sub_cancel_left,Nat.zero_sub,Nat.mul_zero,zero_mul,add_zero]
      rw [show (3+m+1)*(3+m+2)=(m+1)*(m+2)+6*(3+m) by ring];omega
    rcases (show n=1 ∨ n=2 by omega) with rfl|rfl <;> decide
  · cases a with
    | zero => contradiction
    | succ a =>
      have r : 2 ≤ n := by omega
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le r
      have t : a ≤ m := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
      rw [show 2+(a+k)-(a+1)=k+1 by omega,Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.add_sub_cancel_left]
      rw [show (2+(a+k)+1)*(2+(a+k)+2)+2*(a+1)*(k+1)=
          (a+k+1)*(a+k+2)+2*a*k+6*(2+(a+k)) by ring]
      omega
end Census
end
section
open Peel
namespace Census
noncomputable def width (n : ℕ) (b : Prop) : ℕ := by
  classical exact if b then min n (n/2+1) else n
def stopIso (n : ℕ) (b : Prop) : Stop n b ≃ Fin (width n b) where
  toFun x := ⟨x.val,by have := x.property;unfold width;split <;> grind⟩
  invFun x := ⟨x.val,by have := x.isLt;unfold width at this;split at this <;> grind⟩
  left_inv x := rfl
  right_inv x := rfl
end Census
end
section
open Peel
namespace Census
section
variable {X : Type} (f : X → X) (K : X → Prop) (iv : Function.Involutive f)
  (rule : ∀ x, K (f x) ↔ ¬ K x ∨ f x=x)
include rule in
theorem both (x : X) : (K x ∧ K (f x)) ↔ f x=x := by
  rw [rule]
  constructor
  · rintro ⟨h,t⟩;exact t.resolve_left (not_not.mpr h)
  intro e;have r := rule x;rw [e] at r
  exact ⟨r.mpr (.inr rfl),.inr e⟩
include iv rule in
theorem fixedSum [Finite X] :
    2*Nat.card (Subtype K)=Nat.card X + Nat.card {x // f x=x} := by
  classical
  let q (x : X) := f x=x
  let g : X ≃ X := ⟨f,f,iv,iv⟩
  have t := Nat.card_congr (Equiv.sumCompl K)
  have u := Nat.card_congr (Equiv.sumCompl (fun x : Subtype K => q x.val))
  let A : {x : Subtype K // q x.val} ≃ Subtype q :=
    Equiv.subtypeSubtypeEquivSubtype (fun {x} h => ((both f K rule x).mpr h).1)
  let B : {x : Subtype K // ¬ q x.val} ≃ {x // ¬ K x} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter K (fun x => ¬ q x)).trans
      (Equiv.subtypeEquiv g (by intro x;change K x ∧ ¬ f x=x ↔ ¬K (f x);rw [rule];tauto))
  rw [Nat.card_sum] at t
  rw [Nat.card_sum,Nat.card_congr A,Nat.card_congr B] at u
  change 2*Nat.card (Subtype K)=Nat.card X + Nat.card (Subtype q)
  rw [←t,←u];ring
end
def rev (m y : ℕ) := if y=0 then 0 else m-y
variable {n a : ℕ}
end Census
end
section
open Peel
namespace Census
variable {n : ℕ}
def triFlip (x : Fin n) : Fin n := ⟨rev n x.val,by have := x.isLt;unfold rev;split <;> omega⟩
theorem triInv : Function.Involutive (@triFlip n) := by
  intro x;apply Fin.ext;have := x.isLt;simp only [triFlip,rev];split_ifs <;> omega
theorem triRule (x : Fin n) : 2*(triFlip x).val ≤ n ↔ ¬2*x.val ≤ n ∨ triFlip x=x := by
  rw [Fin.ext_iff];have := x.isLt;simp only [triFlip,rev];split <;> omega
def triLow (n : ℕ) : {x : Fin n // 2*x.val ≤ n} ≃ Stop n True where
  toFun x := ⟨x.val.val,x.val.isLt,fun _ => x.property⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,x.property.2 trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem triFixed (h : 0 < n) : Nat.card {x : Fin n // triFlip x=x}=1+(if n%2=0 then 1 else 0) := by
  have g := fixedSum triFlip (fun x : Fin n => 2*x.val ≤ n) triInv triRule
  rw [Nat.card_congr (triLow n),Nat.card_congr (stopIso n True),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fin,Fintype.card_fin] at g
  simp only [width,if_true] at g;split <;> omega
end Census
end
section
open Peel
namespace Census
abbrev Hex := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
abbrev Pent := ℕ → ℕ → ℕ → ℕ → ℕ → Prop
def flat (a b c d e f : ℕ) := a+f=c+d ∧ b+c=e+f
structure HexRules (H : Hex) : Prop where
  rot : ∀ {a b c d e f}, H a b c d e f → H b c d e f a
  row : ∀ {a b c d e f}, H a b c d e f → 0 < a → 0 < c → H (a-1) (b+1) (c-1) d e f
  long : ∀ {a d e f}, H a 0 0 d e f → 0 < a → 0 < d ∧ H (a-1) 0 0 (d-1) e f
variable {H : Hex} {P : Pent}
theorem balance (L : HexRules H) {a b c d e f : ℕ} (g : H a b c d e f) :
    flat a b c d e f := by
  generalize t : a+b+c+d+e+f=n
  induction n using Nat.strong_induction_on generalizing a b c d e f with
  | h n ih =>
    have localStep {u v w x y z : ℕ} (h : H u v w x y z) (s : u+v+w+x+y+z=n)
        (bad : ¬flat u v w x y z) : 0 < u → 0 < v ∧ w=0 := by
      intro i
      have zero : w=0 := by
        by_contra k
        have j := ih _ (by omega : u-1+(v+1)+(w-1)+x+y+z < n) (L.row h i (by omega)) rfl
        unfold flat at *;omega
      subst w
      refine ⟨?_,rfl⟩
      by_contra p
      have : v=0 := by omega
      subst v
      obtain ⟨r,q⟩ := L.long h i
      have j := ih _ (by omega : u-1+0+0+(x-1)+y+z < n) q rfl
      unfold flat at *;omega
    by_contra bad
    have g1 := L.rot g
    have g2 := L.rot g1
    have g3 := L.rot g2
    have g4 := L.rot g3
    have g5 := L.rot g4
    unfold flat at bad
    have j0 := localStep g t bad
    have j1 := localStep g1 (by omega) (by unfold flat;omega)
    have j2 := localStep g2 (by omega) (by unfold flat;omega)
    have j3 := localStep g3 (by omega) (by unfold flat;omega)
    have j4 := localStep g4 (by omega) (by unfold flat;omega)
    have j5 := localStep g5 (by omega) (by unfold flat;omega)
    omega
structure PentRules (H : Hex) (P : Pent) : Prop where
  rot : ∀ {a b c d e}, P a b c d e → P b c d e a
  row : ∀ {a b c d e}, P a b c d e → 0 < a → 0 < c →
    (∃ i j, i+j=b ∧ H a i j c d e) ∨ P (a-1) (b+1) (c-1) d e
  long : ∀ {a d e}, P a 0 0 d e → 0 < a → 0 < d ∧ P (a-1) 0 0 (d-1) e
  back : ∀ {a b c}, P a b c 0 0 → 0 < a → 0 < c ∧ P (a-1) b (c-1) 0 0
theorem inequality (L : HexRules H) (R : PentRules H P)
    {a b c d e : ℕ} (g : P a b c d e) : a ≤ c+d := by
  generalize t : a+b+c+d+e=n
  induction n using Nat.strong_induction_on generalizing a b c d e with
  | h n ih =>
    by_contra v
    have pos : 0 < a := by omega
    by_cases y : b=0
    · subst b
      by_cases z : c=0
      · subst c
        obtain ⟨w,u⟩ := R.long g pos
        have j := ih _ (by omega : a-1+0+0+(d-1)+e < n) u rfl
        omega
      rcases R.row g pos (by omega) with ⟨i,j,r,u⟩|u
      · have k := balance L u;unfold flat at k;omega
      have j := ih _ (by omega : a-1+(0+1)+(c-1)+d+e < n) u rfl
      omega
    by_cases w : e=0
    · subst e
      by_cases z : d=0
      · subst d
        obtain ⟨q,u⟩ := R.back g pos
        have j := ih _ (by omega : a-1+b+(c-1)+0+0 < n) u rfl
        omega
      rcases R.row (R.rot (R.rot (R.rot g))) (by omega) pos with ⟨i,j,r,u⟩|u
      · have k := balance L u;unfold flat at k;omega
      have j := ih _ (by omega : a-1+b+c+(d-1)+1 < n) (R.rot (R.rot u)) rfl
      omega
    rcases R.row (R.rot (R.rot (R.rot (R.rot g)))) (by omega) (by omega) with ⟨i,j,r,u⟩|u
    · have k := balance L u;unfold flat at k;omega
    have j := ih _ (by omega : a+1+(b-1)+c+d+(e-1) < n) (R.rot u) rfl
    omega
end Census
end
section
open Peel
namespace Census
variable {H : Hex} {P : Pent} {Q : Quad}
def bare (P : Pent) (a b c d : ℕ) := ∀ i j, i+j=a → ¬P i j b c d
theorem bound (L : HexRules H) (R : PentRules H P)
    {i j b c d : ℕ} (g : P i j b c d) : c ≤ i+j ∧ b ≤ d+i ∧ d ≤ j+b := by
  have t := R.rot (R.rot g)
  exact ⟨inequality L R (R.rot t),inequality L R t,inequality L R (R.rot (R.rot t))⟩
theorem forced (L : HexRules H) (R : PentRules H P) {a b c d : ℕ}
    (h : a < c ∨ a+b < d ∨ a+d < b) : bare P a b c d := by
  intro i j v g;have := bound L R g;omega
theorem markedHex (L : HexRules H) (R : PentRules H P)
    {j k n : ℕ} (e : j+k=n) (h : 0 < n) : ¬P j 0 k n n := by
  intro g
  have := bound L R g
  omega
structure RowMoves (P : Pent) (Q : Quad) where
  adjacent : ∀ m s b, Q m 0 0 s b → Nonempty (Q 0 0 s m b)
  zero : ∀ m s b, Q 0 0 m s b → 0 < m ∧ 0 < s ∧ Nonempty (Q 0 0 (m-1) (s-1) b)
  right : ∀ a c d b, 0 < a → 0 < c → (b → a=c) → bare P 0 c d a →
    Q a 0 c d b ≃ Q (a-1) 1 (c-1) d b
  left : ∀ a c d b, 0 < d → (b → a=0 ∧ c=0) → bare P a 1 c d →
    Q a 1 c d b ≃ Q (a+1) 0 c (d-1) b
  two : ∀ a c d b, 0 < a → 0 < c → 0 < d → (b → a=c) →
    bare P a c d d → bare P c d d a → Q a c d d b ≃ Q a c (d-1) (d-1) b
  three : ∀ a d b, 0 < a → 2 < d → bare P a 1 a d → bare P 1 a d a → bare P a d a 1 →
    Q a 1 a d b ≃ Q a 0 a (d-2) b
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
def At (M : MapData) (a : D M) (j : ℕ) (w : List ℕ) :=
  ∃ x ∈ outside M, ((face M)^(2*j)) x=a ∧ boundaryWord M x=w
def quad (j k : ℕ) := side j ++ side k ++ side (j+k) ++ side (j+k)
theorem len (j : ℕ) : (side j).length=2*j+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : side (j+1)=side j ++ [2,3] := by simp [side,List.replicate_succ']
    rw [e,List.length_append,ih];simp;omega
theorem before (s : Cut2 M N a b) {k : ℕ} (o : x ∈ outside M) (m : ((face M)^k) x=a)
    (l : k<(outside M).card) : ((face N)^k) (s.i x)=s.i a := by
  have out (j : ℕ) : ((face M)^j) x≠b := fun e =>
    s.inn (e ▸ (show ((face M)^j) x ∈ outside M from orb.mpr (sameCycle_pow_right.mpr (orb.mp o))))
  have pre (j : ℕ) (g : j ≤ k) : ((face N)^j) (s.i x)=s.i (((face M)^j) x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply,mul_apply,ih (by omega),
        s.plain _ (fun e => powersDistinct o (by omega : k < (outside M).card)
          (by omega : j < k) (e.trans m.symm)) (out j)]
  rw [pre k le_rfl,m]
theorem undoWord (s : Cut2 M N a b) (o : x ∈ outside M) (m : ((face M)^(2*j)) x=a)
    (u : boundaryWord N (s.i x)=quad j k) : boundaryWord M x=boundary (j+k) := by
  let w := side (j+k) ++ side (j+k)
  have t : boundaryWord N (s.i x)=side j ++ [2] ++ (pairs k ++ w) := by
    rw [u];simp [w,quad,side,pairs]
  have l := congrArg List.length t
  rw [boundaryWord,List.length_map,List.length_range,s.perimeter,List.length_append,
    List.length_append,len,List.length_singleton] at l
  have l' : (outside M).card=2*j+1+(pairs k ++ w).length := by omega
  rw [s.insertWord o m l'] at t
  have r : (readAt (levels M x) 0 (2*j+1)).length=(side j).length := by simp [readAt,len]
  have z := List.append_inj_left t (by simp [r])
  have y := List.append_inj_right t (by simp [r])
  rw [fullRead,l',splitRead,Nat.zero_add,List.append_inj_left z r,y]
  simp only [boundary,w,pairs,side,List.replicate_add,List.flatten_append,List.cons_append,
    List.append_assoc]
theorem iffWord (s : Cut2 M N a b) :
    At M a j (boundary (j+k)) ↔ At N (s.i a) j (quad j k) := by
  constructor
  · rintro ⟨x,o,m,u⟩
    have l := congrArg List.length u
    simp only [boundaryWord,boundary,List.length_map,List.length_range,List.length_append,len] at l
    exact ⟨s.i x,s.rim.mpr o,before s o m (by omega),s.triangle o m u⟩
  · rintro ⟨y,p,v,u⟩
    let x := ((face M)^(2*j)).symm a
    have e : ((face M)^(2*j)) x=a := Equiv.apply_symm_apply _ _
    have o : x ∈ outside M := by
      rw [outside,orb,←sameCycle_pow_right (n:=2*j),e];exact orb.mp s.out
    have l := congrArg List.length u
    simp only [boundaryWord,quad,List.length_map,List.length_range,List.length_append,len,s.perimeter] at l
    have r := ((face N)^(2*j)).injective ((before s o e (by omega)).trans v.symm)
    exact ⟨x,o,e,undoWord s o e (r.symm ▸ u)⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
def Real5 (a b c d e : ℕ) :=
  ∃ (M : MapData) (x : D M), Proper 1 M ∧ x ∈ outside M ∧
    boundaryWord M x=side a ++ side b ++ side c ++ side d ++ side e
def Real6 (a b c d e f : ℕ) :=
  ∃ (M : MapData) (x : D M), Proper 0 M ∧ x ∈ outside M ∧
    boundaryWord M x=side a ++ side b ++ side c ++ side d ++ side e ++ side f
def TriAt (j k : ℕ) (z : Mark) :=
  Proper 3 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (boundary (j+k)) ∧ (orbit (face z.map) (z.map.flip z.dart)).card=5
def QuadAt (j k : ℕ) (z : Mark) :=
  Proper 2 z.map ∧ z.dart ∈ outside z.map ∧ At z.map z.dart j (quad j k)
theorem forceReal (g : Proper 2 M) (o : a ∈ outside M)
    (w : At M a j (quad j k)) (no : ¬Real5 j 0 k (j+k) (j+k)) : six M a := by
  have t := (interior _ _).mpr (Disk.Output.otherFace g.basic o)
  rcases g.sizes _ t with l|l
  · exfalso;apply no
    obtain ⟨x,r,e,u⟩ := w
    obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
    refine ⟨N,s.i x,s.promote g l,s.rim.mpr r,?_⟩
    have b : boundaryWord M x=side (j+0) ++ (side k ++ side (j+k) ++ side (j+k)) := by
      rw [u];simp [quad,List.append_assoc]
    rw [s.splitSide r e b];simp only [List.append_assoc]
  exact l
theorem eligible {z : Mark} (g : QuadAt j k z) (n : 0 < j+k)
    (no : ¬Real5 j 0 k (j+k) (j+k)) : Six 2 z := by
  obtain ⟨h,o,r⟩ := g
  have hex := forceReal h o r no
  obtain ⟨x,_,m,u⟩ := r
  have l := congrArg List.length u
  simp only [boundaryWord,quad,List.length_map,List.length_range,List.length_append,len] at l
  have v : ∃ w, boundaryWord z.map x=side j ++ (2::2::w) := by
    rw [u];cases k <;> simp [quad,side,List.replicate_succ,List.append_assoc]
  obtain ⟨_,v⟩ := v
  have f := atWord x (2*j+1) (by omega)
  have t := atWord x (2*j+1+1) (by omega)
  rw [v,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply,m] at f
  rw [v,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left,
    pow_succ',mul_apply,pow_succ',mul_apply,m] at t
  exact ⟨h,o,hex,by omega,(Option.some.inj f.symm),.inr (Option.some.inj t.symm)⟩
theorem realForward {z : Mark} (h : TriAt j k z) : ∃ y, QuadAt j k y ∧ Link z y := by
  obtain ⟨g,o,w,t⟩ := h
  obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
  exact ⟨⟨N,s.i z.dart⟩,⟨s.promote g t,s.mark,(iffWord s).mp w⟩,s,rfl⟩
theorem realBack {z : Mark} (h : QuadAt j k z) (n : 0 < j+k)
    (no : ¬Real5 j 0 k (j+k) (j+k)) : ∃ x, TriAt j k x ∧ Link x z := by
  obtain ⟨x,⟨g,o,t,_⟩,s,m⟩ := Bisect.back _ (eligible h n no)
  have v := h.2.2
  rw [←m] at v
  exact ⟨x,⟨g,o,(iffWord s).mpr v,t⟩,s,m⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
theorem markedCompat {x y z w : Mark} (h : Link x y) (g : Link z w) :
    SameMarked x.map z.map x.dart z.dart ↔ SameMarked y.map w.map y.dart w.dart := by
  simpa [BisectionRel] using compat false h g
noncomputable def actualSplit (n : 0 < j+k) (no : ¬Real5 j 0 k (j+k) (j+k)) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (QuadAt j k) := by
  let A := TriAt j k
  let B := QuadAt j k
  let a := rel A
  let b := rel B
  have f (x : Subtype A) : ∃ y : Subtype B, Link x.val y.val := by
    obtain ⟨y,t,u⟩ := realForward x.property
    exact ⟨⟨y,t⟩,u⟩
  have g (y : Subtype B) : ∃ x : Subtype A, Link x.val y.val := by
    obtain ⟨x,t,u⟩ := realBack y.property n no
    exact ⟨⟨x,t⟩,u⟩
  let F (x : Subtype A) := (f x).choose
  let G (y : Subtype B) := (g y).choose
  have h (x : Subtype A) : Link x.val (F x).val := (f x).choose_spec
  have j (y : Subtype B) : Link (G y).val y.val := (g y).choose_spec
  refine ⟨Quot.lift (fun x => Quot.mk b (F x)) (fun x y e =>
    Quot.sound ((markedCompat (h x) (h y)).mp e)),
    Quot.lift (fun y => Quot.mk a (G y)) (fun x y e =>
    Quot.sound ((markedCompat (j x) (j y)).mpr e)),?_,?_⟩
  · intro x
    refine Quot.inductionOn x fun u => ?_
    exact Quot.sound (r:=a) (a:=G (F u)) (b:=u)
      ((markedCompat (j (F u)) (h u)).mpr (sameSelf (F u).val))
  · intro y
    refine Quot.inductionOn y fun u => ?_
    exact Quot.sound (r:=b) (a:=F (G u)) (b:=u)
      ((markedCompat (h (G u)) (j u)).mp (sameSelf (G u).val))
noncomputable def fromLocal (L : HexRules Real6) (R : PentRules Real6 Real5) (n : 0 < j+k) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (QuadAt j k) :=
  actualSplit n (markedHex L R rfl n)
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
def StopLaw (Q : Quad) := ∀ (n a : ℕ), 0 < n → 2*a ≤ n →
  Nonempty (full Q n a False ≃ Fin n ⊕ outer Q n a False)
theorem orientedCount {Q : Quad} (L : Rows Q) (D : StopLaw Q) (n a : ℕ) (u : 2*a ≤ n) :
    Finite (full Q n a False) ∧ Nat.card (full Q n a False)=count n a := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h : n=0
    · subst n
      have e : a=0 := by omega
      subst a
      have : IsEmpty (full Q 0 0 False) := L.zeros _ _ _
      exact ⟨inferInstance,Nat.card_of_isEmpty⟩
    have t : 0 < n := by omega
    obtain ⟨e⟩ := D n a t u
    let f := e.trans (Equiv.sumCongr (Equiv.refl _) (shrink L n a False t ⟨u,False.elim⟩))
    obtain ⟨i,r⟩ := ih _ (less (a:=a) t) (a-1) (by unfold Peel.down;split <;> omega)
    refine ⟨Finite.of_equiv _ f.symm,?_⟩
    rw [Nat.card_congr f,Nat.card_sum,Nat.card_eq_fintype_card,Fintype.card_fin,r,stepCount t u]
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
variable {p : ℕ} {u v : List ℕ}
def Fill (p : ℕ) (w : List ℕ) := ∃ M : MapData, ∃ x : D M,
    Proper p M ∧ x ∈ outside M ∧ boundaryWord M x=w
theorem rotate (h : Fill p (u ++ v)) : Fill p (v ++ u) := by
  obtain ⟨M,x,g,o,t⟩ := h
  have l := congrArg List.length t
  rw [boundaryWord,List.length_map,List.length_range,List.length_append] at l
  rw [fullRead,l,splitRead,Nat.zero_add] at t
  have b : (readAt (levels M x) 0 u.length).length=u.length := by simp [readAt]
  refine ⟨M,along M x u.length,g,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),?_⟩
  rw [fullRead,l,Nat.add_comm,splitRead,Nat.zero_add]
  apply congrArg₂ List.append
  · refine Eq.trans ?_ (List.append_inj_right t b);apply equalRead;intro r _;simp [levels,chain]
  · refine Eq.trans ?_ (List.append_inj_left t b);apply equalRead;intro r _
    simp only [levels,Nat.zero_add,chain,←Nat.add_assoc,←l]
    rw [←chain x (outside M).card r,lap o]
theorem rot5 {a b c d e : ℕ} (h : Real5 a b c d e) : Real5 b c d e a := by
  change Fill 1 _ at h ⊢
  simp only [List.append_assoc] at h
  have q := rotate h;simpa only [List.append_assoc] using q
theorem rot6 {a b c d e f : ℕ} (h : Real6 a b c d e f) : Real6 b c d e f a := by
  change Fill 0 _ at h ⊢
  simp only [List.append_assoc] at h
  have q := rotate h;simpa only [List.append_assoc] using q
def Clear (M : MapData) (x : D M) (b : ℕ) :=
  ∀ i ≤ b, six M (along M x (2*i))
theorem notClear {b : ℕ} (h : Proper p M) (g : x ∈ outside M)
    (t : boundaryWord M x=side b ++ v) (bad : ¬Clear M x b) :
    ∃ i j, i+j=b ∧ ∃ N : MapData, ∃ y : D N, ∃ z, p=z+1 ∧ Proper z N ∧ y ∈ outside N ∧
      boundaryWord N y=side i ++ side j ++ v := by
  unfold Clear at bad
  push Not at bad
  obtain ⟨i,m,e⟩ := bad
  let a := along M x (2*i)
  have o : a ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp g))
  have l := (interior _ _).mpr (Disk.Output.otherFace h.basic o)
  have f := (h.sizes _ l).resolve_right e
  have q : 0 < p := by
    rw [←h.count];exact card_pos.mpr ⟨_,mem_filter.mpr ⟨l,f⟩⟩
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  obtain ⟨N,⟨s⟩⟩ := Bisect.build h.basic o
  exact ⟨i,b-i,Nat.add_sub_of_le m,N,s.i x,z,rfl,s.promote h f,s.rim.mpr g,
    s.splitSide g rfl (by rw [Nat.add_sub_of_le m];exact t)⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k : ℕ}
def Tail (p : ℕ) (v : List ℕ) := ∃ w : List ℕ, w.length=p ∧ v=w.flatMap side
structure Deletions : Prop where
  one : ∀ {p a b c : ℕ} {v : List ℕ} {M : MapData} {x : D M}, p≤1 → Tail (3-p) v → 0 < a → 0 < c →
    Proper p M → x ∈ outside M → boundaryWord M x=side b ++ (side c ++ v ++ side a) →
    Clear M x b → Fill p (side (b+1) ++ (side (c-1) ++ v ++ side (a-1)))
  long : ∀ {p a d : ℕ} {v : List ℕ}, p≤1 → Tail (2-p) v → 0 < a+d →
    Fill p (side 0 ++ side 0 ++ side d ++ v ++ side a) →
    0 < a ∧ 0 < d ∧ Fill p (side 0 ++ side 0 ++ side (d-1) ++ v ++ side (a-1))
theorem localCases (D : Deletions) {p a b c : ℕ} {v : List ℕ} (r : p≤1) (tail : Tail (3-p) v)
    (u : 0 < a) (w : 0 < c) (g : Fill p (side a ++ side b ++ side c ++ v)) :
    (p=1 ∧ ∃ i j, i+j=b ∧ Fill 0 (side a ++ side i ++ side j ++ side c ++ v)) ∨
    Fill p (side (a-1) ++ side (b+1) ++ side (c-1) ++ v) := by
  have t : Fill p (side b ++ (side c ++ v ++ side a)) := by
    simp only [List.append_assoc] at g
    simpa only [List.append_assoc] using rotate g
  obtain ⟨M,x,h,o,z⟩ := t
  by_cases y : Clear M x b
  · right
    have f := D.one r tail u w h o z y
    rw [←List.append_assoc] at f
    simpa only [List.append_assoc] using rotate f
  obtain ⟨i,j,q,N,d,k,l,s,m,e⟩ := notClear h o z y
  have : k=0 := by omega
  subst k
  refine .inl ⟨by omega,i,j,q,?_⟩
  have f : Fill 0 _ := ⟨N,d,s,m,e⟩
  rw [←List.append_assoc] at f
  simpa only [List.append_assoc] using rotate f
theorem localLong (D : Deletions) {p a d : ℕ} {v : List ℕ} (r : p≤1) (tail : Tail (2-p) v)
    (u : 0 < a+d) (g : Fill p (side a ++ side 0 ++ side 0 ++ side d ++ v)) :
    0 < a ∧ 0 < d ∧ Fill p (side (a-1) ++ side 0 ++ side 0 ++ side (d-1) ++ v) := by
  simp only [List.append_assoc] at g
  obtain ⟨i,j,w⟩ := D.long (v:=v) r tail u (by simpa only [List.append_assoc] using rotate g)
  exact ⟨i,j,by simpa only [List.append_assoc] using rotate w⟩
theorem realHex (D : Deletions) : HexRules Real6 where
  rot := rot6
  row := by
    intro a b c d e f h i j
    change Fill 0 _ at h ⊢
    have g := localCases D (p:=0) (v:=side d ++ side e ++ side f) (by decide) ⟨[d,e,f],rfl,by simp⟩ i j (b:=b)
      (by simpa only [List.append_assoc] using h)
    simpa only [List.append_assoc] using g.resolve_left (by simp)
  long := by
    intro a d e f h i
    change Fill 0 _ at h
    obtain ⟨_,u,g⟩ := localLong D (p:=0) (v:=side e ++ side f) (a:=a) (d:=d) (by decide) ⟨[e,f],rfl,by simp⟩
      (by omega) (by simpa only [List.append_assoc] using h)
    refine ⟨u,?_⟩;change Fill 0 _;simpa only [List.append_assoc] using g
theorem realPent (D : Deletions) : PentRules Real6 Real5 where
  rot := rot5
  row := by
    intro a b c d e h i j
    change Fill 1 _ at h
    rcases localCases D (p:=1) (v:=side d ++ side e) (by decide) ⟨[d,e],rfl,by simp⟩ i j (b:=b)
      (by simpa only [List.append_assoc] using h) with ⟨_,s,t,l,g⟩|g
    · refine .inl ⟨s,t,l,?_⟩;change Fill 0 _;simpa only [List.append_assoc] using g
    · right;change Fill 1 _;simpa only [List.append_assoc] using g
  long := by
    intro a d e h i
    exact (localLong D (p:=1) (v:=side e) (a:=a) (d:=d) (by decide) ⟨[e],rfl,by simp⟩ (by omega) h).2
  back := by
    intro a b c h i
    obtain ⟨s,_,g⟩ := localLong D (p:=1) (v:=side b) (a:=c) (d:=a)
      (by decide) ⟨[b],rfl,by simp⟩ (by omega) (rot5 (rot5 h))
    exact ⟨s,rot5 (rot5 (rot5 g))⟩
noncomputable def excludeAndSplit (D : Deletions) (n : 0 < j+k) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (QuadAt j k) :=
  fromLocal (realHex D) (realPent D) n
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def Smooth (l : List ℕ) := ∀ i < l.length+1,
  (3::l)[i]?=some 2 ∨ (3::l)[i+1]?=some 2
theorem addTwo (s : Smooth v) : Smooth (2::v) := by
  rintro (_|_|i) h
  · right;rfl
  · left;rfl
  · simpa using s (i+1) (by simp at h;omega)
theorem addPair (s : Smooth v) : Smooth (2::3::v) := by
  rintro (_|_|i) h
  · right;rfl
  · left;rfl
  · simpa using s i (by simp at h;omega)
theorem addPairs (n : ℕ) (s : Smooth v) : Smooth (pairs n ++ v) := by
  induction n with
  | zero => exact s
  | succ n ih => rw [frontSucc,List.append_assoc];exact addPair ih
theorem addSide (n : ℕ) (s : Smooth v) : Smooth (side n ++ v) := addTwo (addPairs n s)
theorem addTail (t : Tail n u) (s : Smooth v) : Smooth (u ++ v) := by
  obtain ⟨w,rfl,rfl⟩ := t
  induction w with
  | nil => exact s
  | cons y w ih => rw [List.flatMap_cons,List.append_assoc];exact addSide y ih
theorem endTwo : Smooth [2] := by
  intro i l
  simp at l
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
theorem pick {f : ℕ → ℕ} {q i : ℕ} (h : readAt f q n=v) (b : i < n) :
    v[i]?=some (f (q+i)) := by rw [←h];simp [readAt,b]
theorem cutRead {f : ℕ → ℕ} {q : ℕ} (h : readAt f q n=u ++ v) (l : u.length=k) :
    readAt f q k=u ∧ readAt f (q+k) (n-k)=v := by
  have g := congrArg List.length h
  simp [readAt,l] at g
  rw [show n=k+(n-k) by omega,splitRead] at h
  have t : (readAt f q k).length=u.length := by simp [readAt,l]
  exact ⟨List.append_inj_left h t,List.append_inj_right h t⟩
theorem safeRest {w : ℕ → ℕ} (s : Smooth v) (h : readAt w 1 v.length=v) :
    HexSafe (v.length+1) w := by
  intro i t
  rcases s i t with j|j
  · cases i with
    | zero => simp at j
    | succ i =>
      change v[i]?=some 2 at j
      rw [pick h (by omega : i < v.length),Nat.add_comm] at j
      exact .inl ⟨by omega,Option.some.inj j⟩
  · change v[i]?=some 2 at j
    have m : i < v.length := by
      by_contra g;rw [List.getElem?_eq_none (by omega)] at j;contradiction
    rw [pick h m,Nat.add_comm] at j
    exact .inr ⟨by omega,Option.some.inj j⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def Checks (M : MapData) (d : D M) : ℕ → List ℕ → Prop
| _,[] => True
| i,t::ts => six M (along M d i) ∧ Checks M d (i+t) ts
theorem stripLen (l : ∀ i ∈ u, 0 < i) : (strips u).length=u.sum := by
  induction u with
  | nil => rfl
  | cons t ts ih =>
    have g : 0 < t := l _ (by simp)
    have e := ih (fun i m => l i (by simp [m]))
    change ((List.replicate (t-1) 2 ++ [3]) ++ strips ts).length=_
    simp only [List.length_append,List.length_replicate,List.length_singleton,e,List.sum_cons]
    omega
theorem readChecks (l : ∀ i ∈ u, i=2 ∨ i=3)
    (r : readAt (levels M d) (k+1) u.sum=strips u)
    (h : Checks M d k u) : Runs M (along M d) k u := by
  induction u generalizing k with
  | nil => trivial
  | cons t ts ih =>
    have g := l t (by simp)
    rw [List.sum_cons] at r
    change readAt _ _ _ = (List.replicate (t-1) 2 ++ [3]) ++ strips ts at r
    obtain ⟨e,f⟩ := cutRead (k:=t) r (by simp;omega)
    obtain ⟨a,b⟩ := parsePiece 2 3 (by omega) e
    obtain ⟨x,y⟩ := h
    rw [Nat.add_sub_cancel_left,show k+1+t=k+t+1 by omega] at f
    exact ⟨g,x,a,b,ih (fun i m => l i (by simp [m])) f y⟩
theorem decodeWord (l : 0 < k) (o : d ∈ outside M)
    (u' : boundaryWord M d=[3] ++ (List.replicate (k-1) 2 ++ [3]) ++ v) :
    Slot M d k ∧ readAt (levels M d) (k+1) v.length=v ∧
      (outside M).card=k+1+v.length := by
  have t := congrArg List.length u'
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append,
    List.length_replicate,List.length_singleton] at t
  have e : (outside M).card=k+1+v.length := by omega
  rw [fullRead,List.append_assoc] at u'
  obtain ⟨a,b⟩ := cutRead (k:=1) u' rfl
  rw [oneRead,List.singleton_inj] at a
  obtain ⟨r,s⟩ := cutRead (k:=k) b (by simp;omega)
  have z := parsePiece 2 3 (q:=0) l r
  rw [show 0+1+k=k+1 by omega,show (outside M).card-1-k=v.length by omega] at s
  rw [Nat.zero_add] at z
  exact ⟨⟨o,l,a,z.1,z.2⟩,s,e⟩
theorem parseLine (q : Proper p M) (o : d ∈ outside M) (l : legal k u) (s : Smooth v)
    (h : six M d) (g : Checks M d k u)
    (w : boundaryWord M d=[3] ++ (List.replicate (k-1) 2 ++ [3]) ++ (strips u ++ v)) :
    ∃ j L, codes k u=j::L ∧ Fill p ([2] ++ joints L ++
      (List.replicate (5-j) 3 ++ [2]) ++ v) := by
  obtain ⟨slot,t,m⟩ := decodeWord (k:=k) (lt_of_lt_of_le (by decide : 0<3) l.1) o w
  have r := stripLen (u:=u) (by intro i b;have:=l.2.2 i b;omega)
  obtain ⟨z,f⟩ := cutRead t r
  rw [List.length_append,r] at m
  rw [List.length_append,r,Nat.add_sub_cancel_left,show k+1+u.sum=k+u.sum+1 by omega] at f
  have ln : Line M d k u := by
    refine ⟨l.1,l.2.1,by omega,slot,h,?_⟩
    exact runsShift (r:=k) (fun i => chain d k i) (by rw [Nat.add_zero];exact readChecks l.2.2 z g)
  let W (i : ℕ) := levels M d (k+u.sum+i)
  have j : readAt W 1 v.length=v := by
    refine Eq.trans (equalRead ?_) f
    intro i _;simp [W,Nat.add_assoc]
  have lg : HexLarge p k u (v.length+1) W ⟨M,d⟩ :=
    ⟨q,ln,by change (outside M).card=_;omega,fun _ _ _ => rfl⟩
  obtain ⟨y,t',_⟩ := AddHex.down l (safeRest s j) lg
  rw [hexShapeTarget l (by omega)] at t'
  obtain ⟨hn,x,i,L,e,a,_,b⟩ := t'
  rw [Nat.add_sub_cancel,j] at b
  exact ⟨i,L,e,_,x,hn,a,b⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem rollBack (o : x ∈ outside M) (h : boundaryWord M x=v ++ [3]) :
    ∃ d ∈ outside M, face M d=x ∧ boundaryWord M d=3::v := by
  have l := congrArg List.length h
  rw [boundaryWord,List.length_map,List.length_range,List.length_append,List.length_singleton] at l
  let d := along M x v.length
  have t : along M d 1=x := by rw [show d=along M x v.length from rfl,chain,←l,lap o]
  have t' : face M d=x := by simpa [along] using t
  rw [fullRead] at h
  obtain ⟨u,r⟩ := cutRead h rfl
  rw [l,Nat.add_sub_cancel_left,Nat.zero_add,oneRead,List.singleton_inj] at r
  refine ⟨d,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),t',?_⟩
  rw [fullRead,l,Nat.add_comm,splitRead,Nat.zero_add,oneRead,
    show levels M d 0=3 from r,List.singleton_append]
  congr 1
  refine Eq.trans (equalRead ?_) u
  intro i _
  simp only [levels,Nat.zero_add,←chain d 1 i,t]
theorem firstSix (h : Local M) (m : face M d=x) (l : degree M x=2)
    (c : six M x) : six M d := by
  subst x
  have g : face M (M.flip (face M d))=M.flip d := by
    change M.turn (M.flip (M.flip (face M d)))=_
    rw [h.inv]
    exact (h.ofTwo l (tailFlip d).symm (h.move _)).1
  unfold six at *
  have y := sameOrb (step (face M) (M.flip (face M d)))
  rw [g] at y
  rw [←y];exact c
theorem stepChecks (m : face M d=x) (s : Clear M x (b+1)) :
    Checks M d 3 (leg (b+1)) := by
  have h (i : ℕ) (l : i ≤ b) : six M (along M d (3+2*i)) := by
    have q : along M d 1=x := by simpa [along] using m
    rw [show 3+2*i=1+2*(i+1) by omega,←chain,q]
    exact s _ (by omega)
  have r (n i : ℕ) (e : n+i=b) :
      Checks M d (3+2*i) (List.replicate n 2 ++ [3]) := by
    induction n generalizing i with
    | zero => exact ⟨h i (by omega),trivial⟩
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append]
      refine ⟨h i (by omega),?_⟩
      rw [show 3+2*i+2=3+2*(i+1) by omega]
      exact ih (i+1) (by omega)
  exact r b 0 rfl
theorem degStart (o : x ∈ outside M) (h : boundaryWord M x=side b ++ v) :
    degree M x=2 := by
  have t := atWord x 0 (card_pos.mpr ⟨_,o⟩)
  rw [h] at t
  exact Option.some.inj t.symm
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def tailWord (a c : ℕ) (v : List ℕ) := pairs c ++ v ++ side a ++ [2]
theorem smoothTail (r : Tail n v) : Smooth (tailWord a c v) := by
  simp only [tailWord,List.append_assoc]
  exact addPairs _ (addTail r (addSide _ endTwo))
theorem endLabel (a : ℕ) : side (a+1)=side a ++ [2,3] := by simp [side,List.replicate_succ']
theorem prefixWord (b c a : ℕ) (v : List ℕ) :
    side b ++ (side (c+1) ++ v ++ side (a+1))=
    (side b ++ [2,2,3] ++ tailWord a c v) ++ [3] := by
  rw [endLabel a,←AddHex.triple (Nat.succ_pos c)]
  simp [tailWord,List.append_assoc]
theorem finishDel (t : Fill p ([2] ++ revPairs b ++ [3,2] ++ tailWord a c v)) :
    Fill p (side (b+1) ++ (side c ++ v ++ side a)) := by
  rw [AddHex.switch,tailWord] at t
  have g : Fill p ((pairs (b+1) ++ side c ++ v ++ side a) ++ [2]) := by
    rw [pairSucc]
    simpa [List.append_assoc,show side c=2::pairs c from rfl] using t
  have y := rotate g
  change Fill p ((2::pairs (b+1)) ++ _)
  simpa [List.append_assoc] using y
theorem deleteSide (r : Tail n v) (q : Proper p M) (o : x ∈ outside M)
    (w : boundaryWord M x=side b ++ (side (c+1) ++ v ++ side (a+1)))
    (z : Clear M x b) : Fill p (side (b+1) ++ (side c ++ v ++ side a)) := by
  have g := degStart o w
  rw [prefixWord] at w
  obtain ⟨d,y,m,t⟩ := rollBack o w
  have s := firstSix q.basic m g (z 0 (by omega))
  have u : Smooth (tailWord a c v) := smoothTail r
  apply finishDel
  cases b with
  | zero =>
    obtain ⟨j,L,e,f⟩ := parseLine q y (k:=4) (u:=[]) ⟨by decide,by decide,by simp⟩ u s trivial
      (by rw [t];rfl)
    change [4]=j::L at e
    cases e;exact f
  | succ b =>
    have l : legal 3 (leg (b+1)) := ⟨by decide,by decide,fun _ h => legMem h⟩
    obtain ⟨j,L,e,f⟩ := parseLine q y l u s (stepChecks m z) (by
      rw [t,←AddHex.triple (Nat.succ_pos b),legStrips];simp [List.append_assoc])
    rw [codeOne (by omega)] at e
    cases e
    rw [joint3] at f;exact f
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem slotLimit (q : Proper p M) (s : Slot M d k) :
    k < (orbit (face M) (M.flip d)).card ∧ (orbit (face M) (M.flip d)).card ≤ 6 := by
  have t := q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic s.outer))
  refine ⟨?_,by omega⟩
  rw [←s.count]
  apply card_lt_card
  exact ⟨s.sub q.basic,fun h => s.noNext q.basic (h (orb.mpr (step _ _)))⟩
theorem nextCubic (q : Proper p M) (o : d ∈ outside M) (g : degree M d=3) :
    ∃ k, Slot M d k := by
  have e : ∃ i : ℕ, 0 < i ∧ levels M d i=3 := by
    refine ⟨_,card_pos.mpr ⟨_,o⟩,?_⟩
    rw [levels,lap o,g]
  let k := Nat.find e
  obtain ⟨pos,h⟩ := Nat.find_spec e
  refine ⟨k,o,pos,g,h,?_⟩
  intro i l m
  exact (q.basic.deg _).resolve_left (fun v => Nat.find_min e m ⟨l,v⟩)
theorem impossible (q : Proper p M) (o : d ∈ outside M)
    (e : boundaryWord M d=3::2::2::2::2::2::v) : False := by
  have l := congrArg List.length e
  simp only [boundaryWord,List.length_map,List.length_range,List.length_cons] at l
  have r := atWord d 0 (by omega)
  rw [e] at r
  obtain ⟨k,s⟩ := nextCubic q o (Option.some.inj r.symm)
  obtain ⟨a,b⟩ := slotLimit q s
  have m := s.pos
  have g := atWord d k (by omega)
  rw [s.right,e] at g
  rcases (show k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 by omega) with h|h|h|h|h <;>
    subst k <;> simp at g
theorem fiveTwosAux {z : List ℕ} (g : Fill p ([2,2,2,2,2] ++ z ++ v)) (m : 3 ∈ v) : False := by
  induction v using List.reverseRecOn generalizing z with
  | nil => simp at m
  | append_singleton v a ih =>
    have h := rotate (u:=[2,2,2,2,2] ++ z ++ v) (v:=[a]) (p:=p)
      (by rw [List.append_assoc];exact g)
    obtain ⟨M,d,q,o,t⟩ := h
    have r := atWord d 0 (card_pos.mpr ⟨_,o⟩)
    rw [t] at r
    have y : a=degree M d := Option.some.inj r
    rcases q.basic.deg d with l|l
    · rw [y,l] at t;exact impossible q o t
    · have : a=2 := y.trans l
      rw [this] at t m
      exact ih (z:=2::z) ⟨M,d,q,o,t⟩ (by simpa using m)
theorem fiveTwos (g : Fill p (2::2::2::2::2::v)) (m : 3 ∈ v) : False :=
  fiveTwosAux (z:=[]) (v:=v) g m
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem twoHead (h : Tail n v) (l : 0 < n) (a : ℕ) :
    ∃ w, v ++ side a = 2::2::w := by
  obtain ⟨w,rfl,rfl⟩ := h
  cases w with
  | nil => simp at l
  | cons x w =>
    cases x with
    | zero => cases w <;> simp [side]
    | succ x => simp [side,List.replicate_succ]
theorem endsPos {z : ℕ} (l : p≤1) (r : Tail (2-p) v) (t : 0 < a+z)
    (h : Fill p (side 0 ++ side 0 ++ side z ++ v ++ side a)) : 0 < a ∧ 0 < z := by
  by_cases A : a=0
  · subst a
    cases z with
    | zero => omega
    | succ z =>
      have j := rotate h
      rw [←AddHex.triple (Nat.succ_pos z)] at j
      exact (fiveTwos (v:=3::(pairs (z.succ-1) ++ v)) j (by simp)).elim
  by_cases Z : z=0
  · subst z
    obtain ⟨w,e⟩ := twoHead r (by omega) a
    have m : 3 ∈ v ++ side a := by
      apply List.mem_append.mpr;right
      cases a with
      | zero => contradiction
      | succ a => rw [endLabel];simp
    rw [e] at m
    simp at m
    rw [List.append_assoc _ v,e] at h
    exact (fiveTwos (v:=w) h m).elim
  omega
theorem guardSmooth (o : d ∈ outside M) (w : boundaryWord M d=3::v)
    (s : Smooth v) : Guard M d := by
  intro y m a b
  obtain ⟨i,l,rfl⟩ := enumerate o m
  have e := congrArg List.length w
  rw [boundaryWord,List.length_map,List.length_range,List.length_cons] at e
  have f := atWord d i l
  rw [w] at f
  rcases s i (by omega) with z|z
  · rw [f] at z;exact (by unfold along at a;rw [Option.some.inj z] at a;contradiction)
  · have r : i+1<(outside M).card := by
      by_contra h;rw [List.getElem?_eq_none (by rw [List.length_cons];omega)] at z;contradiction
    have j := atWord d (i+1) r
    rw [w,pow_succ',mul_apply] at j
    rw [j] at z
    change degree M (face M (((face M)^i) d))=3 at b
    rw [Option.some.inj z] at b;contradiction
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem cutFive (q : Proper p M) (o : d ∈ outside M)
    (e : boundaryWord M d=3::2::2::2::2::3::v) (s : Smooth v) :
    Fill p (2::2::v) := by
  obtain ⟨w,r,l⟩ := decodeWord (k:=5) (v:=v) (by decide) o e
  obtain ⟨a,b⟩ := slotLimit q w
  have g := guardSmooth o e (addTwo (addTwo (addTwo (addPair s))))
  obtain ⟨X⟩ := w.cut q (by decide) g (by omega)
  refine ⟨_,X.frame.mark,X.proper,X.marked,?_⟩
  have h : ((boundaryWord M X.frame.y).take ((outside M).card-5)).drop 1=v := by
    have j : readAt (levels M X.frame.y) 1 v.length=v := by
      refine Eq.trans (equalRead ?_) r
      intro i _
      have f : X.frame.y=along M d 5 := w.end_eq X
      rw [levels,levels,f,chain,Nat.add_assoc]
    have m : (outside M).card=1+v.length+5 := by omega
    rw [fullRead,m,splitRead _ 0 (1+v.length) 5,Nat.add_sub_cancel,
      List.take_append_of_le_length (by simp [readAt]),
      List.take_of_length_le (by simp [readAt]),splitRead _ 0 1 v.length,Nat.zero_add,j,oneRead]
    rfl
  rw [X.word,replacement,h];rfl
theorem deleteLong (r : Tail n v)
    (f : Fill p (side 0 ++ side 0 ++ side (c+1) ++ v ++ side (a+1))) :
    Fill p (side 0 ++ side 0 ++ side c ++ v ++ side a) := by
  obtain ⟨M,x,h,o,e⟩ := f
  have z : boundaryWord M x=(2::2::2::2::3::tailWord a c v) ++ [3] := by
    rw [e,endLabel a,←AddHex.triple (Nat.succ_pos c)]
    simp [tailWord,side,List.append_assoc]
  obtain ⟨d,m,_,w⟩ := rollBack o z
  have j := cutFive h m w (smoothTail r)
  have b : Fill p (([2,2] ++ pairs c ++ v ++ side a) ++ [2]) := by
    simpa [tailWord,List.append_assoc] using j
  simpa [side,pairs,List.append_assoc] using rotate b
theorem provedDeletions : Deletions where
  one := by
    intro p a b c v M x _ r A C h o u l
    cases a with
    | zero => omega
    | succ a =>
      cases c with
      | zero => omega
      | succ c => exact deleteSide r h o u l
  long := by
    intro p a d v l r h g
    obtain ⟨A,D⟩ := endsPos l r h g
    refine ⟨A,D,?_⟩
    cases a with
    | zero => omega
    | succ a =>
      cases d with
      | zero => omega
      | succ d => exact deleteLong r g
theorem flatReal : HexRules Real6 := realHex provedDeletions
theorem pentReal : PentRules Real6 Real5 := realPent provedDeletions
theorem pentIneq {a b c d e : ℕ} (g : Real5 a b c d e) : a ≤ c+d :=
  inequality flatReal pentReal g
theorem noException {j k : ℕ} (n : 0 < j+k) : ¬Real5 j 0 k (j+k) (j+k) :=
  markedHex flatReal pentReal rfl n
noncomputable def indexedEquiv {j k : ℕ} (n : 0 < j+k) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (QuadAt j k) :=
  excludeAndSplit provedDeletions n
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {P Q : Mark → Prop} {N : MapData} {y : D N}
theorem alongIso (i : ℕ) : SameMarked M N (along M x i) (along N y i) ↔ SameMarked M N x y := by
  refine ⟨pullMark i,?_⟩
  rintro ⟨e,f,r,m⟩
  refine ⟨e,f,r,?_⟩
  induction i with
  | zero => exact m
  | succ i ih =>
    change e (((face M)^(i+1)) x)=((face N)^(i+1)) y
    rw [pow_succ',pow_succ',mul_apply,mul_apply]
    exact (r _).trans ((congrArg N.turn (f _)).trans (congrArg (face N) ih))
noncomputable def correspond (R : Mark → Mark → Prop)
    (F : ∀ x, P x → ∃ y, Q y ∧ R x y)
    (G : ∀ y, Q y → ∃ x, P x ∧ R x y)
    (I : ∀ {x y z w}, R x y → R z w →
      (SameMarked x.map z.map x.dart z.dart ↔ SameMarked y.map w.map y.dart w.dart)) :
    MarkedClasses P ≃ MarkedClasses Q := by
  have f (x : Subtype P) : ∃ y : Subtype Q, R x.val y.val := by
    obtain ⟨y,t,u⟩ := F _ x.property
    exact ⟨⟨y,t⟩,u⟩
  have g (y : Subtype Q) : ∃ x : Subtype P, R x.val y.val := by
    obtain ⟨x,t,u⟩ := G _ y.property
    exact ⟨⟨x,t⟩,u⟩
  let A (x : Subtype P) := (f x).choose
  let B (y : Subtype Q) := (g y).choose
  have h (x : Subtype P) : R x.val (A x).val := (f x).choose_spec
  have j (y : Subtype Q) : R (B y).val y.val := (g y).choose_spec
  refine ⟨Quot.lift (fun x => Quot.mk (rel Q) (A x)) (fun x y e =>
    Quot.sound ((I (h x) (h y)).mp e)),
    Quot.lift (fun y => Quot.mk (rel P) (B y)) (fun x y e =>
    Quot.sound ((I (j x) (j y)).mpr e)),?_,?_⟩
  · intro x
    refine Quot.inductionOn x fun u => ?_
    exact Quot.sound (r:=rel P) (a:=B (A u)) (b:=u)
      ((I (j (A u)) (h u)).mpr (sameSelf (A u).val))
  · intro y
    refine Quot.inductionOn y fun u => ?_
    exact Quot.sound (r:=rel Q) (a:=A (B u)) (b:=u)
      ((I (h (B u)) (j u)).mp (sameSelf (B u).val))
def Plain (p : ℕ) (w : List ℕ) (z : Mark) :=
  Proper p z.map ∧ z.dart ∈ outside z.map ∧ boundaryWord z.map z.dart=w
def shift (k : ℕ) (x : Mark) : Mark := ⟨x.map,along x.map x.dart k⟩
noncomputable def moveMark (k : ℕ) (f : ∀ x, P x → Q (shift k x))
    (g : ∀ y, Q y → ∃ x, P x ∧ shift k x=y) :
    MarkedClasses P ≃ MarkedClasses Q :=
  correspond (fun x y => shift k x=y) (fun x h => ⟨_,f x h,rfl⟩) g (by
    rintro x y z w rfl rfl;exact (alongIso k).symm)
theorem rollWord (o : x ∈ outside M) (t : boundaryWord M x=u ++ v) :
    boundaryWord M (along M x u.length)=v ++ u := by
  have l := congrArg List.length t
  rw [boundaryWord,List.length_map,List.length_range,List.length_append] at l
  rw [fullRead,l,splitRead,Nat.zero_add] at t
  have b : (readAt (levels M x) 0 u.length).length=u.length := by simp [readAt]
  rw [fullRead,l,Nat.add_comm,splitRead,Nat.zero_add]
  apply congrArg₂ List.append
  · refine Eq.trans (equalRead ?_) (List.append_inj_right t b);intro r _;simp [levels,chain]
  · refine Eq.trans (equalRead ?_) (List.append_inj_left t b);intro r _
    simp only [levels,Nat.zero_add,chain,←Nat.add_assoc,←l]
    rw [←chain x (outside M).card r,lap o]
noncomputable def rotateClasses (p : ℕ) (u v : List ℕ) :
    MarkedClasses (Plain p (u++v)) ≃ MarkedClasses (Plain p (v++u)) := by
  apply moveMark u.length
  · rintro ⟨M,x⟩ ⟨h,o,t⟩
    exact ⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),rollWord o t⟩
  · rintro ⟨M,x⟩ ⟨h,o,t⟩
    change boundaryWord M x=v++u at t
    have l := congrArg List.length t
    rw [boundaryWord,List.length_map,List.length_range,List.length_append] at l
    refine ⟨⟨M,along M x v.length⟩,⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),rollWord o t⟩,?_⟩
    change Mark.mk M (along M (along M x v.length) u.length)=_
    rw [chain,←l,lap o]
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem largeOf (q : Proper p M) (o : d ∈ outside M) (l : legal k u) {f : ℕ → ℕ} (s : readAt f 1 v.length=v)
    (h : six M d) (g : Checks M d k u)
    (w : boundaryWord M d=[3] ++ (List.replicate (k-1) 2 ++ [3]) ++ (strips u ++ v)) :
    HexLarge p k u (v.length+1) f ⟨M,d⟩ := by
  obtain ⟨slot,t,m⟩ := decodeWord (k:=k) (lt_of_lt_of_le (by decide : 0<3) l.1) o w
  have r := stripLen (u:=u) (by intro i b;have:=l.2.2 i b;omega)
  obtain ⟨z,f⟩ := cutRead t r
  rw [List.length_append,r] at m
  rw [List.length_append,r,Nat.add_sub_cancel_left,show k+1+u.sum=k+u.sum+1 by omega] at f
  have ln : Line M d k u := by
    refine ⟨l.1,l.2.1,by omega,slot,h,?_⟩
    exact runsShift (r:=k) (fun i => chain d k i) (by rw [Nat.add_zero];exact readChecks l.2.2 z g)
  let W (i : ℕ) := levels M d (k+u.sum+i)
  have j : readAt W 1 v.length=v := by
    refine Eq.trans (equalRead ?_) f
    intro i _;simp [W,Nat.add_assoc]
  refine ⟨q,ln,by change (outside M).card=_;omega,?_⟩
  intro i a b
  cases i with
  | zero => omega
  | succ i =>
    have g := pick j (by omega : i < v.length)
    rw [pick s (by omega : i < v.length)] at g
    rw [Nat.add_comm 1] at g
    exact (Option.some.inj g).symm
def sourceWord (k : ℕ) (u v : List ℕ) :=
  [3] ++ (List.replicate (k-1) 2 ++ [3]) ++ (strips u ++ v)
def newWord (j : ℕ) (L v : List ℕ) :=
  [2] ++ joints L ++ (List.replicate (5-j) 3 ++ [2]) ++ v
def Clean (p k : ℕ) (u v : List ℕ) (z : Mark) :=
  Plain p (sourceWord k u v) z ∧ ∀ i < k+u.sum, six z.map (along z.map z.dart i)
theorem checksFrom (pos : ∀ t ∈ u, 0 < t) (g : ∀ i, k ≤ i → i < k+u.sum → six M (along M d i)) :
    Checks M d k u := by
  induction u generalizing k with
  | nil => trivial
  | cons a u ih =>
    rw [List.sum_cons] at g
    have t := pos a (by simp)
    exact ⟨g k le_rfl (by omega),ih (fun z h => pos z (by simp [h])) (by intro i r t;exact g _ (by omega) (by omega))⟩
theorem cleanEq {f : ℕ → ℕ} (l : legal k u) (s : Smooth v) (w : readAt f 1 v.length=v) :
    Clean p k u v=HexLarge p k u (v.length+1) f := by
  funext z;apply propext
  constructor
  · rintro ⟨⟨h,o,t⟩,g⟩
    have i := l.1
    exact largeOf h o l w (g 0 (by omega)) (checksFrom (fun t h => by have := l.2.2 t h;omega) (by intro j _ a;exact g _ a)) t
  intro a
  obtain ⟨y,_,r⟩ := AddHex.down l (safeRest s w) a
  obtain ⟨h,o,t,g⟩ := a
  have b := outsideWord o t g
  rw [Nat.add_sub_cancel,w] at b
  exact ⟨⟨h,o.slot.outer,by simpa [sourceWord,strips,List.append_assoc] using b⟩,
    fun i a => selected r o i a⟩
noncomputable def chainEquiv {j : ℕ} {L : List ℕ} (p : ℕ) (l : legal k u)
    (s : Smooth v) (e : codes k u=j::L) :
    MarkedClasses (Clean p k u v) ≃ MarkedClasses (Plain p (newWord j L v)) := by
  let f (i : ℕ) := v[i-1]?.getD 0
  have w : readAt f 1 v.length=v := by
    apply List.ext_getElem
    · simp [readAt]
    intro i a b
    simp [readAt,f,List.getElem?_eq_getElem b]
  rw [cleanEq l s w]
  refine (rowEquiv p l (safeRest s w)).trans ?_
  rw [hexShapeTarget l (by omega)]
  symm
  apply moveMark (Width L)
  · rintro ⟨M,x⟩ ⟨h,o,g⟩
    exact ⟨h,x,j,L,e,o,rfl,by rw [Nat.add_sub_cancel,w];exact g⟩
  · rintro ⟨M,x⟩ ⟨h,y,i,t,r,o,b,g⟩
    rw [e] at r;cases r
    rw [Nat.add_sub_cancel,w] at g
    exact ⟨⟨M,y⟩,⟨h,o,g⟩,congrArg (Mark.mk M) b⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def firstSlot (b : ℕ) := if b=0 then 4 else 3
def others (b : ℕ) := if b=0 then [] else leg b
def ClearWord (p b : ℕ) (v : List ℕ) (z : Mark) :=
  Plain p (side b ++ v) z ∧ Clear z.map z.dart b
theorem legOK (b : ℕ) : legal (firstSlot b) (others b) := by
  cases b with
  | zero => exact ⟨by decide,by decide,by simp [others]⟩
  | succ b => exact ⟨by simp [firstSlot],by simp [firstSlot],fun _ h => legMem h⟩
theorem sideCode (b : ℕ) : codes (firstSlot b) (others b)=4::run3 b := by
  cases b with
  | zero => rfl
  | succ b => exact codeOne (Nat.succ_pos b)
theorem sideSource (b : ℕ) (v : List ℕ) :
    sourceWord (firstSlot b) (others b) v=[3] ++ (side b ++ [2,2,3] ++ v) := by
  cases b with
  | zero => rfl
  | succ b =>
    change sourceWord 3 (leg (b+1)) v=_
    rw [sourceWord,←AddHex.triple (Nat.succ_pos b),legStrips]
    simp [List.append_assoc]
theorem packClean (q : Proper p M) (o : d ∈ outside M) (l : legal k u) (s : Smooth v)
    (h : six M d) (g : Checks M d k u) (t : boundaryWord M d=sourceWord k u v) :
    Clean p k u v ⟨M,d⟩ := by
  let f (i : ℕ) := v[i-1]?.getD 0
  have w : readAt f 1 v.length=v := by
    apply List.ext_getElem
    · simp [readAt]
    intro i a b
    simp [readAt,f,List.getElem?_eq_getElem b]
  rw [cleanEq l s w]
  exact largeOf q o l w h g t
noncomputable def oneInput (p a b c : ℕ) (r : Tail n v) :
    MarkedClasses (Clean p (firstSlot b) (others b) (tailWord a c v)) ≃
    MarkedClasses (ClearWord p b (side (c+1) ++ v ++ side (a+1))) := by
  apply moveMark 1
  · rintro ⟨M,d⟩ ⟨⟨q,o,w⟩,h⟩
    refine ⟨⟨q,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),?_⟩,?_⟩
    · rw [prefixWord]
      exact rollWord (u:=[3]) o (w.trans (sideSource b _))
    intro i hi
    change six M (along M (along M d 1) (2*i))
    rw [chain]
    apply h
    cases b <;> simp [firstSlot,others,leg,List.sum_replicate] <;> omega
  · rintro ⟨M,x⟩ ⟨⟨q,o,w⟩,h⟩
    change boundaryWord M x=side b ++ _ at w
    have j := degStart o w
    rw [prefixWord] at w
    obtain ⟨d,y,m,t⟩ := rollBack o w
    refine ⟨⟨M,d⟩,packClean q y (legOK b) (smoothTail r) (firstSix q.basic m j (h 0 (by omega))) ?_ ?_,?_⟩
    · cases b with
      | zero => trivial
      | succ b => exact stepChecks m h
    · rw [sideSource];exact t
    · exact congrArg (Mark.mk M) (show along M d 1=x by simpa [along] using m)
noncomputable def oneSideEquiv (p a b c : ℕ) (r : Tail n v) :
    MarkedClasses (ClearWord p b (side (c+1) ++ v ++ side (a+1))) ≃
    MarkedClasses (Plain p (side (b+1) ++ (side c ++ v ++ side a))) := by
  refine (oneInput p a b c r).symm.trans ((chainEquiv p (legOK b) (smoothTail r) (sideCode b)).trans ?_)
  have e : newWord 4 (run3 b) (tailWord a c v)=(pairs (b+1) ++ side c ++ v ++ side a) ++ [2] := by
    rw [newWord,joint3,AddHex.switch,tailWord,pairSucc]
    simp [List.append_assoc,show side c=2::pairs c from rfl]
  rw [e]
  simpa [side,pairs,List.append_assoc] using rotateClasses p (pairs (b+1) ++ side c ++ v ++ side a) [2]
noncomputable def unshiftQuad (j k : ℕ) :
    MarkedClasses (Plain 2 (quad j k)) ≃ MarkedClasses (QuadAt j k) := by
  apply moveMark (2*j)
  · rintro ⟨M,x⟩ ⟨h,o,w⟩
    exact ⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),x,o,rfl,w⟩
  · rintro ⟨M,x⟩ ⟨h,_,y,o,t,w⟩
    exact ⟨⟨M,y⟩,⟨h,o,w⟩,congrArg (Mark.mk M) t⟩
noncomputable def plainSite {j k : ℕ} (h : 0 < j+k) :
    MarkedClasses (TriAt j k) ≃ MarkedClasses (Plain 2 (quad j k)) :=
  (indexedEquiv h).trans (unshiftQuad j k).symm
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem squareEmpty (g : Fill p [2,2,2,2]) : False := by
  obtain ⟨M,x,h,o,w⟩ := g
  have l := congrArg List.length w
  simp [boundaryWord] at l
  have t (y : D M) (b : y ∈ outside M) : degree M y=2 := by
    obtain ⟨i,r,rfl⟩ := enumerate o b
    have e := atWord x i r
    rw [w] at e
    have z : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases z with j|j|j|j <;> subst i <;> exact Option.some.inj e.symm
  have f : orbit (face M) (M.flip x) ⊆ (outside M).image M.flip := by
    intro z hz
    obtain ⟨i,rfl⟩ := (orb.mp hz).exists_nat_pow_eq
    clear hz
    induction i with
    | zero => exact mem_image.mpr ⟨x,o,by simp⟩
    | succ i ih =>
      obtain ⟨y,a,e⟩ := mem_image.mp ih
      let d := (face M)⁻¹ y
      have m : face M d=y := Equiv.apply_symm_apply _ _
      have r : d ∈ outside M := orb.mpr (sameCycle_apply_right.mp (by rw [m];exact orb.mp a))
      refine mem_image.mpr ⟨d,r,?_⟩
      rw [pow_succ',mul_apply,←e,←m]
      symm
      change M.turn (M.flip (M.flip (face M d)))=_
      rw [h.basic.inv]
      exact (h.basic.ofTwo (by rw [m];exact t y a) (tailFlip d).symm (h.basic.move _)).1
  have z := (card_le_card f).trans card_image_le
  have v := h.sizes _ ((interior _ _).mpr (Disk.Output.otherFace h.basic o))
  omega
def W (a b c d : ℕ) := side a ++ (side b ++ side c ++ side d)
abbrev Q4 (a b c d : ℕ) := MarkedClasses (Plain 2 (W a b c d))
theorem zerosAux (m s : ℕ) (g : Fill 2 (W 0 0 m s)) : False := by
  induction m generalizing s with
  | zero =>
    cases s with
    | zero => exact squareEmpty g
    | succ s =>
      unfold W at g
      rw [←AddHex.triple (Nat.succ_pos s)] at g
      exact fiveTwos (v:=3::pairs s) g (by simp)
  | succ m ih =>
    cases s with
    | zero =>
      have t := rotate (u:=side 0 ++ side 0 ++ side (m+1)) (v:=side 0)
        (p:=2) (by simpa [W,List.append_assoc] using g)
      rw [←AddHex.triple (Nat.succ_pos m)] at t
      exact fiveTwos (v:=3::pairs m) t (by simp)
    | succ s =>
      have r := deleteLong (p:=2) (a:=s) (c:=m) (v:=[]) (n:=0)
        ⟨[],rfl,rfl⟩ (by simpa [W,List.append_assoc] using g)
      exact ih s (by simpa [W,List.append_assoc] using r)
theorem zeros4 (m s : ℕ) : IsEmpty (Q4 0 0 m s) := by
  constructor;intro z
  refine Quot.inductionOn z ?_
  rintro ⟨⟨M,x⟩,h⟩
  exact zerosAux m s ⟨M,x,h⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {d' s t : ℕ}
noncomputable def spin (a b c d : ℕ) : Q4 a b c d ≃ Q4 b c d a := by
  simpa [Q4,W,List.append_assoc] using rotateClasses 2 (side a) (side b ++ side c ++ side d)
theorem clearAll {z : Mark} (f : bare Real5 a b c d') (h : Plain 2 (W a b c d') z) :
    Clear z.map z.dart a := by
  obtain ⟨q,o,w⟩ := h
  by_contra bad
  obtain ⟨i,j,l,N,y,r,m,g,u,e⟩ := notClear (v:=side b ++ side c ++ side d') q o w bad
  have h : r=1 := by omega
  subst r
  exact f i j l ⟨N,y,g,u,by simpa [List.append_assoc] using e⟩
noncomputable def peelA (B : 0 < b) (D : 0 < d') (f : bare Real5 a b c d') :
    Q4 a b c d' ≃ Q4 (a+1) (b-1) c (d'-1) := by
  have e : Plain 2 (W a b c d')=ClearWord 2 a (side b ++ side c ++ side d') := by
    funext z;apply propext;exact ⟨fun h => ⟨h,clearAll f h⟩,fun h => h.1⟩
  unfold Q4
  rw [e]
  simpa [W,Nat.sub_add_cancel B,Nat.sub_add_cancel D] using
    oneSideEquiv 2 (d'-1) a (b-1) (n:=1) (v:=side c) ⟨[c],rfl,by simp⟩
noncomputable def peelB (A : 0 < a) (C : 0 < c) (f : bare Real5 b c d' a) :
    Q4 a b c d' ≃ Q4 (a-1) (b+1) (c-1) d' :=
  (spin _ _ _ _).trans ((peelA C A f).trans (spin _ _ _ _).symm)
noncomputable def peelC (B : 0 < b) (D : 0 < d') (f : bare Real5 c d' a b) :
    Q4 a b c d' ≃ Q4 a (b-1) (c+1) (d'-1) :=
  (spin _ _ _ _).trans ((peelB B D f).trans (spin _ _ _ _).symm)
noncomputable def paired (A : 0 < a) (H : a+b < s) :
    Q4 a b s s ≃ Q4 a b (s-1) (s-1) := by
  by_cases m : b=0
  · subst b
    have e : Q4 a 0 s s ≃ Q4 (a-1) 1 (s-1) s :=
      peelB A (by omega) (forced flatReal pentReal (by omega))
    have r := peelA (a:=a-1) (b:=1) (c:=s-1) (d':=s) (by omega) (by omega)
      (forced flatReal pentReal (by omega))
    rw [Nat.sub_add_cancel A] at r
    exact e.trans r
  have e : Q4 a b s s ≃ Q4 (a+1) (b-1) s (s-1) :=
    peelA (by omega) (by omega) (forced flatReal pentReal (by omega))
  have r := peelB (a:=a+1) (b:=b-1) (c:=s) (d':=s-1) (by omega) (by omega)
    (forced flatReal pentReal (by omega))
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at r
  exact e.trans r
noncomputable def threeSteps (A : 0 < a) (H : a+1 < s) :
    Q4 a 1 a s ≃ Q4 a 0 a (s-2) := by
  have e : Q4 a 1 a s ≃ Q4 (a-1) 2 (a-1) s :=
    peelB A A (forced flatReal pentReal (by omega))
  have r : Q4 (a-1) 2 (a-1) s ≃ Q4 a 1 (a-1) (s-1) := by
    simpa only [Nat.sub_add_cancel A] using
      peelA (a:=a-1) (b:=2) (c:=a-1) (d':=s) (by omega) (by omega) (forced flatReal pentReal (by omega))
  have w := peelC (a:=a) (b:=1) (c:=a-1) (d':=s-1) (by omega) (by omega)
    (forced flatReal pentReal (by omega))
  rw [Nat.sub_add_cancel A] at w
  exact (e.trans r).trans w
def oriented4 : Quad := fun a b c d _ => Q4 a b c d
noncomputable def actualRows : Rows oriented4 where
  zeros m s _ := zeros4 m s
  tiny s _ h := by
    constructor;intro x
    have e : Q4 1 0 1 s ≃ Q4 0 1 0 s :=
      peelB (by omega) (by omega) (forced flatReal pentReal (by omega))
    have r : Q4 0 1 0 s ≃ Q4 1 0 0 (s-1) :=
      peelA (by omega) (by omega) (forced flatReal pentReal (by omega))
    exact (zeros4 (s-1) 1).false (spin _ _ _ _ (r (e x)))
  parallel _ _ _ _ A _ H _ := paired A H
  center t s _ h g := peelB (a:=t) (b:=0) (c:=t) (d':=s) (by omega) (by omega)
    (forced flatReal pentReal (by omega))
  arms t s _ h g := threeSteps (a:=t-1) (s:=s) (by omega) (by omega)
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {P : Mark → Prop} {y z : Mark}
theorem sameSymm (g : SameMarked y.map z.map y.dart z.dart) :
    SameMarked z.map y.map z.dart y.dart := by
  obtain ⟨e,h,l,t⟩ := g
  exact ⟨e.symm,fun u => e.symm_apply_eq.mpr (by rw [h,Equiv.apply_symm_apply]),
    fun u => e.symm_apply_eq.mpr (by rw [l,Equiv.apply_symm_apply]),e.symm_apply_eq.mpr t.symm⟩
theorem classesEq (x y : Subtype P) :
    Quot.mk (rel P) x=Quot.mk (rel P) y ↔ rel P x y := by
  refine ⟨?_,Quot.sound⟩
  have trans {x y z : Subtype P} (a : rel P x y) (b : rel P y z) : rel P x z := by
    obtain ⟨f,m,n,l⟩ := a
    obtain ⟨g,o,p,u⟩ := b
    exact ⟨f.trans g,fun t => by simp [m,o],fun t => by simp [n,p],by simp [l,u]⟩
  let D : MarkedClasses P → Prop := Quot.lift (rel P x) (fun a b h => propext
    ⟨fun t => trans t h,fun t => trans t (sameSymm (y:=a.val) (z:=b.val) h)⟩)
  intro e
  change D (Quot.mk (rel P) y)
  rw [←e];exact sameSelf x.val
theorem faceCard {N : MapData} {e : D N} (r : SameMarked M N d e) :
    (orbit (face M) (M.flip d)).card=(orbit (face N) (N.flip e)).card := by
  obtain ⟨f,h,g,rfl⟩ := r
  have a : (orbit (face M) (M.flip d)).image f=orbit (face N) (N.flip (f d)) := by
    ext x
    rw [mem_image,orb,←h]
    constructor
    · rintro ⟨z,m,rfl⟩
      obtain ⟨i,rfl⟩ := (orb.mp m).exists_nat_pow_eq
      rw [show f (((face M)^i) (M.flip d))=along N (f (M.flip d)) i from walkIso f h g _ _]
      exact sameCycle_pow_right.mpr SameCycle.rfl
    intro m
    obtain ⟨i,rfl⟩ := m.exists_nat_pow_eq
    exact ⟨along M (M.flip d) i,orb.mpr (sameCycle_pow_right.mpr SameCycle.rfl),walkIso f h g _ _⟩
  rw [←a,card_image_of_injective _ f.injective]
def Bad (a b c d : ℕ) (z : Mark) := Plain 2 (W a b c d) z ∧ ¬Clear z.map z.dart a
theorem clearCongr (g : SameMarked y.map z.map y.dart z.dart) :
    Clear y.map y.dart a ↔ Clear z.map z.dart a := by
  unfold Clear six
  exact forall_congr' fun i => forall_congr' fun _ => by rw [faceCard ((alongIso (2*i)).mpr g)]
noncomputable def forget {P R : Mark → Prop} (h : ∀ x, R x → P x) :
    MarkedClasses R → MarkedClasses P :=
  Quot.lift (fun x => Quot.mk (rel P) ⟨x.val,h _ x.property⟩)
    (fun x y g => Quot.sound (r:=rel P) (a:=⟨x.val,h _ x.property⟩) (b:=⟨y.val,h _ y.property⟩) g)
theorem forgetInj {R : Mark → Prop} (h : ∀ x, R x → P x) : Function.Injective (forget h) := by
  intro x y
  refine Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => ?_
  rename_i a b;intro g
  exact Quot.sound ((classesEq (P:=P) ⟨a.val,h _ a.property⟩ ⟨b.val,h _ b.property⟩).mp g)
noncomputable def partition4 (a b c d : ℕ) :
    Q4 a b c d ≃ MarkedClasses (Bad a b c d) ⊕
      MarkedClasses (ClearWord 2 a (side b ++ side c ++ side d)) := by
  let F : ∀ x, Bad a b c d x → Plain 2 (W a b c d) x := fun _ h => h.1
  let G : ∀ x, ClearWord 2 a (side b ++ side c ++ side d) x → Plain 2 (W a b c d) x := fun _ h => h.1
  have dis (x : MarkedClasses (Bad a b c d)) (y : MarkedClasses (ClearWord 2 a (side b ++ side c ++ side d))) :
      forget F x ≠ forget G y := by
    refine Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => ?_
    rename_i u v;intro h
    exact u.property.2 ((clearCongr (y:=u.val) (z:=v.val) ((classesEq (P:=Plain 2 (W a b c d))
      ⟨u.val,u.property.1⟩ ⟨v.val,v.property.1⟩).mp h)).mpr v.property.2)
  symm
  apply Equiv.ofBijective (Sum.elim (forget F) (forget G))
  constructor
  · rintro (x|x) (y|y) g
    · exact congrArg Sum.inl (forgetInj F g)
    · exact (dis x y g).elim
    · exact (dis y x g.symm).elim
    · exact congrArg Sum.inr (forgetInj G g)
  intro x;refine Quot.inductionOn x ?_
  intro u
  by_cases h : Clear u.val.map u.val.dart a
  · exact ⟨.inr (Quot.mk _ ⟨u.val,u.property,h⟩),rfl⟩
  · exact ⟨.inl (Quot.mk _ ⟨u.val,u.property,h⟩),rfl⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {j l m s : ℕ}
abbrev Halt (a b c d : ℕ) := MarkedClasses (Bad a b c d)
noncomputable def branch (a b c d : ℕ) (B : 0 < b) (D : 0 < d) :
    Q4 a b c d ≃ Halt a b c d ⊕ Q4 (a+1) (b-1) c (d-1) := by
  refine (partition4 a b c d).trans (Equiv.sumCongr (Equiv.refl _) ?_)
  simpa [Q4,W,Nat.sub_add_cancel B,Nat.sub_add_cancel D] using
    oneSideEquiv 2 (d-1) a (b-1) (n:=1) (v:=side c) ⟨[c],rfl,by simp⟩
noncomputable def lastFirst (a b c d : ℕ) : Q4 a b c d ≃ Q4 d a b c := (spin _ _ _ _).symm
noncomputable def atCorner (h : 0 < n) :
    Q4 n 0 n n ≃ Halt n n 0 n ⊕ Q4 (n-1) 0 (n-1) (n+1) :=
  (lastFirst _ _ _ _).trans ((branch _ _ _ _ h h).trans (Equiv.sumCongr (Equiv.refl _) (spin _ _ _ _)))
noncomputable def insidePair (J : 0 < j) (K : 0 < k) (N : 0 < n) :
    Q4 j k n n ≃ (Halt n n j k ⊕ Halt (n-1) j (k-1) (n+1)) ⊕ Q4 (j-1) (k-1) n n := by
  have e : Q4 (n-1) j (k-1) (n+1) ≃ Halt (n-1) j (k-1) (n+1) ⊕ Q4 (j-1) (k-1) n n := by
    refine (branch _ _ _ _ J (by omega)).trans (Equiv.sumCongr (Equiv.refl _) ?_)
    rw [Nat.sub_add_cancel N]
    exact spin _ _ _ _
  exact (spin _ _ _ _).trans ((spin _ _ _ _).trans ((branch _ _ _ _ N K).trans
    ((Equiv.sumCongr (Equiv.refl _) ((spin _ _ _ _).trans e)).trans (Equiv.sumAssoc _ _ _).symm)))
def exits (n a : ℕ) : Type := if a=0 then Halt n n 0 n
  else Halt n n (n-a) a ⊕ Halt (n-1) (n-a) (a-1) (n+1)
noncomputable def splitNow (h : 0 < n) (u : 2*a ≤ n) :
    full oriented4 n a False ≃ exits n a ⊕ outer oriented4 n a False := by
  unfold full outer exits oriented4
  by_cases l : a=0
  · subst a;rw [if_pos rfl,if_pos rfl];exact atCorner h
  rw [if_neg l,if_neg l]
  exact insidePair (by omega) (by omega) h
structure Signatures : Prop where
  corner : ∀ n, 0 < n → Nonempty (Halt n n 0 n ≃ Fin n)
  early : ∀ j k, 0 < k → 0 < j → Nonempty (Halt (j+k) (j+k) j k ≃ Fin (k+1))
  late : ∀ j k, 0 < k → 0 < j → Nonempty (Halt (j+k-1) j (k-1) (j+k+1) ≃ Fin (j-1))
theorem stopNow (S : Signatures) : StopLaw oriented4 := by
  intro n a h u
  suffices e : Nonempty (exits n a ≃ Fin n) by
    exact ⟨(splitNow h u).trans (Equiv.sumCongr e.some (Equiv.refl _))⟩
  unfold exits
  by_cases g : a=0
  · rw [if_pos g];exact S.corner n h
  rw [if_neg g]
  obtain ⟨f⟩ := S.early (n-a) a (by omega) (by omega)
  obtain ⟨t⟩ := S.late (n-a) a (by omega) (by omega)
  rw [Nat.sub_add_cancel (show a ≤ n by omega)] at f t
  exact ⟨(Equiv.sumCongr f t).trans (finSumFinEquiv.trans (finCongr (by omega)))⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M N : MapData} {x a b : D M} {j k r t u : ℕ} {w : List ℕ}
theorem undoAny (s : Cut2 M N a b) (o : x ∈ outside M) (m : ((face M)^(2*j)) x=a)
    (u : boundaryWord N (s.i x)=side j ++ side k ++ w) : boundaryWord M x=side (j+k) ++ w := by
  have t : boundaryWord N (s.i x)=side j ++ [2] ++ (pairs k ++ w) := by
    rw [u];simp [side,pairs]
  have l := congrArg List.length t
  rw [boundaryWord,List.length_map,List.length_range,s.perimeter,List.length_append,
    List.length_append,len,List.length_singleton] at l
  have l' : (outside M).card=2*j+1+(pairs k ++ w).length := by omega
  rw [s.insertWord o m l'] at t
  have r : (readAt (levels M x) 0 (2*j+1)).length=(side j).length := by simp [readAt,len]
  have z := List.append_inj_left t (by simp [r])
  have y := List.append_inj_right t (by simp [r])
  rw [fullRead,l',splitRead,Nat.zero_add,List.append_inj_left z r,y]
  simp only [pairs,side,List.replicate_add,List.flatten_append,List.cons_append,
    List.append_assoc]
theorem iffAny (s : Cut2 M N a b) :
    At M a j (side (j+k) ++ w) ↔ At N (s.i a) j (side j ++ side k ++ w) := by
  constructor
  · rintro ⟨x,o,m,u⟩
    have l := congrArg List.length u
    simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len] at l
    exact ⟨s.i x,s.rim.mpr o,before s o m (by omega),s.splitSide o m u⟩
  · rintro ⟨y,p,v,u⟩
    let x := ((face M)^(2*j)).symm a
    have e : ((face M)^(2*j)) x=a := Equiv.apply_symm_apply _ _
    have o : x ∈ outside M := by
      rw [outside,orb,←sameCycle_pow_right (n:=2*j),e];exact orb.mp s.out
    have l := congrArg List.length u
    simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len,s.perimeter] at l
    have r := ((face N)^(2*j)).injective ((before s o e (by omega)).trans v.symm)
    exact ⟨x,o,e,undoAny s o e (r.symm ▸ u)⟩
def Site4 (j k r t u : ℕ) (z : Mark) :=
  Proper 2 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (W (j+k) r t u) ∧ (orbit (face z.map) (z.map.flip z.dart)).card=5
def Site5 (j k r t u : ℕ) (z : Mark) :=
  Proper 1 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (side j ++ side k ++ (side r ++ side t ++ side u))
theorem seam (g : Proper 1 M) (o : a ∈ outside M)
    (w : At M a j (side j ++ side k ++ (side r ++ side t ++ side u)))
    (no : ¬flat j 0 k r t u) : six M a := by
  have t0 := (interior _ _).mpr (Disk.Output.otherFace g.basic o)
  rcases g.sizes _ t0 with l|l
  · exfalso;apply no;apply balance flatReal
    obtain ⟨x,y,e,v⟩ := w
    obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
    refine ⟨N,s.i x,s.promote g l,s.rim.mpr y,?_⟩
    have m : boundaryWord M x=side (j+0) ++ (side k ++ side r ++ side t ++ side u) := by
      rw [v];simp [List.append_assoc]
    rw [s.splitSide y e m];simp only [List.append_assoc]
  exact l
theorem permit {z : Mark} (g : Site5 j k r t u z)
    (no : ¬flat j 0 k r t u) : Six 1 z := by
  obtain ⟨h,o,r⟩ := g
  have hex := seam h o r no
  obtain ⟨x,_,m,w⟩ := r
  have l := congrArg List.length w
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len] at l
  have v : ∃ w, boundaryWord z.map x=side j ++ (2::2::w) := by
    rw [w];cases k <;> simp [side,List.replicate_succ,List.append_assoc]
  obtain ⟨_,v⟩ := v
  have f := atWord x (2*j+1) (by omega)
  have tt := atWord x (2*j+1+1) (by omega)
  rw [v,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply,m] at f
  rw [v,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left,
    pow_succ',mul_apply,pow_succ',mul_apply,m] at tt
  exact ⟨h,o,hex,by omega,(Option.some.inj f.symm),.inr (Option.some.inj tt.symm)⟩
theorem toFive {z : Mark} (h : Site4 j k r t u z) : ∃ y, Site5 j k r t u y ∧ Link z y := by
  obtain ⟨g,o,w,t⟩ := h
  obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
  exact ⟨⟨N,s.i z.dart⟩,⟨s.promote g t,s.mark,(iffAny s).mp w⟩,s,rfl⟩
theorem toFour {z : Mark} (h : Site5 j k r t u z)
    (no : ¬flat j 0 k r t u) : ∃ x, Site4 j k r t u x ∧ Link x z := by
  obtain ⟨x,⟨g,o,t,_⟩,s,m⟩ := Bisect.back _ (permit h no)
  have v := h.2.2
  rw [←m] at v
  exact ⟨x,⟨g,o,(iffAny s).mpr v,t⟩,s,m⟩
abbrev P5 (j k r t u : ℕ) := MarkedClasses (Plain 1 (side j ++ side k ++ (side r ++ side t ++ side u)))
noncomputable def splitAt4 (no : ¬flat j 0 k r t u) :
    MarkedClasses (Site4 j k r t u) ≃ P5 j k r t u := by
  have e : MarkedClasses (Site4 j k r t u) ≃ MarkedClasses (Site5 j k r t u) :=
    correspond Link (fun _ => toFive) (fun _ h => toFour h no) (fun h g => markedCompat h g)
  refine e.trans ?_
  symm
  apply moveMark (2*j)
  · rintro ⟨M,x⟩ ⟨h,o,v⟩
    exact ⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),x,o,rfl,v⟩
  · rintro ⟨M,x⟩ ⟨h,_,y,o,m,v⟩
    exact ⟨⟨M,y⟩,⟨h,o,v⟩,congrArg (Mark.mk M) m⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {y : D M}
def footprint (M : MapData) (x : D M) : Finset (D M) :=
  {M.flip (face M x), M.flip x, face M (M.flip x)}
theorem follows (h : Local M) (s : degree M (face M x)=2) :
    face M (M.flip (face M x))=M.flip x := by
  change M.turn (M.flip (M.flip (face M x)))=_
  rw [h.inv]
  exact (h.ofTwo s (tailFlip x).symm (h.move _)).1
theorem foot (h : Local M) (s : degree M (face M x)=2) :
    (footprint M x).card=3 ∧ footprint M x ⊆ orbit (face M) (M.flip x) := by
  have f := follows h s
  have e : M.flip (face M x)≠face M (M.flip x) := fun r => h.two_ne _ ((congrArg (face M) r.symm).trans f)
  have m := step (face M) (M.flip (face M x))
  rw [f] at m
  constructor
  · simp [footprint,e,h.next_ne,h.next_ne (M.flip x) |>.symm]
  simp [footprint,insert_subset_iff,orb,m.symm,SameCycle.rfl]
theorem bypass (h : Local M) (o : x ∈ outside M) (r : y ∈ outside M) (n : x≠face M y) :
    face M (M.flip x)≠M.flip y := by
  intro e
  rw [face,mul_apply,h.inv] at e
  apply n
  exact h.faceSimple _ _ ((orb.mp o).symm.trans ((orb.mp r).trans (step _ _)))
    (((step M.turn x).trans (by rw [e];exact tailFlip y)))
theorem cubicOut (h : Local M) (o : y ∈ outside M) (g : degree M y=3) (r : x ∈ outside M) :
    face M (M.flip y)≠M.flip x := by
  intro e
  have k := h.joint (x:=M.flip y) (by rw [Shared,h.inv];exact o) (by rw [e,Shared,h.inv];exact r)
  rw [face,mul_apply,h.inv,←deg_eq (step _ _),g] at k
  contradiction
theorem apart (h : Local M) (o : x ∈ outside M) (r : y ∈ outside M)
    (g : degree M y=3) (s : degree M (face M x)=2) (t : degree M (face M y)=2)
    (i : x≠y) (j : x≠face M y) (k : x≠face M (face M y))
    (p : (orbit (face M) (M.flip x)).card=5) :
    orbit (face M) (M.flip x)≠orbit (face M) (M.flip y) := by
  intro e
  have a : face M x≠y := by intro m;rw [m,g] at s;contradiction
  have b : face M (M.flip x)≠M.flip y := bypass h o r j
  have c : face M (M.flip x)≠M.flip (face M y) :=
    bypass h o (orb.mpr ((orb.mp r).trans (step _ _))) k
  have u := cubicOut h r g o
  have v := cubicOut h r g (x:=face M x) (orb.mpr ((orb.mp o).trans (step _ _)))
  have z : Disjoint (footprint M x) (footprint M y) := by
    simp [footprint,Finset.disjoint_left]
    grind [Equiv.injective]
  obtain ⟨l,m⟩ := foot h s
  obtain ⟨w,f⟩ := foot h t
  rw [←e] at f
  have q := card_le_card (union_subset m f)
  rw [card_union_of_disjoint z,l,w,p] at q
  omega
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i l j s : ℕ}
def spot (M : MapData) (x : D M) (i : ℕ) := along M x (2*i)
def struck (M : MapData) (x : D M) (i : ℕ) :=
  (orbit (face M) (M.flip (spot M x i))).card=5
theorem siteDegrees (_o : x ∈ outside M) (w : boundaryWord M x=W a b c s) (m : i ≤ a) :
    degree M (face M (spot M x i))=2 ∧ (0 < i → degree M (spot M x i)=3) := by
  have L := congrArg List.length w
  simp only [W,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  have w' : ∃ v, boundaryWord M x=side i ++ (2::v) := by
    have e : side a=side i ++ pairs (a-i) := by
      conv => lhs;rw [←Nat.add_sub_of_le m]
      simp only [side,pairs,List.replicate_add,List.flatten_append,List.cons_append]
    rw [w,W,e,List.append_assoc]
    cases a-i <;> simp [pairs,side,List.replicate_succ]
  obtain ⟨v,r⟩ := w'
  have g := atWord x (2*i+1) (by omega)
  rw [r,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply] at g
  refine ⟨Option.some.inj g.symm,?_⟩
  cases i with
  | zero => omega
  | succ i =>
    intro _
    have t := atWord x (2*(i+1)) (by omega)
    rw [r,endLabel,List.append_assoc,List.getElem?_append_right (by rw [len];omega),len,
      show 2*(i+1)-(2*i+1)=1 by omega] at t
    exact Option.some.inj t.symm
theorem collision (q : Proper 2 M) (o : x ∈ outside M) (w : boundaryWord M x=W a b c s)
    (h : i < l) (k : l ≤ a) (r : struck M x i) (t : struck M x l) :
    flat i (l-i) (a-l) b c s := by
  have L := congrArg List.length w
  simp only [W,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  let y := spot M x i
  let z := spot M x l
  have oy : y ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have oz : z ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  obtain ⟨m,cv⟩ := siteDegrees o w k
  have A : y≠z := powersDistinct o (j:=2*l) (i:=2*i) (by omega) (by omega)
  have B : y≠face M z := by
    have g := powersDistinct o (j:=2*l+1) (i:=2*i) (by omega) (by omega)
    rw [pow_succ',mul_apply] at g;exact g
  have C : y≠face M (face M z) := by
    have g := powersDistinct o (j:=2*l+1+1) (i:=2*i) (by omega) (by omega)
    rw [pow_succ',mul_apply,pow_succ',mul_apply] at g;exact g
  have neq := apart q.basic oy oz (cv (by omega)) (siteDegrees o w (by omega : i ≤ a)).1 m A B C r
  obtain ⟨N,⟨f⟩⟩ := Bisect.build q.basic oz
  have pre : along N (f.i x) (2*i)=f.i y := by
    have P (u : ℕ) (g : u≤2*i) : ((face N)^u) (f.i x)=f.i (((face M)^u) x) := by
      induction u with
      | zero => rfl
      | succ u ih =>
        rw [pow_succ',mul_apply,ih (by omega),pow_succ',mul_apply,f.plain _
          (powersDistinct o (j:=2*l) (i:=u) (by omega) (by omega))
          (fun e => f.inn (e ▸ (show ((face M)^u) x ∈ outside M from orb.mpr (sameCycle_pow_right.mpr (orb.mp o)))))]
    exact P _ le_rfl
  have inn := (interior _ _).mpr (Disk.Output.otherFace q.basic oy)
  have v : (orbit (face N) (N.flip (f.i y))).card=5 := by
    rw [f.flip _ A (fun e => f.inn (e ▸ oy)),←f.liftF,f.changed inn,if_neg neq];exact r
  have g := f.promote q t
  have u := f.rim.mpr o
  obtain ⟨O,⟨e⟩⟩ := Bisect.build g.basic (f.rim.mpr oy)
  apply balance flatReal
  refine ⟨O,e.i (f.i x),e.promote g v,e.rim.mpr u,?_⟩
  have w1 : boundaryWord M x=side (l+(a-l)) ++ (side b ++ side c ++ side s) := by
    rw [Nat.add_sub_of_le k];exact w
  have w2 := f.splitSide o (j:=l) rfl w1
  rw [List.append_assoc (side l),←Nat.add_sub_of_le (le_of_lt h)] at w2
  rw [e.splitSide u pre w2]
  simp only [List.append_assoc,Nat.add_sub_of_le (le_of_lt h)]
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i l s m : ℕ} {z : Mark}
def Conditions (a b c d e : ℕ) :=
  a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c
def PentUnique := ∀ a b c d e, Conditions a b c d e →
  Nonempty (P5 a b c d e) ∧ Subsingleton (P5 a b c d e)
def endsTogether := ∀ (n : ℕ), 0 < n → ∀ (z : Mark), Plain 2 (W n n 0 n) z →
  struck z.map z.dart n → struck z.map z.dart 0
theorem badHit (h : Bad a b c s z) : ∃ i, i ≤ a ∧ struck z.map z.dart i := by
  obtain ⟨⟨q,o,_⟩,u⟩ := h
  unfold Clear at u
  push Not at u
  obtain ⟨i,l,t⟩ := u
  have g : spot z.map z.dart i ∈ outside z.map := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  exact ⟨i,l,(q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic g))).resolve_right t⟩
theorem asSite (r : Plain 2 (W a b c s) z) (m : i ≤ a) (h : struck z.map z.dart i) :
    Site4 i (a-i) b c s (shift (2*i) z) := by
  refine ⟨r.1,orb.mpr (sameCycle_pow_right.mpr (orb.mp r.2.1)),⟨z.dart,r.2.1,rfl,?_⟩,h⟩
  rw [Nat.add_sub_of_le m];exact r.2.2
theorem hitBound (r : Plain 2 (W a b c s) z) (m : i ≤ a) (h : struck z.map z.dart i) :
    c ≤ a ∧ b ≤ s+i ∧ s ≤ a-i+b := by
  obtain ⟨y,⟨q,_,x,o,_,w⟩,_⟩ := toFive (asSite r m h)
  have e : Real5 i (a-i) b c s := ⟨_,x,q,o,by simpa only [List.append_assoc] using w⟩
  have := bound flatReal pentReal e
  omega
theorem hitFiber (P : PentUnique) (m : i ≤ a) (t : Conditions i (a-i) b c s)
    (e : ¬flat i 0 (a-i) b c s) :
    (∃ z : Subtype (Bad a b c s), struck z.val.map z.val.dart i) ∧
    ∀ x y : Subtype (Bad a b c s), struck x.val.map x.val.dart i → struck y.val.map y.val.dart i →
      rel (Bad a b c s) x y := by
  obtain ⟨⟨v⟩,q⟩ := P _ _ _ _ _ t
  let E := splitAt4 e
  constructor
  · let Y := E.symm v
    refine Quot.inductionOn Y ?_
    rintro ⟨⟨M,d⟩,p,_,⟨x,o,l,w⟩,g⟩
    change ((face M)^(2*i)) x=d at l
    change (orbit (face M) (M.flip d)).card=5 at g
    rw [←l] at g
    rw [Nat.add_sub_of_le m] at w
    refine ⟨⟨⟨M,x⟩,⟨p,o,w⟩,?_⟩,g⟩
    intro h
    have u := h i m
    change (orbit (face M) (M.flip (((face M)^(2*i)) x))).card=5 at g
    exact (by omega : (5:ℕ)≠6) (g.symm.trans u)
  intro x y A B
  let u : Subtype (Site4 i (a-i) b c s) := ⟨_,asSite x.property.1 m A⟩
  let w : Subtype (Site4 i (a-i) b c s) := ⟨_,asSite y.property.1 m B⟩
  have l : rel _ u w := (classesEq u w).mp (E.injective (q.elim _ _))
  exact pullMark (2*i) l
theorem byLabels (P : PentUnique) (f : Fin m → ℕ)
    (valid : ∀ r, f r ≤ a ∧ Conditions (f r) (a-f r) b c s ∧ ¬flat (f r) 0 (a-f r) b c s)
    (cover : ∀ z, Bad a b c s z → ∃ r, struck z.map z.dart (f r))
    (unique : ∀ z, Bad a b c s z → ∀ r t, struck z.map z.dart (f r) → struck z.map z.dart (f t) → r=t) :
    Nonempty (Halt a b c s ≃ Fin m) := by
  let A := Bad a b c s
  have H (r : Fin m) := hitFiber P (valid r).1 (valid r).2.1 (valid r).2.2
  let F (r : Fin m) := (H r).1.choose
  have g (r : Fin m) : struck (F r).val.map (F r).val.dart (f r) := (H r).1.choose_spec
  refine ⟨(Equiv.ofBijective (fun r => Quot.mk (rel A) (F r)) ⟨?_,?_⟩).symm⟩
  · intro r t e
    have u := (classesEq (F r) (F t)).mp e
    apply unique _ (F r).property _ _ (g r)
    exact (faceCard ((alongIso (2*f t)).mpr u)).trans (g t)
  · intro y
    refine Quot.inductionOn y ?_
    intro v
    obtain ⟨r,h⟩ := cover _ v.property
    exact ⟨r,Quot.sound ((H r).2 _ _ (g r) h)⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {s i l : ℕ}
variable {z : Mark}
theorem collisionBound (g : Bad a b c s z) (i l : ℕ) (h : i < l) (m : l ≤ a)
    (A : struck z.map z.dart i) (B : struck z.map z.dart l) :
    i+s=a-l+b ∧ a-i=c+s := by
  have t := collision g.1.1 g.1.2.1 g.1.2.2 h m A B
  unfold flat at t;omega
theorem signatures (P : PentUnique) (E : endsTogether) : Signatures where
  corner n h := by
    apply byLabels P (fun r : Fin n => r.val)
    · intro r;unfold Conditions flat;omega
    · intro z g
      obtain ⟨i,m,e⟩ := badHit g
      by_cases u : i=n
      · subst i;exact ⟨⟨0,h⟩,E n h z g.1 e⟩
      exact ⟨⟨i,by omega⟩,e⟩
    intro z g r t A B
    apply Fin.ext
    rcases lt_trichotomy r.val t.val with u|u|u
    · have := collisionBound g _ _ u (by omega) A B;omega
    · exact u
    · have := collisionBound g _ _ u (by omega) B A;omega
  early j k h y := by
    apply byLabels P (fun r : Fin (k+1) => j+r.val)
    · intro r;unfold Conditions flat;omega
    · intro z g
      obtain ⟨i,m,e⟩ := badHit g
      have := hitBound g.1 m e
      exact ⟨⟨i-j,by omega⟩,by simpa [Nat.add_sub_of_le (by omega : j ≤ i)] using e⟩
    intro z g r t A B
    apply Fin.ext
    rcases lt_trichotomy (j+r.val) (j+t.val) with u|u|u
    · have := collisionBound g _ _ u (by omega) A B;omega
    · omega
    · have := collisionBound g _ _ u (by omega) B A;omega
  late j k h y := by
    apply byLabels P (fun r : Fin (j-1) => r.val)
    · intro r;unfold Conditions flat;omega
    · intro z g
      obtain ⟨i,m,e⟩ := badHit g
      have := hitBound g.1 m e
      exact ⟨⟨i,by omega⟩,e⟩
    intro z g r t A B
    apply Fin.ext
    rcases lt_trichotomy r.val t.val with u|u|u
    · have := collisionBound g _ _ u (by omega) A B;omega
    · exact u
    · have := collisionBound g _ _ u (by omega) B A;omega
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem forceZero (q : Proper 1 M) (o : x ∈ outside M)
    (w : boundaryWord M x=side n ++ (side 1 ++ (side n ++ side 0) ++ side (n+1))) :
    (orbit (face M) (M.flip x)).card=5 := by
  by_cases g : Clear M x n
  · have h := deleteSide (n:=2) (v:=side n ++ side 0) (c:=0) (a:=n)
      ⟨[n,0],rfl,by simp⟩ q o w g
    obtain ⟨N,y,r,s,t⟩ := h
    have f : Real5 (n+1) 0 n 0 n := ⟨N,y,r,s,by simpa only [List.append_assoc] using t⟩
    have := pentIneq f;omega
  unfold Clear at g;push Not at g
  obtain ⟨i,h,r⟩ := g
  have y : along M x (2*i) ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have t := (q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic y))).resolve_right r
  obtain ⟨N,⟨f⟩⟩ := Bisect.build q.basic y
  have e : Real6 i (n-i) 1 n 0 (n+1) := by
    refine ⟨_,f.i x,f.promote q t,f.rim.mpr o,?_⟩
    have z : boundaryWord M x=side (i+(n-i)) ++ (side 1 ++ (side n ++ side 0) ++ side (n+1)) := by
      rw [Nat.add_sub_of_le h];exact w
    rw [f.splitSide o rfl z];simp only [List.append_assoc]
  have a := balance flatReal e
  unfold flat at a
  have : i=0 := by omega
  subst i;exact t
theorem preserve4 (q : Proper 1 M) (o : d ∈ outside M) (s : Smooth v) (h : six M d)
    (w : boundaryWord M d=[3,2,2,2,3] ++ v) (i : ℕ) (l : i ≤ v.length) :
    ∃ (N : MapData) (y : D N), Proper 1 N ∧ y ∈ outside N ∧ boundaryWord N y=[2,3,2] ++ v ∧
      edgeSize N y (2+i)=edgeSize M d (4+i) := by
  let f (i : ℕ) := v[i-1]?.getD 0
  have j : readAt f 1 v.length=v := by
    apply List.ext_getElem
    · simp [readAt]
    intro i a b
    simp [readAt,f,List.getElem?_eq_getElem b]
  have L : legal 4 [] := ⟨by decide,by decide,by simp⟩
  have a := largeOf q o L j h trivial w
  obtain ⟨⟨N,y⟩,b,r⟩ := AddHex.down L (safeRest s j) a
  have z := a.2.2.1
  change (outside M).card=4+[].sum+(v.length+1) at z
  have t := sameEdge r a.2.1 i (by change 4+[].sum+i < (outside M).card;omega)
  rw [hexShapeTarget L (by omega)] at b
  obtain ⟨g,u,k,A,e,m,r',v'⟩ := b
  change [4]=k::A at e;cases e
  change u=y at r'
  change edgeSize N y (2+i)=edgeSize M d (4+i) at t
  rw [←r'] at t
  rw [Nat.add_sub_cancel,j] at v'
  exact ⟨N,u,g,m,v',t⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem cornerFive (q : Proper 1 M) (o : x ∈ outside M)
    (w : boundaryWord M x=side (n+1) ++ side 0 ++ (side (n+1) ++ side 0 ++ side (n+1))) :
    (orbit (face M) (M.flip x)).card=5 := by
  let A := side n ++ [2]
  let U := pairs n ++ side 0 ++ side (n+1)
  let d := along M x A.length
  have H : A.length=2*(n+1) := by simp [A,len];omega
  have y : d ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have f : six M d := by
    have g := (q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic y)))
    rcases g with t|t
    · obtain ⟨N,⟨b⟩⟩ := Bisect.build q.basic y
      have l : Real6 (n+1) 0 0 (n+1) 0 (n+1) := by
        refine ⟨_,b.i x,b.promote q t,b.rim.mpr o,?_⟩
        have p : ((face M)^(2*(n+1))) x=d := by rw [←H];rfl
        have k : boundaryWord M x=side (n+1+0) ++ (side 0 ++ side (n+1) ++ side 0 ++ side (n+1)) := by
          simpa [List.append_assoc] using w
        rw [b.splitSide o p k];simp only [List.append_assoc]
      have := balance flatReal l;unfold flat at this;omega
    exact t
  have u : boundaryWord M x=A ++ ([3,2,2,2,3] ++ U) := by
    rw [w]
    have j : side (n+1)=A ++ [3] := by rw [endLabel];simp [A,List.append_assoc]
    conv => lhs;lhs;lhs;rw [j]
    unfold U
    rw [←AddHex.triple (Nat.succ_pos n)]
    simp [List.append_assoc,show side 0=[2] from rfl]
  have r : boundaryWord M d=[3,2,2,2,3] ++ (U ++ A) := by
    simpa only [List.append_assoc] using rollWord o u
  have B : Smooth (U ++ A) := by
    simp only [U,A,List.append_assoc]
    exact addPairs _ (addSide _ (addSide _ (addSide _ endTwo)))
  obtain ⟨N,z,g,v,e,t⟩ := preserve4 q y B f r (1+U.length) (by simp [A];omega)
  have R : boundaryWord N z=([2,3,2] ++ U) ++ A := by simp only [e,List.append_assoc]
  let x' := along N z ([2,3,2] ++ U).length
  have a : x' ∈ outside N := orb.mpr (sameCycle_pow_right.mpr (orb.mp v))
  have L : boundaryWord N x'=side n ++ (side 1 ++ (side n ++ side 0) ++ side (n+1)) := by
    have m := rollWord v R
    change boundaryWord N x'=_ at m
    rw [m]
    simp [A,U,List.append_assoc,show side n=2::pairs n from rfl,show side 1=[2,2,3] from rfl]
  have hit := forceZero g a L
  have c := congrArg List.length u
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append] at c
  have z1 : along N z (2+(1+U.length))=x' := by
    apply congrArg (along N z)
    conv => rhs; rw [List.length_append]
    change 2+(1+U.length)=3+U.length;omega
  have z2 : along M d (4+(1+U.length))=x := by
    unfold d;rw [chain,show A.length+(4+(1+U.length))=(outside M).card by rw [c];simp;omega,lap o]
  rw [edgeSize,edgeSize,z1,z2] at t
  exact t.symm.trans hit
theorem cornerRule : endsTogether := by
  rintro (_|n) h ⟨M,x⟩ ⟨q,o,w⟩ t
  · omega
  let d := spot M x (n+1)
  have y : d ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  obtain ⟨N,⟨f⟩⟩ := Bisect.build q.basic y
  change Proper 2 M at q
  change x ∈ outside M at o
  change boundaryWord M x=W (n+1) (n+1) 0 (n+1) at w
  have L := congrArg List.length w
  simp only [W,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  have z : boundaryWord M x=side (n+1+0) ++ (side (n+1) ++ side 0 ++ side (n+1)) := w
  have m := cornerFive (n:=n) (f.promote q t) (f.rim.mpr o) (f.splitSide o rfl z)
  have A : x≠d := powersDistinct o (i:=0) (j:=2*(n+1)) (by omega) (by omega)
  have inn := (interior _ _).mpr (Disk.Output.otherFace q.basic o)
  rw [f.flip _ A (fun e => f.inn (e ▸ o)),←f.liftF,f.changed inn] at m
  have p := q.sizes _ inn
  change (orbit (face M) (M.flip x)).card=5
  split at m <;> omega
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x : D M} {j k r t u v : ℕ}
theorem flatSix (h : Proper 0 M) (o : x ∈ outside M) : six M x := by
  have m := (interior _ _).mpr (Disk.Output.otherFace h.basic o)
  rcases h.sizes _ m with e|e
  · have f := card_pos.mpr (show ((inside M).filter (fun F => F.card=5)).Nonempty from
      ⟨_,mem_filter.mpr ⟨m,e⟩⟩)
    rw [h.count] at f;omega
  exact e
theorem pentZero (h : Proper 1 M) (o : x ∈ outside M) (w : boundaryWord M x=[2,2,2,2,2]) :
    (orbit (face M) (M.flip x)).card=5 := by
  have l := congrArg List.length w
  simp [boundaryWord] at l
  have t (y : D M) (b : y ∈ outside M) : degree M y=2 := by
    obtain ⟨i,r,rfl⟩ := enumerate o b
    have e := atWord x i r
    rw [w] at e
    have z : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases z with j|j|j|j|j <;> subst i <;> exact Option.some.inj e.symm
  have f : orbit (face M) (M.flip x) ⊆ (outside M).image M.flip := by
    intro z hz
    obtain ⟨i,rfl⟩ := (orb.mp hz).exists_nat_pow_eq
    clear hz
    induction i with
    | zero => exact mem_image.mpr ⟨x,o,by simp⟩
    | succ i ih =>
      obtain ⟨y,a,e⟩ := mem_image.mp ih
      let d := (face M)⁻¹ y
      have m : face M d=y := Equiv.apply_symm_apply _ _
      have r : d ∈ outside M := orb.mpr (sameCycle_apply_right.mp (by rw [m];exact orb.mp a))
      refine mem_image.mpr ⟨d,r,?_⟩
      rw [pow_succ',mul_apply,←e,←m]
      symm
      change M.turn (M.flip (M.flip (face M d)))=_
      rw [h.basic.inv]
      exact (h.basic.ofTwo (by rw [m];exact t y a) (tailFlip d).symm (h.basic.move _)).1
  have z := (card_le_card f).trans card_image_le
  have v := h.sizes _ ((interior _ _).mpr (Disk.Output.otherFace h.basic o))
  omega
def PentStart (j k r t u v : ℕ) (z : Mark) :=
  Proper 1 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (side (j+k) ++ (side r ++ side t ++ side u ++ side v)) ∧ (orbit (face z.map) (z.map.flip z.dart)).card=5
def SixTarget (j k r t u v : ℕ) (z : Mark) :=
  Proper 0 z.map ∧ z.dart ∈ outside z.map ∧
  At z.map z.dart j (side j ++ side k ++ (side r ++ side t ++ side u ++ side v))
theorem allowedSix {z : Mark} (g : SixTarget j k r t u v z)
    : Six 0 z := by
  obtain ⟨h,o,r⟩ := g
  have hex := flatSix h o
  obtain ⟨x,_,m,w⟩ := r
  have l := congrArg List.length w
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len] at l
  have v : ∃ w, boundaryWord z.map x=side j ++ (2::2::w) := by
    rw [w];cases k <;> simp [side,List.replicate_succ,List.append_assoc]
  obtain ⟨_,v⟩ := v
  have f := atWord x (2*j+1) (by omega)
  have tt := atWord x (2*j+1+1) (by omega)
  rw [v,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply,m] at f
  rw [v,List.getElem?_append_right (by rw [len];omega),len,Nat.add_sub_cancel_left,
    pow_succ',mul_apply,pow_succ',mul_apply,m] at tt
  exact ⟨h,o,hex,by omega,(Option.some.inj f.symm),.inr (Option.some.inj tt.symm)⟩
theorem raiseFive {z : Mark} (h : PentStart j k r t u v z) : ∃ y, SixTarget j k r t u v y ∧ Link z y := by
  obtain ⟨g,o,w,t⟩ := h
  obtain ⟨N,⟨s⟩⟩ := Bisect.build g.basic o
  exact ⟨⟨N,s.i z.dart⟩,⟨s.promote g t,s.mark,(iffAny s).mp w⟩,s,rfl⟩
theorem lowerSix {z : Mark} (h : SixTarget j k r t u v z)
    : ∃ x, PentStart j k r t u v x ∧ Link x z := by
  obtain ⟨x,⟨g,o,t,_⟩,s,m⟩ := Bisect.back _ (allowedSix h)
  have v := h.2.2
  rw [←m] at v
  exact ⟨x,⟨g,o,(iffAny s).mpr v,t⟩,s,m⟩
abbrev H6 (j k r t u v : ℕ) := MarkedClasses (Plain 0 (side j ++ side k ++ (side r ++ side t ++ side u ++ side v)))
noncomputable def splitAt5 :
    MarkedClasses (PentStart j k r t u v) ≃ H6 j k r t u v := by
  have e : MarkedClasses (PentStart j k r t u v) ≃ MarkedClasses (SixTarget j k r t u v) :=
    correspond Link (fun _ => raiseFive) (fun _ h => lowerSix h) (fun h g => markedCompat h g)
  refine e.trans ?_
  symm
  apply moveMark (2*j)
  · rintro ⟨M,x⟩ ⟨h,o,v⟩
    exact ⟨h,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),x,o,rfl,v⟩
  · rintro ⟨M,x⟩ ⟨h,_,y,o,m,v⟩
    exact ⟨⟨M,y⟩,⟨h,o,v⟩,congrArg (Mark.mk M) m⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {j r s t : ℕ}
def UniqueClass (X : Type) := Nonempty X ∧ Subsingleton X
theorem carry {X Y : Type} (f : X ≃ Y) (g : UniqueClass Y) : UniqueClass X :=
  ⟨⟨f.symm g.1.some⟩,⟨fun _ _ => f.injective (g.2.elim _ _)⟩⟩
def HexUnique := ∀ a b c d e f, flat a b c d e f → UniqueClass (H6 a b c d e f)
def V (a b c d e : ℕ) := side a ++ (side b ++ side c ++ side d ++ side e)
theorem hitEq (q : Proper 1 M) (o : x ∈ outside M) (w : boundaryWord M x=V a b c r s)
    (g : ¬Clear M x a) : ∃ i, i ≤ a ∧ struck M x i ∧ flat i (a-i) b c r s := by
  unfold Clear at g;push Not at g
  obtain ⟨i,h,k⟩ := g
  have y : along M x (2*i) ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have t := (q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic y))).resolve_right k
  obtain ⟨N,⟨f⟩⟩ := Bisect.build q.basic y
  refine ⟨i,h,t,balance flatReal ?_⟩
  refine ⟨_,f.i x,f.promote q t,f.rim.mpr o,?_⟩
  have z : boundaryWord M x=side (i+(a-i)) ++ (side b ++ side c ++ side r ++ side s) := by
    rw [Nat.add_sub_of_le h];exact w
  rw [f.splitSide o rfl z];simp only [List.append_assoc]
theorem eqPent (H : HexUnique) (F : flat j k b c r s)
    (g : ∀ (M : MapData) (x : D M), Proper 1 M → x ∈ outside M →
      boundaryWord M x=V (j+k) b c r s → struck M x j) :
    UniqueClass (P5 (j+k) b c r s) := by
  have f : MarkedClasses (Plain 1 (V (j+k) b c r s)) ≃ MarkedClasses (PentStart j k b c r s) := by
    apply moveMark (2*j)
    · rintro ⟨M,x⟩ ⟨q,o,w⟩
      exact ⟨q,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),⟨x,o,rfl,w⟩,g M x q o w⟩
    · rintro ⟨M,x⟩ ⟨q,_,⟨y,o,m,w⟩,_⟩
      exact ⟨⟨M,y⟩,⟨q,o,w⟩,congrArg (Mark.mk M) m⟩
  simpa only [P5,V,List.append_assoc] using carry (f.trans splitAt5) (H _ _ _ _ _ _ F)
theorem pentStep (H : HexUnique) (h : Conditions a b c r s) (B : 0 < b) (S : 0 < s)
    (ih : Conditions (a+1) (b-1) c r (s-1) → UniqueClass (P5 (a+1) (b-1) c r (s-1))) :
    UniqueClass (P5 a b c r s) := by
  unfold Conditions at h
  by_cases e : a=c+r
  · let j := b+c-s
    let k := a-j
    have L : j+k=a := by unfold k j;omega
    have f : flat j k b c r s := by unfold flat;omega
    rw [←L]
    apply eqPent H f
    intro M x q o w
    rw [L] at w
    by_cases m : Clear M x a
    · have w' : boundaryWord M x=side a ++ (side (b-1+1) ++ (side c ++ side r) ++ side (s-1+1)) := by
        simpa only [Nat.sub_add_cancel B,Nat.sub_add_cancel S,V,List.append_assoc] using w
      obtain ⟨N,y,g,u,t⟩ := deleteSide (n:=2) (v:=side c ++ side r)
        ⟨[c,r],rfl,by simp⟩ q o w' m
      have d := pentIneq (a:=a+1) (b:=b-1) (c:=c) (d:=r) (e:=s-1)
        ⟨N,y,g,u,by simpa only [List.append_assoc] using t⟩
      omega
    obtain ⟨i,_,g,t⟩ := hitEq q o w m
    unfold flat at t f
    rwa [show j=i by omega]
  have G : Plain 1 (V a b c r s)=ClearWord 1 a (side b ++ side c ++ side r ++ side s) := by
    funext z;apply propext;refine ⟨fun l => ⟨l,?_⟩,fun l => l.1⟩
    by_contra m
    obtain ⟨i,z,_,f⟩ := hitEq l.1 l.2.1 l.2.2 m
    unfold flat at f;omega
  have E := oneSideEquiv 1 (s-1) a (b-1) (n:=2) (v:=side c ++ side r) ⟨[c,r],rfl,by simp⟩
  have y : P5 a b c r s ≃ P5 (a+1) (b-1) c r (s-1) := by
    have D : MarkedClasses (Plain 1 (V a b c r s)) ≃ P5 (a+1) (b-1) c r (s-1) := by
      rw [G]
      simpa only [P5,Nat.sub_add_cancel B,Nat.sub_add_cancel S,List.append_assoc] using E
    simpa only [P5,V,List.append_assoc] using D
  exact carry y (ih (by unfold Conditions;omega))
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {r s : ℕ}
theorem rotate5 (h : UniqueClass (P5 b c r s a)) : UniqueClass (P5 a b c r s) := by
  refine carry ?_ h
  simpa only [P5,List.append_assoc] using rotateClasses 1 (side a) (side b ++ side c ++ side r ++ side s)
theorem pentagonLaw (H : HexUnique) : PentUnique := by
  intro a b c d e h
  change UniqueClass (P5 a b c d e)
  generalize m : a+b+c+d+e=n
  induction n using Nat.strong_induction_on generalizing a b c d e with
  | h n ih =>
    have step (p q r s t : ℕ) (B : 0 < q ∧ 0 < t) (L : p+q+r+s+t=n)
        (w : Conditions p q r s t) : UniqueClass (P5 p q r s t) :=
      pentStep H w B.1 B.2 (fun v => ih _ (by omega : p+1+(q-1)+r+s+(t-1) < n) _ _ _ _ _ v rfl)
    unfold Conditions at h
    by_cases z : n=0
    · have A : a=0 := by omega
      have B : b=0 := by omega
      have C : c=0 := by omega
      have D : d=0 := by omega
      have E : e=0 := by omega
      subst a b c d e
      exact eqPent (j:=0) (k:=0) H (by unfold flat;omega) fun _ _ q o w => pentZero q o w
    have T : (0 < b ∧ 0 < e) ∨ (0 < c ∧ 0 < a) ∨ (0 < d ∧ 0 < b) ∨ (0 < e ∧ 0 < c) ∨ (0 < a ∧ 0 < d) := by omega
    rcases T with t|t|t|t|t
    · exact step a b c d e t m h
    · exact rotate5 (step b c d e a t (by omega) (by unfold Conditions;omega))
    · exact rotate5 (rotate5 (step c d e a b t (by omega) (by unfold Conditions;omega)))
    · exact rotate5 (rotate5 (rotate5 (step d e a b c t (by omega) (by unfold Conditions;omega))))
    · exact rotate5 (rotate5 (rotate5 (rotate5 (step e a b c d t (by omega) (by unfold Conditions;omega)))))
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {r s t : ℕ}
def Ladder := ∀ a, UniqueClass (H6 a 0 0 a 0 0)
theorem rotate6 (h : UniqueClass (H6 b c r s t a)) : UniqueClass (H6 a b c r s t) := by
  refine carry ?_ h
  simpa only [H6,List.append_assoc] using rotateClasses 0 (side a) (side b ++ side c ++ side r ++ side s ++ side t)
theorem hexStep (B : 0 < b) (T : 0 < t) (h : UniqueClass (H6 (a+1) (b-1) c r s (t-1))) :
    UniqueClass (H6 a b c r s t) := by
  have G : Plain 0 (side a ++ (side b ++ (side c ++ side r ++ side s) ++ side t))=
      ClearWord 0 a (side b ++ (side c ++ side r ++ side s) ++ side t) := by
    funext z;apply propext
    exact ⟨fun l => ⟨l,fun _ _ => flatSix l.1 (orb.mpr (sameCycle_pow_right.mpr (orb.mp l.2.1)))⟩,
      fun l => l.1⟩
  have E := oneSideEquiv 0 (t-1) a (b-1) (n:=3) (v:=side c ++ side r ++ side s) ⟨[c,r,s],rfl,by simp⟩
  rw [Nat.sub_add_cancel B,Nat.sub_add_cancel T,←G] at E
  refine carry ?_ h
  simpa only [H6,List.append_assoc] using E
theorem hexagonLaw (L : Ladder) : HexUnique := by
  intro a b c d e f h
  generalize m : a+b+c+d+e+f=n
  induction n using Nat.strong_induction_on generalizing a b c d e f with
  | h n ih =>
    have step (p q r s t u : ℕ) (B : 0 < q ∧ 0 < u) (w : p+q+r+s+t+u=n)
        (g : flat p q r s t u) : UniqueClass (H6 p q r s t u) := by
      unfold flat at g
      exact hexStep B.1 B.2 (ih _ (by omega : p+1+(q-1)+r+s+t+(u-1) < n) _ _ _ _ _ _ (by unfold flat;omega) rfl)
    unfold flat at h
    by_cases T : (0 < b ∧ 0 < f) ∨ (0 < c ∧ 0 < a) ∨ (0 < d ∧ 0 < b) ∨ (0 < e ∧ 0 < c) ∨ (0 < f ∧ 0 < d) ∨ (0 < a ∧ 0 < e)
    · rcases T with t|t|t|t|t|t
      · exact step a b c d e f t m h
      · exact rotate6 (step b c d e f a t (by omega) (by unfold flat;omega))
      · exact rotate6 (rotate6 (step c d e f a b t (by omega) (by unfold flat;omega)))
      · exact rotate6 (rotate6 (rotate6 (step d e f a b c t (by omega) (by unfold flat;omega))))
      · exact rotate6 (rotate6 (rotate6 (rotate6 (step e f a b c d t (by omega) (by unfold flat;omega)))))
      · exact rotate6 (rotate6 (rotate6 (rotate6 (rotate6 (step f a b c d e t (by omega) (by unfold flat;omega))))))
    have E : (b=0 ∧ c=0 ∧ d=a ∧ e=0 ∧ f=0) ∨ (a=0 ∧ c=0 ∧ d=0 ∧ e=b ∧ f=0) ∨
        (a=0 ∧ b=0 ∧ d=0 ∧ e=0 ∧ f=c) := by omega
    rcases E with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
    · apply L
    · apply rotate6;apply L
    · apply rotate6;apply rotate6;apply L
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {N : MapData} {y : D N}
def head5 (v : List ℕ) := 3::2::2::2::2::3::v
abbrev WC (p : ℕ) (v : List ℕ) := MarkedClasses (Plain p v)
theorem longRestore (r : Records p d 5 [] y) (b : boundaryWord N y=2::2::v) :
    d ∈ outside M ∧ boundaryWord M d=head5 v := by
  cases r with
  | last w X =>
    have m := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at m
    have l := congrArg List.length b
    simp only [boundaryWord,List.length_map,List.length_range,List.length_cons] at l
    have a : (outside M).card=1+v.length+5 := by omega
    have t : readAt (levels M X.frame.y) 1 v.length=v := by
      rw [X.word,replacement,fullRead,a,splitRead _ 0 (1+v.length) 5,Nat.add_sub_cancel,
        List.take_append_of_le_length (by simp [readAt]),
        List.take_of_length_le (by simp [readAt]),splitRead _ 0 1 v.length,Nat.zero_add,oneRead] at b
      exact (List.cons.inj (List.cons.inj b).2).2
    have u : readAt (levels M d) (1+5) v.length=v := by
      refine Eq.trans (equalRead ?_) t
      intro i _
      have f : X.frame.y=along M d 5 := w.end_eq X
      rw [levels,levels,f,chain,Nat.add_assoc,Nat.add_left_comm 1 5 i]
    have e : levels M d (0+5)=3 := w.right
    have f : levels M d 0=3 := w.left
    refine ⟨w.outer,?_⟩
    rw [fullRead,show (outside M).card=1+5+v.length by omega,splitRead,splitRead,Nat.zero_add,Nat.zero_add,
      u,oneRead,f,pieceRead (j:=0) (a:=2) (by decide) e (fun i h l => w.mid i h l)]
    rfl
theorem longExist (q : Proper p M) (o : x ∈ outside M) (e : boundaryWord M x=2::2::v) :
    Nonempty (WC p (head5 v)) := by
  have l := congrArg List.length e
  simp only [boundaryWord,List.length_map,List.length_range,List.length_cons] at l
  have g : 1 < (outside M).card := by omega
  have h : (AddHex.path o g).block 0 := by
    have a := atWord x 0 (by omega)
    have b := atWord x 1 g
    rw [e] at a b
    exact ⟨Option.some.inj a.symm,Option.some.inj b.symm,by intros;omega⟩
  obtain ⟨N,y,m,_,⟨i,L,f,r⟩,_⟩ :=
    inverseRow q o g (k:=5) (q:=0) (ks:=[]) (by decide) (by decide) rfl h rfl
  change [5]=i::L at f
  cases f
  obtain ⟨u,w⟩ := longRestore (v:=v) r e
  exact ⟨Quot.mk _ ⟨⟨N,y⟩,m,u,w⟩⟩
theorem trimRecord (q : Proper p M) (o : d ∈ outside M)
    (e : boundaryWord M d=head5 v) (s : Smooth v) :
    ∃ z : Subtype (Plain p (2::2::v)), Records p d 5 [] z.val.dart := by
  obtain ⟨w,r,l⟩ := decodeWord (k:=5) (v:=v) (by decide) o e
  obtain ⟨a,b⟩ := slotLimit q w
  have g := guardSmooth o e (addTwo (addTwo (addTwo (addPair s))))
  obtain ⟨X⟩ := w.cut q (by decide) g (by omega)
  have t : boundaryWord X.K.small X.frame.mark=2::2::v := by
    have j : readAt (levels M X.frame.y) 1 v.length=v := by
      refine Eq.trans (equalRead ?_) r
      intro i _
      have f : X.frame.y=along M d 5 := w.end_eq X
      rw [levels,levels,f,chain,Nat.add_assoc]
    have m : (outside M).card=1+v.length+5 := by omega
    rw [X.word,replacement,fullRead,m,splitRead _ 0 (1+v.length) 5,Nat.add_sub_cancel,
      List.take_append_of_le_length (by simp [readAt]),
      List.take_of_length_le (by simp [readAt]),splitRead _ 0 1 v.length,Nat.zero_add,j,oneRead]
    rfl
  exact ⟨⟨⟨_,X.frame.mark⟩,X.proper,X.marked,t⟩,.last w X⟩
theorem longUnique (s : Smooth v) (H : UniqueClass (WC p (2::2::v))) : UniqueClass (WC p (head5 v)) := by
  constructor
  · obtain ⟨z⟩ := H.1
    refine Quot.inductionOn z ?_
    rintro ⟨⟨M,x⟩,q,o,t⟩;exact longExist q o t
  constructor;intro x y
  refine Quot.inductionOn x fun a => Quot.inductionOn y fun b => ?_
  obtain ⟨z,r⟩ := trimRecord a.property.1 a.property.2.1 a.property.2.2 s
  obtain ⟨w,t⟩ := trimRecord b.property.1 b.property.2.1 b.property.2.2 s
  exact Quot.sound (r:=rel _) (a:=a) (b:=b) (reflectRow r t ((classesEq z w).mp (H.2.elim _ _)))
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def Seed := UniqueClass (H6 0 0 0 0 0 0)
theorem ladderLaw (B : Seed) : Ladder := by
  suffices g : ∀ n, UniqueClass (H6 0 0 n 0 0 n) from fun n => rotate6 (g n)
  intro n;induction n with
  | zero => exact B
  | succ n ih =>
    let v := tailWord n n [2,2]
    have g : UniqueClass (WC 0 (2::2::v)) := by
      refine carry ?_ ih
      have R := rotateClasses 0 ([2,2] ++ pairs n ++ [2,2] ++ side n) [2]
      simpa [WC,H6,v,tailWord,List.append_assoc,show side 0=[2] from rfl,show side n=2::pairs n from rfl] using R
    have e := longUnique (smoothTail (n:=2) (v:=[2,2]) ⟨[0,0],rfl,rfl⟩) g
    refine carry ?_ e
    have l : side 0 ++ side 0 ++ (side (n+1) ++ side 0 ++ side 0 ++ side (n+1)) =
        (2::2::2::2::3::v) ++ [3] := by
      conv => lhs;rhs;rhs;rw [endLabel]
      rw [←AddHex.triple (Nat.succ_pos n)]
      simp [v,tailWord,List.append_assoc,show side 0=[2] from rfl]
    unfold H6
    rw [l]
    exact rotateClasses 0 (2::2::2::2::3::v) [3]
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
namespace Polygon
def fl (i : Fin 12) : Fin 12 := ⟨(i.val+6)%12,by omega⟩
def tu (i : Fin 12) : Fin 12 :=
  if i.val < 6 then ⟨(i.val+5)%6+6,by omega⟩ else ⟨(i.val+1)%6,by omega⟩
abbrev hex : MapData where
  size := 12
  flip := ⟨fl,fl,by unfold Function.LeftInverse;decide,by unfold Function.RightInverse Function.LeftInverse;decide⟩
  turn := ⟨tu,tu,by unfold Function.LeftInverse;decide,by unfold Function.RightInverse Function.LeftInverse;decide⟩
  root := 0
def vtx (i : Fin 12) := if i.val < 6 then i.val else (i.val+1)%6
def half (i : Fin 12) := i.val/6
theorem cycles (r : Equiv.Perm (Fin 12)) (u : Fin 12 → ℕ)
    (a : ∀ i, u (r i)=u i)
    (b : ∀ i j, u i=u j → ∃ k : Fin 6, (r^k.val) i=j) (i j : Fin 12) :
    r.SameCycle i j ↔ u i=u j := by
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',mul_apply,a];exact ih (sameCycle_pow_right.mpr SameCycle.rfl)
  intro h
  obtain ⟨k,rfl⟩ := b i j h
  exact sameCycle_pow_right.mpr SameCycle.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem vt (i j : Fin 12) : hex.turn.SameCycle i j ↔ vtx i=vtx j :=
  cycles hex.turn vtx (by decide) (by decide) i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem fc (i j : Fin 12) : (face hex).SameCycle i j ↔ half i=half j :=
  cycles (face hex) half (by decide) (by decide) i j
end Polygon
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
namespace Polygon
open Relation Surgery
def fiber (u : Fin 12 → ℕ) (i : Fin 12) := univ.filter fun j => u i=u j
theorem vo : orbit hex.turn=fiber vtx := by
  funext i;ext j;rw [orb,vt];simp [fiber]
theorem fo : orbit (face hex)=fiber half := by
  funext i;ext j;rw [orb,fc];simp [fiber]
theorem reachStep (i : D hex) : ReflTransGen (adjacent hex) i (face hex i) :=
  (ReflTransGen.single (show adjacent hex i (hex.flip i) from .inr rfl)).tail (.inl (step _ _))
theorem reachHalf (i j : D hex) (e : half i=half j) : ReflTransGen (adjacent hex) i j := by
  obtain ⟨k,rfl⟩ := ((fc i j).mpr e).exists_nat_pow_eq
  clear e
  induction k with
  | zero => exact .refl
  | succ k ih => rw [pow_succ',mul_apply];exact ih.trans (reachStep _)
theorem hexConn : Connected hex := by
  have g : ∀ i j : Fin 12, half i=half j ∨ half (fl i)=half j := by decide
  intro i j
  rcases g i j with a|a
  · exact reachHalf _ _ a
  exact (ReflTransGen.single (show adjacent hex i (hex.flip i) from .inr rfl)).trans (reachHalf _ _ a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deg2 (i : D hex) : degree hex i=2 := by
  unfold degree;rw [vo];exact (by decide : ∀ i : Fin 12, (fiber vtx i).card=2) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem properHex : Proper 0 hex := by
  refine ⟨⟨?_,?_,?_,?_,fun i => .inr (deg2 i)⟩,hexConn,?_,?_,?_,?_⟩
  · change ∀ i : Fin 12, fl (fl i)=i;decide
  · intro i;rw [vt];exact (by decide : ∀ i, vtx i≠vtx (fl i)) i
  · intro i j;rw [vt,vt]
    exact (by decide : ∀ i j, vtx i=vtx j → vtx (fl i)=vtx (fl j) → i=j) i j
  · intro i j;rw [fc,vt]
    exact (by decide : ∀ i j, half i=half j → vtx i=vtx j → i=j) i j
  · unfold Euler orbits;rw [vo,fo];decide
  · intro i;refine .inr ⟨deg2 i,?_⟩
    have g : ∀ i : Fin 12, ∃ j, half 0=half j ∧ vtx i=vtx j := by decide
    obtain ⟨j,h,v⟩ := g i
    exact ⟨j,orb.mpr ((fc _ _).mpr h),(vt _ _).mpr v⟩
  · intro F h
    obtain ⟨z,_,rfl⟩ := mem_image.mp (mem_erase.mp h).2
    rw [fo];exact .inr ((by decide : ∀ i : Fin 12, (fiber half i).card=6) z)
  · unfold inside outside orbits;rw [fo];decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem existsHex : Nonempty (H6 0 0 0 0 0 0) := by
  refine ⟨Quot.mk _ ⟨⟨hex,hex.root⟩,properHex,orb.mpr SameCycle.rfl,?_⟩⟩
  change boundaryWord hex hex.root=[2,2,2,2,2,2]
  have c : (outside hex).card=6 := by unfold outside;rw [fo];decide
  simp [boundaryWord,c,deg2,List.range_succ]
end Polygon
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
namespace Polygon
def send (x : D M) (i : Fin 12) : D M :=
  if i.val < 6 then along M x (i.val%6) else M.flip (along M x (i.val%6))
theorem isoHex (q : Proper 0 M) (o : x ∈ outside M) (w : boundaryWord M x=[2,2,2,2,2,2]) :
    SameMarked hex M hex.root x := by
  have L := congrArg List.length w
  simp [boundaryWord] at L
  have lap6 : along M x 6=x := L ▸ lap o
  have d (i : ℕ) (l : i<6) : degree M (along M x i)=2 := by
    have e := atWord x i (by omega)
    rw [w] at e
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with a|a|a|a|a|a <;>
      subst i <;> exact Option.some.inj e.symm
  have out (i : ℕ) : along M x i ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have nxt (i : ℕ) (l : i<6) : face M (along M x i)=along M x ((i+1)%6) := by
    change face M (((face M)^i) x)=_
    rw [←mul_apply,←pow_succ']
    by_cases h : i+1<6
    · rw [Nat.mod_eq_of_lt h];rfl
    rw [show i+1=6 by omega];exact lap6
  have f (i : Fin 12) : send x (fl i)=M.flip (send x i) := by
    have A : (fl i).val%6=i.val%6 := (by decide : ∀ i,(fl i).val%6=i.val%6) i
    have B : (fl i).val<6 ↔ ¬i.val<6 := (by decide : ∀ i,(fl i).val<6 ↔ ¬i.val<6) i
    simp only [send,A,B]
    split <;> simp_all only [not_false_eq_true,ite_true,q.basic.inv,not_not]
  have g (i : Fin 12) : send x (tu i)=M.turn (send x i) := by
    unfold send
    by_cases h : i.val<6
    · have a := (by decide : ∀ i, i.val<6 → ¬(tu i).val<6 ∧ ((tu i).val%6+1)%6=i.val%6) i h
      rw [if_neg a.1,if_pos h]
      have m := nxt ((tu i).val%6) (by omega)
      rw [a.2] at m
      have z := q.basic.ofTwo (d (i.val%6) (by omega)) (y:=M.flip (along M x ((tu i).val%6)))
        (by rw [←m];exact (tailFlip _).symm) (by rw [←m];exact q.basic.move _)
      exact z.1.symm
    have a := (by decide : ∀ i, ¬i.val<6 → (tu i).val<6 ∧ (tu i).val%6=(i.val%6+1)%6) i h
    rw [if_pos a.1,if_neg h,a.2]
    exact (nxt (i.val%6) (by omega)).symm
  have inj : Function.Injective (send x) := by
    have e (i j : Fin 12) (h : along M x (i.val%6)=along M x (j.val%6)) : i.val%6=j.val%6 :=
      le_antisymm (le_of_not_gt fun t => powersDistinct o (by omega) t h.symm)
        (le_of_not_gt fun t => powersDistinct o (by omega) t h)
    intro i j t
    unfold send at t
    split at t <;> split at t
    · have := e _ _ t;apply Fin.ext;omega
    · exact (Disk.Output.otherFace q.basic (out _) (t ▸ out _)).elim
    · exact (Disk.Output.otherFace q.basic (out _) (t.symm ▸ out _)).elim
    · have := e _ _ (M.flip.injective t);apply Fin.ext;omega
  have sur : Function.Surjective (send x) := by
    intro y
    have walk := q.conn x y
    induction walk with
    | refl => exact ⟨0,rfl⟩
    | @tail a b _ h ih =>
      obtain ⟨i,rfl⟩ := ih
      rcases h with r|rfl
      · by_cases t : send x i=b
        · exact ⟨i,t⟩
        have p : degree M (send x i)=2 := by
          unfold send;split
          · exact d _ (by omega)
          rw [deg_eq (tailFlip _),nxt _ (by omega)];exact d _ (by omega)
        exact ⟨tu i,(g i).trans (q.basic.ofTwo p r t).1⟩
      exact ⟨fl i,f i⟩
  exact ⟨Equiv.ofBijective (send x) ⟨inj,sur⟩,f,g,rfl⟩
theorem singleHex : Seed := by
  refine ⟨existsHex,?_⟩
  let P := Plain 0 [2,2,2,2,2,2]
  let base : Subtype P := ⟨⟨hex,hex.root⟩,properHex,orb.mpr SameCycle.rfl,by
    change boundaryWord hex hex.root=_
    have c : (outside hex).card=6 := by unfold outside;rw [fo];decide
    simp [boundaryWord,c,deg2,List.range_succ]⟩
  have all (z : MarkedClasses P) : Quot.mk (rel P) base=z := by
    refine Quot.inductionOn z ?_
    rintro ⟨⟨M,x⟩,q,o,w⟩
    exact Quot.sound (r:=rel P) (a:=base) (b:=⟨⟨M,x⟩,q,o,w⟩) (isoHex q o w)
  exact ⟨fun x y => (all x).symm.trans (all y)⟩
end Polygon
theorem sixClassification : HexUnique := hexagonLaw (ladderLaw Polygon.singleHex)
theorem fiveClassification : PentUnique := pentagonLaw sixClassification
theorem stopClassification : Signatures := signatures fiveClassification cornerRule
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {j s : ℕ}
noncomputable def eitherPair (g : 0 < s) (L : a+b < s) :
    Q4 a b s s ≃ Q4 a b (s-1) (s-1) := by
  by_cases A : 0 < a
  · exact paired A L
  have : a=0 := by omega
  subst a
  by_cases B : b=0
  · subst b;exact nilIso _ _ (zeros4 _ _) (zeros4 _ _)
  have e : Q4 0 b s s ≃ Q4 1 (b-1) s (s-1) :=
    peelA (by omega) g (forced flatReal pentReal (by omega))
  have r := peelB (a:=1) (b:=b-1) (c:=s) (d':=s-1) (by omega) g
    (forced flatReal pentReal (by omega))
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at r
  exact e.trans r
abbrev Rooted4 (j k : ℕ) := Q4 j k (j+k) (j+k)
noncomputable def lowerBoth (j k : ℕ) :
    Rooted4 (j+1) (k+1) ≃ Fin (j+1+(k+1)) ⊕ Rooted4 j k := by
  let n := j+1+(k+1)
  let e := (stopClassification.early (j+1) (k+1) (by omega) (by omega)).some
  let f := (stopClassification.late (j+1) (k+1) (by omega) (by omega)).some
  refine (insidePair (j:=j+1) (k:=k+1) (n:=n) (by omega) (by omega) (by omega)).trans
    (Equiv.sumCongr ((Equiv.sumCongr e f).trans (finSumFinEquiv.trans (finCongr (by omega)))) ?_)
  have u := (eitherPair (a:=j) (b:=k) (s:=n) (by omega) (by omega)).trans
    (eitherPair (s:=n-1) (by omega) (by omega))
  rw [show n-1-1=j+k by omega] at u;exact u
noncomputable def switchSites : ∀ j k, Rooted4 j k ≃ Rooted4 k j
  | 0,k => by simpa [Rooted4] using lastFirst 0 k k k
  | j+1,0 => by simpa [Rooted4] using spin (j+1) 0 (j+1) (j+1)
  | j+1,k+1 => (lowerBoth j k).trans ((Equiv.sumCongr (finCongr (by omega))
      (switchSites j k)).trans (lowerBoth k j).symm)
noncomputable def identify (h : 0 < j+k) : MarkedClasses (TriAt j k) ≃ Rooted4 j k := by
  simpa only [Rooted4,quad,Q4,W,List.append_assoc] using plainSite h
theorem allQuad (j k : ℕ) :
    Finite (Rooted4 j k) ∧ Nat.card (Rooted4 j k)=((j+k+1)*(j+k+2)+2*j*k)/6 := by
  have g (u v : ℕ) (m : v ≤ u) :
      Finite (Rooted4 u v) ∧ Nat.card (Rooted4 u v)=((u+v+1)*(u+v+2)+2*u*v)/6 := by
    have r := orientedCount actualRows (stopNow stopClassification) (u+v) v (by omega)
    unfold full count at r;rw [Nat.add_sub_cancel,mul_assoc 2 v u,mul_comm v u,←mul_assoc 2 u v] at r
    exact r
  rcases le_total k j with m|m
  · exact g _ _ m
  obtain ⟨q,t⟩ := g _ _ m
  refine ⟨Finite.of_equiv _ (switchSites j k).symm,?_⟩
  rw [Nat.card_congr (switchSites j k),t,add_comm k j,mul_assoc 2 k j,mul_comm k j,←mul_assoc 2 j k]
theorem allMarked (j k : ℕ) (h : 0 < j+k) :
    Finite (MarkedClasses (TriAt j k)) ∧
    Nat.card (MarkedClasses (TriAt j k))=((j+k+1)*(j+k+2)+2*j*k)/6 := by
  have f := (allQuad j k).1
  exact ⟨Finite.of_equiv _ (identify h).symm,(Nat.card_congr (identify h)).trans (allQuad j k).2⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem reversed (n : ℕ) : (pairs n).reverse=revPairs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairSucc,List.reverse_append,ih]
    simp [revPairs,List.replicate_succ]
theorem sideMirror (n : ℕ) : side n ++ [2,2]=[2,2] ++ (side n).reverse := by
  have e : side n=[2] ++ pairs n := rfl
  rw [e,List.reverse_append,reversed,show [2,2]=[2] ++ [2] from rfl]
  simp only [List.reverse_singleton,List.append_assoc]
  rw [←List.append_assoc ( [2] : List ℕ) (revPairs n),AddHex.switch]
  simp only [List.append_assoc]
theorem orient (h : IsPatch (boundary n) M) (hn : 0 < n) : ∃ x ∈ outside M, boundaryWord M x=boundary n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,x,o,r|r⟩ := h
  · exact ⟨x,o,r⟩
  have f : boundary n ++ [2,2]=[2,2] ++ (boundary n).reverse := by
    simp only [boundary,List.reverse_append,List.append_assoc]
    rw [sideMirror,←List.append_assoc (side n) [2,2],sideMirror,
      List.append_assoc [2,2],←List.append_assoc (side n) [2,2],sideMirror]
    simp only [List.append_assoc]
  obtain ⟨u,e⟩ : ∃ u, boundary n=[2,2] ++ u := by
    cases n with
    | zero => omega
    | succ n => simp [boundary,side,List.replicate_succ]
  rw [e,List.append_assoc] at f
  have t := List.append_cancel_left f
  rw [e,←t] at r
  exact ⟨_,orb.mpr (sameCycle_pow_right.mpr (orb.mp o)),(rollWord o r).trans e.symm⟩
theorem cycleWord (o : x ∈ outside M) (w : boundaryWord M x=boundary n) :
    boundaryWord M (along M x (2*n+1))=boundary n := by
  have t := rollWord (u:=side n) (v:=side n ++ side n) o (by simpa [boundary,List.append_assoc] using w)
  rw [len] at t;exact t
theorem relocate (o : x ∈ outside M) (w : boundaryWord M x=boundary n) (r : d ∈ outside M) :
    ∃ y ∈ outside M, boundaryWord M y=boundary n ∧ ∃ i, i≤2*n ∧ along M y i=d := by
  obtain ⟨i,l,e⟩ := enumerate o r
  have g := congrArg List.length w
  simp only [boundaryWord,boundary,List.length_map,List.length_range,List.length_append,len] at g
  by_cases b : i≤2*n
  · exact ⟨x,o,w,i,b,e⟩
  let y := along M x (2*n+1)
  have a : y ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have t := cycleWord o w
  by_cases j : i≤2*n+1+2*n
  · refine ⟨y,a,t,i-(2*n+1),by omega,?_⟩
    unfold y;rw [chain,Nat.add_sub_of_le (by omega : 2*n+1 ≤ i),e]
  refine ⟨_,orb.mpr (sameCycle_pow_right.mpr (orb.mp a)),cycleWord a t,i-(2*n+1+ (2*n+1)),by omega,?_⟩
  unfold y
  change along M (along M (along M x (2*n+1)) (2*n+1)) _=d
  rw [chain,chain,←Nat.add_assoc,Nat.add_sub_of_le (by omega : 2*n+1+(2*n+1) ≤ i),e]
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem represent (q : IsPatch (boundary n) M) (h : 0 < n) :
    ∃ j : Fin n, ∃ y : D M, TriAt j.val (n-j.val) ⟨M,y⟩ := by
  obtain ⟨r,d,o,F,g,m,t⟩ := fromPatch q
  obtain ⟨x,v,w⟩ := orient q h
  obtain ⟨y,u,z,i,l,e⟩ := relocate v w o
  obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_erase.mp g).2
  have H : (orbit (face M) (M.flip d)).card=5 :=
    (congrArg Finset.card (sameOrb (orb.mp t))).symm.trans m
  have p (j : ℕ) (b : j < n) (x : D M) (v : x ∈ outside M) (w : boundaryWord M x=boundary n)
      (t : struck M x j) : TriAt j (n-j) ⟨M,spot M x j⟩ :=
    ⟨r,orb.mpr (sameCycle_pow_right.mpr (orb.mp v)),⟨x,v,rfl,by rw [Nat.add_sub_of_le b.le];exact w⟩,t⟩
  by_cases a : i=2*n
  · subst i
    let b := along M y (2*n+1)
    have b' : b ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp u))
    have f := cycleWord u z
    have B : degree M b=2 := degStart (b:=n) (v:=side n ++ side n) b' (by simpa [boundary,List.append_assoc] using f)
    have k : b=face M d := by rw [←e];unfold b along;rw [pow_succ',mul_apply]
    have l := follows r.basic (x:=d) (k ▸ B)
    have j := sameOrb (step (face M) (M.flip (face M d)))
    rw [l,←k] at j
    exact ⟨⟨0,h⟩,_,p 0 h b b' f ((congrArg Finset.card j).trans H)⟩
  let j := i/2
  have b : j < n := by omega
  refine ⟨⟨j,b⟩,_,p j b y u z ?_⟩
  rcases (show i=2*j ∨ i=2*j+1 by omega) with m|m
  · rw [m] at e;rw [←e] at H;exact H
  have f : face M (spot M y j)=d := by
    rw [←e,m];unfold spot along;rw [pow_succ',mul_apply]
  have T : ∃ v, boundaryWord M y=side j ++ (2::v) := by
    have R : side n=side j ++ pairs (n-j) := by
      conv => lhs;rw [←Nat.add_sub_of_le b.le]
      simp only [side,pairs,List.replicate_add,List.flatten_append,List.cons_append]
    rw [z,boundary,R]
    cases m' : n-j <;> simp [pairs,List.replicate_succ,List.append_assoc,side]
  obtain ⟨_,T⟩ := T
  have c := congrArg List.length z
  simp only [boundaryWord,boundary,List.length_map,List.length_range,List.length_append,len] at c
  have g := atWord y (2*j+1) (by omega)
  rw [T,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply] at g
  have k := follows r.basic (x:=spot M y j) (Option.some.inj g.symm)
  rw [f] at k
  have v := sameOrb (step (face M) (M.flip d))
  rw [k] at v
  exact (congrArg Finset.card v).symm.trans H
theorem toOfficial {j k : ℕ} {z : Mark} (h : TriAt j k z) : IsPatch (boundary (j+k)) z.map := by
  obtain ⟨q,o,⟨x,v,_,w⟩,m⟩ := h
  have g : Hit z.map := ⟨_,o,_,(interior _ _).mpr (Disk.Output.otherFace q.basic o),m,memOrb _ _⟩
  obtain ⟨a,b,c,d,e,f,r,t,u,l,s,p,_⟩ := toPatch q g
  exact ⟨a,b,c,d,e,f,r,t,u,l,s,p,x,v,.inl w⟩
theorem unroot {N : MapData} {y : D N} (o : x ∈ outside M) (v : y ∈ outside N)
    (g : SameMarked M N x y) : Isomorphic M N := by
  obtain ⟨f,b,c,m⟩ := g
  refine ⟨f,b,.inl ⟨c,?_⟩⟩
  obtain ⟨i,l⟩ := (orb.mp o).exists_nat_pow_eq
  have e : along N (f M.root) i=y := (walkIso f b c _ _).symm.trans ((congrArg f l).trans m)
  have t : (face N).SameCycle (f M.root) y := by
    rw [←e];exact sameCycle_pow_right.mpr SameCycle.rfl
  exact t.trans (orb.mp v).symm
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
abbrev SitesAll (n : ℕ) := Σ j : Fin n, MarkedClasses (TriAt j.val (n-j.val))
theorem patchAtIndex {j : Fin n} {z : Mark} (g : TriAt j.val (n-j.val) z) : IsPatch (boundary n) z.map := by
  have v := toOfficial g
  rw [Nat.add_sub_of_le j.isLt.le] at v;exact v
def unlabel (n : ℕ) (u : SitesAll n) : Classes (boundary n) :=
  Quot.lift (fun z : Subtype (TriAt u.1.val (n-u.1.val)) =>
    Quot.mk (fun P Q : {M // IsPatch (boundary n) M} => Isomorphic P.val Q.val)
      ⟨z.val.map,patchAtIndex (j:=u.1) z.property⟩)
    (fun x y g => Quot.sound (r:=fun P Q : {M // IsPatch (boundary n) M} => Isomorphic P.val Q.val)
      (a:=⟨x.val.map,patchAtIndex (j:=u.1) x.property⟩) (b:=⟨y.val.map,patchAtIndex (j:=u.1) y.property⟩)
      (unroot x.property.2.1 y.property.2.1 g)) u.2
theorem onto (h : 0 < n) : Function.Surjective (unlabel n) := by
  intro y;refine Quot.inductionOn y ?_
  rintro ⟨M,q⟩
  obtain ⟨j,x,g⟩ := represent q h
  exact ⟨⟨j,Quot.mk _ ⟨⟨M,x⟩,g⟩⟩,rfl⟩
theorem finiteMarks (n : ℕ) : Finite (SitesAll n) := by
  have f (j : Fin n) : Finite (MarkedClasses (TriAt j.val (n-j.val))) :=
    (allMarked _ _ (by omega)).1
  unfold SitesAll;infer_instance
theorem officialFinite (n : ℕ) (h : 0 < n) : Finite (Classes (boundary n)) := by
  have := finiteMarks n
  exact Finite.of_surjective _ (onto h)
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
theorem officialExists (n : ℕ) (h : 0 < n) : Nonempty (Classes (boundary n)) := by
  have y := (stopClassification.corner n h).some.symm ⟨0,h⟩
  have m : Rooted4 n 0 := (atCorner h).symm (.inl y)
  have p : Rooted4 0 n := switchSites n 0 m
  have t : MarkedClasses (TriAt 0 n) := (identify (by omega : 0<0+n)).symm p
  exact ⟨unlabel n ⟨⟨0,h⟩,t⟩⟩
end Census
end
/- Rotation -/
section
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {y : D M} {N : MapData} {i j l : ℕ}
theorem apartFar (h : Local M) (o : x ∈ outside M) (r : y ∈ outside M)
    (g : y≠face M x) (w : y≠face M (face M x)) (s : degree M (face M x)=2) (t : degree M (face M y)=2)
    (i : x≠y) (j : x≠face M y) (k : x≠face M (face M y))
    (p : (orbit (face M) (M.flip x)).card=5) :
    orbit (face M) (M.flip x)≠orbit (face M) (M.flip y) := by
  intro e
  have a : face M x≠y := g.symm
  have b : face M (M.flip x)≠M.flip y := bypass h o r j
  have c : face M (M.flip x)≠M.flip (face M y) :=
    bypass h o (orb.mpr ((orb.mp r).trans (step _ _))) k
  have u := bypass h r o g
  have v := bypass h r (orb.mpr ((orb.mp o).trans (step _ _))) w
  have z : Disjoint (footprint M x) (footprint M y) := by
    simp [footprint,Finset.disjoint_left]
    grind [Equiv.injective]
  obtain ⟨l,m⟩ := foot h s
  obtain ⟨w,f⟩ := foot h t
  rw [←e] at f
  have q := card_le_card (union_subset m f)
  rw [card_union_of_disjoint z,l,w,p] at q
  omega
theorem prior (s : Cut2 M N d y) {k : ℕ} (o : x ∈ outside M) (m : ((face M)^k) x=d)
    {i : ℕ} (h : i ≤ k) (l : k<(outside M).card) : along N (s.i x) i=s.i (along M x i) := by
  have out (j : ℕ) : ((face M)^j) x≠y := fun e =>
    s.inn (e ▸ (show ((face M)^j) x ∈ outside M from orb.mpr (sameCycle_pow_right.mpr (orb.mp o))))
  have pre (j : ℕ) (g : j ≤ k) : ((face N)^j) (s.i x)=s.i (((face M)^j) x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply,mul_apply,ih (by omega),
        s.plain _ (fun e => powersDistinct o (by omega : k < (outside M).card)
          (by omega : j < k) (e.trans m.symm)) (out j)]
  exact pre i h
def touch (M : MapData) (x : D M) (i : ℕ) :=
  (orbit (face M) (M.flip (along M x i))).card=5
theorem extAlong (o : x ∈ outside M) (i : ℕ) : along M x i ∈ outside M :=
  orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
theorem keepTouch (q : Proper p M) (o : x ∈ outside M)
    (s : Cut2 M N (along M x l) (M.flip (along M x l)))
    (g : i+2 < l) (h : l+2<(outside M).card)
    (r : degree M (face M (along M x i))=2)
    (t : degree M (face M (along M x l))=2) :
    touch N (s.i x) i ↔ touch M x i := by
  have a := powersDistinct o (j:=l) (i:=i) (by omega) (by omega)
  have b := powersDistinct o (j:=l+1) (i:=i) (by omega) (by omega)
  have c := powersDistinct o (j:=l+1+1) (i:=i) (by omega) (by omega)
  have e := powersDistinct o (j:=l) (i:=i+1) (by omega) (by omega)
  have f := powersDistinct o (j:=l) (i:=i+1+1) (by omega) (by omega)
  rw [pow_succ',mul_apply] at b e
  rw [pow_succ',mul_apply,pow_succ',mul_apply] at c f
  have oy := extAlong o i
  have inn := (interior _ _).mpr (Disk.Output.otherFace q.basic oy)
  have z := q.sizes _ inn
  unfold touch
  rw [prior s o (k:=l) rfl (by omega) (by omega),s.flip (along M x i) a (fun m => s.inn (m ▸ oy)),
    ←s.liftF,s.changed inn]
  constructor
  · split <;> omega
  · intro m
    rw [if_neg (apartFar q.basic oy (extAlong o l) (Ne.symm e) (Ne.symm f) r t a b c m)]
    exact m
theorem turnBack (o : x ∈ outside M) (t : boundaryWord M (along M x u.length)=v ++ u) :
    boundaryWord M x=u ++ v := by
  have l := congrArg List.length t
  rw [boundaryWord,List.length_map,List.length_range,List.length_append,Nat.add_comm] at l
  have r := rollWord (extAlong o _) t
  rw [chain,←l,lap o] at r
  exact r
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i j l : ℕ} {I : List ℕ} {N : MapData}
def recorded (p : ℕ) (w I : List ℕ) (z : Mark) :=
  Plain p w z ∧ ∀ i ∈ I, touch z.map z.dart i
def early (u I : List ℕ) := ∀ i ∈ I, i+2 < u.length ∧ u[i+1]?=some 2
theorem secondTwo {w : List ℕ} (m : boundaryWord M x=side (j+k) ++ w)
    (h : 0 < k) : degree M (face M (along M x (2*j)))=2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have e : side (j+k.succ)=side j ++ (2::3::pairs k) := by
    simp only [side,pairs,List.replicate_add,List.replicate_succ,List.flatten_append,
      List.cons_append,List.flatten_cons,List.nil_append]
  have l := congrArg List.length m
  simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len] at l
  have r := atWord x (2*j+1) (by omega)
  rw [m,e,List.append_assoc,List.getElem?_append_right (by rw [len]),len,
    Nat.sub_self,pow_succ',mul_apply] at r
  exact Option.some.inj r.symm
theorem recordedIff (h : 0 < k) (e : early u I)
    (o : x ∈ outside M) (q : Proper (p+1) M)
    (s : Cut2 M N (along M x (u.length+2*j)) (M.flip (along M x (u.length+2*j))))
    (a : u.length+2*j+2 < (outside M).card)
    (w : boundaryWord M x=u ++ (side (j+k) ++ v)) :
    (∀ i ∈ I, touch N (s.i x) i) ↔ (∀ i ∈ I, touch M x i) := by
  have t := rollWord o w
  rw [List.append_assoc] at t
  have b := secondTwo t h
  rw [chain] at b
  apply forall_congr';intro i
  apply forall_congr';intro z
  obtain ⟨r,y⟩ := e i z
  apply keepTouch q o s (by omega) a _ b
  have m := atWord x (i+1) (by omega)
  rw [w,List.getElem?_append_left (by omega),y,pow_succ',mul_apply] at m
  exact Option.some.inj m.symm
def freeSeam (p j k : ℕ) (w : List ℕ) :=
  ∀ z : Mark, Proper p z.map → z.dart ∈ outside z.map →
    At z.map z.dart j (side j ++ side k ++ w) → Six p z
noncomputable def openSide (h : 0 < k) (e : early u I)
    (S : freeSeam p j k (v++u)) :
    MarkedClasses (recorded (p+1) (u ++ (side (j+k) ++ v)) ((u.length+2*j)::I)) ≃
    MarkedClasses (recorded p (u ++ (side j ++ side k ++ v)) I) := by
  let L := u.length+2*j
  apply correspond (fun z y => Link (shift L z) (shift L y))
  · rintro ⟨M,x⟩ ⟨⟨q,o,w⟩,marks⟩
    change boundaryWord M x=u ++ (side (j+k) ++ v) at w
    change x ∈ outside M at o
    change Proper (p+1) M at q
    have a := congrArg List.length w
    simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len] at a
    have t := rollWord o w
    rw [List.append_assoc] at t
    obtain ⟨N,⟨s⟩⟩ := Bisect.build q.basic (extAlong o (u.length+2*j))
    have m : along N (s.i x) L=s.i (along M x L) :=
      prior s o (k:=L) rfl le_rfl (by unfold L;omega)
    refine ⟨⟨N,s.i x⟩,⟨⟨s.promote q (marks L (List.mem_cons_self ..)),s.rim.mpr o,?_⟩,
      (recordedIff h e o q s (by omega) w).mpr (fun i r => marks i (List.mem_cons_of_mem _ r))⟩,s,m.symm⟩
    apply turnBack (s.rim.mpr o)
    rw [prior s o (k:=L) rfl (by unfold L;omega) (by unfold L;omega)]
    rw [s.splitSide (extAlong o _) (by exact chain x u.length (2*j)) t,List.append_assoc _ v u]
  · rintro ⟨N,y⟩ ⟨⟨q,o,w⟩,marks⟩
    change boundaryWord N y=u ++ (side j ++ side k ++ v) at w
    have t := rollWord o w
    rw [List.append_assoc _ v u] at t
    have z := S ⟨N,along N y L⟩ q (extAlong o _) ⟨_,extAlong o _,chain y u.length (2*j),t⟩
    obtain ⟨⟨M,d⟩,⟨r,f,b,_⟩,s,m⟩ := Bisect.back _ z
    change d ∈ outside M at f
    change Cut2 M N d (M.flip d) at s
    change s.i d=along N y L at m
    let x := ((face M)^L).symm d
    have a : ((face M)^L) x=d := Equiv.apply_symm_apply _ _
    have O : x ∈ outside M := by
      rw [outside,orb,←sameCycle_pow_right (n:=L),a];exact orb.mp f
    have B := congrArg List.length w
    simp only [boundaryWord,List.length_map,List.length_range,List.length_append,len,s.perimeter] at B
    have E := ((face N)^L).injective ((before s O a (by unfold L;omega)).trans m)
    have T : boundaryWord M x=u ++ (side (j+k) ++ v) := by
      apply turnBack O
      rw [List.append_assoc]
      apply undoAny s (extAlong O _) ((chain x u.length (2*j)).trans a)
      rw [←prior s O a (by unfold L;omega) (by unfold L;omega),E];exact t
    change (orbit (face M) (M.flip d)).card=5 at b
    have l : along M x (u.length+2*j)=d := a
    obtain ⟨ss,E'⟩ : ∃ ss : Cut2 M N (along M x (u.length+2*j)) (M.flip (along M x (u.length+2*j))), ss.i x=y := by
      rw [l];exact ⟨s,E⟩
    refine ⟨⟨M,x⟩,⟨⟨r,O,T⟩,?_⟩,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · change touch M x _
        unfold touch;rw [l];exact b
      · exact (recordedIff h e O r ss (by omega) T).mp (by rw [E'];exact marks) i hi
    · change ∃ s : Cut2 M N (along M x L) (M.flip (along M x L)), s.i (along M x L)=along N y L
      rw [show along M x L=d from a];exact ⟨s,m⟩
  · intro x y z w l m
    exact (alongIso L).symm.trans ((markedCompat l m).trans (alongIso L))
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i j l : ℕ} {I : List ℕ}
theorem triSeam (m : j < n) : freeSeam 2 j (n-j) (side n ++ side n) := by
  intro z q o w
  apply eligible (j:=j) (k:=n-j) _ (by omega) (noException (by omega))
  refine ⟨q,o,?_⟩
  simpa only [quad,List.append_assoc,Nat.add_sub_of_le m.le] using w
theorem quadSeam (m : i < n) (t : j < n) :
    freeSeam 1 i (n-i) (side j ++ side (n-j) ++ side n) := by
  intro z q o w
  exact permit (j:=i) (k:=n-i) (r:=j) (t:=n-j) (u:=n) ⟨q,o,w⟩ (by unfold flat;omega)
theorem pentSeam (n i j l : ℕ) :
    freeSeam 0 i (n-i) (side j ++ side (n-j) ++ side l ++ side (n-l)) := by
  intro z q o w
  exact allowedSix (j:=i) (k:=n-i) (r:=j) (t:=n-j) (u:=l) (v:=n-l) ⟨q,o,w⟩
theorem atSide (m : i < n) : (side n)[2*i+1]?=some 2 := by
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n by omega)
  rw [e,show i+1+r=i+(r+1) by omega]
  have a : side (i+(r+1))=side i ++ (2::3::pairs r) := by
    simp only [side,pairs,List.replicate_add,List.replicate_succ,List.flatten_append,
      List.cons_append,List.flatten_cons,List.nil_append]
  rw [a,List.getElem?_append_right (by rw [len]),len,Nat.sub_self]
  rfl
theorem firstEarly (m : i < n) : early (side n) [2*i] := by
  intro r h;obtain rfl := List.mem_singleton.mp h
  exact ⟨by rw [len];omega,atSide m⟩
theorem bothEarly (m : i < n) (t : j < n) :
    early (side n ++ side n) [2*n+1+2*j,2*i] := by
  intro r h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · refine ⟨by rw [List.length_append,len];omega,?_⟩
    rw [List.getElem?_append_right (by rw [len];omega),len,
      show 2*n+1+2*j+1-(2*n+1)=2*j+1 by omega]
    exact atSide t
  · refine ⟨by rw [List.length_append,len];omega,?_⟩
    rw [List.getElem?_append_left (by rw [len];omega)]
    exact atSide m
noncomputable def cutE (m : j < n) (e : early u I) (S : freeSeam p j (n-j) (v++u)) :
    MarkedClasses (recorded (p+1) (u ++ (side n ++ v)) ((u.length+2*j)::I)) ≃
    MarkedClasses (recorded p (u ++ (side j ++ side (n-j) ++ v)) I) := by
  simpa only [Nat.add_sub_of_le m.le] using openSide (j:=j) (k:=n-j) (by omega) e S
noncomputable def cutFirst (m : i < n) (S : freeSeam p i (n-i) v) :
    MarkedClasses (recorded (p+1) (side n ++ v) [2*i]) ≃
    MarkedClasses (Plain p (side i ++ side (n-i) ++ v)) := by
  have h := cutE (u:=[]) (v:=v) (I:=[]) m (by simp [early]) (by simpa using S : freeSeam p i (n-i) (v++[]))
  have rn (w : List ℕ) : recorded p w []=Plain p w := by funext z;simp [recorded]
  simpa [rn] using h
def dualHits (n i j : ℕ) := recorded 3 (boundary n) [2*n+1+2*j,2*i]
def tripleHits (n i j l : ℕ) := recorded 3 (boundary n) [2*n+1+(2*n+1)+2*l,2*n+1+2*j,2*i]
noncomputable def dualCut (m : i < n) (t : j < n) :
    MarkedClasses (dualHits n i j) ≃ P5 i (n-i) j (n-j) n := by
  have e := cutE (v:=side n) t (firstEarly m) (triSeam t)
  have f := cutFirst m (quadSeam m t)
  simp only [len,List.append_assoc] at e f
  unfold dualHits boundary P5
  simp only [List.append_assoc]
  exact e.trans f
noncomputable def tripleCut (m : i < n) (t : j < n) (h : l < n) :
    MarkedClasses (tripleHits n i j l) ≃ H6 i (n-i) j (n-j) l (n-l) := by
  have e := cutE (v:=[]) h (bothEarly m t) (by simpa using triSeam h : freeSeam 2 l (n-l) ([]++(side n ++ side n)))
  have f := cutE (v:=side l ++ side (n-l)) t (firstEarly m) (quadSeam t h)
  have r := cutFirst m (pentSeam n i j l)
  simp only [List.length_append,len,List.append_nil,List.append_assoc] at e f r
  unfold tripleHits boundary H6
  simp only [List.append_assoc]
  exact e.trans (f.trans r)
theorem dualClassification (m : i < n) (t : j < n) :
    (i ≤ j → UniqueClass (MarkedClasses (dualHits n i j))) ∧
    (Nonempty (MarkedClasses (dualHits n i j)) → i ≤ j) := by
  constructor
  · intro a
    exact carry (dualCut m t) (fiveClassification _ _ _ _ _ (by unfold Conditions;omega))
  rintro ⟨z⟩
  refine Quot.inductionOn (dualCut m t z) ?_
  rintro ⟨⟨M,x⟩,q,o,w⟩
  have e : Real5 i (n-i) j (n-j) n := ⟨M,x,q,o,by simpa only [List.append_assoc] using w⟩
  have := pentIneq (rot5 (rot5 (rot5 (rot5 e))))
  omega
theorem tripleClassification (m : i < n) (t : j < n) (h : l < n) :
    (i=j ∧ j=l → UniqueClass (MarkedClasses (tripleHits n i j l))) ∧
    (Nonempty (MarkedClasses (tripleHits n i j l)) → i=j ∧ j=l) := by
  constructor
  · intro a
    exact carry (tripleCut m t h) (sixClassification _ _ _ _ _ _ (by unfold flat;omega))
  rintro ⟨z⟩
  refine Quot.inductionOn (tripleCut m t h z) ?_
  rintro ⟨⟨M,x⟩,q,o,w⟩
  have e : Real6 i (n-i) j (n-j) l (n-l) := ⟨M,x,q,o,by simpa only [List.append_assoc] using w⟩
  have := balance flatReal e
  unfold flat at this
  omega
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i j l : ℕ}
theorem triDegrees (w : boundaryWord M x=boundary n) (m : i < n) :
    degree M (face M (spot M x i))=2 ∧ (0 < i → degree M (spot M x i)=3) := by
  have L := congrArg List.length w
  simp only [boundary,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  have w' : ∃ v, boundaryWord M x=side i ++ (2::v) := by
    have e : side n=side i ++ pairs (n-i) := by
      conv => lhs;rw [←Nat.add_sub_of_le m.le]
      simp only [side,pairs,List.replicate_add,List.flatten_append,List.cons_append]
    rw [w,boundary,List.append_assoc]
    rw [e,List.append_assoc]
    cases n-i <;> simp [pairs,side,List.replicate_succ]
  obtain ⟨v,r⟩ := w'
  have g := atWord x (2*i+1) (by omega)
  rw [r,List.getElem?_append_right (by rw [len]),len,Nat.sub_self,pow_succ',mul_apply] at g
  refine ⟨Option.some.inj g.symm,?_⟩
  cases i with
  | zero => omega
  | succ i =>
    intro _
    have t := atWord x (2*(i+1)) (by omega)
    rw [r,endLabel,List.append_assoc,List.getElem?_append_right (by rw [len];omega),len,
      show 2*(i+1)-(2*i+1)=1 by omega] at t
    exact Option.some.inj t.symm
theorem noSame (q : Proper 3 M) (o : x ∈ outside M) (w : boundaryWord M x=boundary n)
    (h : i < l) (k : l < n) (r : struck M x i) (t : struck M x l) : False := by
  have L := congrArg List.length w
  simp only [boundary,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  let y := spot M x i
  let z := spot M x l
  have oy : y ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  have oz : z ∈ outside M := orb.mpr (sameCycle_pow_right.mpr (orb.mp o))
  obtain ⟨m,cv⟩ := triDegrees w k
  have A : y≠z := powersDistinct o (j:=2*l) (i:=2*i) (by omega) (by omega)
  have B : y≠face M z := by
    have g := powersDistinct o (j:=2*l+1) (i:=2*i) (by omega) (by omega)
    rw [pow_succ',mul_apply] at g;exact g
  have C : y≠face M (face M z) := by
    have g := powersDistinct o (j:=2*l+1+1) (i:=2*i) (by omega) (by omega)
    rw [pow_succ',mul_apply,pow_succ',mul_apply] at g;exact g
  have neq := apart q.basic oy oz (cv (by omega)) (triDegrees w (by omega : i < n)).1 m A B C r
  obtain ⟨N,⟨f⟩⟩ := Bisect.build q.basic oz
  have pre : along N (f.i x) (2*i)=f.i y := prior f o (k:=2*l) rfl (by omega) (by omega)
  have inn := (interior _ _).mpr (Disk.Output.otherFace q.basic oy)
  have v : (orbit (face N) (N.flip (f.i y))).card=5 := by
    rw [f.flip _ A (fun e => f.inn (e ▸ oy)),←f.liftF,f.changed inn,if_neg neq];exact r
  have g := f.promote q t
  have w1 : boundaryWord M x=side (l+(n-l)) ++ (side n ++ side n) := by
    rw [Nat.add_sub_of_le k.le];simpa [boundary] using w
  have w2 := f.splitSide o (j:=l) rfl w1
  have Z : Plain 2 (W l (n-l) n n) ⟨N,f.i x⟩ := ⟨g,f.rim.mpr o,by simpa [W] using w2⟩
  have V : struck N (f.i x) i := by unfold struck spot;rw [pre];exact v
  have := hitBound Z h.le V
  omega
theorem oneIndex (q : Proper 3 M) (o : x ∈ outside M) (w : boundaryWord M x=boundary n)
    (m : i < n) (t : j < n) (r : touch M x (2*i)) (s : touch M x (2*j)) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (noSame q o w h t r s).elim
  · exact h
  · exact (noSame q o w h m s r).elim
theorem conserved {N : MapData} {y : D N} (g : SameMarked M N x y) (i : ℕ) :
    touch M x i ↔ touch N y i := by
  unfold touch;rw [faceCard ((alongIso i).mpr g)]
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i j l : ℕ} {I : List ℕ}
abbrev Board (n : ℕ) := MarkedClasses (Plain 3 (boundary n))
def sees (k : ℕ) : Board n → Prop :=
  Quot.lift (fun x : Subtype (Plain 3 (boundary n)) => touch x.val.map x.val.dart k)
    (fun _ _ h => propext (conserved h _))
def sideA (i : ℕ) (z : Board n) := sees (2*i) z
def sideB (i : ℕ) (z : Board n) := sees (2*n+1+2*i) z
def sideC (i : ℕ) (z : Board n) := sees (2*n+1+(2*n+1)+2*i) z
def turn3 (n : ℕ) : Board n → Board n :=
  Quot.lift (fun z : Subtype (Plain 3 (boundary n)) =>
    Quot.mk (rel (Plain 3 (boundary n))) ⟨shift (2*n+1) z.val,z.property.1,extAlong z.property.2.1 _,
      cycleWord z.property.2.1 z.property.2.2⟩)
    (fun x y h => by apply Quot.sound;exact (alongIso (2*n+1)).mpr h)
theorem turnA (z : Board n) : sideA i (turn3 n z) ↔ sideB i z := by
  refine Quot.inductionOn z ?_
  rintro ⟨⟨M,x⟩,_⟩
  change touch M (along M x (2*n+1)) (2*i) ↔ touch M x _
  unfold touch;rw [chain]
theorem turnB (z : Board n) : sideB i (turn3 n z) ↔ sideC i z := by
  refine Quot.inductionOn z ?_
  rintro ⟨⟨M,x⟩,_⟩
  change touch M (along M x (2*n+1)) (2*n+1+2*i) ↔ touch M x _
  unfold touch;rw [chain,←add_assoc (2*n+1) (2*n+1)]
theorem turnCube (z : Board n) : turn3 n (turn3 n (turn3 n z))=z := by
  refine Quot.inductionOn z ?_
  rintro ⟨⟨M,x⟩,q,o,w⟩
  apply Quot.sound
  change x ∈ outside M at o
  change boundaryWord M x=boundary n at w
  have a := congrArg List.length w
  simp only [boundaryWord,List.length_map,List.length_range,boundary,List.length_append,len] at a
  let L := 2*n+1
  change SameMarked M M (along M (along M (along M x L) L) L) x
  rw [chain,chain,←add_assoc L L,←a,lap o]
  exact sameSelf ⟨M,x⟩
theorem turnC (z : Board n) : sideC i (turn3 n z) ↔ sideA i z := by
  rw [←turnB,←turnA,turnCube]
def turnEquiv (n : ℕ) : Board n ≃ Board n :=
  ⟨turn3 n,fun z => turn3 n (turn3 n z),turnCube,turnCube⟩
theorem exclusive (z : Board n) (m : i < n) (t : j < n) (a : sideA i z) (b : sideA j z) : i=j := by
  revert a b
  refine Quot.inductionOn z ?_
  rintro ⟨⟨M,x⟩,q,o,w⟩
  exact oneIndex q o w m t
noncomputable def restriction (n : ℕ) (I : List ℕ) (P : Board n → Prop)
    (h : ∀ z, P z ↔ ∀ i ∈ I, sees i z) :
    Subtype P ≃ MarkedClasses (recorded 3 (boundary n) I) := by
  let g : ∀ x, recorded 3 (boundary n) I x → Plain 3 (boundary n) x := fun _ r => r.1
  have f (x : MarkedClasses (recorded 3 (boundary n) I)) : P (forget g x) := by
    apply (h _).mpr
    refine Quot.inductionOn x ?_
    exact fun u => u.property.2
  symm
  apply Equiv.ofBijective (fun x => (⟨forget g x,f x⟩ : Subtype P))
  constructor
  · intro x y e;exact forgetInj g (congrArg Subtype.val e)
  rintro ⟨y,t⟩
  revert t
  refine Quot.inductionOn y ?_
  intro u t
  exact ⟨Quot.mk _ ⟨u.val,u.property,(h _).mp t⟩,rfl⟩
noncomputable def asPair (n i j : ℕ) :
    {z : Board n // sideA i z ∧ sideB j z} ≃ MarkedClasses (dualHits n i j) :=
  restriction n [2*n+1+2*j,2*i] _ (by simp [sideA,sideB,and_comm])
noncomputable def asTriple (n i j l : ℕ) :
    {z : Board n // sideA i z ∧ sideB j z ∧ sideC l z} ≃ MarkedClasses (tripleHits n i j l) :=
  restriction n [2*n+1+(2*n+1)+2*l,2*n+1+2*j,2*i] _ (by simp [sideA,sideB,sideC,and_comm,and_assoc])
noncomputable def asSiteA (m : i < n) :
    {z : Board n // sideA i z} ≃ MarkedClasses (TriAt i (n-i)) := by
  refine (restriction n [2*i] _ (by simp [sideA])).trans ?_
  apply moveMark (2*i)
  · rintro ⟨M,x⟩ ⟨⟨q,o,w⟩,t⟩
    refine ⟨q,extAlong o _,⟨x,o,rfl,?_⟩,t _ (List.mem_cons_self ..)⟩
    rw [Nat.add_sub_of_le m.le];exact w
  · rintro ⟨M,x⟩ ⟨q,_,⟨y,o,r,w⟩,t⟩
    rw [Nat.add_sub_of_le m.le] at w
    refine ⟨⟨M,y⟩,⟨⟨q,o,w⟩,?_⟩,congrArg (Mark.mk M) r⟩
    intro a g
    obtain rfl := List.mem_singleton.mp g
    change ((face M)^(2*i)) y=x at r
    change touch M y (2*i)
    unfold touch along;rw [r];exact t
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i j l : ℕ} {z : Board n}
theorem orderedPair (m : i < n) (t : j < n) (a : sideA i z) (b : sideB j z) : i ≤ j :=
  (dualClassification m t).2 ⟨asPair n i j ⟨z,a,b⟩⟩
theorem tripleEq (m : i < n) (t : j < n) (h : l < n) (a : sideA i z) (b : sideB j z)
    (c : sideC l z) : i=j ∧ j=l :=
  (tripleClassification m t h).2 ⟨asTriple n i j l ⟨z,a,b,c⟩⟩
theorem completePair (m : i < n) (a : sideA i z) (b : sideB i z) : sideC i z := by
  have g := carry (asTriple n i i i) ((tripleClassification m m m).1 ⟨rfl,rfl⟩)
  obtain ⟨⟨y,r,s,t⟩⟩ := g.1
  have p := carry (asPair n i i) ((dualClassification m m).1 le_rfl)
  have e : y=z := congrArg Subtype.val (p.2.elim ⟨y,r,s⟩ ⟨z,a,b⟩)
  exact e ▸ t
theorem orderedLast (m : i < n) (t : j < n) (a : sideA i z) (c : sideC j z) : j ≤ i :=
  orderedPair t m ((turnA _).mpr ((turnB _).mpr c)) ((turnB _).mpr ((turnC _).mpr a))
theorem completeLast (m : i < n) (a : sideA i z) (c : sideC i z) : sideB i z :=
  (turnA _).mp ((turnC _).mp
    (completePair m ((turnA _).mpr ((turnB _).mpr c)) ((turnB _).mpr ((turnC _).mpr a))))
def other (j : ℕ) (z : Board n) := sideB j z ∨ sideC j z
theorem otherUnique (m : i < n) (t : j < n) (h : l < n) (a : sideA i z)
    (b : other j z) (c : other l z) : j=l := by
  rcases b with b|b <;> rcases c with c|c
  · exact exclusive _ t h ((turnA _).mpr b) ((turnA _).mpr c)
  · exact (tripleEq m t h a b c).2
  · exact (tripleEq m h t a c b).2.symm
  · exact exclusive _ t h ((turnA _).mpr ((turnB _).mpr b)) ((turnA _).mpr ((turnB _).mpr c))
theorem otherClass (m : i < n) (t : j < n) :
    UniqueClass {z : Board n // sideA i z ∧ other j z} := by
  by_cases e : i ≤ j
  · refine carry (Equiv.subtypeEquiv (Equiv.refl _) ?_)
      (carry (asPair n i j) ((dualClassification m t).1 e))
    intro z
    change sideA i z ∧ other j z ↔ sideA i z ∧ sideB j z
    refine ⟨?_,fun h => ⟨h.1,Or.inl h.2⟩⟩
    rintro ⟨a,b|c⟩
    · exact ⟨a,b⟩
    have r := (le_antisymm e (orderedLast m t a c))
    subst j
    exact ⟨a,completeLast m a c⟩
  · refine carry (Equiv.subtypeEquiv (turnEquiv n).symm ?_)
      (carry (asPair n j i) ((dualClassification t m).1 (by omega)))
    intro z
    change sideA i z ∧ other j z ↔ sideA j (turn3 n (turn3 n z)) ∧ sideB i (turn3 n (turn3 n z))
    rw [turnA,turnB,turnB,turnC]
    refine ⟨?_,fun h => ⟨h.2,Or.inr h.1⟩⟩
    rintro ⟨a,b|c⟩
    · exact (e (orderedPair m t a b)).elim
    exact ⟨c,a⟩
def multiple (z : Board n) := ∃ j : Fin n, other j.val z
def soleAt (n i : ℕ) := {z : Board n // sideA i z ∧ ¬multiple z}
def manyAt (n i : ℕ) := {z : Board n // sideA i z ∧ multiple z}
noncomputable def classifyOthers (m : i < n) : Fin n ≃ manyAt n i := by
  let f (j : Fin n) := (otherClass m j.isLt).1.some
  apply Equiv.ofBijective (fun j => (⟨(f j).val,(f j).property.1,j,(f j).property.2⟩ : manyAt n i))
  constructor
  · intro j l e
    have E : (f j).val=(f l).val := congrArg Subtype.val e
    apply Fin.ext
    exact otherUnique m j.isLt l.isLt (f j).property.1 (f j).property.2 (by rw [E];exact (f l).property.2)
  rintro ⟨z,a,j,b⟩
  refine ⟨j,Subtype.ext ?_⟩
  change (f j).val=z
  exact congrArg Subtype.val ((otherClass m j.isLt).2.elim (f j) ⟨z,a,b⟩)
noncomputable def splitAtSite (m : i < n) :
    Fin n ⊕ soleAt n i ≃ MarkedClasses (TriAt i (n-i)) := by
  classical
  let G := fun z : {z : Board n // sideA i z} => multiple z.val
  refine (Equiv.sumCongr (classifyOthers m) (Equiv.refl _)).trans ?_
  refine (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter (sideA i) multiple).symm
    (Equiv.subtypeSubtypeEquivSubtypeInter (sideA i) (fun z : Board n => ¬multiple z)).symm).trans ?_
  exact (Equiv.sumCompl G).trans (asSiteA m)
theorem onlyOneCount (m : i < n) :
    Finite (soleAt n i) ∧ Nat.card (soleAt n i) + n = ((n+1)*(n+2)+2*i*(n-i))/6 := by
  have r := allMarked i (n-i) (by omega)
  let e := splitAtSite m
  let := r.1
  let : Finite (Fin n ⊕ soleAt n i) := Finite.of_equiv _ e.symm
  let : Finite (soleAt n i) := Finite.of_injective (Sum.inr (α:=Fin n)) Sum.inr_injective
  have q := (Nat.card_congr e).trans r.2
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Fin n),Fintype.card_fin,Nat.add_sub_of_le m.le,add_comm n (Nat.card _)] at q
  exact ⟨inferInstance,q⟩
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i j l : ℕ} {z : Board n}
def hasA (z : Board n) := ∃ i : Fin n, sideA i.val z
def hasB (z : Board n) := ∃ i : Fin n, sideB i.val z
def hasC (z : Board n) := ∃ i : Fin n, sideC i.val z
def active (z : Board n) := hasA z ∨ hasB z ∨ hasC z
def chosen (z : Board n) := hasA z ∧ (hasC z → hasB z)
def around (x y : Board n) := x=y ∨ turn3 n x=y ∨ turn3 n (turn3 n x)=y
abbrev Orbits3 (n : ℕ) := Quot (fun x y : {z : Board n // active z} => around x.val y.val)
theorem moveA (z : Board n) : hasA (turn3 n z) ↔ hasB z := exists_congr fun _ => turnA z
theorem moveB (z : Board n) : hasB (turn3 n z) ↔ hasC z := exists_congr fun _ => turnB z
theorem moveC (z : Board n) : hasC (turn3 n z) ↔ hasA z := exists_congr fun _ => turnC z
theorem fixedTriple (z : Board n) : hasA z → hasB z → hasC z → turn3 n z=z := by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨l,c⟩
  obtain ⟨e,f⟩ := tripleEq i.isLt j.isLt l.isLt a b c
  rw [←e] at b;rw [←f,←e] at c
  have u := carry (asPair n i.val i.val) ((dualClassification i.isLt i.isLt).1 le_rfl)
  exact congrArg Subtype.val (u.2.elim ⟨turn3 n z,(turnA _).mpr b,(turnB _).mpr c⟩ ⟨z,a,b⟩)
theorem pickOne (r : active z) : ∃ y : {x : Board n // chosen x}, around z y.val := by
  have h : chosen z ∨ chosen (turn3 n z) ∨ chosen (turn3 n (turn3 n z)) := by
    simp only [chosen,moveA,moveB,moveC]
    unfold active at r;tauto
  rcases h with a|a|a
  · exact ⟨⟨_,a⟩,.inl rfl⟩
  · exact ⟨⟨_,a⟩,.inr (.inl rfl)⟩
  exact ⟨⟨_,a⟩,.inr (.inr rfl)⟩
theorem pickUnique {y : Board n} (h : chosen z) (g : chosen y) (r : around z y) : z=y := by
  rcases r with rfl|rfl|rfl
  · rfl
  · simp only [chosen,moveA,moveB,moveC] at g
    exact (fixedTriple z h.1 g.1 (g.2 h.1)).symm
  · simp only [chosen,moveA,moveB,moveC] at g
    rw [fixedTriple z h.1 (h.2 g.1) g.1,fixedTriple z h.1 (h.2 g.1) g.1]
theorem aroundFlip {y : Board n} (r : around z y) : around y z := by
  rcases r with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inr (turnCube _))
  exact .inr (.inl (turnCube _))
theorem aroundJoin {x y : Board n} (r : around z x) (s : around x y) : around z y := by
  rcases r with rfl|rfl|rfl <;> rcases s with rfl|rfl|rfl <;> simp [around,turnCube]
noncomputable def chooseOrbit (n : ℕ) : Orbits3 n ≃ {z : Board n // chosen z} := by
  let f (z : {z : Board n // active z}) := (pickOne z.property).choose
  have e (z : {z : Board n // active z}) : around z.val (f z).val := (pickOne z.property).choose_spec
  apply folded _ f (fun y => ⟨y.val,Or.inl y.property.1⟩)
  · intro x y t
    exact Subtype.ext (pickUnique (f x).property (f y).property (aroundJoin (aroundFlip (e x)) (aroundJoin t (e y))))
  · intro x;exact .inr (e x)
  intro y
  exact Subtype.ext (pickUnique (f _).property y.property (aroundFlip (e ⟨y.val,.inl y.property.1⟩)))
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {i j l : ℕ} {z : Board n}
def accepted (i : ℕ) (z : Board n) := sideA i z ∧ (hasC z → hasB z)
noncomputable def pickIndex (n : ℕ) :
    (Σ i : Fin n, {z : Board n // accepted i.val z}) ≃ {z : Board n // chosen z} := by
  apply Equiv.ofBijective (fun x => ⟨x.2.val,⟨x.1,x.2.property.1⟩,x.2.property.2⟩)
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    have a : x.val=y.val := congrArg Subtype.val e
    have b : i=j := Fin.ext (exclusive _ i.isLt j.isLt x.property.1 (by rw [a];exact y.property.1))
    subst j;rw [show x=y from Subtype.ext a]
  rintro ⟨z,⟨i,a⟩,b⟩
  exact ⟨⟨i,z,a,b⟩,rfl⟩
noncomputable def hitB (m : i < n) :
    Fin (n-i) ≃ {z : Board n // sideA i z ∧ hasB z} := by
  have u (v : Fin (n-i)) := carry (asPair n i (i+v.val))
    ((dualClassification m (by omega)).1 (by omega))
  let f (v : Fin (n-i)) := (u v).1.some
  apply Equiv.ofBijective (fun v => ⟨(f v).val,(f v).property.1,⟨i+v.val,by omega⟩,(f v).property.2⟩)
  constructor
  · intro r s h
    have a : (f r).val=(f s).val := congrArg Subtype.val h
    have : i+r.val=i+s.val := exclusive (turn3 n (f r).val) (by omega) (by omega)
      ((turnA _).mpr (f r).property.2) (by rw [a];exact (turnA _).mpr (f s).property.2)
    exact Fin.ext (by omega)
  rintro ⟨z,a,j,b⟩
  have l := orderedPair m j.isLt a b
  let v : Fin (n-i) := ⟨j.val-i,by omega⟩
  have h : sideB (i+v.val) z := by rw [show i+v.val=j.val from Nat.add_sub_of_le l];exact b
  refine ⟨v,Subtype.ext ?_⟩
  change (f v).val=z
  exact congrArg Subtype.val ((u v).2.elim _ ⟨z,a,h⟩)
theorem multipleIff (z : Board n) : multiple z ↔ hasB z ∨ hasC z := by
  simp only [multiple,other,hasB,hasC,exists_or]
noncomputable def acceptedEquiv (m : i < n) :
    Fin (n-i) ⊕ soleAt n i ≃ {z : Board n // accepted i z} := by
  classical
  let b := fun z : {z : Board n // accepted i z} => hasB z.val
  refine (Equiv.sumCongr (hitB m) (Equiv.refl _)).trans ?_
  refine Equiv.trans (Equiv.sumCongr ?_ ?_) (Equiv.sumCompl b)
  · refine Equiv.trans (Equiv.subtypeEquiv (Equiv.refl _) ?_)
      (Equiv.subtypeSubtypeEquivSubtypeInter (accepted i) hasB).symm
    intro z
    change sideA i z ∧ hasB z ↔ accepted i z ∧ hasB z
    unfold accepted;tauto
  · refine Equiv.trans (Equiv.subtypeEquiv (Equiv.refl _) ?_)
      (Equiv.subtypeSubtypeEquivSubtypeInter (accepted i) (fun z : Board n => ¬hasB z)).symm
    intro z
    change sideA i z ∧ ¬multiple z ↔ accepted i z ∧ ¬hasB z
    rw [multipleIff];unfold accepted;tauto
noncomputable def rotationClassification (n : ℕ) :
    Orbits3 n ≃ (Σ i : Fin n, Fin (n-i.val) ⊕ soleAt n i.val) :=
  ((chooseOrbit n).trans (pickIndex n).symm).trans (Equiv.sigmaCongrRight fun i => (acceptedEquiv i.isLt).symm)
theorem rotationCount (n : ℕ) :
    Finite (Orbits3 n) ∧ Nat.card (Orbits3 n) =
      ∑ i : Fin n, (((n+1)*(n+2)+2*i.val*(n-i.val))/6-i.val) := by
  have f (i : Fin n) : Finite (soleAt n i.val) := (onlyOneCount i.isLt).1
  refine ⟨Finite.of_equiv _ (rotationClassification n).symm,?_⟩
  rw [Nat.card_congr (rotationClassification n),Nat.card_sigma]
  apply sum_congr rfl
  intro i _
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Fin (n-i.val)),Fintype.card_fin]
  have := (onlyOneCount i.isLt).2
  omega
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {z y : Board n}
abbrev Reps (n : ℕ) := {z : Board n // chosen z}
theorem turnActive (h : active z) : active (turn3 n z) := by
  simp only [active,moveA,moveB,moveC];unfold active at h;tauto
theorem injectTurn (e : turn3 n z=turn3 n y) : z=y :=
  (turnEquiv n).injective e
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
abbrev Base3 (n : ℕ) := Subtype (Plain 3 (boundary n))
def asBoard (x : Base3 n) : Board n := Quot.mk _ x
theorem valid3 (x : Base3 n) (h : active (asBoard x)) : IsPatch (boundary n) x.val.map := by
  obtain ⟨q,o,w⟩ := x.property
  have t : ∃ i, touch x.val.map x.val.dart i := by
    rcases h with ⟨i,a⟩|⟨i,b⟩|⟨i,c⟩
    · exact ⟨_,a⟩
    · exact ⟨_,b⟩
    · exact ⟨_,c⟩
  obtain ⟨i,t⟩ := t
  have v := extAlong o i
  have g : Hit x.val.map := ⟨_,v,_,(interior _ _).mpr (Disk.Output.otherFace q.basic v),t,memOrb _ _⟩
  obtain ⟨a,b,c,d,e,f,r,u,l,s,p,k,_⟩ := toPatch q g
  exact ⟨a,b,c,d,e,f,r,u,l,s,p,k,_,o,.inl w⟩
def actual3 (x : Base3 n) (h : active (asBoard x)) : Classes (boundary n) :=
  Quot.mk _ ⟨x.val.map,valid3 x h⟩
noncomputable def boardMap (h : 0 < n) : Board n → Classes (boundary n) := by
  classical
  apply Quot.lift (fun x : Base3 n => if a : active (asBoard x) then actual3 x a else (officialExists n h).some)
  intro x y e
  have g : asBoard x=asBoard y := Quot.sound e
  split_ifs with r s s
  · exact Quot.sound (r:=fun P Q : {M // IsPatch (boundary n) M} => Isomorphic P.val Q.val)
      (a:=⟨x.val.map,valid3 x r⟩) (b:=⟨y.val.map,valid3 y s⟩)
      (unroot x.property.2.1 y.property.2.1 e)
  · exact (s (g ▸ r)).elim
  · exact (r (g.symm ▸ s)).elim
  rfl
theorem boardValue (h : 0 < n) (x : Base3 n) (a : active (asBoard x)) :
    boardMap h (asBoard x)=actual3 x a := by
  classical
  exact dif_pos a
theorem unchanged (h : 0 < n) (z : Board n) (a : active z) :
    boardMap h (turn3 n z)=boardMap h z := by
  revert a
  refine Quot.inductionOn z ?_
  intro x a
  let y : Base3 n := ⟨shift (2*n+1) x.val,x.property.1,extAlong x.property.2.1 _,cycleWord x.property.2.1 x.property.2.2⟩
  change boardMap h (asBoard y)=boardMap h (asBoard x)
  rw [boardValue h y (turnActive a),boardValue h x a]
  rfl
theorem repsOnto (h : 0 < n) :
    Function.Surjective (fun z : Reps n => boardMap h z.val) := by
  intro c;refine Quot.inductionOn c ?_
  rintro ⟨M,q⟩
  obtain ⟨j,x,⟨r,_,⟨y,o,e,w⟩,t⟩⟩ := represent q h
  rw [Nat.add_sub_of_le j.isLt.le] at w
  let u : Base3 n := ⟨⟨M,y⟩,r,o,w⟩
  have a : active (asBoard u) := by
    apply Or.inl;refine ⟨j,?_⟩
    change touch M y (2*j.val)
    change ((face M)^(2*j.val)) y=x at e
    unfold touch along;rw [e];exact t
  obtain ⟨v,g⟩ := pickOne a
  refine ⟨v,?_⟩
  change boardMap h v.val=_
  rcases g with b|b|b
  · rw [←b,boardValue h u a];rfl
  · rw [←b,unchanged h _ a,boardValue h u a];rfl
  rw [←b,unchanged h _ (turnActive a),unchanged h _ a,boardValue h u a];rfl
end Census
end
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
def weight3 (n i : ℕ) := ((n+1)*(n+2)+2*i*(n-i))/6-i
def rs (n : ℕ) := ∑ i ∈ range n, weight3 n i
theorem countRS (n : ℕ) : Nat.card (Orbits3 n)=rs n :=
  (rotationCount n).2.trans (Fin.sum_univ_eq_sum_range (weight3 n) n)
theorem growByThree {i : ℕ} (m : i < n) :
    weight3 (n+3) i = weight3 n i + (n+3) + i := by
  have h := (onlyOneCount m).2
  unfold weight3
  rw [show n+3-i=n-i+3 by omega,
    show (n+3+1)*(n+3+2)+2*i*(n-i+3)=(n+1)*(n+2)+2*i*(n-i)+6*(n+3+i) by ring]
  omega
theorem lastThree (n : ℕ) :
    2*(weight3 (n+3) n + weight3 (n+3) (n+1) + weight3 (n+3) (n+2)) =
      n^2+7*n+16 := by
  unfold weight3
  rw [show n+3-n=3 by omega,show n+3-(n+1)=2 by omega,show n+3-(n+2)=1 by omega]
  have h : n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+2 := by omega
  generalize n/3=m at h
  have hh : m=2*(m/2) ∨ m=2*(m/2)+1 := by omega
  generalize m/2=k at hh
  rcases h with rfl|rfl|rfl <;> rcases hh with rfl|rfl <;> ring_nf <;> omega
theorem recurrenceRS (n : ℕ) : rs (n+3)=rs n+2*n^2+6*n+8 := by
  have g : (∑ i ∈ range n, weight3 (n+3) i)=rs n + n*(n+3)+(∑ i ∈ range n,i) := by
    have e := sum_congr (s₁:=range n) (s₂:=range n) rfl
      (f:=weight3 (n+3)) (g:=fun i => weight3 n i + (n+3) + i)
      (fun i h => growByThree (mem_range.mp h))
    rw [e,sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul];rfl
  have t := sum_range_id_mul_two n
  have e : n*(n-1)+n=n^2 := by cases n <;> simp; ring
  have f := lastThree n
  unfold rs at *
  rw [sum_range_succ,sum_range_succ,sum_range_succ,g]
  rw [show n*(n+3)=n^2+3*n by ring]
  omega
theorem rsCubic (n : ℕ) : rs n=(2*n^3+6*n+4)/9 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | m+3 =>
      rw [recurrenceRS,ih m (by omega),
        show 2*(m+3)^3+6*(m+3)+4=2*m^3+6*m+4+9*(2*m^2+6*m+8) by ring]
      omega
theorem cubicOrbits (n : ℕ) : Nat.card (Orbits3 n)=(2*n^3+6*n+4)/9 :=
  (countRS n).trans (rsCubic n)
end Census
end
end
/- Fibers -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
variable {N P : MapData}
theorem cycTransfer {α β : Type} [Finite α] [Finite β] (f : α ≃ β)
    (r : Equiv.Perm α) (s : Equiv.Perm β) (e : ∀ x, f (r x)=s (f x)) (x y : α) :
    r.SameCycle x y ↔ s.SameCycle (f x) (f y) := by
  have g (i : ℕ) : f ((r^i) x)=(s^i) (f x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,e,ih]
  constructor
  · intro t
    obtain ⟨i,rfl⟩ := t.exists_nat_pow_eq
    rw [g];exact sameCycle_pow_right.mpr SameCycle.rfl
  · intro t
    obtain ⟨i,h⟩ := t.exists_nat_pow_eq
    rw [←g] at h
    rw [←f.injective h];exact sameCycle_pow_right.mpr SameCycle.rfl
def plusF (f : D M ≃ D N) := ∀ x, f (face M x)=face N (f x)
def negF (f : D M ≃ D N) := ∀ x, f (face M x)=(face N)⁻¹ (f x)
structure Carrier (M N : MapData) (f : D M ≃ D N) : Prop where
  flip : ∀ x, f (M.flip x)=N.flip (f x)
  rim : ∀ x, f x ∈ outside N ↔ x ∈ outside M
def posIso (M N : MapData) := ∃ f : D M ≃ D N, Carrier M N f ∧ plusF (M:=M) (N:=N) f
def negIso (M N : MapData) := ∃ f : D M ≃ D N, Carrier M N f ∧ negF (M:=M) (N:=N) f
def signed (M N : MapData) := posIso M N ∨ negIso M N
theorem apply_inv_self_aux {α : Type} (p : Equiv.Perm α) (y : α) : p (p⁻¹ y)=y := p.apply_symm_apply y
theorem negBack {f : D M ≃ D N} (a : negF (M:=M) (N:=N) f) (x : D M) :
    f ((face M)⁻¹ x)=face N (f x) := by
  have g := a ((face M)⁻¹ x)
  rw [apply_inv_self_aux] at g
  exact ((congrArg (face N) g).trans (apply_inv_self_aux _ _)).symm
theorem signOf (m : Local M) (h : Isomorphic M N) : signed M N := by
  obtain ⟨f,b,⟨c,t⟩|⟨c,t⟩⟩ := h
  · have e : plusF (M:=M) (N:=N) f := fun x => (c _).trans (congrArg N.turn (b x))
    refine .inl ⟨f,⟨b,fun x => ?_⟩,e⟩
    rw [outside,outside,orb,orb,cycTransfer f _ _ e]
    exact ⟨fun h => t.trans h,fun h => t.symm.trans h⟩
  · let g := f.trans N.flip
    have e : negF (M:=M) (N:=N) g := by
      intro x
      apply (face N).injective
      rw [apply_inv_self_aux]
      have v (u : D M) : N.flip (N.flip (f u))=f u := by rw [←b,←b,m.inv]
      change N.turn (N.flip (N.flip (f (face M x))))=N.flip (f x)
      rw [v,face,mul_apply,c,Equiv.apply_symm_apply,b]
    refine .inr ⟨g,⟨fun x => congrArg N.flip (b x),fun x => ?_⟩,e⟩
    rw [outside,outside,orb,orb,cycTransfer g _ ((face N)⁻¹) e,sameCycle_inv]
    exact ⟨fun h => t.trans h,fun h => t.symm.trans h⟩
theorem Carrier.rev {f : D M ≃ D N} (a : Carrier M N f) : Carrier N M f.symm := by
  constructor
  · intro x;apply f.injective;rw [Equiv.apply_symm_apply,a.flip,Equiv.apply_symm_apply]
  · intro x;rw [←a.rim,Equiv.apply_symm_apply]
theorem Carrier.join {f : D M ≃ D N} {g : D N ≃ D P} (a : Carrier M N f) (b : Carrier N P g) :
    Carrier M P (f.trans g) :=
  ⟨fun x => (congrArg g (a.flip x)).trans (b.flip _),fun _ => (b.rim _).trans (a.rim _)⟩
theorem revPos (a : posIso M N) : posIso N M := by
  obtain ⟨f,b,c⟩ := a
  refine ⟨f.symm,b.rev,fun x => ?_⟩
  apply f.injective;rw [Equiv.apply_symm_apply,c,Equiv.apply_symm_apply]
theorem revNeg (a : negIso M N) : negIso N M := by
  obtain ⟨f,b,c⟩ := a
  refine ⟨f.symm,b.rev,fun x => ?_⟩
  apply f.injective;rw [Equiv.apply_symm_apply,negBack c,Equiv.apply_symm_apply]
theorem twoNeg (a : negIso M N) (d : negIso N P) : posIso M P := by
  obtain ⟨f,b,c⟩ := a
  obtain ⟨g,r,s⟩ := d
  exact ⟨_,b.join r,fun x => (congrArg g (c x)).trans (negBack s _)⟩
theorem joinSign (a : signed M N) (d : signed N P) : signed M P := by
  rcases a with ⟨f,b,c⟩|a
  · rcases d with ⟨g,r,s⟩|⟨g,r,s⟩
    · exact .inl ⟨_,b.join r,fun x => (congrArg g (c x)).trans (s _)⟩
    · exact .inr ⟨_,b.join r,fun x => (congrArg g (c x)).trans (s _)⟩
  rcases d with ⟨g,r,s⟩|d
  · obtain ⟨f,b,c⟩ := a
    refine .inr ⟨_,b.join r,fun x => (congrArg g (c x)).trans ?_⟩
    apply (face P).injective;rw [apply_inv_self_aux,←s,apply_inv_self_aux];rfl
  exact .inl (twoNeg a d)
theorem soundSign {X Y : Subtype (IsPatch (boundary n))}
    (h : (Quot.mk _ X : Classes (boundary n))=Quot.mk _ Y) : signed X.val Y.val := by
  have g := Quot.eq.mp h
  clear h
  induction g with
  | rel x y a => exact signOf (local_of_patch x.property) a
  | refl x => exact .inl ⟨Equiv.refl _,⟨fun _ => rfl,fun _ => Iff.rfl⟩,fun _ => rfl⟩
  | symm x y _ ih => exact ih.imp revPos revNeg
  | trans x y z _ _ a b => exact joinSign a b
theorem start22 (h : 0 < n) (o : x ∈ outside M) (w : boundaryWord M x=boundary n) :
    degree M x=2 ∧ degree M (face M x)=2 :=
  ⟨degStart (b:=n) (v:=side n ++ side n) o (by simpa [boundary,List.append_assoc] using w),
    (triDegrees w h).1⟩
theorem insideStart (w : boundaryWord M x=boundary n) {i : ℕ} (b : i≤2*n)
    (g : degree M (along M x i)=2) (j : degree M (face M (along M x i))=2) :
    along M x i=x := by
  have t (k : ℕ) (a : k < n) : degree M (along M x (2*(k+1)))=3 := by
    have L := congrArg List.length w
    simp only [boundary,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
    have e : side n=side (k+1) ++ pairs (n-(k+1)) := by
      generalize hh : k+1=m at *
      conv => lhs;rw [←Nat.add_sub_of_le (show m ≤ n by omega)]
      simp only [side,pairs,List.replicate_add,List.flatten_append,List.cons_append]
    have u := atWord x (2*(k+1)) (by omega)
    rw [w,boundary,e,endLabel,List.append_assoc,List.append_assoc,List.append_assoc,
      List.getElem?_append_right (by rw [len];omega),len,show 2*(k+1)-(2*k+1)=1 by omega] at u
    exact Option.some.inj u.symm
  by_cases z : i=0
  · subst i;rfl
  have r := t ((i-1)/2) (by omega)
  rcases (show 2*((i-1)/2+1)=i ∨ 2*((i-1)/2+1)=i+1 by omega) with l|l
  · rw [l,g] at r;contradiction
  rw [l,along,pow_succ',mul_apply] at r
  exact absurd (j.symm.trans r) (by decide)
theorem threeStarts (o : x ∈ outside M) (w : boundaryWord M x=boundary n)
    (r : d ∈ outside M) (g : degree M d=2) (j : degree M (face M d)=2) :
    d=x ∨ d=along M x (2*n+1) ∨ d=along M (along M x (2*n+1)) (2*n+1) := by
  obtain ⟨i,l,rfl⟩ := enumerate o r
  have L := congrArg List.length w
  simp only [boundary,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  by_cases b : i≤2*n
  · exact .inl (insideStart w b g j)
  have v := cycleWord o w
  by_cases c : i≤2*n+1+2*n
  · have e : along M x i=along M (along M x (2*n+1)) (i-(2*n+1)) := by
      rw [chain,Nat.add_sub_of_le (by omega : 2*n+1≤ i)]
    rw [e] at g j ⊢
    exact .inr (.inl (insideStart v (by omega) g j))
  have e : along M x i=along M (along M (along M x (2*n+1)) (2*n+1)) (i-(2*n+1+(2*n+1))) := by
    rw [chain,chain,←Nat.add_assoc,Nat.add_sub_of_le (by omega : 2*n+1+(2*n+1)≤ i)]
  rw [e] at g j ⊢
  exact .inr (.inr (insideStart (cycleWord (extAlong o _) v) (by omega) g j))
theorem degreeConj (f : D M ≃ D N) (a : ∀ y, f (M.turn y)=N.turn (f y)) (y : D M) :
    degree N (f y)=degree M y := by
  have e : (orbit M.turn y).image f=orbit N.turn (f y) := by
    ext z
    obtain ⟨z,rfl⟩ := f.surjective z
    rw [mem_image,orb,←cycTransfer f _ _ a,←orb]
    exact ⟨by rintro ⟨u,v,t⟩;rwa [←f.injective t],fun h => ⟨_,h,rfl⟩⟩
  unfold degree;rw [←e,card_image_of_injective _ f.injective]
theorem posAround (h : 0 < n) (u v : Base3 n) (a : posIso u.val.map v.val.map) :
    around (asBoard v) (asBoard u) := by
  obtain ⟨⟨M,x⟩,p,o,w⟩ := u
  obtain ⟨⟨N,y⟩,q,r,t⟩ := v
  change posIso M N at a
  obtain ⟨f,b,c⟩ := a
  have A : ∀ z, f (M.turn z)=N.turn (f z) := by
    intro z
    have e := c (M.flip z)
    rw [face,face,mul_apply,mul_apply,p.basic.inv,b.flip,q.basic.inv] at e
    exact e
  have s := start22 h o w
  have l := threeStarts r t ((b.rim x).mpr o) ((degreeConj f A x).trans s.1)
    (by rw [←c,degreeConj f A];exact s.2)
  rcases l with l|l|l
  · left;symm;apply Quot.sound;exact ⟨f,b.flip,A,l⟩
  · right;left;symm;apply Quot.sound;exact ⟨f,b.flip,A,l⟩
  · right;right;symm;apply Quot.sound;exact ⟨f,b.flip,A,l⟩
noncomputable def forget3 (h : 0 < n) (z : Reps n) := boardMap h z.val
theorem threeInFiber (h : 0 < n) (x y z : Reps n) (e : forget3 h x=forget3 h y)
    (f : forget3 h x=forget3 h z) : x=y ∨ x=z ∨ y=z := by
  obtain ⟨x,a⟩ := x
  obtain ⟨y,b⟩ := y
  obtain ⟨z,c⟩ := z
  change boardMap h x=boardMap h y at e
  change boardMap h x=boardMap h z at f
  simp only [Subtype.mk.injEq]
  revert a b c e f
  refine Quot.inductionOn x fun u => ?_
  refine Quot.inductionOn y fun v => ?_
  refine Quot.inductionOn z fun w => ?_
  intro a b c e f
  change boardMap h (asBoard u)=boardMap h (asBoard v) at e
  change boardMap h (asBoard u)=boardMap h (asBoard w) at f
  rw [boardValue h u (.inl a.1),boardValue h v (.inl b.1)] at e
  rw [boardValue h u (.inl a.1),boardValue h w (.inl c.1)] at f
  rcases soundSign e with i|i
  · exact .inl (pickUnique b a (posAround h u v i)).symm
  rcases soundSign f with j|j
  · exact .inr (.inl (pickUnique c a (posAround h u w j)).symm)
  exact .inr (.inr (pickUnique c b (posAround h v w (twoNeg (revNeg i) j))).symm)
abbrev Fib3 (h : 0 < n) (c : Classes (boundary n)) := {x : Reps n // forget3 h x=c}
theorem oneOrTwo (h : 0 < n) (c : Classes (boundary n)) :
    Nat.card (Fib3 h c)=1 ∨ Nat.card (Fib3 h c)=2 := by
  classical
  obtain ⟨x,hx⟩ := repsOnto h c
  let a : Fib3 h c := ⟨x,hx⟩
  by_cases g : ∀ y : Fib3 h c, a=y
  · exact .inl (Nat.card_eq_one_iff_unique.mpr ⟨⟨fun y z => (g y).symm.trans (g z)⟩,⟨a⟩⟩)
  push Not at g
  obtain ⟨b,l⟩ := g
  have : Finite (Orbits3 n) := (rotationCount n).1
  have : Finite (Reps n) := Finite.of_equiv _ (chooseOrbit n)
  let := Fintype.ofFinite (Fib3 h c)
  right
  rw [Nat.card_eq_fintype_card,←Finset.card_univ]
  apply Finset.card_eq_two.mpr
  refine ⟨a,b,l,?_⟩
  ext y
  simp only [mem_univ,mem_insert,mem_singleton,true_iff]
  rcases threeInFiber h a.val b.val y.val (a.property.trans b.property.symm)
    (a.property.trans y.property.symm) with i|i|i
  · exact False.elim (l (Subtype.ext i))
  · exact .inl (Subtype.ext i.symm)
  · exact .inr (Subtype.ext i.symm)
noncomputable def singleCount (h : 0 < n) :=
  Nat.card {c : Classes (boundary n) // Nat.card (Fib3 h c)=1}
theorem officialIdentity (h : 0 < n) :
    2*Nat.card (Classes (boundary n))=(2*n^3+6*n+4)/9+singleCount h := by
  classical
  have : Finite (Orbits3 n) := (rotationCount n).1
  have : Finite (Reps n) := Finite.of_equiv _ (chooseOrbit n)
  have := officialFinite n h
  let := Fintype.ofFinite (Classes (boundary n))
  rw [←cubicOrbits,Nat.card_congr (chooseOrbit n),←Nat.card_congr (Equiv.sigmaFiberEquiv (forget3 h)),
    Nat.card_sigma]
  have r : singleCount h=∑ c : Classes (boundary n), if Nat.card (Fib3 h c)=1 then 1 else 0 := by
    rw [Finset.sum_boole,singleCount,Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp
  rw [r,←Finset.sum_add_distrib]
  calc
    _ = ∑ _c : Classes (boundary n), (2 : ℕ) := by simp [Nat.card_eq_fintype_card,mul_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      change 2=Nat.card (Fib3 h c)+_
      rcases oneOrTwo h c with t|t <;> simp [t]
end Census
end
/- Criterion -/
section
namespace Census
open OMA.S_oeis_a197988 PowerSeries
def targetSingle (n : ℕ) := (if n%2=0 then 2*n-1 else n) - (if n%3=0 then 1 else 0)
noncomputable def total2 (n : ℕ) : ℚ := (rs n : ℚ) + targetSingle n
theorem deltaTotal {n : ℕ} (h : 0 < n) :
    total2 (n+3)-total2 n=2*(n:ℚ)^2+6*n+8+(if n%2=0 then 4-(n:ℚ) else (n:ℚ)+5) := by
  unfold total2
  rw [recurrenceRS]
  push_cast
  by_cases b : n%2=0
  · rw [if_pos b]
    have e : targetSingle (n+3)+n=targetSingle n+4 := by
      unfold targetSingle;split_ifs <;> omega
    have t : (targetSingle (n+3):ℚ)+n=targetSingle n+4 := by exact_mod_cast e
    linear_combination t
  · rw [if_neg b]
    have e : targetSingle (n+3)=targetSingle n+n+5 := by
      unfold targetSingle;split_ifs <;> omega
    rw [e];push_cast;ring
theorem eightStep {n : ℕ} (h : 0 < n) :
    total2 (n+8)+total2 (n+5)+total2 (n+4)+total2 (n+4)+total2 (n+3)+total2 n =
    total2 (n+7)+total2 (n+6)+total2 (n+6)+total2 (n+2)+total2 (n+2)+total2 (n+1) := by
  have g (i : ℕ) : total2 (n+i+3)-total2 (n+i)=2*((n:ℚ)+i)^2+6*(n+i)+8+
      (if (n+i)%2=0 then 4-((n:ℚ)+i) else (n:ℚ)+i+5) := by
    rw [deltaTotal (by omega)];push_cast;ring_nf
  have a := g 5
  have b := g 4
  have c := g 3
  have d := g 2
  have e := g 1
  have f := g 0
  simp only [Nat.add_zero,Nat.add_assoc] at a b c d e f
  by_cases t : n%2=0
  · simp only [if_pos (show n%2=0 by omega), if_neg (show ¬ (n+1)%2=0 by omega), if_pos (show (n+2)%2=0 by omega), if_neg (show ¬ (n+3)%2=0 by omega), if_pos (show (n+4)%2=0 by omega), if_neg (show ¬ (n+5)%2=0 by omega)] at a b c d e f
    norm_num at a b c d e f
    linear_combination a-b-2*c+2*d+e-f
  · simp only [if_neg (show ¬ n%2=0 by omega), if_pos (show (n+1)%2=0 by omega), if_neg (show ¬ (n+2)%2=0 by omega), if_pos (show (n+3)%2=0 by omega), if_neg (show ¬ (n+4)%2=0 by omega), if_pos (show (n+5)%2=0 by omega)] at a b c d e f
    norm_num at a b c d e f
    linear_combination a-b-2*c+2*d+e-f
noncomputable def den : PowerSeries ℚ := (1-X)^4*(1+X)^2*(1+X+X^2)
noncomputable def num : PowerSeries ℚ := (X^7+X^5+X^4+2*X^3+2*X+1)*X
set_option maxHeartbeats 1600000 in
theorem predictedGF : (PowerSeries.mk total2)*den=num+num := by
  let F := PowerSeries.mk total2
  have e : F*den=F+F*X^3+F*X^4+F*X^4+F*X^5+F*X^8-
    (F*X^1+F*X^2+F*X^2+F*X^6+F*X^6+F*X^7) := by unfold den;ring
  have g : num=X^8+X^6+X^5+X^4+X^4+X^2+X^2+X^1 := by unfold num;ring
  rw [e,g]
  ext n
  simp only [map_sub,map_add,coeff_mul_X_pow',coeff_X_pow,F,coeff_mk]
  by_cases h : n≤8
  · have b : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
    rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [total2,rsCubic,targetSingle]
  obtain ⟨m,p,rfl⟩ : ∃ m, 0 < m ∧ n=m+8 := ⟨n-8,by omega,by omega⟩
  simp only [if_pos (show 1 ≤ m+8 by omega),if_neg (show m+8 ≠ 1 by omega),show m+8-1=m+7 by omega,
    if_pos (show 2 ≤ m+8 by omega),if_neg (show m+8 ≠ 2 by omega),show m+8-2=m+6 by omega,
    if_pos (show 3 ≤ m+8 by omega),show m+8-3=m+5 by omega,
    if_pos (show 4 ≤ m+8 by omega),if_neg (show m+8 ≠ 4 by omega),show m+8-4=m+4 by omega,
    if_pos (show 5 ≤ m+8 by omega),if_neg (show m+8 ≠ 5 by omega),show m+8-5=m+3 by omega,
    if_pos (show 6 ≤ m+8 by omega),if_neg (show m+8 ≠ 6 by omega),show m+8-6=m+2 by omega,
    if_pos (show 7 ≤ m+8 by omega),show m+8-7=m+1 by omega,
    if_pos (show 8 ≤ m+8 by omega),if_neg (show m+8 ≠ 8 by omega),show m+8-8=m+0 by omega,Nat.add_zero]
  linear_combination eightStep p
theorem exactCriterion :
    (series*den=num) ↔ (∀ n : ℕ, ∀ h : 0 < n, singleCount h=targetSingle n) := by
  have d : den≠0 := by
    intro e
    have g := congrArg (constantCoeff (R:=ℚ)) e
    simp [den] at g
  constructor
  · intro a n h
    have eq : series+series=PowerSeries.mk total2 :=
      mul_right_cancel₀ d (by rw [add_mul,a,predictedGF])
    have t := congrArg (coeff n) eq
    simp only [series,map_add,coeff_mk,if_neg h.ne',total2,rsCubic] at t
    have u : Nat.card (Classes (boundary n))+Nat.card (Classes (boundary n))=
        (2*n^3+6*n+4)/9+targetSingle n := by exact_mod_cast t
    have := officialIdentity h
    omega
  · intro a
    have eq : series+series=PowerSeries.mk total2 := by
      ext n
      simp only [series,map_add,coeff_mk,total2,rsCubic]
      by_cases b : n=0
      · subst n;norm_num [targetSingle]
      rw [if_neg b]
      have t := officialIdentity (Nat.pos_of_ne_zero b)
      rw [a,two_mul] at t
      exact_mod_cast t
    have e := predictedGF
    rw [←eq,add_mul,←two_mul,←two_mul] at e
    exact mul_left_cancel₀ (by intro t; have g := congrArg (constantCoeff (R:=ℚ)) t; rw [show (2:PowerSeries ℚ)=1+1 by ring,map_add,map_one,map_zero] at g;norm_num at g : (2:PowerSeries ℚ)≠0) e
end Census
end
/- Reflection -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {M : MapData} {x d : D M} {p a b c k n : ℕ} {v u : List ℕ}
abbrev reflected (M : MapData) : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip M.root⟩
theorem reflectStep (h : Local M) (y : D M) :
    face (reflected M) (M.flip (face M y))=M.flip y := by
  change M.turn⁻¹ (M.flip (M.flip (M.turn (M.flip y))))=_
  rw [h.inv];exact M.turn.symm_apply_apply _
theorem reflectCyc (h : Local M) (x y : D M) :
    (face (reflected M)).SameCycle (M.flip x) (M.flip y) ↔ (face M).SameCycle x y := by
  have g : ∀ d, M.flip (face M d)=(face (reflected M))⁻¹ (M.flip d) := by
    intro d;apply (face (reflected M)).injective;rw [reflectStep h,apply_inv_self_aux]
  rw [cycTransfer M.flip _ ((face (reflected M))⁻¹) g,sameCycle_inv]
theorem reflectOrb (h : Local M) (x : D M) :
    orbit (face (reflected M)) (M.flip x)=(orbit (face M) x).map M.flip.toEmbedding := by
  ext y
  obtain ⟨z,rfl⟩ := M.flip.surjective y
  rw [orb,reflectCyc h,←orb]
  simp
theorem reflectOuter (h : Local M) :
    outside (reflected M)=(outside M).map M.flip.toEmbedding := reflectOrb h _
def flipSet (M : MapData) : Finset (D M) ↪ Finset (D M) :=
  ⟨_,Finset.map_injective M.flip.toEmbedding⟩
theorem reflectFaces (h : Local M) :
    orbits (face (reflected M))=(orbits (face M)).map (flipSet M) := by
  ext F
  simp only [orbits,mem_image,mem_univ,true_and,Finset.mem_map]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := M.flip.surjective y
    exact ⟨_,⟨x,rfl⟩,(reflectOrb h x).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,reflectOrb h x⟩
theorem reflectInside (h : Local M) :
    inside (reflected M)=(inside M).map (flipSet M) := by
  rw [inside,inside,reflectFaces h,reflectOuter h,map_erase];rfl
theorem reflectTurn (M : MapData) : orbit (reflected M).turn=orbit M.turn := by
  funext x;ext y;rw [orb,orb];exact sameCycle_inv
theorem reflectDeg (M : MapData) (x : D M) : degree (reflected M) x=degree M x := by
  rw [degree,degree,reflectTurn]
theorem reflectProper (q : Proper p M) : Proper p (reflected M) := by
  have h := q.basic
  have adj : adjacent (reflected M)=adjacent M := by
    funext x y;exact propext (or_congr sameCycle_inv Iff.rfl)
  constructor
  · refine ⟨h.inv,fun d t => h.loop d t.of_inv,fun d e t g => h.simple d e t.of_inv g.of_inv,?_,?_⟩
    · intro d e
      obtain ⟨x,rfl⟩ := M.flip.surjective d
      obtain ⟨y,rfl⟩ := M.flip.surjective e
      intro a b
      apply congrArg M.flip;apply (face M).injective;exact (h.faceSimple (face M x) (face M y) ((reflectCyc h _ _).mp a).apply_left.apply_right
        ((tailFlip x).symm.trans (b.of_inv.trans (tailFlip y))))
    · intro d;rw [reflectDeg];exact h.deg d
  · unfold Connected;rw [adj];exact q.conn
  · unfold Euler orbits
    rw [reflectTurn]
    have t := congrArg Finset.card (reflectFaces h)
    rw [card_map] at t
    unfold orbits at t
    rw [t];exact q.euler
  · intro d;rw [reflectDeg]
    rcases q.valence d with a|⟨a,y,b,c⟩
    · exact .inl a
    let z := (face M)⁻¹ y
    have e : face M z=y := apply_inv_self_aux _ _
    refine .inr ⟨a,M.flip z,?_,(c.trans (show M.turn.SameCycle y (M.flip z) by
      exact e ▸ (tailFlip z).symm)).inv⟩
    rw [reflectOuter h]
    apply Finset.mem_map_of_mem
    exact orb.mpr (sameCycle_apply_right.mp (e.symm ▸ orb.mp b))
  · intro F a
    rw [reflectInside h] at a
    obtain ⟨G,b,rfl⟩ := Finset.mem_map.mp a
    change (G.map _).card=5 ∨ (G.map _).card=6
    rw [card_map];exact q.sizes _ b
  · rw [reflectInside h,filter_map,card_map]
    simpa [Function.comp_def,flipSet] using q.count
theorem reverseWalk (h : Local M) (x : D M) (i j : ℕ) :
    along (reflected M) (M.flip (along M x (i+j))) j=M.flip (along M x i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [←Nat.add_assoc,show along M x (i+j+1)=face M (along M x (i+j)) by
      unfold along;rw [pow_succ',mul_apply]]
    rw [show along (reflected M) (M.flip (face M (along M x (i+j)))) (j+1)=
      along (reflected M) (face (reflected M) (M.flip (face M (along M x (i+j))))) j by
        unfold along;rw [pow_succ,mul_apply],reflectStep h,ih]
theorem reverseWord (h : Local M) (o : x ∈ outside M) :
    boundaryWord (reflected M) (along (reflected M) (M.flip x) 2)=(boundaryWord M x).reverse := by
  have c : (outside (reflected M)).card=(outside M).card := by rw [reflectOuter h,card_map]
  apply List.ext_getElem (by simp [boundaryWord,c])
  intro i a b
  have bi : i < (outside M).card := by simpa [boundaryWord] using b
  rw [List.getElem_reverse]
  simp only [boundaryWord,List.length_map,List.length_range,c,List.getElem_map,List.getElem_range] at *
  let k := (outside M).card-1-i
  have e : along (reflected M) (M.flip x) (2+i) =
      M.flip ((face M)⁻¹ (along M x k)) := by
    have v := reverseWalk h x k (1+i)
    rw [show k+(1+i)=(outside M).card by unfold k;omega,lap o] at v
    rw [show 2+i=1+i+1 by omega,along,pow_succ',mul_apply]
    change face (reflected M) (along (reflected M) (M.flip x) (1+i))=_
    rw [v]
    have g := reflectStep h ((face M)⁻¹ (along M x k))
    rw [apply_inv_self_aux] at g;exact g
  change degree (reflected M) (along (reflected M) (along (reflected M) (M.flip x) 2) i)=
    degree M (along M x k)
  rw [chain,e,reflectDeg]
  have t := tailFlip ((face M)⁻¹ (along M x k))
  rw [apply_inv_self_aux] at t
  exact deg_eq t
theorem mirrorBoundary (h : Local M) (o : x ∈ outside M) (w : boundaryWord M x=boundary n)
    (hn : 0 < n) : boundaryWord (reflected M) (M.flip x)=boundary n := by
  have r := reverseWord h o
  rw [w] at r
  have f : boundary n ++ [2,2]=[2,2] ++ (boundary n).reverse := by
    simp only [boundary,List.reverse_append,List.append_assoc]
    rw [sideMirror,←List.append_assoc (side n) [2,2],sideMirror,
      List.append_assoc [2,2],←List.append_assoc (side n) [2,2],sideMirror]
    simp only [List.append_assoc]
  obtain ⟨u,e⟩ : ∃ u, boundary n=[2,2] ++ u := by
    cases n with
    | zero => omega
    | succ n => simp [boundary,side,List.replicate_succ]
  rw [e,List.append_assoc] at f
  have t := List.append_cancel_left f
  rw [e,←t] at r
  have a : M.flip x ∈ outside (reflected M) := by rw [reflectOuter h];exact Finset.mem_map_of_mem M.flip.toEmbedding o
  rw [e]
  exact turnBack (u:=[2,2]) a r
theorem mirrorTouch (h : Local M) (o : x ∈ outside M) {i j : ℕ}
    (e : i+j=(outside M).card) : touch (reflected M) (M.flip x) j ↔ touch M x i := by
  have g := reverseWalk h x i j
  rw [e,lap o] at g
  unfold touch
  rw [g]
  change (orbit (face (reflected M)) (M.flip (M.flip (along M x i)))).card=5 ↔ _
  rw [reflectOrb h,card_map]
def reverseBase (hn : 0 < n) (u : Base3 n) : Base3 n :=
  ⟨⟨reflected u.val.map,u.val.map.flip u.val.dart⟩,reflectProper u.property.1,
    by rw [reflectOuter u.property.1.basic];exact Finset.mem_map_of_mem _ u.property.2.1,
    mirrorBoundary u.property.1.basic u.property.2.1 u.property.2.2 hn⟩
def reflection3 (hn : 0 < n) : Board n → Board n :=
  Quot.lift (fun u => asBoard (reverseBase hn u)) (by
    intro u v e
    obtain ⟨f,a,b,c⟩ := e
    apply Quot.sound
    refine ⟨f,a,fun x => ?_,(a _).trans (congrArg v.val.map.flip c)⟩
    change f (u.val.map.turn⁻¹ x)=v.val.map.turn⁻¹ (f x)
    apply v.val.map.turn.injective
    rw [apply_inv_self_aux,←b];exact congrArg f (apply_inv_self_aux u.val.map.turn x))
theorem reflectionSquare (hn : 0 < n) (z : Board n) : reflection3 hn (reflection3 hn z)=z := by
  refine Quot.inductionOn z fun u => ?_
  apply Quot.sound
  exact ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,u.property.1.basic.inv _⟩
theorem reflectRotation (hn : 0 < n) (z : Board n) :
    reflection3 hn (turn3 n z)=turn3 n (turn3 n (reflection3 hn z)) := by
  refine Quot.inductionOn z ?_
  rintro ⟨⟨M,x⟩,q,o,w⟩
  have L := congrArg List.length w
  simp only [boundary,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  have g := reverseWalk q.basic x (2*n+1) (2*n+1+(2*n+1))
  rw [←Nat.add_assoc,←L,lap o,←chain] at g
  apply Quot.sound
  exact ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,g.symm⟩
theorem zeroMirror (hn : 0 < n) (z : Board n) :
    sideA 0 (reflection3 hn z) ↔ sideA 0 z := by
  refine Quot.inductionOn z ?_
  rintro ⟨⟨M,x⟩,q,o,w⟩
  have t := mirrorTouch q.basic o (i:=(outside M).card) (j:=0) (Nat.add_zero _)
  unfold touch at t
  rw [lap o] at t;exact t
theorem innerMirror (hn : 0 < n) (z : Board n) {i : ℕ} (l : 0 < i) (m : i < n) :
    sideA i (reflection3 hn z) ↔ sideC (n-i) z := by
  refine Quot.inductionOn z ?_
  rintro ⟨⟨M,x⟩,q,o,w⟩
  have L := congrArg List.length w
  simp only [boundary,boundaryWord,List.length_map,List.length_range,List.length_append,len] at L
  let k := 2*n+1+(2*n+1)+2*(n-i)
  change (outside M).card=_ at L
  have t := mirrorTouch q.basic o (i:=k+1) (j:=2*i) (by unfold k;rw [L];omega)
  change touch (reflected M) (M.flip x) (2*i) ↔ touch M x k
  rw [t]
  have s := (triDegrees (cycleWord (extAlong o _) (cycleWord o w)) (show n-i < n by omega)).1
  rw [spot,chain,chain,←Nat.add_assoc] at s
  have g := sameOrb (step (face M) (M.flip (face M (along M x k))))
  rw [follows q.basic s] at g
  unfold touch
  rw [show along M x (k+1)=face M (along M x k) by unfold along;rw [pow_succ',mul_apply],g]
theorem mirrorActive (hn : 0 < n) {z : Board n} (a : active z) : active (reflection3 hn z) := by
  have t (v : Board n) (b : hasA v) : active (reflection3 hn v) := by
    obtain ⟨⟨i,l⟩,g⟩ := b
    change sideA i v at g
    by_cases p : i=0
    · subst i;exact .inl ⟨⟨0,hn⟩,(zeroMirror hn v).mpr g⟩
    have r := innerMirror hn (reflection3 hn v) (by omega : 0 < i) l
    rw [reflectionSquare] at r
    exact .inr (.inr ⟨⟨n-i,by omega⟩,r.mp g⟩)
  have u (v : Board n) (b : active (turn3 n v)) : active v := by
    simp only [active,moveA,moveB,moveC] at b
    unfold active;tauto
  rcases a with a|a|a
  · exact t _ a
  · have b := t _ ((moveA z).mpr a)
    rw [reflectRotation] at b;exact u _ (u _ b)
  have b := t _ ((moveA _).mpr ((moveB z).mpr a))
  rw [reflectRotation,reflectRotation,turnCube] at b
  exact u _ b
theorem negMirror (q : Local M) : negIso M (reflected M) := by
  refine ⟨M.flip,⟨fun _ => rfl,fun x => ?_⟩,fun x => ?_⟩
  · rw [reflectOuter q];simp
  · apply (face (reflected M)).injective
    rw [reflectStep q,apply_inv_self_aux]
theorem mirrorSame (h : 0 < n) (z : Board n) (a : active z) :
    boardMap h (reflection3 h z)=boardMap h z := by
  revert a
  refine Quot.inductionOn z fun u a => ?_
  change boardMap h (asBoard (reverseBase h u))=boardMap h (asBoard u)
  rw [boardValue h _ (mirrorActive h a),boardValue h _ a]
  symm
  apply Quot.sound
  exact ⟨Equiv.refl _,fun _ => rfl,.inr ⟨fun _ => rfl,SameCycle.rfl⟩⟩
theorem fullOrbit (h : 0 < n) (x y : Board n) (a : active x) (b : active y) :
    boardMap h x=boardMap h y ↔ around x y ∨ around (reflection3 h x) y := by
  constructor
  · revert a b
    refine Quot.inductionOn x fun u => ?_
    refine Quot.inductionOn y fun v a b e => ?_
    change boardMap h (asBoard u)=boardMap h (asBoard v) at e
    rw [boardValue h u a,boardValue h v b] at e
    rcases soundSign e with t|t
    · exact .inl (aroundFlip (posAround h u v t))
    exact .inr (aroundFlip (posAround h (reverseBase h u) v
      (twoNeg (revNeg (negMirror u.property.1.basic)) t)))
  have g (z : Board n) (p : active z) (r : around z y) : boardMap h z=boardMap h y := by
    rcases r with rfl|rfl|rfl
    · rfl
    · exact (unchanged h _ p).symm
    rw [unchanged h _ (turnActive p),unchanged h _ p]
  rintro (r|r)
  · exact g x a r
  exact (mirrorSame h x a).symm.trans (g _ (mirrorActive h a) r)
theorem singletonIff (h : 0 < n) (x : Reps n) :
    Nat.card (Fib3 h (forget3 h x))=1 ↔ around (reflection3 h x.val) x.val := by
  have a : active x.val := .inl x.property.1
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨s,_⟩
    obtain ⟨y,r⟩ := pickOne (mirrorActive h a)
    have e := (fullOrbit h _ _ a (.inl y.property.1)).mpr (.inr r)
    have k : y=x := congrArg Subtype.val (s.elim ⟨y,e.symm⟩ ⟨x,rfl⟩)
    rw [k] at r;exact r
  intro t
  have unique (z : Fib3 h (forget3 h x)) : x=z.val := by
    apply Subtype.ext
    apply pickUnique x.property z.val.property
    rcases (fullOrbit h _ _ a (.inl z.val.property.1)).mp z.property.symm with r|r
    · exact r
    exact aroundJoin (aroundFlip t) r
  exact ⟨⟨fun z w => Subtype.ext ((unique z).symm.trans (unique w))⟩,⟨⟨x,rfl⟩⟩⟩
abbrev FixedReps (h : 0 < n) := {x : Reps n // around (reflection3 h x.val) x.val}
theorem fixedCount (h : 0 < n) : Nat.card (FixedReps h)=singleCount h := by
  let f : FixedReps h → {c : Classes (boundary n) // Nat.card (Fib3 h c)=1} :=
    fun x => ⟨forget3 h x.val,(singletonIff h _).mpr x.property⟩
  have g : Function.Bijective f := by
    constructor
    · intro x y e
      have s := (Nat.card_eq_one_iff_unique.mp ((singletonIff h _).mpr x.property)).1
      have t : forget3 h x.val=forget3 h y.val := congrArg Subtype.val e
      exact Subtype.ext (congrArg (fun z : Fib3 h (forget3 h x.val) => z.val) (s.elim ⟨x.val,rfl⟩ ⟨y.val,t.symm⟩))
    · rintro ⟨c,e⟩
      obtain ⟨x,r⟩ := repsOnto h c
      change forget3 h x=c at r
      subst c
      exact ⟨⟨x,(singletonIff h x).mp e⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f g)
end Census
end
/- Axes -/
section
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Finset AddHex Bisect
variable {n i j : ℕ} {z y : Board n}
abbrev Axis (h : 0 < n) := {x : Board n // active x ∧ reflection3 h x=x}
theorem mirrorAround (h : 0 < n) (a : around z y) : around (reflection3 h z) (reflection3 h y) := by
  rcases a with rfl|rfl|rfl <;> simp [around,reflectRotation,turnCube]
theorem axisUnique (h : 0 < n) (a : reflection3 h z=z) (b : reflection3 h y=y)
    (r : around z y) : z=y := by
  rcases r with rfl|rfl|rfl
  · rfl
  · rw [reflectRotation,a] at b
    exact (injectTurn b).symm
  · rw [reflectRotation,reflectRotation,turnCube,a] at b
    exact (injectTurn b).trans b
theorem onAxis (h : 0 < n) (a : active z) (r : around (reflection3 h z) z) :
    ∃ x : Axis h, around z x.val := by
  rcases r with e|e|e
  · exact ⟨⟨z,a,e⟩,.inl rfl⟩
  · refine ⟨⟨turn3 n z,turnActive a,?_⟩,.inr (.inl rfl)⟩
    rw [reflectRotation,e]
  · refine ⟨⟨turn3 n (turn3 n z),turnActive (turnActive a),?_⟩,.inr (.inr rfl)⟩
    rw [reflectRotation,reflectRotation,turnCube]
    have g := congrArg (turn3 n) (congrArg (turn3 n) e)
    rw [turnCube] at g;exact g
noncomputable def alignAxis (h : 0 < n) : FixedReps h ≃ Axis h := by
  have a (x : FixedReps h) := onAxis h (.inl x.val.property.1) x.property
  let f (x : FixedReps h) := (a x).choose
  have r (x : FixedReps h) : around x.val.val (f x).val := (a x).choose_spec
  apply Equiv.ofBijective f
  constructor
  · intro x y e
    have t := r x
    rw [e] at t
    exact Subtype.ext (Subtype.ext (pickUnique x.val.property y.val.property (aroundJoin t (aroundFlip (r y)))))
  · intro x
    obtain ⟨y,b⟩ := pickOne x.property.1
    have g := mirrorAround h b
    rw [x.property.2] at g
    let u : FixedReps h := ⟨y,aroundJoin (aroundFlip g) b⟩
    exact ⟨u,Subtype.ext (axisUnique h (f u).property.2 x.property.2 (aroundFlip (aroundJoin b (r u))))⟩
theorem axisCard3 (h : 0 < n) : Nat.card (Axis h)=singleCount h :=
  (Nat.card_congr (alignAxis h).symm).trans (fixedCount h)
theorem zeroB (h : 0 < n) (z : Board n) : sideB 0 (reflection3 h z) ↔ sideC 0 z := by
  have t := zeroMirror h (turn3 n (turn3 n z))
  rw [reflectRotation,reflectRotation,turnCube,turnA,turnA,turnB] at t
  exact t
theorem innerB (h : 0 < n) (z : Board n) (l : 0 < i) (m : i < n) :
    sideB i (reflection3 h z) ↔ sideB (n-i) z := by
  have t := innerMirror h (turn3 n (turn3 n z)) l m
  rw [reflectRotation,reflectRotation,turnCube,turnA,turnC,turnA] at t
  exact t
theorem innerC (h : 0 < n) (z : Board n) (l : 0 < i) (m : i < n) :
    sideC i (reflection3 h z) ↔ sideA (n-i) z := by
  have t := innerMirror h (turn3 n z) l m
  rw [reflectRotation,turnA,turnB,turnC] at t
  exact t
theorem axisNoncorner (h : 0 < n) (s : reflection3 h z=z) (l : 0 < i) (m : i < n)
    (a : sideA i z) : n-i≤ i ∧ sideC (n-i) z := by
  have t := innerMirror h z l m
  rw [s] at t
  exact ⟨orderedLast m (by omega) a (t.mp a),t.mp a⟩
theorem axisNoA (h : 0 < n) (s : reflection3 h z=z) (a : active z) (r : ¬hasA z) :
    n%2=0 ∧ sideB (n/2) z ∧ ¬hasC z := by
  have t := zeroB h z
  rw [s] at t
  have c : ¬hasC z := by
    rintro ⟨⟨i,m⟩,u⟩
    change sideC i z at u
    by_cases b : i=0
    · subst i
      exact r ⟨⟨0,h⟩,(turnC _).mp (completePair h ((turnA _).mpr (t.mpr u)) ((turnB _).mpr u))⟩
    have f := innerC h z (by omega : 0 < i) m
    rw [s] at f
    exact r ⟨⟨n-i,by omega⟩,f.mp u⟩
  obtain ⟨⟨i,m⟩,u⟩ := (a.resolve_left r).resolve_right c
  change sideB i z at u
  by_cases b : i=0
  · subst i;exact False.elim (c ⟨⟨0,h⟩,t.mp u⟩)
  have f := innerB h z (by omega : 0 < i) m
  rw [s] at f
  have e := exclusive _ m (show n-i < n by omega) ((turnA _).mpr u) ((turnA _).mpr (f.mp u))
  exact ⟨by omega,by rwa [show n/2=i by omega],c⟩
abbrev CornerAxis (h : 0 < n) := {z : Board n // sideA 0 z ∧ reflection3 h z=z}
abbrev MiddleSolo (h : 0 < n) :=
  {z : Board n // ¬hasA z ∧ sideB (n/2) z ∧ ¬hasC z ∧ reflection3 h z=z}
theorem axisPair (h : 0 < n) (j : Fin (n/2)) :
    ∃ x : Axis h, sideA (n-1-j.val) x.val := by
  let i := n-1-j.val
  let k := n-i
  have l : 0 < i := by unfold i;omega
  have m : i < n := by unfold i;omega
  have b : k < n := by unfold k;omega
  have d : 0 < k := by unfold k;omega
  have t := otherClass m b
  obtain ⟨⟨z,a,r⟩⟩ := t.1
  have c : sideC k z := by
    rcases r with r|r
    · have e := orderedPair m b a r
      have g : k=i := by unfold k i at *;omega
      rw [g] at r ⊢;exact completePair m a r
    exact r
  have v : sideA i (reflection3 h z) := (innerMirror h z l m).mpr c
  have w : sideC k (reflection3 h z) := (innerC h z d b).mpr (by rw [show n-k=i by unfold k;omega];exact a)
  exact ⟨⟨z,.inl ⟨⟨i,m⟩,a⟩,congrArg Subtype.val (t.2.elim ⟨_,v,.inr w⟩ ⟨_,a,.inr c⟩)⟩,a⟩
noncomputable def splitAxis (h : 0 < n) :
    CornerAxis h ⊕ Fin (n/2) ⊕ MiddleSolo h ≃ Axis h := by
  let f : CornerAxis h ⊕ Fin (n/2) ⊕ MiddleSolo h → Axis h
    | .inl x => ⟨x.val,.inl ⟨⟨0,h⟩,x.property.1⟩,x.property.2⟩
    | .inr (.inl j) => (axisPair h j).choose
    | .inr (.inr y) => ⟨y.val,.inr (.inl ⟨⟨n/2,by omega⟩,y.property.2.1⟩),y.property.2.2.2⟩
  have u (j : Fin (n/2)) : sideA (n-1-j.val) (f (.inr (.inl j))).val := (axisPair h j).choose_spec
  have p (x : CornerAxis h) (j : Fin (n/2)) (e : f (.inl x)=f (.inr (.inl j))) : False := by
    have t := u j;rw [←e] at t
    have := exclusive x.val h (by omega : n-1-j.val < n) x.property.1 t
    omega
  have q (x : CornerAxis h) (y : MiddleSolo h) (e : f (.inl x)=f (.inr (.inr y))) : False := by
    have t : sideA 0 (f (.inl x)).val := x.property.1
    rw [e] at t;exact y.property.1 ⟨⟨0,h⟩,t⟩
  have r (j : Fin (n/2)) (y : MiddleSolo h) (e : f (.inr (.inl j))=f (.inr (.inr y))) : False := by
    have t := u j;rw [e] at t;exact y.property.1 ⟨⟨n-1-j.val,by omega⟩,t⟩
  apply Equiv.ofBijective f
  constructor
  · rintro (x|j|y) (x'|j'|y') e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : Axis h => t.val) e))
    · exact (p x j' e).elim
    · exact (q x y' e).elim
    · exact (p x' j e.symm).elim
    · have t := u j;rw [e] at t
      have := exclusive _ (show n-1-j.val < n by omega) (show n-1-j'.val < n by omega) t (u j')
      rw [show j=j' by apply Fin.ext;omega]
    · exact (r j y' e).elim
    · exact (q x' y e.symm).elim
    · exact (r j' y e.symm).elim
    exact congrArg (fun a => Sum.inr (Sum.inr a)) (Subtype.ext (congrArg (fun t : Axis h => t.val) e))
  intro x
  by_cases a : hasA x.val
  · obtain ⟨⟨i,m⟩,b⟩ := a
    change sideA i x.val at b
    by_cases l : i=0
    · subst i;exact ⟨.inl ⟨x.val,b,x.property.2⟩,rfl⟩
    obtain ⟨g,c⟩ := axisNoncorner h x.property.2 (by omega) m b
    let j : Fin (n/2) := ⟨n-1-i,by omega⟩
    have t := u j
    rw [show n-1-j.val=i by unfold j;simp;omega] at t
    have w := (axisNoncorner h (f (.inr (.inl j))).property.2 (by omega) m t).2
    exact ⟨.inr (.inl j),Subtype.ext (congrArg (fun t : {z : Board n // sideA i z ∧ other (n-i) z} => t.val)
      ((otherClass m (by omega : n-i < n)).2.elim ⟨_,t,.inr w⟩ ⟨_,b,.inr c⟩))⟩
  obtain ⟨_,b,c⟩ := axisNoA h x.property.2 x.property.1 a
  exact ⟨.inr (.inr ⟨_,a,b,c,x.property.2⟩),rfl⟩
theorem axisFormula (h : 0 < n) :
    singleCount h=Nat.card (CornerAxis h)+ (n/2+Nat.card (MiddleSolo h)) := by
  have : Finite (Orbits3 n) := (rotationCount n).1
  have : Finite (Reps n) := Finite.of_equiv _ (chooseOrbit n)
  have : Finite (Axis h) := Finite.of_equiv _ (alignAxis h)
  have : Finite (CornerAxis h ⊕ Fin (n/2) ⊕ MiddleSolo h) := Finite.of_equiv _ (splitAxis h).symm
  have : Finite (CornerAxis h) := Finite.of_injective (Sum.inl (β:=Fin (n/2) ⊕ MiddleSolo h)) Sum.inl_injective
  have : Finite (MiddleSolo h) := Finite.of_injective
    (fun x : MiddleSolo h => (Sum.inr (Sum.inr x) : CornerAxis h ⊕ Fin (n/2) ⊕ MiddleSolo h))
    (by intro x y;simp)
  rw [←axisCard3,←Nat.card_congr (splitAxis h),Nat.card_sum,Nat.card_sum,Nat.card_fin]
theorem middleOdd (h : 0 < n) (a : n%2≠0) : Nat.card (MiddleSolo h)=0 := by
  have : IsEmpty (MiddleSolo h) :=
    ⟨fun x => a (axisNoA h x.property.2.2.2
      (.inr (.inl ⟨⟨n/2,by omega⟩,x.property.2.1⟩)) x.property.1).1⟩
  simp
open PowerSeries
theorem axisCriterion : series*den=num ↔
    ∀ n : ℕ, ∀ h : 0 < n, Nat.card (CornerAxis h)+Nat.card (MiddleSolo h)=targetSingle n-n/2 := by
  rw [exactCriterion]
  apply forall_congr';intro n
  apply forall_congr';intro h
  rw [axisFormula]
  unfold targetSingle;split_ifs <;> omega
end Census
end
/- Solo -/
section
namespace Census
open OMA.S_oeis_a197988
variable {n : ℕ} {z : Board n}
theorem otherMirror (h : 0 < n) (a : sideA 0 z) (j : Fin n) (b : other j.val z) :
    other (triFlip j).val (reflection3 h z) := by
  have r : sideB j.val z := by
    rcases b with t|t
    · exact t
    have g := orderedLast h j.isLt a t
    rw [show j.val=0 by omega] at t ⊢
    exact completeLast h a t
  by_cases e : j.val=0
  · have g : (triFlip j).val=0 := by simp [triFlip,rev,e]
    rw [e] at r
    rw [g]
    exact .inl ((zeroB h z).mpr (completePair h a r))
  have l := j.isLt
  have g : (triFlip j).val=n-j.val := by simp [triFlip,rev,e]
  rw [g]
  exact .inl ((innerB h z (by omega : 0 < n-j.val) (by omega)).mpr (by rwa [Nat.sub_sub_self l.le]))
abbrev CornerSolo (h : 0 < n) := {x : CornerAxis h // ¬multiple x.val}
abbrev CornerMany (h : 0 < n) := {x : CornerAxis h // multiple x.val}
noncomputable def corners (h : 0 < n) :
    {j : Fin n // triFlip j=j} ≃ CornerMany h := by
  let board (j : Fin n) := (otherClass h j.isLt).1.some
  have g (j : Fin n) : sideA 0 (board j).val ∧ other j.val (board j).val := (board j).property
  have fixed (j : Fin n) : reflection3 h (board j).val=(board j).val ↔ triFlip j=j := by
    have a := (g j).1
    have b := (g j).2
    have t := otherMirror h a j b
    constructor
    · intro e;rw [e] at t
      exact Fin.ext (otherUnique h (triFlip j).isLt j.isLt a t b)
    intro e;rw [e] at t
    exact congrArg Subtype.val ((otherClass h j.isLt).2.elim
      ⟨_,(zeroMirror h _).mpr a,t⟩ (board j))
  let f (j : {j : Fin n // triFlip j=j}) : CornerMany h :=
    ⟨⟨_,(g j.val).1,(fixed _).mpr j.property⟩,j.val,(g j.val).2⟩
  apply Equiv.ofBijective f
  constructor
  · intro j k e
    have t : (board j.val).val=(board k.val).val := congrArg (fun x : CornerMany h => x.val.val) e
    exact Subtype.ext (Fin.ext (otherUnique h j.val.isLt k.val.isLt (g j.val).1 (g j.val).2
      (by rw [t];exact (g k.val).2)))
  rintro ⟨⟨z,a,b⟩,j,c⟩
  have t : (board j).val=z := congrArg Subtype.val ((otherClass h j.isLt).2.elim (board j) ⟨z,a,c⟩)
  exact ⟨⟨j,(fixed j).mp (by rw [t,b])⟩,Subtype.ext (Subtype.ext t)⟩
theorem cornerFormula (h : 0 < n) :
    Nat.card (CornerAxis h)=(1+if n%2=0 then 1 else 0)+Nat.card (CornerSolo h) := by
  classical
  have : Finite (Orbits3 n) := (rotationCount n).1
  have : Finite (Reps n) := Finite.of_equiv _ (chooseOrbit n)
  have : Finite (Axis h) := Finite.of_equiv _ (alignAxis h)
  have : Finite (CornerAxis h ⊕ Fin (n/2) ⊕ MiddleSolo h) := Finite.of_equiv _ (splitAxis h).symm
  have : Finite (CornerAxis h) := Finite.of_injective (Sum.inl (β:=Fin (n/2) ⊕ MiddleSolo h)) Sum.inl_injective
  rw [←Nat.card_congr (Equiv.sumCompl (fun x : CornerAxis h => multiple x.val)),Nat.card_sum,
    ←triFixed h,Nat.card_congr (corners h)]
open PowerSeries
theorem soleCriterion : series*den=num ↔
    ∀ n : ℕ, ∀ h : 0 < n, Nat.card (CornerSolo h)+Nat.card (MiddleSolo h)=
      ((n+1)/2-1-(if n%3=0 then 1 else 0))+(if n%2=0 then n-2 else 0) := by
  rw [axisCriterion]
  apply forall_congr';intro n
  apply forall_congr';intro h
  rw [cornerFormula]
  unfold targetSingle;split_ifs <;> omega
end Census
end
/- Bounds -/
section
namespace Census
open OMA.S_oeis_a197988 PowerSeries
variable {n : ℕ}
theorem cornerBound (h : 0 < n) : Nat.card (CornerSolo h)+n ≤ (n+1)*(n+2)/6 := by
  let f : CornerSolo h → soleAt n 0 := fun x => ⟨_,x.val.property.1,x.property⟩
  have g : Function.Injective f := fun x y e => Subtype.ext (Subtype.ext
    (congrArg (fun t : soleAt n 0 => t.val) e))
  have := (onlyOneCount h).1
  have t := (onlyOneCount h).2
  simp only [mul_zero,zero_mul,add_zero] at t
  exact (Nat.add_le_add_right (Nat.card_le_card_of_injective _ g) _).trans_eq t
theorem midBound (h : 0 < n) :
    Nat.card (MiddleSolo h)+n ≤ ((n+1)*(n+2)+2*(n/2)*(n-n/2))/6 := by
  let f : MiddleSolo h → soleAt n (n/2) := fun x => ⟨turn3 n x.val,
    (turnA _).mpr x.property.2.1,by
      rw [multipleIff,moveB,moveC]
      exact not_or.mpr ⟨x.property.2.2.1,x.property.1⟩⟩
  have g : Function.Injective f := fun x y e => Subtype.ext (injectTurn
    (congrArg (fun t : soleAt n (n/2) => t.val) e))
  have r := onlyOneCount (show n/2 < n by omega)
  have := r.1
  exact (Nat.add_le_add_right (Nat.card_le_card_of_injective _ g) _).trans_eq r.2
theorem smallCorner (h : 0 < n) (b : n≤3) : Nat.card (CornerSolo h)=0 := by
  have t := cornerBound h
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl <;> omega
theorem smallMiddle (h : 0<2) : Nat.card (MiddleSolo h)=0 := by
  have t := midBound h;omega
def CornerStep := ∀ m : ℕ, ∀ h : 0 < m,
  Nat.card (CornerSolo (show 0 < m+3 by omega))=Nat.card (CornerAxis h)
def MiddleStep := ∀ m : ℕ, ∀ h : 0 < m, m%2=0 →
  Nat.card (MiddleSolo (show 0 < m+2 by omega))=Nat.card (MiddleSolo h)+2
theorem fromSteps (c : CornerStep) (b : MiddleStep) :
    (∀ n : ℕ, 0 < n → Finite (Classes (boundary n))) ∧ series*den=num := by
  refine ⟨officialFinite,soleCriterion.mpr ?_⟩
  have C (n : ℕ) (h : 0 < n) : Nat.card (CornerSolo h)=(n+1)/2-1-(if n%3=0 then 1 else 0) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases t : n≤3
      · rw [smallCorner h t];split <;> omega
      obtain ⟨m,p,rfl⟩ : ∃ m, 0 < m ∧ n=m+3 := ⟨n-3,by omega,by omega⟩
      rw [c m p,cornerFormula,ih m (by omega) p];split_ifs <;> omega
  intro n h
  rw [C]
  congr 1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    split
    next e =>
      by_cases t : n=2
      · subst n;exact smallMiddle _
      obtain ⟨m,p,rfl⟩ : ∃ m, 0 < m ∧ n=m+2 := ⟨n-2,by omega,by omega⟩
      rw [b m p (by omega),ih m (by omega) p];split <;> omega
    next e => exact middleOdd h e
end Census
end
/- Survive -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex Bisect
variable {M N P Q : MapData} {d x : D M} {z : D N} {p a b c k n i j m : ℕ} {ts u v : List ℕ}
def core (M : MapData) (d : D M) (k : ℕ) (x : D M) :=
  x ∉ outside M ∧ ∀ i < k, ¬(face M).SameCycle (M.flip (along M d i)) x
structure TraceIn (M N : MapData) (f : D N → D M) : Prop where
  inj : Function.Injective f
  fl : ∀ x, f (N.flip x)=M.flip (f x)
  tr : ∀ x, Trace.Jump M.turn (Set.range f) (f x) (f (N.turn x))
theorem traceOld (K : Keep M) : TraceIn M K.small K.old := by
  refine ⟨K.inj,K.flip,fun x => ?_⟩
  have e : Set.range K.old=K.S := by
    funext y;exact propext ⟨by rintro ⟨t,rfl⟩;exact (K.e.symm t).property,oldExists⟩
  rw [e];exact jumpOld K x
theorem TraceIn.join {f : D N → D M} {g : D P → D N} (r : TraceIn M N f) (s : TraceIn N P g) :
    TraceIn M P (f ∘ g) := by
  refine ⟨r.inj.comp s.inj,fun x => by simp [s.fl,r.fl],fun x => ?_⟩
  have sub : ∀ y, Set.range (f ∘ g) y → Set.range f y := by rintro _ ⟨v,rfl⟩;exact ⟨_,rfl⟩
  have aux (u v : D N) (h : Trace.Jump N.turn (Set.range g) u v) :
      Trace.Jump M.turn (Set.range (f ∘ g)) (f u) (f v) := by
    induction h with
    | hit a =>
      obtain ⟨t,e⟩ := a
      exact (r.tr _).restrict sub ⟨t,congrArg f e⟩
    | skip e _ ih =>
      exact (r.tr _).addLast sub (by rintro ⟨t,h⟩;exact e ⟨t,r.inj h⟩) ih
  exact aux _ _ (s.tr x)
variable (w : Slot M d k) (X : Output M (M.flip d) (Slot.block M d k) p k)
include w in
theorem tailOld (_l : k≤4) (h : k+i < (outside M).card) :
    X.K.old (along X.K.small X.nextD (1+i))=along M d (k+i) := by
  rw [←chain X.nextD 1 i]
  change X.K.old (X.behind i)=_
  rw [X.walkTail,straight X.frame.stretch.outer i (by rw [X.frame.len];omega),w.end_eq X];exact chain _ _ _
include w in
theorem firstCore (x : D X.K.small) :
    x ∉ outside X.K.small ↔ core M d k (X.K.old x) := by
  rw [outsideAfter X.frame.cut X.frame.line X.reroot,zone,not_or]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun t => b (orb.mp t),fun i l t => a (SameCycle.trans ?_ t)⟩
    exact orb.mp (w.sub X.frame.cut.localData (Slot.mem l))
  · rintro ⟨a,b⟩
    exact ⟨b 0 w.pos,fun t => a (orb.mpr t)⟩
include w in
theorem oneCover (h : core M d k x) : ∃ y, X.K.old y=x := by
  apply oldExists
  exact free X.frame.cut (fun e => e.elim (h.2 0 w.pos) (fun t => h.1 (orb.mpr t)))
include w in
theorem tailCore (l : 3 ≤ k) (r : k≤4) (b : k+m < (outside M).card) (pos : 0 < m) (x : D X.K.small) :
    core X.K.small X.nextD (m+1) x ↔ core M d (k+m) (X.K.old x) := by
  have E (i : ℕ) (h : i < m) :
      (face X.K.small).SameCycle (X.K.small.flip (along X.K.small X.nextD (1+i))) x ↔
      (face M).SameCycle (M.flip (along M d (k+i))) (X.K.old x) := by
    rw [←orb,←orb,←tailOld w X r (by omega),←X.oldFace (extAlong X.nextRim _)]
    simp [mem_image,X.K.inj.eq_iff]
  have F : (face X.K.small).SameCycle (X.K.small.flip X.nextD) x ↔
      (face M).SameCycle (M.flip (along M d k)) (X.K.old x) := by
    rw [←orb,←orb,along,←w.end_eq X,←X.nextFace l (by omega)]
    simp [mem_image,X.K.inj.eq_iff]
  unfold core
  rw [firstCore w X]
  constructor
  · rintro ⟨⟨a,g⟩,t⟩
    refine ⟨a,fun j v => ?_⟩
    by_cases u : j < k
    · exact g _ u
    rw [←Nat.add_sub_of_le (show k ≤ j by omega),←E _ (by omega)]
    exact t _ (by omega)
  rintro ⟨a,t⟩
  refine ⟨⟨a,fun j v => t _ (by omega)⟩,fun j v => ?_⟩
  cases j with
  | zero => exact fun u => t k (by omega) (F.mp u)
  | succ j =>
    rw [Nat.add_comm j, E _ (by omega)]
    exact t _ (by omega)
theorem traceRow (a : Records p d k ts z) (l : Line M d k ts) :
    ∃ f : D N → D M, TraceIn M N f ∧
      (∀ x, x ∉ outside N ↔ core M d (k+ts.sum) (f x)) ∧
      (∀ x, core M d (k+ts.sum) x → x ∈ Set.range f) ∧
      ∀ i, k+ts.sum+i < (outside M).card →
        f (along N z (6-lastK k ts+i))=along M d (k+ts.sum+i) := by
  induction a with
  | @last M d k w X =>
    simp only [List.sum_nil,Nat.add_zero]
    refine ⟨_,traceOld X.K,firstCore w X,fun _ => oneCover w X,fun i b => ?_⟩
    have j := l.hi
    rw [←tailOld w X j b,Disk.Output.nextD]
    change X.K.old (along _ _ (6-k+i))=X.K.old (along _ (along _ _ (5-k)) (1+i))
    rw [chain,show 5-k+(1+i)=6-k+i by omega]
  | @next M N d z k t ts w X r ih =>
    obtain ⟨f,g,a,c,e⟩ := ih (shiftLine l X)
    have u := l.room
    rw [List.sum_cons] at u
    have j := l.hi
    have v := (l.tail).1
    have H := tailCore w X l.lo j u (by omega)
    rw [List.sum_cons]
    have L : t+1+ts.sum=t+ts.sum+1 := by omega
    rw [L] at a c e
    refine ⟨_,(traceOld X.K).join g,fun y => (a y).trans (H _),?_,?_⟩
    · intro x b
      obtain ⟨y,rfl⟩ := oneCover w X (x:=x) ⟨b.1,fun i h => b.2 _ (by omega)⟩
      obtain ⟨z,h⟩ := c y ((H y).mpr b)
      exact ⟨z,congrArg X.K.old h⟩
    intro i b
    have W := perimeter X.frame.cut X.frame.line X.reroot
    rw [X.frame.len,X.frame.hex] at W
    rw [Function.comp_apply,lastK_cons,e i (by omega),
      show t+ts.sum+1+i=1+(t+ts.sum+i) by omega,tailOld w X j (by omega),←Nat.add_assoc k]
theorem tracedRange {f : D N → D M} (g : TraceIn M N f) (h : Local N) (q : Local M)
    (a : ∀ y, y ∉ outside N ↔ core M d k (f y))
    (b : ∀ y, core M d k y → y ∈ Set.range f) (x : D M) :
    x ∈ Set.range f ↔ core M d k x ∨ core M d k (M.flip x) := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [←g.fl,←a,←a]
    exact or_iff_not_imp_left.mpr (fun e => Disk.Output.otherFace h (not_not.mp e))
  rintro (e|e)
  · exact b _ e
  obtain ⟨y,r⟩ := b _ e
  exact ⟨N.flip y,by rw [g.fl,r,q.inv]⟩
theorem traceReverse {f : D N → D M} (g : TraceIn M N f) :
    TraceIn (reflected M) (reflected N) f := by
  refine ⟨g.inj,g.fl,fun x => ?_⟩
  have t := g.tr (N.turn.symm x)
  rw [Equiv.apply_symm_apply] at t
  exact t.reverse ⟨_,rfl⟩
theorem traceIso {f : D N → D M} {g : D P → D M} (a : TraceIn M N f) (b : TraceIn M P g)
    (r : ∀ x, x ∈ Set.range f ↔ x ∈ Set.range g) {x : D N} {y : D P} (h : f x=g y) :
    SameMarked N P x y := by
  have u (x : D N) : ∃ t, g t=f x := (r _).mp ⟨x,rfl⟩
  choose F e using u
  have v : Function.Bijective F := by
    constructor
    · intro i j k;apply a.inj;rw [←e,k,e]
    intro t
    obtain ⟨z,l⟩ := (r _).mpr ⟨t,rfl⟩
    exact ⟨z,b.inj ((e z).trans l)⟩
  refine ⟨Equiv.ofBijective F v,fun z => ?_,fun z => ?_,b.inj ((e x).trans h)⟩
  · change F _=P.flip (F z)
    apply b.inj;rw [e,b.fl,e,a.fl]
  change F _=P.turn (F z)
  apply b.inj
  have k := b.tr (F z)
  rw [e,show Set.range g=Set.range f by ext;exact (r _).symm] at k
  rw [e];exact (a.tr z).unique k
theorem mirroredCore (h : Local M) (l : 0 < k) (x : D M) :
    core (reflected M) (M.flip (along M d (k-1))) k (M.flip x) ↔ core M d k x := by
  have e (i : ℕ) (b : i < k) :
      along (reflected M) (M.flip (along M d (k-1))) i=M.flip (along M d (k-1-i)) := by
    have t := reverseWalk h d (k-1-i) i
    rw [Nat.sub_add_cancel (by omega : i ≤ k-1)] at t;exact t
  unfold core
  rw [reflectOuter h]
  have r : M.flip x ∈ (outside M).map M.flip.toEmbedding ↔ x ∈ outside M := by simp
  rw [r]
  apply and_congr_right;intro _
  have u (i : ℕ) (b : i < k) :
      (face (reflected M)).SameCycle ((reflected M).flip
        (along (reflected M) (M.flip (along M d (k-1))) i)) (M.flip x) ↔
      (face M).SameCycle (M.flip (along M d (k-1-i))) x := by
    rw [e _ b];exact reflectCyc h _ _
  constructor
  · intro a i b
    have t := a (k-1-i) (by omega)
    rw [u _ (by omega),show k-1-(k-1-i)=i by omega] at t
    exact t
  intro a i b;rw [u _ b];exact a _ (by omega)
end Census
end
/- Commute -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex Bisect
variable {M N P Q : MapData} {d x : D M} {z : D N} {p a b c k n i j m : ℕ} {ts u v : List ℕ}
def Ax (M : MapData) (d : D M) (j : ℕ) :=
  SameMarked M (reflected M) d (M.flip (along M d j))
def Fix (P : Mark → Prop) (j : ℕ) (x : Mark) := P x ∧ Ax x.map x.dart j
abbrev Fx (P : Mark → Prop) (j : ℕ) := MarkedClasses (Fix P j)
abbrev Board4 (a b c d j : ℕ) := Fx (Plain 2 (W a b c d)) j
theorem periodAlong (o : d ∈ outside M) (i : ℕ) :
    along M d ((outside M).card+i)=along M d i := by rw [←chain,lap o]
theorem reverseIndex (h : Local M) (o : d ∈ outside M) (r : b+c=a ∨ b+c=(outside M).card+a) :
    along (reflected M) (M.flip (along M d a)) c=M.flip (along M d b) := by
  have g := reverseWalk h d b c
  rcases r with r|r
  · rwa [r] at g
  rwa [r,periodAlong o] at g
theorem moveAx (h : Local M) (o : d ∈ outside M)
    (e : i+(i+b)=a ∨ i+(i+b)=(outside M).card+a) :
    Ax M d a ↔ Ax M (along M d i) b := by
  unfold Ax
  rw [←alongIso (x:=d) (N:=reflected M) i,chain,reverseIndex h o (b:=i+b) (by omega)]
theorem axRev : Ax M d a ↔ Cut2.Rev M M d (M.flip (along M d a)) := by
  constructor
  · rintro ⟨e,f,t,g⟩
    exact ⟨e,f,fun x => (congrArg M.turn (t x)).trans (apply_inv_self_aux _ _),g⟩
  rintro ⟨e,f,t,g⟩
  exact ⟨e,f,fun x => (M.turn.eq_symm_apply).mpr (t x),g⟩
theorem isoJoin {x : D M} {y : D N} {z : D P} (g : SameMarked M N x y)
    (h : SameMarked N P y z) : SameMarked M P x z := by
  obtain ⟨f,m,n,l⟩ := g
  obtain ⟨g,o,p,u⟩ := h
  exact ⟨f.trans g,fun t => by simp [m,o],fun t => by simp [n,p],by simp [l,u]⟩
theorem isoRev {x : D M} {y : D N} (g : SameMarked M N x y) : SameMarked N M y x :=
  sameSymm (y:=⟨M,x⟩) (z:=⟨N,y⟩) g
theorem mirrorClean (l : legal k ts)
    (pal : (sourceWord k ts []).reverse=sourceWord k ts []) (pv : v.reverse=v)
    (g : Clean p k ts v ⟨M,d⟩) :
    Clean p k ts v ⟨reflected M,M.flip (along M d (k+ts.sum-1))⟩ := by
  obtain ⟨⟨q,o,w⟩,t⟩ := g
  change Proper p M at q
  change d ∈ outside M at o
  change boundaryWord M d=sourceWord k ts v at w
  have h := q.basic
  have a := l.1
  refine ⟨⟨reflectProper q,?_,?_⟩,?_⟩
  · change M.flip _ ∈ outside (reflected M)
    rw [reflectOuter h];exact Finset.mem_map_of_mem _ (extAlong o _)
  · have f : sourceWord k ts v=sourceWord k ts [] ++ v := by simp [sourceWord,List.append_assoc]
    have r := rollWord o (w.trans f)
    have len : (sourceWord k ts []).length=k+ts.sum+1 := by
      simp [sourceWord,stripLen (u:=ts) (fun i b => by have := l.2.2 i b;omega)];omega
    rw [len] at r
    have u := reverseWord h (extAlong o (k+ts.sum+1))
    rw [r,List.reverse_append,pv,pal,←f,reverseIndex h o (b:=k+ts.sum-1) (by omega)] at u
    exact u
  intro i b
  change six (reflected M) (along (reflected M) (M.flip (along M d (k+ts.sum-1))) i)
  rw [reverseIndex h o (b:=k+ts.sum-1-i) (by omega)]
  change (orbit (face (reflected M)) (M.flip (M.flip _))).card=6
  rw [reflectOrb h,card_map]
  exact t _ (by omega)
theorem commutes {y : D P} {w : D N}
    (h : Proper p M) (o : d ∈ outside M)
    (a : Records p d k ts (along N w b)) (u : Line M d k ts)
    (r : Records p (M:=reflected M) (M.flip (along M d (k+ts.sum-1))) k ts (along P y b))
    (v : Line (reflected M) (M.flip (along M d (k+ts.sum-1))) k ts)
    (q : Proper p N) (s : Proper p P) (j : w ∈ outside N)
    (Y : 0 < m) (B : b+(6-lastK k ts)=m)
    (C : (outside N).card+(k+ts.sum)=(outside M).card+m) :
    SameMarked P (reflected N) y (N.flip (along N w (m-1))) := by
  obtain ⟨f,F,A,Dd,E⟩ := traceRow a u
  obtain ⟨g,G,R,T,U⟩ := traceRow r v
  have L := u.room
  have l := u.lo
  have H := h.basic
  have e : (outside (reflected M)).card=(outside M).card := by rw [reflectOuter H,card_map]
  have Z (x : D M) : x ∈ Set.range g ↔ x ∈ Set.range f := by
    rw [tracedRange G s.basic (reflectProper h).basic R T,tracedRange F q.basic H A Dd]
    have V := mirroredCore H (d:=d) (k:=k+ts.sum) (by omega)
    change _ ∨ core (reflected M) _ _ (M.flip x) ↔ _
    have t := V (M.flip x)
    rw [H.inv] at t
    rw [V,t,or_comm]
  rw [←alongIso (M:=P) (N:=reflected N) m]
  apply traceIso G (traceReverse F) Z
  let I := (outside M).card-(k+ts.sum)-1
  have W : k+ts.sum+I+1=(outside M).card := by unfold I;omega
  have J : m+I+1=(outside N).card := by omega
  rw [reverseIndex q.basic j (b:=m+I) (by omega)]
  have A1 := U 0 (by omega)
  have A2 := E I (by omega)
  rw [chain,Nat.add_zero,Nat.add_zero,B] at A1
  rw [chain,←Nat.add_assoc,B] at A2
  rw [A1,F.fl,A2,reverseIndex H o (b:=k+ts.sum+I) (by omega)]
def bridges (p k : ℕ) (ts : List ℕ) (b : ℕ) (x y : Mark) :=
  Records p x.dart k ts (along y.map y.dart b)
theorem bridgeBoth {L : List ℕ} (l : legal k ts) (s : Smooth v) (e : codes k ts=4::L) :
    (∀ x, Clean p k ts v x → ∃ y, Plain p (newWord 4 L v) y ∧ bridges p k ts (Width L) x y) ∧
    (∀ y, Plain p (newWord 4 L v) y → ∃ x, Clean p k ts v x ∧ bridges p k ts (Width L) x y) := by
  let f (i : ℕ) := v[i-1]?.getD 0
  have w : readAt f 1 v.length=v := by
    apply List.ext_getElem
    · simp [readAt]
    intro i a b
    simp [readAt,f,List.getElem?_eq_getElem b]
  rw [cleanEq l s w]
  constructor
  · intro x a
    obtain ⟨y,h,t⟩ := AddHex.down l (safeRest s w) a
    rw [hexShapeTarget l (by omega)] at h
    obtain ⟨g,z,j,U,r,o,b,m⟩ := h
    rw [e] at r;cases r
    rw [Nat.add_sub_cancel,w] at m
    rw [←b] at t
    exact ⟨⟨y.map,z⟩,⟨g,o,m⟩,t⟩
  intro y a
  have g : HexSmall p k ts (v.length+1) f (shift (Width L) y) := by
    rw [hexShapeTarget l (by omega)]
    exact ⟨a.1,y.dart,4,L,e,a.2.1,rfl,by rw [Nat.add_sub_cancel,w];exact a.2.2⟩
  obtain ⟨x,t,h⟩ := AddHex.up l g
  exact ⟨x,t,h⟩
theorem cleanLine (l : legal k ts) (s : Smooth v) (g : Clean p k ts v ⟨M,d⟩) :
    Line M d k ts := by
  let f (i : ℕ) := v[i-1]?.getD 0
  have w : readAt f 1 v.length=v := by
    apply List.ext_getElem
    · simp [readAt]
    intro i a b
    simp [readAt,f,List.getElem?_eq_getElem b]
  rw [cleanEq l s w] at g;exact g.2.1
theorem rowAx {L : List ℕ} (l : legal k ts) (s : Smooth v) (e : codes k ts=4::L)
    (pal : (sourceWord k ts []).reverse=sourceWord k ts []) (pv : v.reverse=v)
    (g : Clean p k ts v ⟨M,d⟩) (b : Plain p (newWord 4 L v) ⟨N,z⟩)
    (a : Records p d k ts (along N z (Width L))) :
    Ax M d (k+ts.sum-1) ↔ Ax N z (Width L+1) := by
  have t := mirrorClean l pal pv g
  obtain ⟨⟨P,y⟩,q,r⟩ := (bridgeBoth l s e).1 _ t
  change Records p (M:=reflected M) (M.flip (along M d (k+ts.sum-1))) k ts (along P y (Width L)) at r
  have C := perimeterRow a l
  rw [e,Width,List.map_cons,List.sum_cons] at C
  have H := commutes (M:=M) (N:=N) (P:=P) g.1.1 g.1.2.1 a (cleanLine l s g) r (cleanLine l s t)
    b.1 q.1 b.2.1 (m:=Width L+2) (by omega) (by rw [firstCode e])
    (by unfold Width;omega)
  unfold Ax
  rw [isoRow a r,alongIso]
  exact ⟨fun u => isoJoin u H,fun u => isoJoin u (isoRev H)⟩
noncomputable def symmetricRow {L : List ℕ} (p : ℕ) (l : legal k ts) (s : Smooth v)
    (e : codes k ts=4::L) (pal : (sourceWord k ts []).reverse=sourceWord k ts []) (pv : v.reverse=v) :
    Fx (Clean p k ts v) (k+ts.sum-1) ≃ Fx (Plain p (newWord 4 L v)) (Width L+1) := by
  have B := bridgeBoth (p:=p) l s e
  apply correspond (bridges p k ts (Width L))
  · rintro ⟨M,x⟩ ⟨g,u⟩
    obtain ⟨⟨N,y⟩,b,r⟩ := B.1 _ g
    exact ⟨_,⟨b,(rowAx l s e pal pv g b r).mp u⟩,r⟩
  · rintro ⟨N,y⟩ ⟨b,u⟩
    obtain ⟨⟨M,x⟩,g,r⟩ := B.2 _ b
    exact ⟨_,⟨g,(rowAx l s e pal pv g b r).mpr u⟩,r⟩
  · intro x y z w r t;exact (isoRow r t).trans (alongIso _)
end Census
end
/- Blocks -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex Bisect
variable {M N P Q : MapData} {d x : D M} {z : D N} {p a b c k n i j m : ℕ} {ts u v : List ℕ}
theorem palJoin (u : List ℕ) (a : ℕ) (e : u ++ [2,2]=[2,2] ++ u.reverse) :
    (side a ++ u ++ side a) ++ [2,2]=[2,2] ++ (side a ++ u ++ side a).reverse := by
  rw [List.append_assoc,sideMirror,←List.append_assoc, List.append_assoc (side a) u,e,
    ←List.append_assoc,sideMirror]
  simp only [List.reverse_append,List.append_assoc]
theorem palBody (u : List ℕ) (h : u ++ [2,2]=[2,2] ++ u.reverse) :
    ([3] ++ (u ++ [2,2,3])).reverse=[3] ++ (u ++ [2,2,3]) := by
  have t : u ++ [2,2,3]=(u ++ [2,2]) ++ [3] := by rw [List.append_assoc];rfl
  rw [t,List.reverse_append,List.reverse_append,List.reverse_append,h,List.append_assoc];rfl
theorem palTail (a : ℕ) (h : v ++ [2,2]=[2,2] ++ v.reverse) :
    (tailWord a a v).reverse=tailWord a a v := by
  have e := palJoin v a h
  have g : side a ++ v ++ side a ++ [2,2]=[2] ++ tailWord a a v ++ [2] := by
    simp [side,tailWord,pairs,List.append_assoc]
  have t : (side a ++ v ++ side a ++ [2,2]).reverse=side a ++ v ++ side a ++ [2,2] := by
    rw [List.reverse_append,e];rfl
  rw [g,List.reverse_append,List.reverse_append] at t
  simpa [List.append_assoc] using t
noncomputable def rotateFx (p : ℕ) (u v : List ℕ) :
    Fx (Plain p (u++v)) u.length ≃ Fx (Plain p (v++u)) v.length := by
  have c {M : MapData} {d : D M} (w : boundaryWord M d=u++v) :
      (outside M).card=u.length+v.length := by simpa [boundaryWord] using congrArg List.length w
  apply moveMark u.length
  · rintro ⟨M,d⟩ ⟨⟨q,o,w⟩,a⟩
    exact ⟨⟨q,extAlong o _,rollWord o w⟩,(moveAx q.basic o (by rw [c w];omega)).mp a⟩
  rintro ⟨M,d⟩ ⟨⟨q,o,w⟩,a⟩
  have t := rollWord o w
  have e : along M (along M d v.length) u.length=d := by
    rw [chain,←List.length_append,←w,boundaryWord,List.length_map,List.length_range,lap o]
  refine ⟨⟨M,along M d v.length⟩,⟨⟨q,extAlong o _,t⟩,?_⟩,congrArg (Mark.mk M) e⟩
  exact (moveAx (M:=M) q.basic o (i:=v.length) (by rw [c t];omega)).mp a
noncomputable def newStart (w : List ℕ) (b : ℕ) :
    Fx (Plain 2 ([2]++w)) (b+2) ≃ Fx (Plain 2 (w++[2])) b := by
  apply moveMark 1
  · rintro ⟨M,d⟩ ⟨⟨q,o,t⟩,h⟩
    exact ⟨⟨q,extAlong o _,rollWord (u:=[2]) o t⟩,(moveAx q.basic o (.inl (by omega))).mp h⟩
  rintro ⟨M,d⟩ ⟨⟨q,o,t⟩,h⟩
  have R := rollWord (u:=w) (v:=[2]) o t
  have e : along M (along M d w.length) 1=d := by
    rw [chain,show w.length+1=(outside M).card by simpa [boundaryWord] using (congrArg List.length t).symm,lap o]
  refine ⟨⟨M,along M d w.length⟩,⟨⟨q,extAlong o _,R⟩,?_⟩,congrArg (Mark.mk M) e⟩
  apply (moveAx (M:=M) q.basic (extAlong o _) (i:=1) (b:=b) (.inl (by omega))).mpr
  rw [e];exact h
def Given (w : List ℕ) (T : Mark → Prop) (z : Mark) := Plain 2 w z ∧ T z
noncomputable def blockMove {T : Mark → Prop} {L V : List ℕ}
    (l : legal k ts) (s : Smooth v) (e : codes k ts=4::L)
    (pal : (sourceWord k ts []).reverse=sourceWord k ts []) (pv : v.reverse=v)
    (r : sourceWord k ts v=[3]++u) (t : newWord 4 L v=V++[2])
    (g : ∀ (M : MapData) (d : D M), Plain 2 ([3]++u) ⟨M,d⟩ →
      (T ⟨M,along M d 1⟩ ↔ ∀ i < k+ts.sum, six M (along M d i)))
    (h : a+3=k+ts.sum) (f : b=Width L+1+2) :
    Fx (Given (u++[3]) T) a ≃ Fx (Plain 2 ([2]++V)) b := by
  have A : Fx (Clean 2 k ts v) (k+ts.sum-1) ≃ Fx (Given (u++[3]) T) a := by
    apply moveMark 1
    · rintro ⟨M,d⟩ ⟨⟨z,i⟩,y⟩
      rw [r] at z
      exact ⟨⟨⟨z.1,extAlong z.2.1 _,rollWord (u:=[3]) z.2.1 z.2.2⟩,(g M d z).mpr i⟩,
        (moveAx z.1.basic z.2.1 (.inl (by omega))).mp y⟩
    rintro ⟨M,x⟩ ⟨⟨⟨q,o,w⟩,c⟩,y⟩
    obtain ⟨d,p,m,i⟩ := rollBack (M:=M) o w
    have D : along M d 1=x := by simpa [along] using m
    refine ⟨⟨M,d⟩,⟨⟨⟨q,p,by rw [r];exact i⟩,(g M d ⟨q,p,i⟩).mp (by rw [D];exact c)⟩,?_⟩,congrArg (Mark.mk M) D⟩
    apply (moveAx (M:=M) q.basic p (i:=1) (b:=a) (.inl (by omega))).mpr
    rw [D];exact y
  have B := symmetricRow 2 l s e pal pv
  rw [t] at B
  rw [f];exact A.symm.trans (B.trans (newStart V _).symm)
def vacant (a : ℕ) (z : Mark) := Clear z.map z.dart a
def doubleVac (a : ℕ) (z : Mark) :=
  vacant a z ∧ vacant a (shift (2*a+1) z)
def armsVac (a : ℕ) (z : Mark) :=
  vacant a z ∧ vacant 1 (shift (2*a+1) z) ∧ vacant a (shift (2*a+1+3) z)
abbrev Half (a b c j : ℕ) := Board4 a b c b j
abbrev Open1 (a b c : ℕ) := Fx (Given (W a b c b) (vacant a)) (2*a+1)
abbrev Open2 (a b : ℕ) := Fx (Given (W a a b b) (doubleVac a)) (4*a+2)
theorem legSum (h : 0 < a) : (leg a).sum=2*a+1 := by simp [leg,List.sum_replicate];omega
theorem runWidth (a : ℕ) : Width (run3 a)=2*a := by simp [Width,run3,List.sum_replicate,Nat.mul_comm]
theorem inputSix (l : legal k ts) (s : Smooth v)
    (q : Proper 2 M) (o : d ∈ outside M) (w : boundaryWord M d=sourceWord k ts v)
    (r : degree M (along M d 1)=2) (y : six M (along M d 1)) (t : Checks M d k ts) :
    ∀ i < k+ts.sum, six M (along M d i) :=
  (packClean q o l s (firstSix q.basic (x:=along M d 1) (by simp [along]) r y) t w).2
theorem inLeg (s : Clear M (along M d (i+1)) a) (l : 0 < a) :
    Checks M d (i+3) (leg a) := by
  have f (r j : ℕ) (e : r+j=a-1) :
      Checks M d (i+3+2*j) (List.replicate r 2 ++ [3]) := by
    have g := s (j+1) (by omega)
    rw [chain,show i+1+2*(j+1)=i+3+2*j by omega] at g
    induction r generalizing j with
    | zero => exact ⟨g,trivial⟩
    | succ r ih =>
      rw [List.replicate_succ,List.cons_append]
      exact ⟨g,by rw [show i+3+2*j+2=i+3+2*(j+1) by omega];exact ih (j+1) (by omega) (by have t:=s (j+1+1) (by omega);rw [chain,show i+1+2*(j+1+1)=i+3+2*(j+1) by omega] at t;exact t)⟩
  exact f _ 0 rfl
theorem checkAdd (h : Checks M d i ts) (g : Checks M d (i+ts.sum) u) : Checks M d i (ts++u) := by
  induction ts generalizing i with
  | nil => simpa using g
  | cons a ts ih =>
    rw [List.cons_append]
    exact ⟨h.1,ih h.2 (by simpa [Nat.add_assoc] using g)⟩
theorem clearPart (t : ∀ i < k, six M (along M d i)) (r : j+2*a < k) : Clear M (along M d j) a := by
  intro i l;rw [chain];exact t _ (by omega)
theorem tailSame (a c : ℕ) : (tailWord a a (side c)).reverse=tailWord a a (side c) :=
  palTail a (sideMirror c)
noncomputable def blockOne (a b c : ℕ) :
    Open1 a (b+1) c ≃ Half (a+1) b c (2*(a+1)+1) := by
  let v := tailWord b b (side c)
  have l := legOK a
  have s : Smooth v := smoothTail (n:=1) ⟨[c],rfl,by simp⟩
  have w : firstSlot a+(others a).sum=2*a+1+3 := by
    cases a <;> simp [firstSlot,others,leg,List.sum_replicate]; omega
  have j : newWord 4 (run3 a) v=(pairs (a+1) ++ side b ++ side c ++ side b) ++ [2] := by
    rw [newWord,joint3,AddHex.switch,pairSucc]
    simp [v,tailWord,List.append_assoc,show side b=2::pairs b from rfl]
  have p : (sourceWord (firstSlot a) (others a) []).reverse=sourceWord (firstSlot a) (others a) [] := by
    simpa only [sideSource,List.append_nil] using palBody _ (sideMirror a)
  have r := blockMove (T:=vacant a) l s (sideCode a) p (tailSame b c) (sideSource a v) j
    (a:=2*a+1) (b:=2*(a+1)+1)
  have e : W a (b+1) c (b+1)=(side a ++ [2,2,3] ++ v) ++ [3] := prefixWord a b b _
  have f : W (a+1) b c b=[2]++(pairs (a+1) ++ side b ++ side c ++ side b) := by
    simp [W,side,pairs,List.append_assoc]
  unfold Open1 Half Board4;rw [e,f]
  refine r ?_ w.symm (by rw [runWidth];omega)
  rintro M d ⟨q,o,t⟩
  change boundaryWord M d=_ at t
  have z : boundaryWord M (along M d 1)=side a ++ (side (b+1) ++ side c ++ side (b+1)) := by
    rw [prefixWord];exact rollWord (u:=[3]) o t
  constructor
  · intro g
    refine inputSix l s q o (by rw [sideSource];exact t) (degStart (extAlong o _) z) (g 0 (by omega)) ?_
    cases a with
    | zero => trivial
    | succ a => exact stepChecks (by simp [along] : face M d=along M d 1) g
  intro t;exact clearPart t (by omega)
theorem prefMultiple (u : List ℕ) (a : ℕ) (v : List ℕ) :
    u ++ (side (a+1) ++ v ++ side (a+1))=(u ++ [2,2,3] ++ tailWord a a v) ++ [3] := by
  simpa [List.append_assoc] using congrArg (fun r => u ++ r) (List.append_cancel_left (by simpa only [List.append_assoc] using prefixWord 0 a a v : side 0 ++ (side (a+1) ++ v ++ side (a+1))=side 0 ++ ([2,2,3] ++ (tailWord a a v ++ [3]))))
theorem doubleWord (h : 0 < a) (v : List ℕ) :
    sourceWord 3 (leg a ++ leg a) v=[3] ++ ((side a ++ side a) ++ [2,2,3] ++ v) := by
  rw [sourceWord,stripAdd,legStrips,←AddHex.triple h]
  simp [List.append_assoc]
theorem widthAdd : Width (ts++u)=Width ts+Width u := by simp [Width]
theorem doubleNew (h : 0 < a) (b : ℕ) :
    newWord 4 (run3 (a-1) ++ [4] ++ run3 a) (tailWord b b []) =
      (pairs a ++ side a ++ side b ++ side b) ++ [2] := by
  rw [newWord,jointAdd,jointAdd,joint3,joint3,←List.append_assoc [2],AddHex.switch]
  have e : pairs a=pairs (a-1) ++ [2,3] := by rw [←pairSucc,Nat.sub_add_cancel h]
  change (pairs a ++ [2]) ++ (([2] : List ℕ) ++ revPairs (a-1)) ++ [3,2] ++ tailWord b b []=_
  rw [AddHex.switch]
  have u : side a=[2] ++ (pairs (a-1) ++ [2,3]) := congrArg (List.cons 2) e
  rw [u]
  simp [tailWord,List.append_assoc,show side b=2::pairs b from rfl]
noncomputable def blockTwo (h : 0 < a) (b : ℕ) :
    Open2 a (b+1) ≃ Board4 a a b b (4*a+2) := by
  let v := tailWord b b []
  have l : legal 3 (leg a ++ leg a) := ⟨by decide,by decide,fun _ t => (List.mem_append.mp t).elim legMem legMem⟩
  have s : Smooth v := smoothTail (n:=0) ⟨[],rfl,rfl⟩
  have w : 3+(leg a ++ leg a).sum=4*a+2+3 := by rw [List.sum_append,legSum h];omega
  have p : (sourceWord 3 (leg a ++ leg a) []).reverse=sourceWord 3 (leg a ++ leg a) [] := by
    rw [doubleWord h,List.append_nil]
    exact palBody _ (by simpa using palJoin [] a rfl)
  have r := blockMove (T:=doubleVac a) l s (codeTwo h) p (palTail b (v:=[]) rfl)
    (doubleWord h v) (doubleNew h b) (a:=4*a+2) (b:=4*a+2)
  have e : W a a (b+1) (b+1)=(side a ++ side a ++ [2,2,3] ++ v) ++ [3] := by
    simpa [W,v,List.append_assoc] using prefMultiple (side a ++ side a) b []
  have f : W a a b b=[2]++(pairs a ++ side a ++ side b ++ side b) := by
    simp [W,side,pairs,List.append_assoc]
  unfold Open2 Board4;rw [e,f]
  refine r ?_ w.symm (by rw [widthAdd,widthAdd,runWidth,runWidth,show Width [4]=1 by rfl];omega)
  rintro M d ⟨q,o,t⟩
  change boundaryWord M d=_ at t
  have z : boundaryWord M (along M d 1)=W a a (b+1) (b+1) := by
    rw [e];exact rollWord (u:=[3]) o t
  change Clear M (along M d 1) a ∧ Clear M (along M (along M d 1) (2*a+1)) a ↔ _
  rw [chain]
  constructor
  · rintro ⟨g,j⟩
    refine inputSix l s q o (by rw [doubleWord h];exact t) (degStart (extAlong o _) z) (g 0 (by omega)) ?_
    apply checkAdd (inLeg (i:=0) g h)
    rw [legSum h,show 0+3+(2*a+1)=(2*a+1)+3 by omega]
    rw [Nat.add_comm 1] at j;exact inLeg j h
  intro t;exact ⟨clearPart t (by omega),clearPart t (by omega)⟩
theorem armsWord (h : 0 < a) (v : List ℕ) :
    sourceWord 3 (leg a ++ [3] ++ leg a) v=[3] ++ ((side a ++ side 1 ++ side a) ++ [2,2,3] ++ v) := by
  rw [sourceWord,stripAdd,stripAdd,legStrips,←AddHex.triple h,
    show side 1=[2,2,3] from rfl,show strips [3]=[2,2,3] from rfl]
  simp [List.append_assoc]
theorem armsCode (h : 0 < a) :
    codes 3 (leg a ++ [3] ++ leg a)=4::(run3 (a-1) ++ [4,4] ++ run3 a) := by
  have t : codes 3 (leg a ++ [3] ++ leg a) =
      (List.map (·+1) (leg a)).reverse ++ [4] ++ codes 3 (leg a) := by simp [codes]
  rw [t,codeOne h];simp [leg,run3]
theorem armsNew (h : 0 < a) (b : ℕ) :
    newWord 4 (run3 (a-1) ++ [4,4] ++ run3 a) (pairs b ++ [2]) =
      (pairs a ++ side 0 ++ side a ++ side b) ++ [2] := by
  rw [newWord,jointAdd,jointAdd,joint3,joint3,←List.append_assoc [2],AddHex.switch]
  have e : pairs a=pairs (a-1) ++ [2,3] := by rw [←pairSucc,Nat.sub_add_cancel h]
  change (pairs a ++ [2]) ++ (([2,2] : List ℕ) ++ revPairs (a-1)) ++ [3,2] ++ (pairs b ++ [2])=_
  rw [show [2,2] ++ revPairs (a-1)=[2]++(pairs (a-1)++[2]) by rw [←AddHex.switch];rfl]
  have u : side a=[2] ++ (pairs (a-1) ++ [2,3]) := congrArg (List.cons 2) e
  rw [u]
  simp [List.append_assoc,show side b=2::pairs b from rfl,show side 0=[2] from rfl]
noncomputable def blockThree (h : 0 < a) (b : ℕ) :
    Fx (Given (W a 1 a (b+2)) (armsVac a)) (4*a+5) ≃ Board4 a 0 a b (4*a+3) := by
  let v := pairs b ++ [2]
  have l : legal 3 (leg a ++ [3] ++ leg a) := by
    refine ⟨by decide,by decide,fun i t => ?_⟩
    simp only [List.mem_append,List.mem_singleton] at t
    exact t.elim (fun e => e.elim legMem Or.inr) legMem
  have s : Smooth v := addPairs _ endTwo
  have w : 3+(leg a ++ [3] ++ leg a).sum=4*a+5+3 := by simp only [List.sum_append,legSum h,List.sum_singleton];omega
  have p : (sourceWord 3 (leg a ++ [3] ++ leg a) []).reverse=sourceWord 3 (leg a ++ [3] ++ leg a) [] := by
    rw [armsWord h,List.append_nil]
    exact palBody _ (palJoin _ a (sideMirror 1))
  have V : v.reverse=v := by unfold v;rw [List.reverse_append,reversed,List.reverse_singleton,AddHex.switch]
  have r := blockMove (T:=armsVac a) l s (armsCode h) p V
    (armsWord h v) (armsNew h b) (a:=4*a+5) (b:=4*a+3)
  have e : W a 1 a (b+2)=(side a ++ side 1 ++ side a ++ [2,2,3] ++ v) ++ [3] := by
    have y : side (b+2)=[2,2,3] ++ (pairs b ++ [2,3]) := by
      rw [←AddHex.triple (Nat.succ_pos (b+1))];exact congrArg (List.append [2,2,3]) (pairSucc (n:=b))
    simp [W,y,v,List.append_assoc]
  have f : W a 0 a b=[2]++(pairs a ++ side 0 ++ side a ++ side b) := by
    simp [W,side,pairs,List.append_assoc]
  unfold Board4;rw [e,f]
  refine r ?_ w.symm (by rw [widthAdd,widthAdd,runWidth,runWidth,show Width [4,4]=2 by rfl];omega)
  rintro M d ⟨q,o,t⟩
  change boundaryWord M d=_ at t
  have z : boundaryWord M (along M d 1)=W a 1 a (b+2) := by
    rw [e];exact rollWord (u:=[3]) o t
  change Clear M (along M d 1) a ∧ Clear M (along M (along M d 1) (2*a+1)) 1 ∧
    Clear M (along M (along M d 1) (2*a+1+3)) a ↔ _
  rw [chain,chain]
  constructor
  · rintro ⟨g,j,y⟩
    refine inputSix l s q o (by rw [armsWord h];exact t) (degStart (extAlong o _) z) (g 0 (by omega)) ?_
    rw [List.append_assoc]
    apply checkAdd (inLeg (i:=0) g h)
    rw [legSum h,show 0+3+(2*a+1)=(2*a+1)+3 by omega]
    rw [Nat.add_comm 1] at j y
    exact checkAdd (inLeg (a:=1) j (by decide)) (inLeg y h)
  intro t;exact ⟨clearPart t (by omega),clearPart t (by omega),clearPart t (by omega)⟩
end Census
end
/- Shrink -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex Bisect
variable {M N P Q : MapData} {d x : D M} {z : D N} {p a b c k n i j m : ℕ} {ts u v : List ℕ}
theorem shiftedPlain (g : Plain 2 (W a b c k) ⟨M,d⟩) :
    Plain 2 (W b c k a) (shift (2*a+1) ⟨M,d⟩) := by
  have t := rollWord (u:=side a) (v:=side b ++ side c ++ side k) g.2.1 g.2.2
  rw [len] at t
  exact ⟨g.1,extAlong g.2.1 _,by simpa only [shift,W,List.append_assoc] using t⟩
noncomputable def rotateAny (u v : List ℕ) (a b : ℕ)
    (e : u.length+(u.length+b)=a ∨ u.length+b=v.length+a) :
    Fx (Plain 2 (u++v)) a ≃ Fx (Plain 2 (v++u)) b := by
  apply moveMark u.length
  · rintro ⟨M,d⟩ ⟨⟨q,o,w⟩,r⟩
    have t : (outside M).card=u.length+v.length := by simpa [boundaryWord] using congrArg List.length w
    exact ⟨⟨q,extAlong o _,rollWord o w⟩,(moveAx (M:=M) q.basic o (by omega)).mp r⟩
  rintro ⟨M,d⟩ ⟨⟨q,o,w⟩,r⟩
  have t := rollWord o w
  have E : along M (along M d v.length) u.length=d := by
    rw [chain,←List.length_append,←w,boundaryWord,List.length_map,List.length_range,lap o]
  refine ⟨⟨M,along M d v.length⟩,⟨⟨q,extAlong o _,t⟩,?_⟩,congrArg (Mark.mk M) E⟩
  have j : (outside M).card=u.length+v.length := by simpa [boundaryWord] using congrArg List.length t
  apply (moveAx (M:=M) q.basic (extAlong o _) (b:=b) (i:=u.length) (by omega)).mpr
  rw [E];exact r
noncomputable def across (a b c : ℕ) :
    Half a b c (2*a+1) ≃ Half c b a (2*c+1) := by
  simpa only [Half,Board4,W,List.append_assoc] using
    rotateAny (side a ++ side b) (side c ++ side b) (2*a+1) (2*c+1)
      (by simp only [List.length_append,len];omega)
noncomputable def centerToArms (a b c : ℕ) :
    Half b a c (2*b+1) ≃ Board4 a b a c (4*a+2*b+3) := by
  symm
  simpa only [Half,Board4,W,List.append_assoc] using
    rotateAny (side a) (side b ++ side a ++ side c) (4*a+2*b+3) (2*b+1)
      (by simp only [List.length_append,len];omega)
noncomputable def flipTwo (a b : ℕ) :
    Board4 a a b b (4*a+2) ≃ Board4 b b a a (4*b+2) := by
  simpa only [Board4,W,List.append_assoc,List.length_append,len,
    show 2*a+1+(2*a+1)=4*a+2 by omega,show 2*b+1+(2*b+1)=4*b+2 by omega] using
    rotateFx 2 (side a ++ side a) (side b ++ side b)
theorem redundant {T : Mark → Prop} {w : List ℕ} (g : ∀ z, Plain 2 w z → T z) :
    Given w T=Plain 2 w := by funext z;exact propext ⟨And.left,fun h => ⟨h,g z h⟩⟩
noncomputable def pairLess (A : 0 < a) (H : 2*a < b+1) :
    Board4 a a (b+1) (b+1) (4*a+2) ≃ Board4 a a b b (4*a+2) := by
  have r := blockTwo A b
  unfold Open2 at r
  rw [redundant] at r
  · exact r
  rintro ⟨M,d⟩ t
  exact ⟨clearAll (forced flatReal pentReal (by omega)) t,
    clearAll (forced flatReal pentReal (by omega)) (shiftedPlain t)⟩
noncomputable def cornerLess (A : 0 < a) (H : a+1 < b+2) :
    Half 0 (a+1) (b+2) 1 ≃ Half 0 a b 1 := by
  have r := blockOne 0 a (b+2)
  have t := blockThree A b
  unfold Open1 at r
  have v : Given (W 0 (a+1) (b+2) (a+1)) (vacant 0)=Plain 2 (W 0 (a+1) (b+2) (a+1)) :=
    redundant (fun _ h => clearAll (forced flatReal pentReal (by omega)) h)
  have u : Given (W a 1 a (b+2)) (armsVac a)=Plain 2 (W a 1 a (b+2)) := by
    apply redundant
    rintro ⟨M,x⟩ h
    have k := shiftedPlain h
    have g := shiftedPlain (M:=M) (d:=along M x (2*a+1)) k
    unfold shift at g
    dsimp only at g
    rw [chain] at g
    exact ⟨clearAll (forced flatReal pentReal (by omega)) h,
      clearAll (forced flatReal pentReal (by omega)) k,
      clearAll (forced flatReal pentReal (by omega)) g⟩
  rw [v] at r
  rw [u] at t
  exact r.trans ((centerToArms a 1 (b+2)).trans (t.trans (centerToArms a 0 b).symm))
noncomputable def cornerRows (m : ℕ) (h : 0 < m) :
    Open1 (m+3) (m+3) 0 ≃ Half (m+0) (m+0) 0 (2*(m+0)+1) := by
  exact (blockOne (m+3) (m+2) 0).trans ((across _ _ _).trans
    ((cornerLess (a:=m+1) (b:=m+2) (by omega) (by omega)).trans
    ((cornerLess (a:=m) (b:=m) h (by omega)).trans (across _ _ _))))
noncomputable def middleRows (a : ℕ) (h : 0 < a) :
    Open2 (a+a+2) (a+1) ≃ Board4 (a+a) (a+a) a a (4*(a+a)+2) := by
  exact (blockTwo (by omega : 0 < a+a+2) a).trans ((flipTwo _ _).trans
    ((pairLess (b:=a+a+1) h (by omega)).trans
    ((pairLess (b:=a+a) h (by omega)).trans (flipTwo _ _))))
end Census
end
/- Slide -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex Bisect
variable {M N P Q : MapData} {d x : D M} {z : D N} {p a b c k n i j m : ℕ} {ts u v : List ℕ}
theorem slide (s : Cut2 M N d (M.flip d)) (h : Local M) (q : degree M (face M d)=2) :
    ∃ t : Cut2 M N (face M d) (M.flip (face M d)), t.i (M.flip (face M d))=s.i (M.flip (face M d)) := by
  let b := M.flip d
  let c := face M d
  have bc : M.turn b=c := rfl
  have cb : M.turn c=b := (h.ofTwo q (tailFlip d).symm (h.move _)).1
  have co : c ∈ outside M := (out_step _).mpr s.out
  have nb : b ∉ outside M := s.inn
  have ne : c≠b := fun e => nb (e ▸ co)
  have cd : c≠d := by intro e;have t : M.turn.SameCycle c (M.flip d) := (tailFlip d).symm;rw [e] at t;exact h.loop _ t
  have db : d≠b := s.ne
  have fc : M.flip c≠c := fun e => h.loop c (e.symm.sameCycle _)
  have fd : M.flip c≠d := fun e => ne ((h.inv c).symm.trans (congrArg M.flip e))
  have fb : M.flip c≠b := fun e => cd (M.flip.injective e)
  let f (x : D M) := if x=c then s.u else if x=b then s.v else s.i x
  have F : f c=s.u := by simp [f]
  have G : f b=s.v := by simp [f,ne.symm]
  have H (x : D M) (u : x≠c) (v : x≠b) : f x=s.i x := by simp [f,u,v]
  have R := H _ fc fb
  refine ⟨⟨f,s.i c,s.i b,?_,?_,?_,fun t => ne (s.inj t),?_,rfl,h.inv _,co,
    Disk.Output.otherFace h co,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,R⟩
  · intro x y
    unfold f;split_ifs <;> simp_all only [s.iu,s.iv,s.uv,s.uv.symm,s.inj.eq_iff,
      Ne.symm (s.iu _),Ne.symm (s.iv _)] <;> grind
  · intro x;unfold f;split_ifs <;> simp_all only [Ne.symm (s.iu _),Ne.symm (s.iv _),s.inj.eq_iff,ne_eq] <;> trivial
  · intro x;unfold f;split_ifs <;> simp_all only [Ne.symm (s.iu _),Ne.symm (s.iv _),s.inj.eq_iff,ne_eq] <;> trivial
  · intro z
    rcases s.cover z with ⟨x,rfl⟩|rfl|rfl
    · by_cases u : x=c
      · exact .inr (.inl (congrArg s.i u))
      by_cases v : x=b
      · exact .inr (.inr (congrArg s.i v))
      exact .inl ⟨_,H x u v⟩
    · exact .inl ⟨_,F⟩
    exact .inl ⟨_,G⟩
  · rw [F,←s.stepA];exact (out_step _).mpr s.mark
  · intro x
    by_cases u : x=c
    · subst x;rw [F,s.tu,cb,G]
    by_cases v : x=b
    · subst x;rw [G,s.tv,bc,F]
    rw [H _ u v,s.turn,H _ (fun t => v (M.turn.injective (t.trans bc.symm)))
      (fun t => u (M.turn.injective (t.trans cb.symm)))]
  · rw [s.turn,cb]
  · rw [s.turn,bc]
  · rw [F,s.fu]
  · rw [R,s.flip _ fd fb,h.inv]
  · rw [R,s.flip _ cd ne]
  · rw [F];exact s.fb
  intro x u v
  by_cases A : x=d
  · subst x;rw [H _ cd.symm db,s.fa];exact G.symm
  by_cases B : x=b
  · subst x;rw [G,s.fv];change s.i d=f (M.flip (M.flip d));rw [h.inv,H _ cd.symm db]
  rw [H _ u B,s.flip _ A B,H _ (fun t => v ((h.inv _).symm.trans (congrArg M.flip t)))
    (fun t => A (M.flip.injective t))]
theorem axSplit (s : Cut2 M N d (M.flip d)) (h : Local M) (q : degree M (face M d)=2)
    (j : a=0 ∨ a=1) : Ax M d a ↔ Ax N (s.i d) (a+1) := by
  rw [axRev,axRev]
  have H (x : D M) (t : Cut2 M N x (M.flip x)) :
      Cut2.Rev M M d (M.flip x) ↔ Cut2.Rev N N (s.i d) (t.i (M.flip x)) := by
    refine ⟨?_,s.undoMirror t⟩
    rintro ⟨f,b,c,e⟩
    obtain ⟨E,F,G,I,_⟩ := s.mirror t f b c e
    exact ⟨E,F,G,I⟩
  rcases j with rfl|rfl
  · change Cut2.Rev M M d (M.flip d) ↔ Cut2.Rev N N (s.i d) (N.flip (face N (s.i d)))
    rw [s.stepA,s.fu];exact H d s
  obtain ⟨t,e⟩ := slide s h q
  have g := H _ t
  rw [e] at g
  have v : face M d≠M.flip d := fun t => s.inn (t ▸ (out_step _).mpr s.out)
  have l : face M d≠d := by
    intro e;have t := (tailFlip d).symm;rw [e] at t;exact h.loop _ t
  change Cut2.Rev M M d (M.flip (face M d)) ↔ Cut2.Rev N N (s.i d) (N.flip (face N (face N (s.i d))))
  rw [s.stepA,s.stepU,s.flip _ l v];exact g
end Census
end
/- Seam -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex Bisect
variable {M N P Q : MapData} {d x : D M} {z : D N} {p a b c k n i j m : ℕ} {ts u v : List ℕ}
def seamAt (n j : ℕ) := 2*n+1+(2*n+1)+2*j
theorem triLength (w : boundaryWord M d=boundary n) :
    (outside M).card=6*n+3 := by
  have e := congrArg List.length w
  simp only [boundaryWord,boundary,List.length_append,List.length_map,List.length_range,len] at e
  omega
theorem triD (o : d ∈ outside M) (w : boundaryWord M d=boundary n) (b : i ≤ n) :
    degree M (face M (along M d (2*i)))=2 := by
  rcases b.eq_or_lt with rfl|t
  · have m := cycleWord o w
    have g := degStart (b:=i) (v:=side i ++ side i) (extAlong o (2*i+1))
      (by simpa [boundary,List.append_assoc] using m)
    rw [along,pow_succ',mul_apply] at g
    exact g
  exact (triDegrees w t).1
theorem seamD (o : d ∈ outside M) (w : boundaryWord M d=boundary n) (b : j < n) :
    degree M (face M (along M d (seamAt n j)))=2 := by
  rw [seamAt,←chain,←chain]
  exact triD (extAlong (extAlong o _) _) (cycleWord (extAlong o _) (cycleWord o w)) b.le
theorem hexIff (q : Proper p M) (o : d ∈ outside M) (i : ℕ) :
    six M (along M d i) ↔ ¬touch M d i := by
  have t := q.sizes _ ((interior _ _).mpr (Disk.Output.otherFace q.basic (extAlong o i)))
  unfold six touch;omega
def transfers (n j : ℕ) (T : Mark → Prop) :=
  ∀ {M N : MapData} {d : D M}, Proper 3 M → d ∈ outside M → boundaryWord M d=boundary n →
  ∀ s : Cut2 M N (along M d (seamAt n j)) (M.flip (along M d (seamAt n j))), Proper 2 N →
    (T ⟨M,d⟩ ↔ T ⟨N,s.i d⟩)
theorem transfersOne (b : j < n) : transfers n j (vacant n) := by
  intro M N d q o w s r
  change Clear M d n ↔ Clear N (s.i d) n
  have l := triLength w
  apply forall_congr';intro i;apply forall_congr';intro a
  rw [hexIff q o,hexIff r (s.rim.mpr o),keepTouch q o s (by unfold seamAt;omega)
    (by unfold seamAt;omega) (triD o w a) (seamD o w b)]
theorem transfersTwo (b : j < n) (c : 0 < j) : transfers n j (doubleVac n) := by
  intro M N d q o w s r
  apply and_congr (transfersOne b q o w s r)
  change Clear M (along M d (2*n+1)) n ↔ Clear N (along N (s.i d) (2*n+1)) n
  have l := triLength w
  apply forall_congr';intro i;apply forall_congr';intro a
  have g := triD (extAlong o _) (cycleWord o w) a
  rw [chain] at g
  rw [chain,chain,hexIff q o,hexIff r (s.rim.mpr o),keepTouch q o s (by unfold seamAt;omega)
    (by unfold seamAt;omega) g (seamD o w b)]
theorem seamAx (b : j < n) (q : Proper 3 M) (o : d ∈ outside M) (w : boundaryWord M d=boundary n)
    (s : Cut2 M N (along M d (seamAt n j)) (M.flip (along M d (seamAt n j))))
    (r : Proper 2 N) (t : i=0 ∨ i=1) (e : 2*(seamAt n j)+i=6*n+3+a) :
    Ax M d a ↔ Ax N (s.i d) a := by
  have l := triLength w
  rw [moveAx q.basic o (i:=seamAt n j) (b:=i) (by omega),
    moveAx r.basic (s.rim.mpr o) (i:=seamAt n j) (b:=i+1) (by rw [s.perimeter];omega),
    prior s o (k:=seamAt n j) rfl le_rfl (by unfold seamAt;omega)]
  exact axSplit s q.basic (seamD o w b) t
def Third (n j : ℕ) (T : Mark → Prop) (z : Mark) :=
  Plain 3 (boundary n) z ∧ touch z.map z.dart (seamAt n j) ∧ T z
abbrev ThirdFx (n j a : ℕ) (T : Mark → Prop) := Fx (Third n j T) a
noncomputable def seamEquiv {T : Mark → Prop} (b : j < n) (f : transfers n j T)
    (t : i=0 ∨ i=1) (e : 2*(seamAt n j)+i=6*n+3+a) :
    ThirdFx n j a T ≃ Fx (Given (W n n j (n-j)) T) a := by
  let u := side n ++ side n
  let L := seamAt n j
  have ll : L=u.length+2*j := by simp [L,seamAt,u,len]
  have S := triSeam b
  have H : W n n j (n-j)=u ++ (side j ++ side (n-j)) := by simp [W,u,List.append_assoc]
  apply correspond (fun z y => Link (shift L z) (shift L y))
  · rintro ⟨M,x⟩ ⟨⟨⟨q,o,w⟩,marks,c⟩,y⟩
    change boundaryWord M x=boundary n at w
    change x ∈ outside M at o
    change Proper 3 M at q
    have l := triLength w
    obtain ⟨N,⟨s⟩⟩ := Bisect.build q.basic (extAlong o L)
    have m : along N (s.i x) L=s.i (along M x L) :=
      prior s o (k:=L) rfl le_rfl (by unfold L seamAt;omega)
    have r := s.promote (p:=2) q marks
    refine ⟨⟨N,s.i x⟩,⟨⟨⟨r,s.rim.mpr o,?_⟩,(f q o w s r).mp c⟩,(seamAx b q o w s r t e).mp y⟩,s,m.symm⟩
    change boundaryWord N (s.i x)=_
    rw [H];apply turnBack (s.rim.mpr o)
    rw [prior s o (k:=L) rfl (by omega) (by unfold L seamAt;omega)]
    have g : boundaryWord M (along M x u.length)=side (j+(n-j)) ++ u := by
      rw [Nat.add_sub_of_le b.le];exact rollWord (u:=u) (v:=side n) o w
    exact s.splitSide (extAlong o _) ((chain x u.length (2*j)).trans (by rw [ll])) g
  · rintro ⟨N,y⟩ ⟨⟨⟨q,o,w⟩,c⟩,Y⟩
    change boundaryWord N y=W n n j (n-j) at w
    rw [H] at w
    have z := S ⟨N,along N y L⟩ q (extAlong o _) ⟨_,extAlong o _,
      (chain y u.length (2*j)).trans (by rw [ll]),rollWord o w⟩
    obtain ⟨⟨M,d⟩,⟨r,g,m,_⟩,s,h⟩ := Bisect.back _ z
    change d ∈ outside M at g
    change Cut2 M N d (M.flip d) at s
    change s.i d=along N y L at h
    let x := ((face M)^L).symm d
    have A : ((face M)^L) x=d := Equiv.apply_symm_apply _ _
    have O : x ∈ outside M := by
      rw [outside,orb,←sameCycle_pow_right (n:=L),A];exact orb.mp g
    have B := congrArg List.length w
    simp only [boundaryWord,u,List.length_map,List.length_range,List.length_append,len,s.perimeter] at B
    have E := ((face N)^L).injective ((before s O A (by unfold L seamAt;omega)).trans h)
    have W : boundaryWord M x=boundary n := by
      apply turnBack (u:=u) (v:=side n) O
      have v := undoAny (j:=j) (k:=n-j) (w:=u) s (extAlong O _)
        ((chain x u.length (2*j)).trans (by rw [←ll];exact A))
      rw [Nat.add_sub_of_le b.le] at v
      apply v
      rw [←prior s O A (by omega) (by unfold L seamAt;omega),E];exact rollWord o w
    change (orbit (face M) (M.flip d)).card=5 at m
    have l : along M x L=d := A
    obtain ⟨ss,E'⟩ : ∃ ss : Cut2 M N (along M x L) (M.flip (along M x L)), ss.i x=y := by
      rw [l];exact ⟨s,E⟩
    refine ⟨⟨M,x⟩,⟨⟨⟨r,O,W⟩,?_,(f r O W ss q).mpr (by rw [E'];exact c)⟩,
      (seamAx b r O W ss q t e).mpr (by rw [E'];exact Y)⟩,?_⟩
    · change touch M x L;unfold touch;rw [l];exact m
    change ∃ s : Cut2 M N (along M x L) (M.flip (along M x L)), s.i (along M x L)=along N y L
    rw [l];exact ⟨s,h⟩
  · intro x y z w l m
    exact (alongIso L).symm.trans ((markedCompat l m).trans (alongIso L))
end Census
end
/- BoardLink -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex Bisect
variable {M N P Q : MapData} {d x : D M} {z : D N} {p a b c k n i j m : ℕ} {ts u v : List ℕ}
def emptyTest (_ : Mark) := True
noncomputable def intoBoard {T : Mark → Prop} (E : Board n ≃ Board n) (R : Board n → Prop)
    (g : ∀ x : Base3 n, R (E (asBoard x)) ↔ Fix (Third n j T) a x.val) :
    ThirdFx n j a T ≃ Subtype R := by
  have h : ∀ z, Fix (Third n j T) a z → Plain 3 (boundary n) z := fun z r => r.1.1
  have p (z : ThirdFx n j a T) : R (E (forget h z)) := by
    refine Quot.inductionOn z fun u => ?_
    exact (g ⟨u.val,h _ u.property⟩).mpr u.property
  apply Equiv.ofBijective (fun z => (⟨E (forget h z),p z⟩ : Subtype R))
  constructor
  · intro x y t
    exact forgetInj h (E.injective (congrArg Subtype.val t))
  rintro ⟨z,t⟩
  obtain ⟨u,r⟩ := Quot.exists_rep (E.symm z)
  have f : E (asBoard u)=z := (E.eq_symm_apply).mp r
  rw [←f] at t
  exact ⟨Quot.mk _ ⟨u.val,(g u).mp t⟩,Subtype.ext f⟩
theorem reflectAt (h : 0 < n) (u : Base3 n) :
    reflection3 h (asBoard u)=asBoard u ↔ Ax u.val.map u.val.dart 0 := by
  rw [eq_comm]
  exact classesEq u (reverseBase h u)
def nextBase (u : Base3 n) : Base3 n :=
  ⟨shift (2*n+1) u.val,u.property.1,extAlong u.property.2.1 _,cycleWord u.property.2.1 u.property.2.2⟩
theorem cornerAx (h : 0 < n) (u : Base3 n) :
    reflection3 h (turn3 n (turn3 n (asBoard u)))=turn3 n (turn3 n (asBoard u)) ↔
      Ax u.val.map u.val.dart (2*n+1) := by
  refine (reflectAt h (nextBase (nextBase u))).trans ?_
  change Ax u.val.map (along u.val.map (along u.val.map u.val.dart (2*n+1)) (2*n+1)) 0 ↔ _
  rw [chain];symm
  exact moveAx u.property.1.basic u.property.2.1 (by rw [triLength u.property.2.2];omega)
theorem middleAx (h : 0 < n) (u : Base3 n) :
    reflection3 h (turn3 n (asBoard u))=turn3 n (asBoard u) ↔
      Ax u.val.map u.val.dart (4*n+2) := by
  refine (reflectAt h (nextBase u)).trans ?_
  exact (moveAx u.property.1.basic u.property.2.1 (i:=2*n+1) (b:=0) (a:=4*n+2) (by omega)).symm
theorem freeFirst (u : Base3 n) : vacant n u.val ↔ ¬hasA (asBoard u) ∧ ¬sideB 0 (asBoard u) := by
  let M := u.val.map
  let d := u.val.dart
  have e : six M (along M d (2*n)) ↔ ¬sideB 0 (asBoard u) := by
    have g := triD u.property.2.1 u.property.2.2 (le_refl n)
    have a := sameOrb (step (face M) (M.flip (face M (along M d (2*n)))))
    rw [follows u.property.1.basic g] at a
    change _ ↔ ¬touch M d (2*n+1)
    rw [←hexIff u.property.1 u.property.2.1]
    unfold six along;rw [pow_succ',mul_apply];exact iff_of_eq (congrArg (fun t : Finset (D M) => t.card=6) a.symm)
  constructor
  · intro f
    exact ⟨by rintro ⟨i,t⟩;exact (hexIff u.property.1 u.property.2.1 _).mp (f i.val i.isLt.le) t,
      e.mp (f n le_rfl)⟩
  rintro ⟨r,t⟩ i l
  rcases l.eq_or_lt with rfl|l
  · exact e.mpr t
  exact (hexIff u.property.1 u.property.2.1 _).mpr (fun b => r ⟨⟨i,l⟩,b⟩)
theorem freeCorner (h : 0 < n) (u : Base3 n) (c : sideC 0 (asBoard u)) :
    ¬multiple (turn3 n (turn3 n (asBoard u))) ↔ vacant n u.val := by
  rw [multipleIff,moveB,moveC,moveC,moveA,freeFirst]
  have t : hasB (asBoard u) → sideB 0 (asBoard u) := by
    rintro ⟨j,a⟩
    have m := orderedPair j.isLt h ((turnA _).mpr a) ((turnB _).mpr c)
    rw [←show j.val=0 by omega];exact a
  exact ⟨fun a => ⟨fun b => a (.inl b),fun b => a (.inr ⟨⟨0,h⟩,b⟩)⟩,
    fun a b => b.elim a.1 (fun z => a.2 (t z))⟩
theorem freeMid (h : 0 < n) (m : 0 < j) (l : j < n) (u : Base3 n) (c : sideC j (asBoard u)) :
    doubleVac n u.val ↔ ¬hasA (asBoard u) ∧ ¬hasB (asBoard u) := by
  have t : ¬sideC 0 (asBoard u) := by
    intro b
    have e := exclusive _ l h ((turnA _).mpr ((turnB _).mpr c)) ((turnA _).mpr ((turnB _).mpr b))
    omega
  change vacant n u.val ∧ vacant n (nextBase u).val ↔ _
  rw [freeFirst,freeFirst]
  change (_ ∧ _) ∧ ¬hasA (turn3 n (asBoard u)) ∧ ¬sideB 0 (turn3 n (asBoard u)) ↔ _
  rw [moveA,turnB]
  exact ⟨fun x => ⟨x.1.1,x.2.1⟩,fun x => ⟨⟨x.1,fun b => x.2 ⟨⟨0,h⟩,b⟩⟩,x.2,t⟩⟩
noncomputable def allCorner (h : 0 < n) :
    ThirdFx n 0 (2*n+1) emptyTest ≃ CornerAxis h := by
  apply intoBoard (turnEquiv n).symm
  intro u
  change sideA 0 (turn3 n (turn3 n (asBoard u))) ∧ reflection3 h (turn3 n (turn3 n (asBoard u)))=turn3 n (turn3 n (asBoard u)) ↔ _
  rw [turnA,turnB,cornerAx]
  exact ⟨fun x => ⟨⟨u.property,x.1,trivial⟩,x.2⟩,fun x => ⟨x.1.2.1,x.2⟩⟩
noncomputable def onlyCorner (h : 0 < n) :
    ThirdFx n 0 (2*n+1) (vacant n) ≃ CornerSolo h := by
  let R (z : Board n) := (sideA 0 z ∧ reflection3 h z=z) ∧ ¬multiple z
  have g : ThirdFx n 0 (2*n+1) (vacant n) ≃ Subtype R := by
    apply intoBoard (turnEquiv n).symm
    intro u
    change (sideA 0 (turn3 n (turn3 n (asBoard u))) ∧ reflection3 h (turn3 n (turn3 n (asBoard u)))=turn3 n (turn3 n (asBoard u))) ∧
      ¬multiple (turn3 n (turn3 n (asBoard u))) ↔ _
    rw [turnA,turnB,cornerAx]
    exact ⟨fun x => ⟨⟨u.property,x.1.1,(freeCorner h u x.1.1).mp x.2⟩,x.1.2⟩,
      fun x => ⟨⟨x.1.2.1,x.2⟩,(freeCorner h u x.1.2.1).mpr x.1.2.2⟩⟩
  exact g.trans ⟨fun x => ⟨⟨_,x.property.1⟩,x.property.2⟩,fun x => ⟨_,x.val.property,x.property⟩,
    fun _ => rfl,fun _ => rfl⟩
abbrev FullMiddle (h : 0 < n) := {z : Board n // sideB (n/2) z ∧ reflection3 h z=z}
noncomputable def allMiddle (h : 0 < n) (e : n/2=j) :
    ThirdFx n j (4*n+2) emptyTest ≃ FullMiddle h := by
  apply intoBoard (turnEquiv n)
  intro u
  change sideB (n/2) (turn3 n (asBoard u)) ∧ reflection3 h (turn3 n (asBoard u))=turn3 n (asBoard u) ↔ _
  rw [e,turnB,middleAx]
  exact ⟨fun x => ⟨⟨u.property,x.1,trivial⟩,x.2⟩,fun x => ⟨x.1.2.1,x.2⟩⟩
noncomputable def onlyMiddle (h : 0 < n) (m : 0 < j) (e : n/2=j) :
    ThirdFx n j (4*n+2) (doubleVac n) ≃ MiddleSolo h := by
  apply intoBoard (turnEquiv n)
  intro u
  change ¬hasA (turn3 n (asBoard u)) ∧ sideB (n/2) (turn3 n (asBoard u)) ∧
    ¬hasC (turn3 n (asBoard u)) ∧ reflection3 h (turn3 n (asBoard u))=turn3 n (asBoard u) ↔ _
  rw [e,moveA,turnB,moveC,middleAx]
  have g := freeMid h m (by omega) u
  exact ⟨fun x => ⟨⟨u.property,x.2.1,(g x.2.1).mpr ⟨x.2.2.1,x.1⟩⟩,x.2.2.2⟩,
    fun x => by
      have v := (g x.1.2.1).mp x.1.2.2
      exact ⟨v.2,x.1.2.1,v.1,x.2⟩⟩
end Census
end
/- Finish -/
section
open Peel
namespace Census
open OMA.S_oeis_a197988 Disk Rim Equiv.Perm Surgery Finset AddHex Bisect
variable {M N P Q : MapData} {d x : D M} {z : D N} {p a b c k n i j m : ℕ} {ts u v : List ℕ}
variable {y : Board n}
theorem midExtra (h : 0 < n) (l : n%2=0) (r : i=0 ∨ i=n/2) :
    UniqueClass {z : FullMiddle h // sideA i z.val} := by
  let j := n/2
  have m : j < n := by unfold j;omega
  have g : 0 < j := by unfold j;omega
  have a : i < n := by omega
  have e : i ≤ j := by unfold j;omega
  have H := carry (asPair n i j) ((dualClassification a m).1 e)
  obtain ⟨⟨z,b,c⟩⟩ := H.1
  have v : sideB j (reflection3 h z) := (innerB h z g m).mpr (by
    rw [show n-j=j by unfold j;omega];exact c)
  have w : sideA i (reflection3 h z) := by
    rcases r with rfl|r
    · exact (zeroMirror h _).mpr b
    change i=j at r
    subst i
    exact (innerMirror h _ g m).mpr (by rw [show n-j=j by unfold j;omega];exact completePair m b c)
  have t : reflection3 h z=z := congrArg Subtype.val (H.2.elim ⟨_,w,v⟩ ⟨_,b,c⟩)
  refine ⟨⟨⟨⟨z,c,t⟩,b⟩⟩,⟨?_⟩⟩
  intro x y
  apply Subtype.ext;apply Subtype.ext
  exact congrArg (fun t : {z : Board n // sideA i z ∧ sideB j z} => t.val)
    (H.2.elim ⟨_,x.property,x.val.property.1⟩ ⟨_,y.property,y.val.property.1⟩)
theorem midMany (h : 0 < n) (l : n%2=0) : Nat.card {x : FullMiddle h // hasA x.val}=2 := by
  obtain ⟨x⟩ := (midExtra h l (.inl rfl)).1
  obtain ⟨y⟩ := (midExtra h l (.inr rfl)).1
  let a : {x : FullMiddle h // hasA x.val} := ⟨x.val,⟨0,h⟩,x.property⟩
  let b : {x : FullMiddle h // hasA x.val} := ⟨y.val,⟨n/2,by omega⟩,y.property⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨a,b,?_,?_⟩
  · intro t
    have g : sideA 0 a.val.val := x.property
    rw [t] at g
    have := exclusive _ h (by omega : n/2 < n) g y.property
    omega
  ext z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
  obtain ⟨⟨i,m⟩,t⟩ := z.property
  change sideA i z.val.val at t
  by_cases r : i=0
  · subst i
    exact .inl (Subtype.ext (congrArg (fun q : {z : FullMiddle h // sideA 0 z.val} => q.val)
      ((midExtra h l (.inl rfl)).2.elim ⟨_,t⟩ x)))
  have v := (axisNoncorner h z.val.property.2 (by omega) m t).1
  have u := orderedPair m (by omega : n/2 < n) t z.val.property.1
  rw [show i=n/2 by omega] at t
  exact .inr (Subtype.ext (congrArg (fun q : {z : FullMiddle h // sideA (n/2) z.val} => q.val)
    ((midExtra h l (.inr rfl)).2.elim ⟨_,t⟩ y)))
theorem midFormula (h : 0 < n) (l : n%2=0) :
    Nat.card (FullMiddle h)=Nat.card (MiddleSolo h)+2 := by
  classical
  have : Finite (Orbits3 n) := (rotationCount n).1
  have : Finite (Reps n) := Finite.of_equiv _ (chooseOrbit n)
  have : Finite (Axis h) := Finite.of_equiv _ (alignAxis h)
  have act (z : FullMiddle h) : active z.val := .inr (.inl ⟨⟨n/2,by omega⟩,z.property.1⟩)
  have : Finite (FullMiddle h) := Finite.of_injective (fun z : FullMiddle h =>
    (⟨_,act z,z.property.2⟩ : Axis h)) (by intro x y e;exact Subtype.ext (congrArg (fun t : Axis h => t.val) e))
  let E : {z : FullMiddle h // ¬hasA z.val} ≃ MiddleSolo h :=
    ⟨fun x => ⟨_,x.property,x.val.property.1,(axisNoA h x.val.property.2 (act x.val) x.property).2.2,
      x.val.property.2⟩,fun x => ⟨⟨_,x.property.2.1,x.property.2.2.2⟩,x.property.1⟩,fun _ => rfl,fun _ => rfl⟩
  rw [←Nat.card_congr (Equiv.sumCompl (fun x : FullMiddle h => hasA x.val)),Nat.card_sum,
    midMany h l,Nat.card_congr E,add_comm]
noncomputable def cornerAllQ (h : 0 < n) :
    CornerAxis h ≃ Half n n 0 (2*n+1) := by
  have r := seamEquiv (T:=emptyTest) (a:=2*n+1) h
    (by intro M N d q o w t f;exact Iff.rfl) (i:=0) (.inl rfl) (by unfold seamAt;omega)
  rw [Nat.sub_zero,redundant (T:=emptyTest) (fun _ _ => trivial)] at r
  exact (allCorner h).symm.trans r
noncomputable def middleAllQ (h : 0 < n) (e : n=a+a) :
    FullMiddle h ≃ Board4 n n a a (4*n+2) := by
  have r := seamEquiv (T:=emptyTest) (a:=4*n+2) (by omega : a < n)
    (by intro M N d q o w t f;exact Iff.rfl) (i:=1) (.inr rfl) (by unfold seamAt;omega)
  rw [show n-a=a by omega,redundant (T:=emptyTest) (fun _ _ => trivial)] at r
  exact (allMiddle h (by omega : n/2=a)).symm.trans r
noncomputable def cornerOnlyQ (h : 0 < n) :
    CornerSolo h ≃ Open1 n n 0 := by
  have r := seamEquiv (a:=2*n+1) h (transfersOne h) (i:=0) (.inl rfl) (by unfold seamAt;omega)
  rw [Nat.sub_zero] at r
  exact (onlyCorner h).symm.trans r
noncomputable def middleOnlyQ (h : 0 < n) (e : n=a+a) :
    MiddleSolo h ≃ Open2 n a := by
  have r := seamEquiv (a:=4*n+2) (by omega : a < n) (transfersTwo (by omega) (by omega)) (i:=1) (.inr rfl)
    (by unfold seamAt;omega)
  rw [show n-a=a by omega] at r
  exact (onlyMiddle h (by omega : 0 < a) (by omega)).symm.trans r
theorem cornerDone : CornerStep := by
  intro m h
  exact Nat.card_congr ((cornerOnlyQ (by omega : 0 < m+3)).trans ((cornerRows m h).trans (cornerAllQ h).symm))
theorem middleDone : MiddleStep := by
  intro m h l
  obtain ⟨a,rfl⟩ : ∃ a, m=a+a := ⟨m/2,by omega⟩
  rw [←midFormula h l]
  have v := middleOnlyQ (by omega : 0 < a+a+2) (by omega : a+a+2=a+1+(a+1))
  exact Nat.card_congr (v.trans ((middleRows a (by omega)).trans (middleAllQ h rfl).symm))
open PowerSeries
theorem resolution : (∀ n : ℕ, 0 < n → Finite (Classes (boundary n))) ∧
    series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) = (X^7 + X^5 + X^4 + 2*X^3 + 2*X + 1)*X :=
  fromSteps cornerDone middleDone
end Census
end

theorem OMA.solution : type_of% @OMA.S_oeis_a197988.main := by
  exact Census.resolution
