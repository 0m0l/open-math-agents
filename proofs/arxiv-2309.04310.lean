import OMAStatements.S_arxiv_2309_04310

open OMA.S_arxiv_2309_04310

private theorem generated_comp {A X Y : Type} {ops : Operations A}
    {s : Set (X → A)} {t : Set (Y → A)} {p : X → A} (e : Y → X)
    (hs : ∀ q ∈ s, Generated ops t (fun y => q (e y)))
    (hp : Generated ops s p) : Generated ops t (fun y => p (e y)) := by
  induction hp with
  | seed h => exact hs _ h
  | constant a => exact .constant a
  | apply ho f _ ih => exact .apply ho (fun i y => f i (e y)) ih

private theorem lift_from_subtype {A : Type} {ops : Operations A} {S : Set A}
    {q : S → A} (hq : Generated ops ({Subtype.val} : Set (S → A)) q) :
    ∃ p : A → A, UnaryPolynomial ops p ∧ ∀ a : S, p a.val = q a := by
  classical
  induction hq with
  | seed h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨id, .seed (by simp), fun _ => rfl⟩
  | constant a => exact ⟨fun _ => a, .constant a, fun _ => rfl⟩
  | @apply n o ho f _ ih =>
    choose p hp heq using ih
    refine ⟨fun a => o (fun i => p i a), .apply ho p hp, fun a => ?_⟩
    exact congrArg o (funext fun i => heq i a)

private theorem unary_preserves {A : Type} {ops : Operations A}
    {p : A → A} (hp : UnaryPolynomial ops p) {x y : A} :
    Principal ops x y (p x) (p y) := by
  intro c hxy
  induction hp with
  | seed h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    exact hxy
  | constant a => exact c.eqv.refl a
  | apply ho f _ ih => exact c.compatible ho (fun i => f i x) (fun i => f i y) ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_04310.main := by
  classical
  intro A _ ops hm
  constructor
  · intro h x u v
    let D : Finset A := Finset.univ.filter (fun a => a ∈ TripleDomain ops x u v)
    have mem_D (a : A) : a ∈ D ↔ a ∈ TripleDomain ops x u v := by simp [D]
    have compatible (a : A) (ha : a ∈ D) (b : A) (hb : b ∈ D) :
        Principal ops a b (spike x u v a) (spike x u v b) := by
      intro c hab
      by_cases hax : a = x <;> by_cases hbx : b = x
      · simp only [spike, if_pos hax, if_pos hbx]
        exact c.eqv.refl v
      · subst a
        have hprincipal := ((mem_D b).mp hb).resolve_left hbx
        simpa [spike, hbx] using c.eqv.symm (hprincipal c hab)
      · subst b
        have hprincipal := ((mem_D a).mp ha).resolve_left hax
        simpa [spike, hax] using hprincipal c (c.eqv.symm hab)
      · simp only [spike, if_neg hax, if_neg hbx]
        exact c.eqv.refl u
    obtain ⟨p, hp, heq⟩ := h D (spike x u v) compatible
    change Generated ops ({Subtype.val} : Set (TripleDomain ops x u v → A)) _
    have hrestrict := generated_comp Subtype.val
      (t := ({Subtype.val} : Set (TripleDomain ops x u v → A)))
      (fun q hq => by
        obtain rfl := Set.mem_singleton_iff.mp hq
        exact .seed (by simp)) hp
    have hagree : (fun a : TripleDomain ops x u v => p a.val) =
        (fun a => spike x u v a.val) :=
      funext fun a => heq a.val ((mem_D a.val).mpr a.property)
    exact hagree ▸ hrestrict
  · intro h
    obtain ⟨m, hm, hleft, hright⟩ := hm
    intro D f
    induction D using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨id, .seed (by simp), by simp⟩
    | @insert x D hxD ih =>
      intro hf
      obtain ⟨p, hp, heq⟩ := ih (fun a ha b hb =>
        hf a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
      obtain ⟨s, hs, hspike⟩ := lift_from_subtype (h x (p x) (f x))
      let q (a : A) : A := m ![p a, p x, s a]
      have hq : UnaryPolynomial ops q := by
        refine generated_comp (fun a : A => ![p a, p x, s a]) ?_ hm
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hp
        · exact .constant (p x)
        · exact hs
      refine ⟨q, hq, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with hax | ha
      · subst a
        have hx : x ∈ TripleDomain ops x (p x) (f x) := Or.inl rfl
        have hsx : s x = f x := by simpa [spike] using hspike ⟨x, hx⟩
        simpa [q, hsx] using hright (f x) (p x)
      · have hax : a ≠ x := fun e => hxD (e ▸ ha)
        have hprincipal : Principal ops x a (p x) (f x) := by
          intro c hxa
          have hp' := unary_preserves hp c hxa
          rw [heq a ha] at hp'
          have hf' := hf x (Finset.mem_insert_self x D)
            a (Finset.mem_insert_of_mem ha) c hxa
          exact c.eqv.trans hp' (c.eqv.symm hf')
        have hsa : s a = p x := by
          simpa [spike, hax] using hspike ⟨a, Or.inr hprincipal⟩
        simpa [q, hsa, heq a ha] using hleft (p a) (p x)
