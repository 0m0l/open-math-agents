import OMAStatements.S_mo_508999
import Mathlib

-- Problem: mo-508999
-- Upstream: https://mathoverflow.net/questions/508999
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_508999
open OMA.S_mo_508999 Function Relation Finset

lemma standard (X : DeltaSet1D) (h : IsConnectedOriented1Manifold X) :
    ∃ (n : ℕ) (hn : 0 < n), Pachner1DEquiv (stdCycle n hn) X := by
  obtain ⟨_, hb, ⟨x⟩, hc⟩ := h
  let s := (Equiv.ofBijective X.d₁ hb).symm
  have hs (v) : X.d₁ (s v) = v := (Equiv.ofBijective X.d₁ hb).apply_symm_apply v
  let f := X.d₀ ∘ s
  have reach (u v : X.V) : ∃ k : ℕ, f^[k] u = v := by
    induction hc u v with
    | refl => exact ⟨0, rfl⟩
    | @tail a b _ step ih =>
      obtain ⟨k, rfl⟩ := ih
      obtain ⟨e, he, rfl⟩ := step
      refine ⟨k+1, ?_⟩
      rw [iterate_succ_apply']
      exact congrArg X.d₀ (hb.1 ((hs _).trans he.symm))
  obtain ⟨k,hk⟩ := reach (f x) x
  have hp : IsPeriodicPt f (k+1) x := by
    rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply]
    exact hk
  let n := minimalPeriod f x
  have hn : 0 < n := hp.minimalPeriod_pos (by omega)
  let g : Fin n → X.V := fun i => f^[i.val] x
  have bg : Bijective g := by
    constructor
    · intro i j hij
      exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
        (f := f) (x := x) i.isLt j.isLt).mp hij)
    · intro v
      obtain ⟨m, hm⟩ := reach x v
      exact ⟨⟨m % n, Nat.mod_lt _ hn⟩, iterate_mod_minimalPeriod_eq.trans hm⟩
  let a := Equiv.ofBijective g bg
  refine ⟨n, hn, EqvGen.rel _ _ (.inl ⟨a, a.trans s, ?_, fun i => (hs _).symm⟩)⟩
  intro i
  change Fin n at i
  change f^[(i.val + 1) % minimalPeriod f x] x = f (f^[i.val] x)
  rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']

lemma grow (n : ℕ) (hn : 0 < n) :
    Pachner1DEquiv (stdCycle (n+1) (by omega)) (stdCycle n hn) := by
  let z : Fin n := ⟨n-1, by omega⟩
  let X := stdCycle n hn
  refine EqvGen.trans _ (subdivide1D X z) _ ?_ (EqvGen.symm _ _
    (EqvGen.rel _ _ (.inr ⟨z,rfl⟩)))
  refine EqvGen.rel _ _ (.inl ⟨finSuccEquivLast, finSuccEquivLast, ?_, ?_⟩)
  · change ∀ i : Fin (n+1), finSuccEquivLast
      (⟨(i.val+1) % (n+1), Nat.mod_lt _ (by omega)⟩ : Fin (n+1)) =
      (subdivide1D X z).d₀ (finSuccEquivLast i)
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [finSuccEquivLast_last]
      have he : (⟨((Fin.last n).val+1) % (n+1), Nat.mod_lt _ (by omega)⟩ : Fin (n+1)) =
          (⟨0, hn⟩ : Fin n).castSucc := by ext; simp
      rw [he, finSuccEquivLast_castSucc]
      change some _ = some (⟨(z.val+1) % n, Nat.mod_lt _ hn⟩ : Fin n)
      have hz : z.val+1 = n := by dsimp [z]; omega
      simp [hz]
    | cast j =>
      rw [finSuccEquivLast_castSucc]
      change _ = if j = z then none else some (⟨(j.val+1) % n, Nat.mod_lt _ hn⟩ : Fin n)
      simp only [Nat.mod_eq_of_lt (show j.castSucc.val + 1 < n+1 by simp)]
      split
      · rename_i h
        convert finSuccEquivLast_last (n := n) using 2
        ext
        simp [h,z]
        omega
      · rename_i h
        have hj : j.val+1 < n := by
          by_contra! h'
          exact h (Fin.ext (by dsimp [z]; omega))
        simp only [Nat.mod_eq_of_lt hj]
        exact finSuccEquivLast_castSucc ⟨_,hj⟩
  · intro i
    change Fin (n+1) at i
    change finSuccEquivLast i = (subdivide1D X z).d₁ (finSuccEquivLast i)
    cases finSuccEquivLast i <;> rfl

lemma reduceCycle (n : ℕ) (hn : 0 < n) :
    Pachner1DEquiv (stdCycle n hn) (stdCycle 1 (by decide)) := by
  induction n, hn using Nat.le_induction with
  | base => exact EqvGen.refl _
  | succ n h ih => exact EqvGen.trans _ _ _ (grow n h) ih

lemma reduceX (X : DeltaSet1D) (h : IsConnectedOriented1Manifold X) :
    Pachner1DEquiv X (stdCycle 1 (by decide)) := by
  obtain ⟨n, hn, e⟩ := standard X h
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ e) (reduceCycle n hn)

lemma complete (X Y : DeltaSet1D) (hx : IsConnectedOriented1Manifold X)
    (hy : IsConnectedOriented1Manifold Y) : Pachner1DEquiv X Y :=
  EqvGen.trans _ _ _ (reduceX X hx) (EqvGen.symm _ _ (reduceX Y hy))

lemma sd (X : DeltaSet1D) (h : IsConnectedOriented1Manifold X) :
    IsConnectedOriented1Manifold (sd1D X) := by
  obtain ⟨h₀,h₁,⟨x⟩,hc⟩ := h
  have count : Fintype.card (sd1D X).E = Fintype.card (sd1D X).V := by
    change Fintype.card (X.E × Bool) = Fintype.card (X.V ⊕ X.E)
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_congr (Equiv.ofBijective _ h₀), mul_two]
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,count⟩,
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,count⟩, ⟨Sum.inl x⟩, ?_⟩
  · rintro ⟨a,_|_⟩ ⟨b,_|_⟩ <;> simp [sd1D, h₀.1.eq_iff]
  · rintro ⟨a,_|_⟩ ⟨b,_|_⟩ <;> simp [sd1D, h₁.1.eq_iff]
  have first (e : X.E) : step1D (sd1D X) (.inl (X.d₁ e)) (.inr e) :=
    ⟨(e,false),rfl,rfl⟩
  have second (e : X.E) : step1D (sd1D X) (.inr e) (.inl (X.d₀ e)) :=
    ⟨(e,true),rfl,rfl⟩
  have liftPath (u v : X.V) :
      ReflTransGen (step1D (sd1D X)) (.inl u) (.inl v) := by
    induction hc u v with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨e,rfl,rfl⟩ := step
      exact (ih.tail (first e)).tail (second e)
  rintro (u|e) (v|d)
  · exact liftPath u v
  · exact (liftPath u _).tail (first d)
  · exact .head (second e) (liftPath _ v)
  · exact .head (second e) ((liftPath _ _).tail (first d))

lemma simple (X : DeltaSet1D) (h : IsConnectedOriented1Manifold X) :
    IsSimple1D (sd1D (sd1D X)) := by
  have noLoop (e : (sd1D X).E) : (sd1D X).d₀ e ≠ (sd1D X).d₁ e := by
    rcases e with ⟨e,_|_⟩ <;> simp [sd1D]
  constructor
  · rintro ⟨e,_|_⟩ <;> simp [sd1D]
  intro a b hab
  rcases hab with hab|hab
  · exact (sd _ (sd X h)).1.1 hab.1
  generalize hy : sd1D X = Y at noLoop a b hab ⊢
  rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;>
    simp [sd1D] at hab <;> obtain ⟨h₁,h₂⟩ := hab <;> subst_vars <;> grind

lemma bounds {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (t : Finset V) (ht : t ∈ F) (n : ℕ) (hn : 0 < n)
    (size : ∀ u ∈ F, u.card = n)
    (link : ∀ e : Finset V, e.card + 1 = n → e ⊆ t →
      (F.filter (fun u => e ⊆ u)).card = 2) :
    n+1 ≤ Fintype.card V ∧ n+1 ≤ F.card := by
  have st := size t ht
  have other (x : V) (hx : x ∈ t) :
      ∃ u ∈ F.erase t, t.erase x ⊆ u ∧ x ∉ u := by
    have l := link (t.erase x) ((card_erase_add_one hx).trans st) (erase_subset _ _)
    obtain ⟨u,hu,ne⟩ := exists_mem_ne (by rw [l]; decide :
      1 < (F.filter (fun u => t.erase x ⊆ u)).card) t
    obtain ⟨hu,sub⟩ := mem_filter.mp hu
    refine ⟨u, mem_erase.mpr ⟨ne,hu⟩, sub, fun h => ne ?_⟩
    have inc : t ⊆ u := by
      intro a ha
      by_cases e : a = x
      · exact e.symm ▸ h
      · exact sub (mem_erase.mpr ⟨e,ha⟩)
    exact (eq_of_subset_of_card_le inc (by rw [size u hu,st])).symm
  choose! g hg hi he using other
  constructor
  · obtain ⟨x,hx⟩ := card_pos.mp (hn.trans_eq st.symm)
    have hu := (mem_erase.mp (hg x hx)).2
    have hlt : g x ⊂ univ := ⟨subset_univ _, fun h => he x hx (h (mem_univ _))⟩
    simpa [size _ hu] using card_lt_card hlt
  · have hle : t.card ≤ (F.erase t).card := by
      apply card_le_card_of_injOn g hg
      intro x hx y hy eq
      by_contra ne
      apply he x hx
      rw [eq]
      exact hi y hy (mem_erase.mpr ⟨ne,hx⟩)
    have := card_erase_add_one ht
    omega

lemma bound1 (K : SimplicialComplex1D) : 3 ≤ Fintype.card K.V ∧ 3 ≤ K.E.card := by
  obtain ⟨x⟩ := K.nonempty
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.zero_lt_two.trans_eq (K.vertex_deg x).symm)
  apply bounds K.E t (mem_filter.mp ht).1 2 (by decide) K.edge_card
  intro e h _
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show e.card = 1 by omega)
  simpa using K.vertex_deg v

lemma bound2 (K : SimplicialComplex2D) : 4 ≤ Fintype.card K.V ∧ 4 ≤ K.F.card := by
  obtain ⟨t,ht⟩ := K.nonempty
  apply bounds K.F t ht 3 (by decide) K.face_card
  intro e h sub
  exact (K.edge_link e (by omega)).resolve_left
    (card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,sub⟩⟩).ne'

lemma omitOne {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    Fintype.card {x : A // x ≠ a} + 1 = Fintype.card A := by
  rw [Fintype.card_subtype]
  have eq : univ.filter (fun x => x ≠ a) = univ.erase a := by ext; simp
  rw [eq,card_erase_add_one (mem_univ _),card_univ]

lemma omitTwo {A : Type} [Fintype A] [DecidableEq A] (a b : A) (hne : a ≠ b) :
    Fintype.card {x : A // x ≠ a ∧ x ≠ b} + 2 = Fintype.card A := by
  rw [Fintype.card_subtype]
  have eq : univ.filter (fun x => x ≠ a ∧ x ≠ b) = (univ.erase a).erase b := by
    ext; simp [and_comm]
  rw [eq, show (2 : ℕ) = 1+1 by rfl, ← Nat.add_assoc, card_erase_add_one (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
    card_erase_add_one (mem_univ _),card_univ]

end OMA.Aux_mo_508999

open OMA.S_mo_508999 OMA.Aux_mo_508999

theorem OMA.solution : type_of% @OMA.S_mo_508999.main := by
  refine ⟨bound1, bound2, ?_, ?_, ?_, complete, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_,?_,⟨(0 : Fin 1)⟩,?_⟩,by decide,by decide,?_⟩
    · change Function.Bijective (fun e : Fin 1 => (⟨(e.val+1)%1, by simp⟩ : Fin 1))
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun v => ⟨v,Subsingleton.elim _ _⟩⟩
    · exact Function.bijective_id
    · intro u v
      have eq : u = v := Subsingleton.elim (α := Fin 1) u v
      rw [eq]
    · exact fun h => h.1 (0 : Fin 1) rfl
  · decide
  · intro X h
    unfold eulerChar1D
    rw [Fintype.card_congr (Equiv.ofBijective _ h.1), sub_self]
  · intro X h
    have hs := sd _ (sd X h)
    exact ⟨hs, simple X h, complete _ _ h hs⟩
  · intro X t
    change (Fintype.card (Option X.V) : ℤ) - Fintype.card (X.E ⊕ Fin 3) +
      Fintype.card ({u : X.F // u ≠ t} ⊕ Fin 3) = eulerChar2D X
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
    unfold eulerChar2D
    have := omitOne t
    omega
  · intro X e a b ne _ _ _ _ _ _ _
    change (Fintype.card X.V : ℤ) - Fintype.card ({x : X.E // x ≠ e} ⊕ Unit) +
      Fintype.card ({u : X.F // u ≠ a ∧ u ≠ b} ⊕ Bool) = eulerChar2D X
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit,
      omitOne e, omitTwo a b ne]
    rfl
  · decide
