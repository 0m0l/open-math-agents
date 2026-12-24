import OMAReductions.R_arxiv_2407_20217_R1

-- Credit: @longvvy

open OMA.S_arxiv_2407_20217
open Finset Relation
open scoped Classical

namespace ChainReliability

/-- A predicate agreeing at the ends of every available edge is constant. -/
private def Uniform {V I : Type} (F : I → V × V) (A : I → Prop) : Prop :=
  ∀ P : V → Prop, (∀ i, A i → (P (F i).1 ↔ P (F i).2)) → ∀ a b, P a ↔ P b

private theorem uniform_iff {V I : Type} (F : I → V × V) (A : I → Prop) :
    Uniform F A ↔
      ∀ a b, ReflTransGen (fun u v => ∃ i, A i ∧ Endpoints (F i) u v) a b := by
  constructor
  · intro h a b
    let P := ReflTransGen (fun u v => ∃ i, A i ∧ Endpoints (F i) u v) a
    have hp : ∀ i, A i → (P (F i).1 ↔ P (F i).2) := by
      intro i hi
      exact ⟨fun t => t.tail ⟨i, hi, Or.inl rfl⟩, fun t => t.tail ⟨i, hi, Or.inr rfl⟩⟩
    exact (h P hp a b).mp .refl
  · intro h P hp a b
    induction h a b with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i, hi, e⟩ := step
      have he := hp i hi
      rcases e with e | e
      · rw [e] at he
        exact ih.trans he
      · rw [e] at he
        exact ih.trans he.symm

private def Base (S : Finset PetersenEdge) : Prop :=
  ∀ a b, ReflTransGen (fun u v => ∃ i ∉ S, Endpoints (petersenEdge i) u v) a b

private theorem base_iff (S : Finset PetersenEdge) :
    Base S ↔ Uniform petersenEdge (· ∉ S) :=
  (uniform_iff _ _).symm

private theorem base_empty : Base ∅ := by
  rw [base_iff]
  intro P hp
  have outer (z : ZMod 5) : P (false, z) ↔ P (false, z + 1) :=
    hp (0, z) (notMem_empty _)
  have spoke (z : ZMod 5) : P (false, z) ↔ P (true, z) :=
    hp (2, z) (notMem_empty _)
  have reach (n : ℕ) : P (false, 0) ↔ P (false, (n : ZMod 5)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih.trans (outer _)
  have allV (a : PetersenVertex) : P (false, 0) ↔ P a := by
    obtain ⟨b, z⟩ := a
    have hz := reach z.val
    rw [ZMod.natCast_zmod_val] at hz
    cases b
    · exact hz
    · exact hz.trans (spoke z)
  exact fun a b => (allV a).symm.trans (allV b)

private theorem vertex_card : Fintype.card PetersenVertex = 10 := by
  simp [PetersenVertex, Fintype.card_prod, ZMod.card]

private theorem edge_card : Fintype.card PetersenEdge = 15 := by
  simp [PetersenEdge, Fintype.card_prod, ZMod.card]

/-- Starting with a nonempty set of vertices, spend one unused edge for each
new vertex. Edges already used have both ends in the growing set. -/
private theorem grow {S : Finset PetersenEdge} (h : Base S)
    (R : Finset PetersenEdge) (U : Finset PetersenVertex) (hu : U.Nonempty)
    (spent : ∀ e ∉ S, e ∉ R → (petersenEdge e).1 ∈ U ∧ (petersenEdge e).2 ∈ U) :
    10 ≤ U.card + R.card := by
  induction R using Finset.strongInductionOn generalizing U with
  | _ R ih =>
    by_cases full : U = univ
    · rw [full, card_univ, vertex_card]
      omega
    have cross : ∃ e ∉ S, ¬ ((petersenEdge e).1 ∈ U ↔ (petersenEdge e).2 ∈ U) := by
      by_contra! no
      obtain ⟨a, ha⟩ := hu
      apply full
      exact eq_univ_of_forall fun b => ((base_iff S).mp h (· ∈ U) no a b).mp ha
    obtain ⟨e, he, hc⟩ := cross
    have hr : e ∈ R := by
      by_contra hn
      obtain ⟨hl, ht⟩ := spent e he hn
      exact hc (iff_of_true hl ht)
    have add : ∃ v ∉ U, (petersenEdge e).1 ∈ insert v U ∧ (petersenEdge e).2 ∈ insert v U := by
      by_cases hl : (petersenEdge e).1 ∈ U
      · exact ⟨_, fun ht => hc (iff_of_true hl ht), mem_insert_of_mem hl, mem_insert_self ..⟩
      · have ht : (petersenEdge e).2 ∈ U := by
          by_contra hn
          exact hc (iff_of_false hl hn)
        exact ⟨_, hl, mem_insert_self .., mem_insert_of_mem ht⟩
    obtain ⟨v, hv, both⟩ := add
    have step := ih (R.erase e) (erase_ssubset hr) (insert v U) (insert_nonempty ..) (by
      intro i hi hn
      by_cases eq : i = e
      · subst i
        exact both
      obtain ⟨hl, ht⟩ := spent i hi (fun hi' => hn (mem_erase.mpr ⟨eq, hi'⟩))
      exact ⟨mem_insert_of_mem hl, mem_insert_of_mem ht⟩)
    rw [card_insert_of_notMem hv, card_erase_of_mem hr] at step
    have := card_pos.mpr (show R.Nonempty from ⟨e, hr⟩)
    omega

private theorem base_bound {S : Finset PetersenEdge} (h : Base S) : S.card < 7 := by
  have b := grow h Sᶜ {(false, 0)} (singleton_nonempty _) (by
    intro i hi hn
    exact (hn (mem_compl.mpr hi)).elim)
  rw [card_singleton, card_compl, edge_card] at b
  omega

variable {x : PetersenEdge → ℕ}

private def chain (x : PetersenEdge → ℕ) (i : NewEdge x) : RawVertex x × RawVertex x :=
  (chainVertex x i.1 i.2.val, chainVertex x i.1 (i.2.val + 1))

private def hit (D : Finset (NewEdge x)) : Finset PetersenEdge :=
  D.image Sigma.fst

private theorem mem_hit {D : Finset (NewEdge x)} {e : PetersenEdge} :
    e ∈ hit D ↔ ∃ j : Fin (x e), (⟨e, j⟩ : NewEdge x) ∈ D := by
  constructor
  · intro h
    obtain ⟨⟨f, j⟩, hj, rfl⟩ := mem_image.mp h
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    exact mem_image.mpr ⟨⟨e, j⟩, hj, rfl⟩

private def Before (D : Finset (NewEdge x)) (e : PetersenEdge) (r : ℕ) : Prop :=
  ∃ j : Fin (x e), (⟨e, j⟩ : NewEdge x) ∈ D ∧ j.val < r

private def After (D : Finset (NewEdge x)) (e : PetersenEdge) (r : ℕ) : Prop :=
  ∃ j : Fin (x e), (⟨e, j⟩ : NewEdge x) ∈ D ∧ r ≤ j.val

/-- Give each end segment its endpoint's color, and color any segment
between two cuts true. -/
private def color (D : Finset (NewEdge x)) (P : PetersenVertex → Prop)
    (e : PetersenEdge) (r : ℕ) : Prop :=
  if Before D e r then After D e r ∨ P (petersenEdge e).2 else P (petersenEdge e).1

private def extend (D : Finset (NewEdge x)) (P : PetersenVertex → Prop) : RawVertex x → Prop :=
  Sum.elim P (fun i => color D P i.1 (i.2.val + 1))

private theorem color_step {D : Finset (NewEdge x)} (P : PetersenVertex → Prop)
    (e : PetersenEdge) (j : Fin (x e)) (hj : (⟨e, j⟩ : NewEdge x) ∉ D) :
    color D P e j.val ↔ color D P e (j.val + 1) := by
  have different (i : Fin (x e)) (hi : (⟨e, i⟩ : NewEdge x) ∈ D) : i.val ≠ j.val := by
    intro eq
    have hij : i = j := Fin.ext eq
    exact hj (hij ▸ hi)
  have left : Before D e j.val ↔ Before D e (j.val + 1) := by
    constructor
    · rintro ⟨i, hi, hlt⟩
      exact ⟨i, hi, by omega⟩
    · rintro ⟨i, hi, hlt⟩
      have := different i hi
      exact ⟨i, hi, by omega⟩
  have right : After D e j.val ↔ After D e (j.val + 1) := by
    constructor
    · rintro ⟨i, hi, hle⟩
      have := different i hi
      exact ⟨i, hi, by omega⟩
    · rintro ⟨i, hi, hle⟩
      exact ⟨i, hi, by omega⟩
  simp only [color, left, right]

private theorem extend_pos {D : Finset (NewEdge x)} {P : PetersenVertex → Prop}
    (hp : ∀ e ∉ hit D, P (petersenEdge e).1 ↔ P (petersenEdge e).2)
    (e : PetersenEdge) (r : ℕ) (hr : r ≤ x e) :
    extend D P (chainVertex x e r) ↔ color D P e r := by
  cases r with
  | zero => simp [chainVertex, extend, color, Before]
  | succ r =>
    by_cases hint : r < x e - 1
    · simp [chainVertex, hint, extend]
    have hend : r + 1 = x e := by omega
    have no : ¬ After D e (r + 1) := by
      rintro ⟨i, _, hi⟩
      omega
    have eq : Before D e (r + 1) ↔ e ∈ hit D := by
      rw [hend, mem_hit]
      exact ⟨fun ⟨j, hj, _⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, hj, j.isLt⟩⟩
    by_cases he : e ∈ hit D
    · simp [chainVertex, hint, extend, color, no, eq, he]
    · simpa [chainVertex, hint, extend, color, no, eq, he] using (hp e he).symm

private theorem extend_agrees {D : Finset (NewEdge x)} {P : PetersenVertex → Prop}
    (hp : ∀ e ∉ hit D, P (petersenEdge e).1 ↔ P (petersenEdge e).2) :
    ∀ i ∉ D, extend D P (chain x i).1 ↔ extend D P (chain x i).2 := by
  rintro ⟨e, j⟩ hj
  exact (extend_pos hp e j.val j.isLt.le).trans
    ((color_step P e j hj).trans (extend_pos hp e (j.val + 1) j.isLt).symm)

private def Valid (D : Finset (NewEdge x)) : Prop :=
  Set.InjOn Sigma.fst (D : Set (NewEdge x)) ∧ Base (hit D)

private theorem necessary {D : Finset (NewEdge x)} (h : Uniform (chain x) (· ∉ D)) :
    Valid D := by
  constructor
  · have impossible (e : PetersenEdge) (a b : Fin (x e))
        (ha : (⟨e, a⟩ : NewEdge x) ∈ D) (hb : (⟨e, b⟩ : NewEdge x) ∈ D)
        (lt : a.val < b.val) : False := by
      let P : PetersenVertex → Prop := fun _ => False
      have hp : ∀ f ∉ hit D, P (petersenEdge f).1 ↔ P (petersenEdge f).2 := fun _ _ => Iff.rfl
      have left : Before D e (a.val + 1) := ⟨a, ha, Nat.lt_succ_self _⟩
      have right : After D e (a.val + 1) := ⟨b, hb, lt⟩
      have t : color D P e (a.val + 1) := by
        rw [color, if_pos left]
        exact Or.inl right
      exact (h _ (extend_agrees hp) _ (.inl (false, 0))).mp
        ((extend_pos hp e _ a.isLt).mpr t)
    rintro ⟨e, a⟩ ha ⟨f, b⟩ hb ef
    change e = f at ef
    subst f
    rcases lt_trichotomy a.val b.val with lt | eq | gt
    · exact (impossible e a b ha hb lt).elim
    · rw [Fin.ext eq]
    · exact (impossible e b a hb ha gt).elim
  · rw [base_iff]
    intro P hp a b
    exact h _ (extend_agrees hp) (.inl a) (.inl b)

/-- A predicate is constant on any uninterrupted interval of a chain. -/
private theorem interval {D : Finset (NewEdge x)} {Q : RawVertex x → Prop}
    (hq : ∀ i ∉ D, Q (chain x i).1 ↔ Q (chain x i).2)
    (e : PetersenEdge) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ x e)
    (clear : ∀ j : Fin (x e), a ≤ j.val → j.val < b → (⟨e, j⟩ : NewEdge x) ∉ D) :
    Q (chainVertex x e a) ↔ Q (chainVertex x e b) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have prev := ih (by omega) (fun j lo hi => clear j lo (by omega))
    exact prev.trans (hq ⟨e, ⟨b, hb⟩⟩ (clear ⟨b, hb⟩ hab (Nat.lt_succ_self _)))

private theorem start_pos (x : PetersenEdge → ℕ) (e : PetersenEdge) :
    chainVertex x e 0 = .inl (petersenEdge e).1 := by
  simp [chainVertex]

private theorem end_pos (pos : ∀ e, 0 < x e) (e : PetersenEdge) :
    chainVertex x e (x e) = .inl (petersenEdge e).2 := by
  simp [chainVertex, (pos e).ne']

private theorem sufficient (pos : ∀ e, 0 < x e) {D : Finset (NewEdge x)}
    (h : Valid D) : Uniform (chain x) (· ∉ D) := by
  intro Q hq
  have intact (e : PetersenEdge) (he : e ∉ hit D) :
      Q (.inl (petersenEdge e).1) ↔ Q (.inl (petersenEdge e).2) := by
    rw [← start_pos x e, ← end_pos pos e]
    exact interval hq e 0 (x e) (Nat.zero_le _) le_rfl
      (fun j _ _ hj => he (mem_hit.mpr ⟨j, hj⟩))
  have base := (base_iff _).mp h.2 (fun v => Q (.inl v)) intact
  have attached (v : RawVertex x) : ∃ a : PetersenVertex, Q v ↔ Q (.inl a) := by
    rcases v with a | ⟨e, i⟩
    · exact ⟨a, Iff.rfl⟩
    have internal : chainVertex x e (i.val + 1) = .inr ⟨e, i⟩ := by
      simp [chainVertex, i.isLt]
    rw [← internal]
    by_cases left : Before D e (i.val + 1)
    · obtain ⟨j, hj, lt⟩ := left
      refine ⟨(petersenEdge e).2, ?_⟩
      rw [← end_pos pos e]
      refine interval hq e _ _ (by omega) le_rfl ?_
      intro k hk _ hd
      have eq : (⟨e, j⟩ : NewEdge x) = ⟨e, k⟩ := h.1 hj hd rfl
      have same : j = k := eq_of_heq (Sigma.mk.inj eq).2
      omega
    · refine ⟨(petersenEdge e).1, ?_⟩
      rw [← start_pos x e]
      exact (interval hq e 0 _ (Nat.zero_le _) (by omega)
        (fun j _ lt hj => left ⟨j, hj, lt⟩)).symm
  intro v w
  obtain ⟨a, ha⟩ := attached v
  obtain ⟨b, hb⟩ := attached w
  exact ha.trans ((base a b).trans hb.symm)

variable {n m : ℕ}

private def network (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) : MultiGraph n m :=
  fun i => (v (chain x (l.symm i)).1, v (chain x (l.symm i)).2)

private def kept (l : NewEdge x ≃ Fin m) : Finset (NewEdge x) ≃ Finset (Fin m) where
  toFun D := (l.finsetCongr D)ᶜ
  invFun T := l.finsetCongr.symm Tᶜ
  left_inv D := by simp only [compl_compl, Equiv.symm_apply_apply]
  right_inv T := by simp only [Equiv.apply_symm_apply, compl_compl]

private theorem kept_mem (l : NewEdge x ≃ Fin m) (D : Finset (NewEdge x)) (i : Fin m) :
    i ∈ kept l D ↔ l.symm i ∉ D := by
  change i ∈ (l.finsetCongr D)ᶜ ↔ _
  rw [mem_compl, Equiv.finsetCongr_apply, mem_map_equiv]

private theorem connected_iff (pos : ∀ e, 0 < x e)
    (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) (D : Finset (NewEdge x)) :
    ConnectedWith (network v l) (kept l D) ↔ Valid D := by
  rw [ConnectedWith, ← uniform_iff]
  constructor
  · intro h
    apply necessary
    intro Q hq a b
    have agree (i : Fin m) (hi : i ∈ kept l D) :
        Q (v.symm (network v l i).1) ↔ Q (v.symm (network v l i).2) := by
      simpa only [network, Equiv.symm_apply_apply] using hq (l.symm i) ((kept_mem l D i).mp hi)
    simpa only [Equiv.symm_apply_apply] using h (fun a => Q (v.symm a)) agree (v a) (v b)
  · intro h P hp a b
    have agree (i : NewEdge x) (hi : i ∉ D) : P (v (chain x i).1) ↔ P (v (chain x i).2) := by
      have mem : l i ∈ kept l D := by simpa only [kept_mem, Equiv.symm_apply_apply] using hi
      simpa only [network, Equiv.symm_apply_apply] using hp (l i) mem
    simpa only [Equiv.apply_symm_apply] using
      sufficient pos h (fun a => P (v a)) agree (v.symm a) (v.symm b)

private theorem full_connected (pos : ∀ e, 0 < x e)
    (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) :
    ConnectedWith (network v l) univ := by
  have h : Valid (∅ : Finset (NewEdge x)) := by
    refine ⟨by simp, ?_⟩
    simpa only [hit, image_empty] using base_empty
  have empty : kept l ∅ = univ := by
    ext i
    simp [kept_mem]
  rw [← empty]
  exact (connected_iff pos v l ∅).mpr h

/-- Turn one choice of a position on each chain in S into a deletion set. -/
private def cuts (S : Finset PetersenEdge) (f : ∀ e ∈ S, Fin (x e)) : Finset (NewEdge x) :=
  S.attach.image (fun e => ⟨e.val, f e.val e.property⟩)

private theorem mem_cuts {S : Finset PetersenEdge} {f : ∀ e ∈ S, Fin (x e)}
    {e : PetersenEdge} {j : Fin (x e)} :
    (⟨e, j⟩ : NewEdge x) ∈ cuts S f ↔ ∃ he : e ∈ S, f e he = j := by
  constructor
  · intro h
    obtain ⟨⟨i, hi⟩, _, eq⟩ := mem_image.mp h
    change (⟨i, f i hi⟩ : NewEdge x) = ⟨e, j⟩ at eq
    have same : i = e := (Sigma.mk.inj eq).1
    subst i
    exact ⟨hi, eq_of_heq (Sigma.mk.inj eq).2⟩
  · rintro ⟨he, rfl⟩
    exact mem_image.mpr ⟨⟨e, he⟩, mem_attach _ _, rfl⟩

private theorem hit_cuts (S : Finset PetersenEdge) (f : ∀ e ∈ S, Fin (x e)) :
    hit (cuts S f) = S := by
  ext e
  rw [mem_hit]
  constructor
  · rintro ⟨j, hj⟩
    exact (mem_cuts.mp hj).choose
  · intro he
    exact ⟨f e he, mem_cuts.mpr ⟨he, rfl⟩⟩

private theorem valid_cuts {S : Finset PetersenEdge} (hs : Base S)
    (f : ∀ e ∈ S, Fin (x e)) : Valid (cuts S f) := by
  refine ⟨?_, by rw [hit_cuts]; exact hs⟩
  rintro ⟨e, i⟩ hi ⟨g, j⟩ hj eq
  change e = g at eq
  subst g
  obtain ⟨he, rfl⟩ := mem_cuts.mp hi
  obtain ⟨_, rfl⟩ := mem_cuts.mp hj
  rfl

private theorem fiber_card (x : PetersenEdge → ℕ) {S : Finset PetersenEdge} (hs : Base S) :
    (((univ : Finset (Finset (NewEdge x))).filter Valid).filter
      (fun D => hit D = S)).card = ∏ e ∈ S, x e := by
  let choices := S.pi (fun e => (univ : Finset (Fin (x e))))
  have size : choices.card = ∏ e ∈ S, x e := by
    simp only [choices, card_pi, card_univ, Fintype.card_fin]
  rw [← size]
  symm
  refine card_bij (fun f _ => cuts S f) ?_ ?_ ?_
  · intro f _
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, valid_cuts hs f⟩, hit_cuts S f⟩
  · intro f _ g _ eq
    funext e he
    have mem : (⟨e, f e he⟩ : NewEdge x) ∈ cuts S g := by
      rw [← eq]
      exact mem_cuts.mpr ⟨he, rfl⟩
    obtain ⟨_, h⟩ := mem_cuts.mp mem
    exact h.symm
  · intro D hd
    obtain ⟨hv, eq⟩ := mem_filter.mp hd
    have inj := (mem_filter.mp hv).2.1
    have exists_cut (e : PetersenEdge) (he : e ∈ S) :
        ∃ i : Fin (x e), (⟨e, i⟩ : NewEdge x) ∈ D :=
      mem_hit.mp (eq.symm ▸ he)
    choose f hf using exists_cut
    refine ⟨f, mem_pi.mpr (fun _ _ => mem_univ _), ?_⟩
    ext ⟨e, i⟩
    rw [mem_cuts]
    constructor
    · rintro ⟨he, rfl⟩
      exact hf e he
    · intro hi
      have he : e ∈ S := eq ▸ mem_hit.mpr ⟨i, hi⟩
      have same : (⟨e, f e he⟩ : NewEdge x) = ⟨e, i⟩ := inj (hf e he) hi rfl
      exact ⟨he, eq_of_heq (Sigma.mk.inj same).2⟩

/-- Complement the operating set and use the fact that no chain was hit twice. -/
private theorem sum_deletions (pos : ∀ e, 0 < x e)
    (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) (p : ℝ) :
    reliability (network v l) p =
      ∑ D ∈ (univ : Finset (Finset (NewEdge x))).filter Valid,
        p ^ (m - (hit D).card) * (1 - p) ^ (hit D).card := by
  rw [reliability, ← sum_filter, powerset_univ]
  symm
  refine sum_bijective (kept l) (kept l).bijective ?_ ?_
  · intro D
    simp only [mem_filter, mem_univ, connected_iff pos]
  · intro D hd
    have hv : Valid D := (mem_filter.mp hd).2
    have same : (hit D).card = D.card := card_image_of_injOn hv.1
    have size : (kept l D).card = m - D.card := by
      change (l.finsetCongr D)ᶜ.card = _
      rw [card_compl, Equiv.finsetCongr_apply, card_map, Fintype.card_fin]
    have le : D.card ≤ m := by
      have bound := card_le_univ D
      rwa [Fintype.card_congr l, Fintype.card_fin] at bound
    rw [size, same, Nat.sub_sub_self le]

private theorem sum_by_hit (x : PetersenEdge → ℕ) (w : ℕ → ℝ) :
    (∑ D ∈ (univ : Finset (Finset (NewEdge x))).filter Valid, w (hit D).card) =
      ∑ S ∈ (univ : Finset (Finset PetersenEdge)).filter Base,
        ((∏ e ∈ S, x e : ℕ) : ℝ) * w S.card := by
  have maps : ∀ D ∈ (univ : Finset (Finset (NewEdge x))).filter Valid,
      hit D ∈ (univ : Finset (Finset PetersenEdge)).filter Base := by
    intro D hd
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2.2⟩
  rw [← sum_fiberwise_of_maps_to (g := hit) maps]
  refine sum_congr rfl ?_
  intro S hs
  have good : Base S := (mem_filter.mp hs).2
  rw [← fiber_card x good, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro D hd
  rw [(mem_filter.mp hd).2]

private theorem sum_by_size (x : PetersenEdge → ℕ) (w : ℕ → ℝ) :
    (∑ S ∈ (univ : Finset (Finset PetersenEdge)).filter Base,
      ((∏ e ∈ S, x e : ℕ) : ℝ) * w S.card) =
    ∑ k ∈ range 7, ((∑ S ∈ ((univ : Finset PetersenEdge).powersetCard k).filter Base,
      ∏ e ∈ S, x e : ℕ) : ℝ) * w k := by
  have maps : ∀ S ∈ (univ : Finset (Finset PetersenEdge)).filter Base,
      S.card ∈ range 7 := by
    intro S hs
    exact mem_range.mpr (base_bound (mem_filter.mp hs).2)
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) maps]
  refine sum_congr rfl ?_
  intro k _
  rw [Nat.cast_sum, sum_mul]
  refine sum_congr ?_ ?_
  · ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact and_comm
  · intro S hs
    rw [(mem_powersetCard.mp (mem_filter.mp hs).1).2]

private theorem raw_count (pos : ∀ e, 0 < x e) (total : (∑ e, x e) = n + 5) :
    Fintype.card (RawVertex x) = n := by
  have split : (∑ e, (x e - 1)) + 15 = n + 5 := by
    calc
      _ = ∑ e, ((x e - 1) + 1) := by
        rw [sum_add_distrib, sum_const, card_univ, edge_card, smul_eq_mul, mul_one]
      _ = ∑ e, x e := sum_congr rfl (fun e _ => Nat.sub_add_cancel (pos e))
      _ = n + 5 := total
  simp only [RawVertex, Fintype.card_sum, vertex_card, Fintype.card_sigma, Fintype.card_fin]
  omega

private theorem law (pos : ∀ e, 0 < x e)
    (v : RawVertex x ≃ Fin n) (l : NewEdge x ≃ Fin m) (p : ℝ) :
    reliability (network v l) p = ∑ k ∈ range 7,
      ((∑ S ∈ ((univ : Finset PetersenEdge).powersetCard k).filter Base,
        ∏ e ∈ S, x e : ℕ) : ℝ) * p ^ (m - k) * (1 - p) ^ k := by
  let w := fun k : ℕ => p ^ (m - k) * (1 - p) ^ k
  rw [sum_deletions pos v l p, sum_by_hit x w, sum_by_size x w]
  exact sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

end ChainReliability

open ChainReliability

theorem OMA.solution : OMA.R_arxiv_2407_20217_R1.H3 := by
  unfold OMA.R_arxiv_2407_20217_R1.H3
  intro C n x pos total
  have edges : Fintype.card (NewEdge x) = n + 5 := by
    simpa only [NewEdge, Fintype.card_sigma, Fintype.card_fin] using total
  let v := Fintype.equivFinOfCardEq (raw_count pos total)
  let l := Fintype.equivFinOfCardEq edges
  refine ⟨network v l, full_connected pos v l, ?_⟩
  intro p
  rw [law pos v l]
  refine sum_congr rfl ?_
  intro k _
  have count : (∑ S ∈ ((univ : Finset PetersenEdge).powersetCard k).filter Base,
      ∏ e ∈ S, x e) = C petersenEdge x k := by
    dsimp only [C]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [mem_filter, Base]
  rw [count]
