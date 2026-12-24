import OMAReductions.R_mo_161434_R3

-- Step mo-161434.R3.H1: hypothesis H1 of reduction mo-161434.R3
-- Credit: @ordinarybob

namespace OMA.P_mo_161434_R3_H1

open Set OMA.S_mo_161434

private abbrev Presentable (A : Set (ℕ → Bool)) : Prop :=
  ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop), ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
    ∃ e : A ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val, (e q).val)

private theorem lex_iff_toLex {p q : ℕ → Bool} : LexLess p q ↔ toLex p < toLex q := by
  change (∃ n, (∀ i < n, p i = q i) ∧ p n = false ∧ q n = true) ↔
    ∃ n, (∀ i < n, p i = q i) ∧ p n < q n
  simp only [Bool.lt_iff]

private theorem lex_irrefl (p : ℕ → Bool) : ¬ LexLess p p := by
  rw [lex_iff_toLex]
  exact lt_irrefl _

private theorem lex_asymm {p q : ℕ → Bool} (h : LexLess p q) : ¬ LexLess q p := by
  rw [lex_iff_toLex] at h ⊢
  exact lt_asymm h

private theorem lex_trans {p q r : ℕ → Bool} (h1 : LexLess p q) (h2 : LexLess q r) :
    LexLess p r := by
  rw [lex_iff_toLex] at h1 h2 ⊢
  exact lt_trans h1 h2

private theorem lex_trichotomy (p q : ℕ → Bool) :
    LexLess p q ∨ p = q ∨ LexLess q p := by
  rcases lt_trichotomy (toLex p) (toLex q) with h | h | h
  · exact Or.inl (lex_iff_toLex.mpr h)
  · exact Or.inr (Or.inl (ofLex_toLex p ▸ ofLex_toLex q ▸ congrArg ofLex h))
  · exact Or.inr (Or.inr (lex_iff_toLex.mpr h))

private theorem pac_paths_countable {T : Set (List Bool)} (h : IsPAC T) :
    {p | IsPath T p}.Countable := by
  let F : {p // IsPath T p} → {f : ℕ → ℕ // Computable f} :=
    fun p => ⟨fun n => Encodable.encode (p.val n), Computable.encode.comp (h.2.2.2 _ p.property)⟩
  apply Function.Injective.countable (f := F)
  intro p q he
  apply Subtype.ext
  funext n
  apply Encodable.encode_injective
  exact congrArg (fun g : {f : ℕ → ℕ // Computable f} => g.val n) he

private theorem isolated_member_of_closed_countable {B : Set (ℕ → Bool)}
    (hb : IsClosed B) (hc : B.Countable) (hn : B.Nonempty) :
    ∃ p ∈ B, ∃ n : ℕ, ∀ q ∈ B, (∀ i < n, q i = p i) → q = p := by
  classical
  have : Countable B := hc
  have : Nonempty B := hn.to_subtype
  have : LocallyCompactSpace B := hb.locallyCompactSpace
  obtain ⟨p, q, hq⟩ := nonempty_interior_of_iUnion_of_closed
    (X := B) (f := fun p : B => ({p} : Set B)) (fun _ => isClosed_singleton)
    (by
      apply Set.eq_univ_of_forall
      intro y
      exact Set.mem_iUnion.mpr ⟨y, Set.mem_singleton y⟩)
  have hqp : q = p := Set.mem_singleton_iff.mp (interior_subset hq)
  subst q
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ({p} : Set B)))
  have hpU : p.val ∈ U := by
    change p ∈ Subtype.val ⁻¹' U
    rw [hpre]
    exact hq
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU p.val hpU
  refine ⟨p.val, p.property, I.sup id + 1, ?_⟩
  intro q hqB agree
  have hqU : q ∈ U := hsub (fun i hi => by
    rw [agree i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
    exact (hu i hi).2)
  have hqint : (⟨q, hqB⟩ : B) ∈ interior ({p} : Set B) := by
    rw [← hpre]
    exact hqU
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp (interior_subset hqint))

private theorem finite_test_closed (n : ℕ) (S : Set (ℕ → Bool))
    (localize : ∀ p q : ℕ → Bool, (∀ i < n, p i = q i) → p ∈ S → q ∈ S) :
    IsClosed S := by
  let sample := fun p : ℕ → Bool => fun i : Fin n => p i
  have continuous_sample : Continuous sample := continuous_pi (fun i => continuous_apply (i : ℕ))
  have eq : S = sample ⁻¹' (sample '' S) := by
    ext p
    constructor
    · intro hp
      exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, eq⟩
      exact localize q p (fun i hi => congrFun eq (⟨i, hi⟩ : Fin n)) hq
  rw [eq]
  exact (isClosed_discrete _).preimage continuous_sample

private theorem small_copy (A : Set (ℕ → Bool)) (h : A.Subsingleton) : Presentable A := by
  classical
  have hc {α : Type} [Primcodable α] : ComputablePred (fun _ : α => False) :=
    (show PrimrecPred (fun _ : α => False) from
      ⟨inferInstance, Primrec.const false⟩).computablePred
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · refine ⟨∅, fun _ => False, hc, hc, Equiv.equivOfIsEmpty _ _, ?_⟩
    exact fun p => isEmptyElim p
  · let e : A ≃ ({0} : Set ℕ) :=
      { toFun := fun _ => ⟨0, rfl⟩
        invFun := fun _ => ⟨a, ha⟩
        left_inv := fun p => Subtype.ext (h ha p.property)
        right_inv := fun n => Subtype.ext (Set.mem_singleton_iff.mp n.property).symm }
    have hD : ComputablePred (fun n : ℕ => n = 0) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
    refine ⟨{0}, fun _ => False, hD, hc, e, ?_⟩
    intro p q
    refine ⟨?_, False.elim⟩
    rintro ⟨n, _, h₀, h₁⟩
    rw [h p.property q.property] at h₀
    exact Bool.noConfusion (h₀.symm.trans h₁)

private theorem finite_concat (A B : Set (ℕ → Bool)) (sep : ∀ p ∈ A, ∀ q ∈ B, LexLess p q)
    (cpA : Presentable A) (cpB : Presentable B) : Presentable (A ∪ B) := by
  classical
  obtain ⟨D, rA, hD, hrA, eA, hEA⟩ := cpA
  obtain ⟨E, rB, hE, hrB, eB, hEB⟩ := cpB
  have hd : Disjoint A B :=
    Set.disjoint_left.mpr (fun _ hp hq => lex_asymm (sep _ hp _ hq) (sep _ hp _ hq))
  let u := Equiv.Set.union hd
  let pool : Set ℕ := {n | if n.bodd then n.div2 ∈ E else n.div2 ∈ D}
  let rel : ℕ × ℕ → Prop := fun z =>
    if z.1.bodd then
      if z.2.bodd then rB (z.1.div2, z.2.div2) else False
    else if z.2.bodd then True else rA (z.1.div2, z.2.div2)
  have hpool : ComputablePred (fun n => n ∈ pool) := by
    apply ComputablePred.computable_iff.mpr
    refine ⟨fun n : ℕ => cond n.bodd (decide (n.div2 ∈ E)) (decide (n.div2 ∈ D)),
      Primrec.nat_bodd.to_comp.cond (hE.decide.comp Primrec.nat_div2.to_comp)
        (hD.decide.comp Primrec.nat_div2.to_comp), ?_⟩
    funext n
    apply propext
    cases hb : n.bodd <;> simp [pool, hb]
  have hrel : ComputablePred rel := by
    let v := fun z : ℕ × ℕ => (z.1.div2, z.2.div2)
    have hv : Computable v := (Primrec.nat_div2.to_comp.comp Computable.fst).pair
      (Primrec.nat_div2.to_comp.comp Computable.snd)
    have hfst := Primrec.nat_bodd.to_comp.comp (Computable.fst (α := ℕ) (β := ℕ))
    have hsnd := Primrec.nat_bodd.to_comp.comp (Computable.snd (α := ℕ) (β := ℕ))
    apply ComputablePred.computable_iff.mpr
    refine ⟨fun z : ℕ × ℕ => cond z.1.bodd
      (cond z.2.bodd (decide (rB (v z))) false) (cond z.2.bodd true (decide (rA (v z)))),
      hfst.cond (hsnd.cond (hrB.decide.comp hv) (Computable.const false))
        (hsnd.cond (Computable.const true) (hrA.decide.comp hv)), ?_⟩
    funext z
    apply propext
    cases hl : z.1.bodd <;> cases hr : z.2.bodd <;> simp [rel, v, hl, hr]
  let code : A ⊕ B → ℕ := Sum.elim (fun a => Nat.bit false (eA a).val)
    (fun b => Nat.bit true (eB b).val)
  have hcode (s : A ⊕ B) : code s ∈ pool := by
    rcases s with a | b
    · simp [pool, code, (eA a).property]
    · simp [pool, code, (eB b).property]
  let pack : A ⊕ B → pool := fun s => ⟨code s, hcode s⟩
  have hinj : Function.Injective pack := by
    intro s t he
    have eq : code s = code t := congrArg Subtype.val he
    rcases s with a | b <;> rcases t with a' | b'
    · apply congrArg Sum.inl
      apply eA.injective
      apply Subtype.ext
      simpa [code, Nat.div2_bit] using congrArg Nat.div2 eq
    · simpa [code, Nat.bodd_bit] using congrArg Nat.bodd eq
    · simpa [code, Nat.bodd_bit] using congrArg Nat.bodd eq
    · apply congrArg Sum.inr
      apply eB.injective
      apply Subtype.ext
      simpa [code, Nat.div2_bit] using congrArg Nat.div2 eq
  have hsurj : Function.Surjective pack := by
    rintro ⟨n, hn⟩
    cases hb : n.bodd with
    | false =>
      have hn' : n.div2 ∈ D := by simpa [pool, hb] using hn
      refine ⟨Sum.inl (eA.symm ⟨n.div2, hn'⟩), Subtype.ext ?_⟩
      simpa [pack, code, hb] using Nat.bit_bodd_div2 n
    | true =>
      have hn' : n.div2 ∈ E := by simpa [pool, hb] using hn
      refine ⟨Sum.inr (eB.symm ⟨n.div2, hn'⟩), Subtype.ext ?_⟩
      simpa [pack, code, hb] using Nat.bit_bodd_div2 n
  have law (s t : A ⊕ B) :
      LexLess (u.symm s).val (u.symm t).val ↔ rel (code s, code t) := by
    rcases s with a | b <;> rcases t with a' | b'
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using hEA a a'
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using sep _ a.property _ b'.property
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using lex_asymm (sep _ a'.property _ b.property)
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using hEB b b'
  refine ⟨pool, rel, hpool, hrel, u.trans (Equiv.ofBijective pack ⟨hinj, hsurj⟩), ?_⟩
  intro p q
  change LexLess p.val q.val ↔ rel (code (u p), code (u q))
  simpa using law (u p) (u q)

private theorem path_extends {T : Set (List Bool)} (hT : IsPAC T)
    {w : List Bool} (hw : w ∈ T) : ∃ q : ℕ → Bool, IsPath T q ∧ Extends q w := by
  classical
  let step : List Bool → List Bool := fun v =>
    if v ++ [false] ∈ T then v ++ [false] else v ++ [true]
  let seq : ℕ → List Bool := fun n => Nat.rec w (fun _ cur => step cur) n
  have hmem : ∀ n, seq n ∈ T := by
    intro n
    induction n with
    | zero => exact hw
    | succ n ih =>
      change step (seq n) ∈ T
      unfold step
      split_ifs with h0
      · exact h0
      · obtain ⟨c, hc⟩ := hT.2.2.1 (seq n) ih
        cases c
        · exact absurd hc h0
        · exact hc
  have hlen : ∀ n, (seq n).length = w.length + n := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      change (step (seq n)).length = w.length + (n + 1)
      unfold step
      split_ifs <;> simp [ih, Nat.add_assoc]
  have hpref : ∀ n, seq n <+: seq (n + 1) := by
    intro n
    change seq n <+: step (seq n)
    unfold step
    split_ifs <;> exact List.prefix_append _ _
  have hpref_le : ∀ {a b : ℕ}, a ≤ b → seq a <+: seq b := by
    intro a b hab
    induction hab with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hpref _)
  let q : ℕ → Bool := fun i => (seq (i + 1))[i]'(by rw [hlen (i + 1)]; omega)
  have hget : ∀ (n i : ℕ) (hi : i < (seq n).length), (seq n)[i] = q i := by
    intro n i hi
    have h1 : i < (seq (i + 1)).length := by rw [hlen (i + 1)]; omega
    rcases le_total n (i + 1) with hle | hle
    · exact (hpref_le hle).getElem hi
    · exact ((hpref_le hle).getElem h1).symm
  have hofFn : ∀ n, List.ofFn (fun i : Fin n => q i) <+: seq n := by
    intro n
    refine List.prefix_iff_getElem?.mpr ?_
    intro i hi
    have hi' : i < n := by simpa using hi
    have hsn : i < (seq n).length := by rw [hlen n]; omega
    rw [List.getElem?_eq_getElem hsn, List.getElem_ofFn, hget n i hsn]
  refine ⟨q, fun n => hT.2.1 _ _ (hofFn n) (hmem n), ?_⟩
  intro i
  exact hget 0 i.val i.isLt

private theorem exists_isolated_extending {T : Set (List Bool)} (hT : IsPAC T)
    {w : List Bool} (hw : w ∈ T) :
    ∃ q : ℕ → Bool, IsIsolatedPath T q ∧ Extends q w := by
  let B : Set (ℕ → Bool) := {q | IsPath T q ∧ Extends q w}
  have hne : B.Nonempty := path_extends hT hw
  have hcnt : B.Countable := (pac_paths_countable hT).mono (fun _ h => h.1)
  have hcl_path : IsClosed {q : ℕ → Bool | IsPath T q} := by
    have heq : {q : ℕ → Bool | IsPath T q} =
        ⋂ n : ℕ, {q : ℕ → Bool | List.ofFn (fun i : Fin n => q i) ∈ T} := by
      ext q
      simp [IsPath]
    rw [heq]
    refine isClosed_iInter fun n => finite_test_closed n _ ?_
    intro q₁ q₂ hagr hq₁
    have hfun : (fun i : Fin n => q₁ i) = (fun i : Fin n => q₂ i) :=
      funext fun i => hagr i.val i.isLt
    change List.ofFn (fun i : Fin n => q₂ i) ∈ T
    rw [← hfun]
    exact hq₁
  have hcl_ext : IsClosed {q : ℕ → Bool | Extends q w} := by
    refine finite_test_closed w.length _ ?_
    intro q₁ q₂ hagr hq₁ i
    exact (hq₁ i).trans (hagr i.val i.isLt)
  have hcl : IsClosed B := hcl_path.inter hcl_ext
  obtain ⟨q, ⟨hq_path, hq_ext⟩, n, huniq⟩ :=
    isolated_member_of_closed_countable hcl hcnt hne
  refine ⟨q, ⟨hq_path, List.ofFn (fun i : Fin (max w.length n) => q i), ?_, ?_⟩, hq_ext⟩
  · intro i
    simp
  · intro r hr_path hr_ext
    have hr_w : Extends r w := by
      intro i
      have hi : i.val < (List.ofFn (fun j : Fin (max w.length n) => q j)).length := by
        simp [Nat.lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)]
      have h1 : (List.ofFn (fun j : Fin (max w.length n) => q j))[i.val]'hi = r i.val :=
        hr_ext ⟨i.val, hi⟩
      rw [List.getElem_ofFn] at h1
      exact (hq_ext i).trans h1
    apply huniq r ⟨hr_path, hr_w⟩
    intro i hi
    have hi' : i < (List.ofFn (fun j : Fin (max w.length n) => q j)).length := by
      simp [Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)]
    have h1 : (List.ofFn (fun j : Fin (max w.length n) => q j))[i]'hi' = r i :=
      hr_ext ⟨i, hi'⟩
    rw [List.getElem_ofFn] at h1
    exact h1.symm

private def treeLt (u v : List Bool) : Prop :=
  (∃ i < u.length, (∀ j < i, u[j]? = v[j]?) ∧ u[i]? = some false ∧ v[i]? = some true) ∨
  (u.length < v.length ∧ (∀ j < u.length, u[j]? = v[j]?) ∧ v[u.length]? = some true) ∨
  (v.length < u.length ∧ (∀ j < v.length, u[j]? = v[j]?) ∧ u[v.length]? = some false)

private theorem primrecRel_forall_lt {β : Type} [Primcodable β] {R : ℕ → β → Prop}
    (hf : PrimrecRel R) : PrimrecRel (fun (n : ℕ) (y : β) => ∀ x < n, R x y) :=
  (hf.forall_mem_list.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq
    fun _ => by simp

private theorem primrecRel_exists_lt {β : Type} [Primcodable β] {R : ℕ → β → Prop}
    (hf : PrimrecRel R) : PrimrecRel (fun (n : ℕ) (y : β) => ∃ x < n, R x y) :=
  (hf.exists_mem_list.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq
    fun _ => by simp

private theorem primrecRel_treeLt : PrimrecRel treeLt := by
  have h_eqj : PrimrecRel (fun (j : ℕ) (z : List Bool × List Bool) => z.1[j]? = z.2[j]?) :=
    Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have h_agree : PrimrecRel (fun (n : ℕ) (z : List Bool × List Bool) =>
      ∀ j < n, z.1[j]? = z.2[j]?) :=
    primrecRel_forall_lt h_eqj
  have h_clause1_body : PrimrecRel (fun (i : ℕ) (z : List Bool × List Bool) =>
      (∀ j < i, z.1[j]? = z.2[j]?) ∧ z.1[i]? = some false ∧ z.2[i]? = some true) :=
    h_agree.and <|
      (Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const (some false))).and
      (Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
        (Primrec.const (some true)))
  have h_c1 : PrimrecRel (fun u v : List Bool =>
      ∃ i < u.length, (∀ j < i, u[j]? = v[j]?) ∧ u[i]? = some false ∧ v[i]? = some true) :=
    (primrecRel_exists_lt h_clause1_body).comp (Primrec.list_length.comp Primrec.fst) Primrec.id
  have h_c2 : PrimrecRel (fun u v : List Bool =>
      u.length < v.length ∧ (∀ j < u.length, u[j]? = v[j]?) ∧ v[u.length]? = some true) :=
    (Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)).and <|
    (h_agree.comp (Primrec.list_length.comp Primrec.fst) Primrec.id).and
    (Primrec.eq.comp
      (Primrec.list_getElem?.comp Primrec.snd (Primrec.list_length.comp Primrec.fst))
      (Primrec.const (some true)))
  have h_c3 : PrimrecRel (fun u v : List Bool =>
      v.length < u.length ∧ (∀ j < v.length, u[j]? = v[j]?) ∧ u[v.length]? = some false) :=
    (Primrec.nat_lt.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)).and <|
    (h_agree.comp (Primrec.list_length.comp Primrec.snd) Primrec.id).and
    (Primrec.eq.comp
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
      (Primrec.const (some false)))
  exact h_c1.or (h_c2.or h_c3)

private def prefixP (p : ℕ → Bool) (n : ℕ) : List Bool :=
  Nat.rec [] (fun k acc => acc ++ [p k]) n

private theorem prefixP_length (p : ℕ → Bool) (n : ℕ) : (prefixP p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (prefixP p n ++ [p n]).length = n + 1
    simp [ih]

private theorem prefixP_getElem (p : ℕ → Bool) (n i : ℕ) (hi : i < (prefixP p n).length) :
    (prefixP p n)[i] = p i := by
  induction n with
  | zero => simp [prefixP] at hi
  | succ n ih =>
    have hlen : (prefixP p n).length = n := prefixP_length p n
    have hi' : i < n + 1 := by rw [prefixP_length] at hi; exact hi
    have hi_app : i < (prefixP p n ++ [p n]).length := hi
    change (prefixP p n ++ [p n])[i]'hi_app = p i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt | rfl
    · have hlt' : i < (prefixP p n).length := by omega
      rw [List.getElem_append_left hlt']
      exact ih hlt'
    · have hle' : (prefixP p i).length ≤ i := by omega
      rw [List.getElem_append_right hle']
      simp [hlen]

private theorem prefixP_eq_ofFn (p : ℕ → Bool) (n : ℕ) :
    prefixP p n = List.ofFn (fun i : Fin n => p i) := by
  apply List.ext_getElem
  · simp [prefixP_length]
  · intro i h1 h2
    rw [prefixP_getElem p n i h1, List.getElem_ofFn]

private theorem computable_prefixP {p : ℕ → Bool} (hp : Computable p) :
    Computable (prefixP p) := by
  have hstep : Computable₂ (fun (_ : ℕ) (z : ℕ × List Bool) => z.2 ++ [p z.1]) :=
    Primrec.list_concat.to_comp.comp₂
      (Computable.snd.comp Computable.snd)
      (hp.comp (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec Computable.id (Computable.const []) hstep

private theorem computablePred_and {α : Type} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred (fun a => P a ∧ Q a) := by
  rw [ComputablePred.computable_iff] at hP hQ ⊢
  obtain ⟨f, hf, rfl⟩ := hP
  obtain ⟨g, hg, rfl⟩ := hQ
  refine ⟨fun a => cond (f a) (g a) false,
    hf.cond hg (Computable.const false), ?_⟩
  funext a
  apply propext
  cases f a <;> cases g a <;> simp

private theorem computablePred_or {α : Type} [Primcodable α] {P Q : α → Prop}
    (hP : ComputablePred P) (hQ : ComputablePred Q) :
    ComputablePred (fun a => P a ∨ Q a) := by
  rw [ComputablePred.computable_iff] at hP hQ ⊢
  obtain ⟨f, hf, rfl⟩ := hP
  obtain ⟨g, hg, rfl⟩ := hQ
  refine ⟨fun a => cond (f a) true (g a),
    hf.cond (Computable.const true) hg, ?_⟩
  funext a
  apply propext
  cases f a <;> cases g a <;> simp

private theorem computablePred_comp {α β : Type} [Primcodable α] [Primcodable β]
    {P : β → Prop} {f : α → β} (hP : ComputablePred P) (hf : Computable f) :
    ComputablePred (fun a => P (f a)) := by
  rw [ComputablePred.computable_iff] at hP ⊢
  obtain ⟨g, hg, rfl⟩ := hP
  exact ⟨fun a => g (f a), hg.comp hf, rfl⟩

private theorem extends_append_mem {q : ℕ → Bool} {w : List Bool} {c : Bool} :
    Extends q (w ++ [c]) ↔ Extends q w ∧ q w.length = c := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi : i.val < (w ++ [c]).length := by simp; omega
      have h1 : (w ++ [c])[i.val]'hi = q i.val := h ⟨i.val, hi⟩
      rw [List.getElem_append_left i.isLt] at h1
      exact h1
    · have hi : w.length < (w ++ [c]).length := by simp
      have h1 : (w ++ [c])[w.length]'hi = q w.length := h ⟨w.length, hi⟩
      rw [List.getElem_append_right le_rfl] at h1
      simpa using h1.symm
  · rintro ⟨hw, hc⟩ ⟨i, hi⟩
    have hi' : i < w.length + 1 := by simpa [List.length_append] using hi
    change (w ++ [c])[i]'hi = q i
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt | rfl
    · rw [List.getElem_append_left hlt]
      exact hw ⟨i, hlt⟩
    · rw [List.getElem_append_right le_rfl]
      simpa using hc.symm

private theorem lex_of_extends_false_true {x y : ℕ → Bool} {w : List Bool}
    (hx : Extends x (w ++ [false])) (hy : Extends y (w ++ [true])) :
    LexLess x y := by
  rw [extends_append_mem] at hx hy
  refine ⟨w.length, fun i hi => ?_, hx.2, hy.2⟩
  exact (hx.1 ⟨i, hi⟩).symm.trans (hy.1 ⟨i, hi⟩)

private theorem list_eq_prefixP_iff {p : ℕ → Bool} {w : List Bool} :
    w = prefixP p w.length ↔ Extends p w := by
  constructor
  · intro h i
    have h1 := congrArg (fun l => l[i.val]?) h
    rw [List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (by rw [prefixP_length]; exact i.isLt)] at h1
    rw [prefixP_getElem] at h1
    exact Option.some.inj h1
  · intro h
    apply List.ext_getElem
    · rw [prefixP_length]
    · intro i h1 h2
      rw [prefixP_getElem]
      exact h ⟨i, h1⟩

private theorem treeLt_same_len_iff {u v : List Bool} (hlen : u.length = v.length) :
    treeLt u v ↔ ∃ i < u.length, (∀ j < i, u[j]? = v[j]?) ∧ u[i]? = some false ∧ v[i]? = some true := by
  unfold treeLt
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · omega
    · omega
  · exact Or.inl

private theorem exists_min_of_lower_bound {S : Set (ℕ → Bool)}
    (hno : ¬ (∃ a : S, ∃ f : ℕ → S, (∀ n, LexLess a.val (f n).val) ∧
      ∀ n, LexLess (f (n + 1)).val (f n).val))
    {U : Set (ℕ → Bool)} (hUS : U ⊆ S) (hUne : U.Nonempty)
    {a : ℕ → Bool} (ha : a ∈ S) (hlb : ∀ y ∈ U, LexLess a y) :
    ∃ y ∈ U, ∀ z ∈ U, z = y ∨ LexLess y z := by
  classical
  by_contra hnomin
  push Not at hnomin
  have hstep : ∀ y : U, ∃ z : U, LexLess z.val y.val := by
    intro y
    obtain ⟨z, hzU, hne, hnlt⟩ := hnomin y.val y.property
    rcases lex_trichotomy z y.val with hlt | heq | hgt
    · exact ⟨⟨z, hzU⟩, hlt⟩
    · exact absurd heq hne
    · exact absurd hgt hnlt
  obtain ⟨y0, hy0⟩ := hUne
  let seq : ℕ → U := fun n => Nat.rec ⟨y0, hy0⟩ (fun _ cur => Classical.choose (hstep cur)) n
  have hdec : ∀ n, LexLess (seq (n + 1)).val (seq n).val := fun n =>
    Classical.choose_spec (hstep (seq n))
  refine hno ⟨⟨a, ha⟩, fun n => ⟨(seq n).val, hUS (seq n).property⟩, ?_, hdec⟩
  intro n
  exact hlb (seq n).val (seq n).property

private theorem presentable_of_computable_list_order
    {A : Set (ℕ → Bool)} {I : Set (List Bool)}
    (hI : ComputablePred (fun w => w ∈ I))
    (e : A ≃ I)
    (hord : ∀ x y : A, LexLess x.val y.val ↔ treeLt (e x).val (e y).val) :
    Presentable A := by
  classical
  let dec2 : ℕ → Option (List Bool) := fun n =>
    (Encodable.decode (α := List Bool) n).bind fun w =>
      cond (decide (Encodable.encode w = n)) (some w) none
  have hdec2_comp : Computable dec2 := by
    refine Computable.option_bind Computable.decode ?_
    refine Computable.cond ?_ (Computable.option_some.comp Computable.snd) (Computable.const none)
    exact ((Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst).computablePred).decide
  have hdec2_iff : ∀ n w, dec2 n = some w ↔ Encodable.encode w = n := by
    intro n w
    unfold dec2
    cases hd : Encodable.decode (α := List Bool) n with
    | none =>
      simp only [Option.bind_none, reduceCtorEq, false_iff]
      intro h
      rw [← h, Encodable.encodek] at hd
      cases hd
    | some v =>
      simp only [Option.bind_some]
      by_cases hv : Encodable.encode v = n
      · simp only [hv, decide_true, cond_true, Option.some.injEq]
        constructor
        · rintro rfl; exact hv
        · intro h
          exact Encodable.encode_injective (hv.trans h.symm)
      · simp only [hv, decide_false, cond_false, reduceCtorEq, false_iff]
        intro h
        rw [← h, Encodable.encodek] at hd
        cases hd
        exact hv h
  let D : Set ℕ := {n | match dec2 n with | some w => w ∈ I | none => False}
  let r : ℕ × ℕ → Prop := fun z =>
    match dec2 z.1, dec2 z.2 with
    | some u, some v => treeLt u v
    | _, _ => False
  have hD : ComputablePred (fun n => n ∈ D) := by
    rw [ComputablePred.computable_iff] at hI ⊢
    obtain ⟨fI, hfI, hfI_eq⟩ := hI
    let fD : ℕ → Bool := fun n => Option.casesOn (motive := fun _ => Bool) (dec2 n) false (fun w => fI w)
    have hcomp : Computable fD :=
      Computable.option_casesOn hdec2_comp (Computable.const false)
        (g := fun (_ : ℕ) (w : List Bool) => fI w) (hfI.comp Computable.snd)
    refine ⟨fD, hcomp, ?_⟩
    funext n
    apply propext
    cases hd : dec2 n with
    | none => simp [fD, D, hd]
    | some w =>
      have hw : (w ∈ I) = (fI w = true) := congrFun hfI_eq w
      simp [fD, D, hd, hw]
  have hr : ComputablePred r := by
    have htree : ComputablePred (fun z : List Bool × List Bool => treeLt z.1 z.2) :=
      primrecRel_treeLt.computablePred
    rw [ComputablePred.computable_iff] at htree ⊢
    obtain ⟨fT, hfT, hfT_eq⟩ := htree
    let f : ℕ × ℕ → Bool := fun z =>
      Option.casesOn (dec2 z.1) false fun u =>
        Option.casesOn (dec2 z.2) false fun v => fT (u, v)
    have hf : Computable f := by
      refine Computable.option_casesOn (hdec2_comp.comp Computable.fst) (Computable.const false)
        (g := fun (z : ℕ × ℕ) (u : List Bool) => Option.casesOn (dec2 z.2) false fun v => fT (u, v)) ?_
      refine Computable.option_casesOn
        (hdec2_comp.comp (Computable.snd.comp Computable.fst))
        (Computable.const false)
        (g := fun (zu : (ℕ × ℕ) × List Bool) (v : List Bool) => fT (zu.2, v)) ?_
      exact hfT.comp ((Computable.snd.comp Computable.fst).pair Computable.snd)
    refine ⟨f, hf, ?_⟩
    funext z
    apply propext
    cases h1 : dec2 z.1 with
    | none => simp [f, r, h1]
    | some u =>
      cases h2 : dec2 z.2 with
      | none => simp [f, r, h1, h2]
      | some v =>
        have ht : treeLt u v = (fT (u, v) = true) := congrFun hfT_eq (u, v)
        simp [f, r, h1, h2, ht]
  let encEquiv : I ≃ D :=
    { toFun := fun w => ⟨Encodable.encode w.val, by
        have hd : dec2 (Encodable.encode w.val) = some w.val := (hdec2_iff _ _).mpr rfl
        change match dec2 (Encodable.encode w.val) with | some v => v ∈ I | none => False
        rw [hd]
        exact w.property⟩
      invFun := fun n =>
        match hd : dec2 n.val with
        | some w => ⟨w, by
            have hn : match dec2 n.val with | some v => v ∈ I | none => False := n.property
            rw [hd] at hn
            exact hn⟩
        | none => False.elim (by
            have hn : match dec2 n.val with | some v => v ∈ I | none => False := n.property
            rw [hd] at hn
            exact hn)
      left_inv := fun w => by
        have hd : dec2 (Encodable.encode w.val) = some w.val := (hdec2_iff _ _).mpr rfl
        apply Subtype.ext
        dsimp only
        split
        · rename_i v hv
          rw [hd] at hv
          exact Option.some.inj hv.symm
        · rename_i hv
          rw [hd] at hv
          cases hv
      right_inv := fun n => by
        cases hd : dec2 n.val with
        | none =>
          have hn : match dec2 n.val with | some v => v ∈ I | none => False := n.property
          rw [hd] at hn
          exact False.elim hn
        | some w =>
          apply Subtype.ext
          dsimp only
          split
          · rename_i v hv
            rw [hd] at hv
            cases hv
            exact (hdec2_iff n.val w).mp hd
          · rename_i hv
            rw [hd] at hv
            cases hv }
  refine ⟨D, r, hD, hr, e.trans encEquiv, ?_⟩
  intro x y
  rw [hord x y]
  have h1 : dec2 (Encodable.encode (e x).val) = some (e x).val := (hdec2_iff _ _).mpr rfl
  have h2 : dec2 (Encodable.encode (e y).val) = some (e y).val := (hdec2_iff _ _).mpr rfl
  change treeLt (e x).val (e y).val ↔
    r (Encodable.encode (e x).val, Encodable.encode (e y).val)
  simp [r, h1, h2]

end OMA.P_mo_161434_R3_H1

theorem OMA.solution : OMA.R_mo_161434_R3.H1 := by
  classical
  intro T hT p hp m b S hno
  open OMA.S_mo_161434 OMA.P_mo_161434_R3_H1 in
  -- Step 1: Construct the computable spine boundary condition spineCond
  let P_side : ℕ → Prop := fun j => p j = !b ∧ (prefixP p j ++ [b]) ∈ T
  have hspine_ex : ∃ spineCond : ℕ → Bool, Computable spineCond ∧
      ∀ k : ℕ, spineCond k = true ↔ ∃ j > k, P_side j := by
    by_cases hinf : ∀ k : ℕ, ∃ j > k, P_side j
    · exact ⟨fun _ => true, Computable.const true, fun k => by simp [hinf k]⟩
    · push Not at hinf
      obtain ⟨K, hK⟩ := hinf
      by_cases hne : ∃ j, P_side j
      · have hfin : (Finset.filter (fun j => P_side j) (Finset.range (K + 1))).Nonempty := by
          obtain ⟨j, hj⟩ := hne
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hj⟩⟩
          by_contra hgt
          have : K < j := by omega
          exact hK j this hj
        let jmax := (Finset.filter (fun j => P_side j) (Finset.range (K + 1))).max' hfin
        have hjmax_mem := Finset.max'_mem _ hfin
        have hjmax_P : P_side jmax := (Finset.mem_filter.mp hjmax_mem).2
        have hjmax_ge : ∀ j, P_side j → j ≤ jmax := by
          intro j hj
          have hleK : j ≤ K := by
            by_contra hgt
            exact hK j (by omega) hj
          exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩)
        refine ⟨fun k => decide (k < jmax),
          ((Primrec.nat_lt.comp Primrec.id (Primrec.const jmax)).computablePred).decide, fun k => ?_⟩
        simp only [decide_eq_true_eq]
        constructor
        · intro hk
          exact ⟨jmax, hk, hjmax_P⟩
        · rintro ⟨j, hkj, hj⟩
          exact lt_of_lt_of_le hkj (hjmax_ge j hj)
      · refine ⟨fun _ => false, Computable.const false, fun k => ?_⟩
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro j _ hj
        exact hne ⟨j, hj⟩
  obtain ⟨spineCond, hspine_comp, hspine_iff⟩ := hspine_ex
  -- Step 2: Define the computable splitting-node set I_S
  let pm : List Bool := prefixP p m
  let I_S : Set (List Bool) := {w |
    w ∈ T ∧ w ++ [false] ∈ T ∧ w ++ [true] ∈ T ∧
    m ≤ w.length ∧ (∀ j < m, w[j]? = pm[j]?) ∧
    ((if b then treeLt (prefixP p w.length) w else treeLt w (prefixP p w.length)) ∨
     (w = prefixP p w.length ∧ p w.length = !b ∧ spineCond w.length = true))}
  -- Step 3: Prove I_S is ComputablePred
  have hp_comp : Computable p := hT.2.2.2 p hp
  have hpref_comp : Computable (prefixP p) := computable_prefixP hp_comp
  have hI_comp : ComputablePred (fun w => w ∈ I_S) := by
    have h1 : ComputablePred (fun w : List Bool => w ∈ T) := hT.1
    have h2 : ComputablePred (fun w : List Bool => w ++ [false] ∈ T) :=
      computablePred_comp hT.1
        (Primrec.list_concat.comp Primrec.id (Primrec.const false)).to_comp
    have h3 : ComputablePred (fun w : List Bool => w ++ [true] ∈ T) :=
      computablePred_comp hT.1
        (Primrec.list_concat.comp Primrec.id (Primrec.const true)).to_comp
    have h4 : ComputablePred (fun w : List Bool => m ≤ w.length) :=
      (Primrec.nat_le.comp (Primrec.const m) Primrec.list_length).computablePred
    have h5 : ComputablePred (fun w : List Bool => ∀ j < m, w[j]? = pm[j]?) := by
      have hbody : PrimrecRel (fun (j : ℕ) (w : List Bool) => w[j]? = pm[j]?) :=
        Primrec.eq.comp
          (Primrec.list_getElem?.comp Primrec.snd Primrec.fst)
          (Primrec.list_getElem?.comp (Primrec.const pm) Primrec.fst)
      exact ((primrecRel_forall_lt hbody).comp (Primrec.const m) Primrec.id).computablePred
    have htree_pred : ComputablePred (fun z : List Bool × List Bool => treeLt z.1 z.2) :=
      primrecRel_treeLt.computablePred
    have h6a : ComputablePred (fun w : List Bool =>
        if b then treeLt (prefixP p w.length) w else treeLt w (prefixP p w.length)) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact computablePred_comp htree_pred
          (Computable.id.pair (hpref_comp.comp Primrec.list_length.to_comp))
      · simp only [↓reduceIte]
        exact computablePred_comp htree_pred
          ((hpref_comp.comp Primrec.list_length.to_comp).pair Computable.id)
    have h6b1 : ComputablePred (fun w : List Bool => w = prefixP p w.length) :=
      computablePred_comp Primrec.eq.computablePred
        (Computable.id.pair (hpref_comp.comp Primrec.list_length.to_comp))
    have h6b2 : ComputablePred (fun w : List Bool => p w.length = !b) :=
      computablePred_comp Primrec.eq.computablePred
        ((hp_comp.comp Primrec.list_length.to_comp).pair (Computable.const (!b)))
    have h6b3 : ComputablePred (fun w : List Bool => spineCond w.length = true) :=
      computablePred_comp Primrec.eq.computablePred
        ((hspine_comp.comp Primrec.list_length.to_comp).pair (Computable.const true))
    exact computablePred_and h1 <| computablePred_and h2 <| computablePred_and h3 <|
      computablePred_and h4 <| computablePred_and h5 <|
      computablePred_or h6a (computablePred_and h6b1 (computablePred_and h6b2 h6b3))
  -- Step 4: Characterize I_S via nonemptiness of left and right cones in S
  have hI_cones : ∀ w ∈ I_S,
      (∃ x ∈ S, Extends x (w ++ [false])) ∧ (∃ y ∈ S, Extends y (w ++ [true])) := by
    intro w hw
    obtain ⟨_, hwf, hwt, hmw, hpm, hcase⟩ := hw
    have hagr_m : ∀ {q : ℕ → Bool}, Extends q w → ∀ i < m, q i = p i := by
      intro q hq i hi
      have h1 := hpm i hi
      have hiw : i < w.length := lt_of_lt_of_le hi hmw
      have him : i < pm.length := by simp [pm, prefixP_length, hi]
      rw [List.getElem?_eq_getElem hiw, List.getElem?_eq_getElem him] at h1
      have h2 := Option.some.inj h1
      have hqw : w[i]'hiw = q i := hq ⟨i, hiw⟩
      rw [hqw, prefixP_getElem] at h2
      exact h2
    rcases hcase with hside | ⟨hweq, hpw, hsc⟩
    · -- Strictly on the b-side of p
      have hside_ext : ∀ {q : ℕ → Bool}, Extends q w →
          (if b then LexLess p q else LexLess q p) := by
        intro q hq
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
          rw [treeLt_same_len_iff (by rw [prefixP_length])] at hside
          obtain ⟨i, hi, hagr, hwi, hpi⟩ := hside
          have hip : i < (prefixP p w.length).length := by rw [prefixP_length]; exact hi
          rw [List.getElem?_eq_getElem hi] at hwi
          rw [List.getElem?_eq_getElem hip, prefixP_getElem] at hpi
          refine ⟨i, fun j hj => ?_, ?_, Option.some.inj hpi⟩
          · have hjw : j < w.length := lt_trans hj hi
            have hjp : j < (prefixP p w.length).length := by rw [prefixP_length]; exact hjw
            have h1 := hagr j hj
            rw [List.getElem?_eq_getElem hjw, List.getElem?_eq_getElem hjp, prefixP_getElem] at h1
            rw [← hq ⟨j, hjw⟩]
            exact Option.some.inj h1
          · rw [← hq ⟨i, hi⟩]
            exact Option.some.inj hwi
        · simp only [↓reduceIte] at hside ⊢
          rw [treeLt_same_len_iff (by rw [prefixP_length])] at hside
          obtain ⟨i, hi, hagr, hpi, hwi⟩ := hside
          have hiw : i < w.length := by rw [prefixP_length] at hi; exact hi
          rw [List.getElem?_eq_getElem hi, prefixP_getElem] at hpi
          rw [List.getElem?_eq_getElem hiw] at hwi
          refine ⟨i, fun j hj => ?_, Option.some.inj hpi, ?_⟩
          · have hjp : j < (prefixP p w.length).length := lt_trans hj hi
            have hjw : j < w.length := by rw [prefixP_length] at hjp; exact hjp
            have h1 := hagr j hj
            rw [List.getElem?_eq_getElem hjp, List.getElem?_eq_getElem hjw, prefixP_getElem] at h1
            rw [← hq ⟨j, hjw⟩]
            exact Option.some.inj h1
          · rw [← hq ⟨i, hiw⟩]
            exact Option.some.inj hwi
      obtain ⟨x, hxiso, hxext⟩ := exists_isolated_extending hT hwf
      obtain ⟨y, hyiso, hyext⟩ := exists_isolated_extending hT hwt
      have hxw : Extends x w := (extends_append_mem.mp hxext).1
      have hyw : Extends y w := (extends_append_mem.mp hyext).1
      exact ⟨⟨x, ⟨hxiso, hagr_m hxw, hside_ext hxw⟩, hxext⟩,
             ⟨y, ⟨hyiso, hagr_m hyw, hside_ext hyw⟩, hyext⟩⟩
    · -- On the spine of p
      have hpw_ext : Extends p w := list_eq_prefixP_iff.mp hweq
      obtain ⟨j, hkj, hpj, huT⟩ := (hspine_iff w.length).mp hsc
      obtain ⟨z, hziso, hzext⟩ := exists_isolated_extending hT huT
      have hzp : ∀ i < j, z i = p i := by
        intro i hi
        have hi' : i < (prefixP p j).length := by rw [prefixP_length]; exact hi
        have h1 : (prefixP p j)[i]'hi' = z i := (extends_append_mem.mp hzext).1 ⟨i, hi'⟩
        rw [prefixP_getElem] at h1
        exact h1.symm
      have hzj : z j = b := by
        have h1 := (extends_append_mem.mp hzext).2
        rwa [prefixP_length] at h1
      have hzw : Extends z w := fun i =>
        (hpw_ext i).trans (hzp i.val (lt_trans i.isLt hkj)).symm
      have hz_m : ∀ i < m, z i = p i := fun i hi => hzp i (lt_of_lt_of_le hi (le_of_lt (lt_of_le_of_lt hmw hkj)))
      cases b
      · -- b = false: p w.length = true, z extends w ++ [true], w ++ [false] goes strictly left
        simp only [Bool.not_false] at hpw hpj
        obtain ⟨x, hxiso, hxext⟩ := exists_isolated_extending hT hwf
        have hxw : Extends x w := (extends_append_mem.mp hxext).1
        have hxl : LexLess x p :=
          ⟨w.length, fun i hi => (hxw ⟨i, hi⟩).symm.trans (hpw_ext ⟨i, hi⟩),
            (extends_append_mem.mp hxext).2, hpw⟩
        have hzl : LexLess z p := ⟨j, hzp, hzj, hpj⟩
        have hzwt : Extends z (w ++ [true]) :=
          extends_append_mem.mpr ⟨hzw, (hzp w.length hkj).trans hpw⟩
        exact ⟨⟨x, ⟨hxiso, hagr_m hxw, by simpa using hxl⟩, hxext⟩,
               ⟨z, ⟨hziso, hz_m, by simpa using hzl⟩, hzwt⟩⟩
      · -- b = true: p w.length = false, z extends w ++ [false], w ++ [true] goes strictly right
        simp only [Bool.not_true] at hpw hpj
        obtain ⟨y, hyiso, hyext⟩ := exists_isolated_extending hT hwt
        have hyw : Extends y w := (extends_append_mem.mp hyext).1
        have hyl : LexLess p y :=
          ⟨w.length, fun i hi => (hpw_ext ⟨i, hi⟩).symm.trans (hyw ⟨i, hi⟩),
            hpw, (extends_append_mem.mp hyext).2⟩
        have hzl : LexLess p z := ⟨j, fun i hi => (hzp i hi).symm, hpj, hzj⟩
        have hzwf : Extends z (w ++ [false]) :=
          extends_append_mem.mpr ⟨hzw, (hzp w.length hkj).trans hpw⟩
        exact ⟨⟨z, ⟨hziso, hz_m, by simpa using hzl⟩, hzwf⟩,
               ⟨y, ⟨hyiso, hagr_m hyw, by simpa using hyl⟩, hyext⟩⟩
  -- Step 5: Converse: any node separating two elements of S belongs to I_S
  have hmem_I_of_sep : ∀ (w : List Bool) (x y : ℕ → Bool), x ∈ S → y ∈ S →
      Extends x (w ++ [false]) → Extends y (w ++ [true]) → w ∈ I_S := by
    intro w x y hxS hyS hxf hyt
    have hxw : Extends x w := (extends_append_mem.mp hxf).1
    have hyw : Extends y w := (extends_append_mem.mp hyt).1
    have hxf_eq : x w.length = false := (extends_append_mem.mp hxf).2
    have hyt_eq : y w.length = true := (extends_append_mem.mp hyt).2
    have hwf_T : w ++ [false] ∈ T := by
      have heq : w ++ [false] = List.ofFn (fun i : Fin (w.length + 1) => x i) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          rw [List.getElem_ofFn]
          exact hxf ⟨i, h1⟩
      rw [heq]
      exact hxS.1.1 (w.length + 1)
    have hwt_T : w ++ [true] ∈ T := by
      have heq : w ++ [true] = List.ofFn (fun i : Fin (w.length + 1) => y i) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          rw [List.getElem_ofFn]
          exact hyt ⟨i, h1⟩
      rw [heq]
      exact hyS.1.1 (w.length + 1)
    have hw_T : w ∈ T := hT.2.1 w (w ++ [false]) (List.prefix_append _ _) hwf_T
    have hmw : m ≤ w.length := by
      by_contra hlt
      have hlt' : w.length < m := by omega
      have h1 := hxS.2.1 w.length hlt'
      have h2 := hyS.2.1 w.length hlt'
      rw [hxf_eq] at h1
      rw [hyt_eq] at h2
      exact Bool.noConfusion (h1.trans h2.symm)
    have hpm : ∀ j < m, w[j]? = pm[j]? := by
      intro j hj
      have hjw : j < w.length := lt_of_lt_of_le hj hmw
      have hjm : j < pm.length := by simp [pm, prefixP_length, hj]
      rw [List.getElem?_eq_getElem hjw, List.getElem?_eq_getElem hjm, prefixP_getElem]
      exact congrArg some ((hxw ⟨j, hjw⟩).trans (hxS.2.1 j hj))
    refine ⟨hw_T, hwf_T, hwt_T, hmw, hpm, ?_⟩
    by_cases hweq : w = prefixP p w.length
    · right
      have hpw_ext : Extends p w := list_eq_prefixP_iff.mp hweq
      cases b
      · -- b = false: LexLess y p
        have hyl : LexLess y p := by simpa using hyS.2.2
        obtain ⟨j, hjagr, hyj, hpj⟩ := hyl
        have hpw : p w.length = true := by
          by_contra hpf
          have hpf' : p w.length = false := by
            cases h : p w.length
            · rfl
            · exact absurd h hpf
          have hpy : LexLess p y :=
            ⟨w.length, fun i hi => (hpw_ext ⟨i, hi⟩).symm.trans (hyw ⟨i, hi⟩), hpf', hyt_eq⟩
          exact lex_asymm hpy ⟨j, hjagr, hyj, hpj⟩
        have hkj : w.length < j := by
          by_contra hle
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | rfl
          · have := (hyw ⟨j, hlt⟩).symm.trans (hpw_ext ⟨j, hlt⟩)
            rw [hyj, hpj] at this
            exact Bool.noConfusion this
          · rw [hyt_eq] at hyj
            exact Bool.noConfusion hyj
        have huT : prefixP p j ++ [false] ∈ T := by
          have heq : prefixP p j ++ [false] = List.ofFn (fun i : Fin (j + 1) => y i) := by
            apply List.ext_getElem
            · simp [prefixP_length]
            · intro i h1 h2
              rw [List.getElem_ofFn]
              simp only [List.length_append, prefixP_length, List.length_singleton] at h1
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | rfl
              · rw [List.getElem_append_left (by rw [prefixP_length]; exact hlt), prefixP_getElem]
                exact (hjagr i hlt).symm
              · rw [List.getElem_append_right (by rw [prefixP_length])]
                simp [prefixP_length, hyj]
          rw [heq]
          exact hyS.1.1 (j + 1)
        exact ⟨hweq, hpw, (hspine_iff w.length).mpr ⟨j, hkj, hpj, huT⟩⟩
      · -- b = true: LexLess p x
        have hxl : LexLess p x := by simpa using hxS.2.2
        obtain ⟨j, hjagr, hpj, hxj⟩ := hxl
        have hpw : p w.length = false := by
          by_contra hpt
          have hpt' : p w.length = true := by
            cases h : p w.length
            · exact absurd h hpt
            · rfl
          have hxp : LexLess x p :=
            ⟨w.length, fun i hi => (hxw ⟨i, hi⟩).symm.trans (hpw_ext ⟨i, hi⟩), hxf_eq, hpt'⟩
          exact lex_asymm hxp ⟨j, hjagr, hpj, hxj⟩
        have hkj : w.length < j := by
          by_contra hle
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | rfl
          · have := (hpw_ext ⟨j, hlt⟩).symm.trans (hxw ⟨j, hlt⟩)
            rw [hpj, hxj] at this
            exact Bool.noConfusion this
          · rw [hxf_eq] at hxj
            exact Bool.noConfusion hxj
        have huT : prefixP p j ++ [true] ∈ T := by
          have heq : prefixP p j ++ [true] = List.ofFn (fun i : Fin (j + 1) => x i) := by
            apply List.ext_getElem
            · simp [prefixP_length]
            · intro i h1 h2
              rw [List.getElem_ofFn]
              simp only [List.length_append, prefixP_length, List.length_singleton] at h1
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | rfl
              · rw [List.getElem_append_left (by rw [prefixP_length]; exact hlt), prefixP_getElem]
                exact hjagr i hlt
              · rw [List.getElem_append_right (by rw [prefixP_length])]
                simp [prefixP_length, hxj]
          rw [heq]
          exact hxS.1.1 (j + 1)
        exact ⟨hweq, hpw, (hspine_iff w.length).mpr ⟨j, hkj, hpj, huT⟩⟩
    · left
      have hdiff : ∃ j < w.length, w[j]? ≠ (prefixP p w.length)[j]? := by
        by_contra hall
        push Not at hall
        apply hweq
        apply List.ext_getElem
        · rw [prefixP_length]
        · intro j h1 h2
          have hj := hall j h1
          rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hj
          exact Option.some.inj hj
      let j := Nat.find hdiff
      have hj_spec := Nat.find_spec hdiff
      have hj_lt : j < w.length := hj_spec.1
      have hj_ne : w[j]? ≠ (prefixP p w.length)[j]? := hj_spec.2
      have hj_min : ∀ i < j, w[i]? = (prefixP p w.length)[i]? := by
        intro i hi
        by_contra hne
        exact Nat.find_min hdiff hi ⟨lt_trans hi hj_lt, hne⟩
      have hj_p : j < (prefixP p w.length).length := by rw [prefixP_length]; exact hj_lt
      have hne_val : w[j] ≠ p j := by
        intro heq
        apply hj_ne
        rw [List.getElem?_eq_getElem hj_lt, List.getElem?_eq_getElem hj_p, prefixP_getElem, heq]
      have hagr_val : ∀ (i : ℕ) (hi : i < j), w[i]'(lt_trans hi hj_lt) = p i := by
        intro i hi
        have h1 := hj_min i hi
        have hiw : i < w.length := lt_trans hi hj_lt
        have hip : i < (prefixP p w.length).length := by rw [prefixP_length]; exact hiw
        rw [List.getElem?_eq_getElem hiw, List.getElem?_eq_getElem hip, prefixP_getElem] at h1
        exact Option.some.inj h1
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [treeLt_same_len_iff (by rw [prefixP_length])]
        have hyl : LexLess y p := by simpa using hyS.2.2
        have hwj_f : w[j] = false ∧ p j = true := by
          cases hwj : w[j] <;> cases hpj : p j
          · exact absurd (hwj.trans hpj.symm) hne_val
          · exact ⟨rfl, rfl⟩
          · exfalso
            have hpy : LexLess p y :=
              ⟨j, fun i hi => (hagr_val i hi).symm.trans (hyw ⟨i, lt_trans hi hj_lt⟩),
                hpj, (hyw ⟨j, hj_lt⟩).symm.trans hwj⟩
            exact lex_asymm hpy hyl
          · exact absurd (hwj.trans hpj.symm) hne_val
        refine ⟨j, hj_lt, hj_min, ?_, ?_⟩
        · rw [List.getElem?_eq_getElem hj_lt, hwj_f.1]
        · rw [List.getElem?_eq_getElem hj_p, prefixP_getElem, hwj_f.2]
      · simp only [↓reduceIte]
        rw [treeLt_same_len_iff (by rw [prefixP_length])]
        have hxl : LexLess p x := by simpa using hxS.2.2
        have hwj_t : p j = false ∧ w[j] = true := by
          cases hpj : p j <;> cases hwj : w[j]
          · exact absurd (hwj.trans hpj.symm) hne_val
          · exact ⟨rfl, rfl⟩
          · exfalso
            have hxp : LexLess x p :=
              ⟨j, fun i hi => (hxw ⟨i, lt_trans hi hj_lt⟩).symm.trans (hagr_val i hi),
                (hxw ⟨j, hj_lt⟩).symm.trans hwj, hpj⟩
            exact lex_asymm hxp hxl
          · exact absurd (hwj.trans hpj.symm) hne_val
        refine ⟨j, hj_p, fun i hi => (hj_min i hi).symm, ?_, ?_⟩
        · rw [List.getElem?_eq_getElem hj_p, prefixP_getElem, hwj_t.1]
        · rw [List.getElem?_eq_getElem hj_lt, hwj_t.2]
  -- Step 6: Define phi : I_S -> S as min(C_R(w) ∩ S)
  let S_above : Set (ℕ → Bool) := {y | y ∈ S ∧ ∃ x ∈ S, LexLess x y}
  have hphi_ex : ∀ w : I_S,
      ∃ y ∈ S, Extends y (w.val ++ [true]) ∧
        ∀ z ∈ S, Extends z (w.val ++ [true]) → z = y ∨ LexLess y z := by
    intro w
    obtain ⟨⟨x, hxS, hxf⟩, ⟨y0, hy0S, hy0t⟩⟩ := hI_cones w.val w.property
    let U : Set (ℕ → Bool) := {z | z ∈ S ∧ Extends z (w.val ++ [true])}
    obtain ⟨y, ⟨hyS, hyt⟩, hymin⟩ := exists_min_of_lower_bound hno (U := U) (fun _ h => h.1)
      ⟨y0, hy0S, hy0t⟩ hxS (fun z hz => lex_of_extends_false_true hxf hz.2)
    exact ⟨y, hyS, hyt, fun z hzS hzt => hymin z ⟨hzS, hzt⟩⟩
  let phi : I_S → S_above := fun w =>
    ⟨Classical.choose (hphi_ex w),
      let hspec := Classical.choose_spec (hphi_ex w)
      let ⟨⟨x, hxS, hxf⟩, _⟩ := hI_cones w.val w.property
      ⟨hspec.1, x, hxS, lex_of_extends_false_true hxf hspec.2.1⟩⟩
  have hphi_ext : ∀ w : I_S, Extends (phi w).val (w.val ++ [true]) :=
    fun w => (Classical.choose_spec (hphi_ex w)).2.1
  have hphi_min : ∀ (w : I_S) (z : ℕ → Bool), z ∈ S → Extends z (w.val ++ [true]) →
      z = (phi w).val ∨ LexLess (phi w).val z :=
    fun w => (Classical.choose_spec (hphi_ex w)).2.2
  -- Step 7: phi is strictly order-preserving (treeLt -> LexLess)
  have hphi_mono : ∀ u v : I_S, treeLt u.val v.val → LexLess (phi u).val (phi v).val := by
    intro u v huv
    have hu_ext := hphi_ext u
    have hv_ext := hphi_ext v
    have hu_w : Extends (phi u).val u.val := (extends_append_mem.mp hu_ext).1
    have hv_w : Extends (phi v).val v.val := (extends_append_mem.mp hv_ext).1
    rcases huv with ⟨i, hi, hagr, hui, hvi⟩ | ⟨hlen, hagr, hvu⟩ | ⟨hlen, hagr, huv'⟩
    · -- Clause 1: incomparable, u[i] = false, v[i] = true
      have hiv : i < v.val.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hvi
        cases hvi
      rw [List.getElem?_eq_getElem hi] at hui
      rw [List.getElem?_eq_getElem hiv] at hvi
      refine ⟨i, fun j hj => ?_, ?_, ?_⟩
      · have hju : j < u.val.length := lt_trans hj hi
        have hjv : j < v.val.length := lt_trans hj hiv
        have h1 := hagr j hj
        rw [List.getElem?_eq_getElem hju, List.getElem?_eq_getElem hjv] at h1
        rw [← hu_w ⟨j, hju⟩, ← hv_w ⟨j, hjv⟩]
        exact Option.some.inj h1
      · rw [← hu_w ⟨i, hi⟩]
        exact Option.some.inj hui
      · rw [← hv_w ⟨i, hiv⟩]
        exact Option.some.inj hvi
    · -- Clause 2: u ++ [true] is a prefix of v
      obtain ⟨⟨x, hxS, hxf⟩, _⟩ := hI_cones v.val v.property
      have hxv : Extends x v.val := (extends_append_mem.mp hxf).1
      have hxu : Extends x (u.val ++ [true]) := by
        rw [extends_append_mem]
        refine ⟨fun j => ?_, ?_⟩
        · have hjv : j.val < v.val.length := lt_trans j.isLt hlen
          have h1 := hagr j.val j.isLt
          rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem hjv] at h1
          exact (Option.some.inj h1).trans (hxv ⟨j.val, hjv⟩)
        · rw [List.getElem?_eq_getElem hlen] at hvu
          exact (hxv ⟨u.val.length, hlen⟩).symm.trans (Option.some.inj hvu)
      have hlt_xv : LexLess x (phi v).val := lex_of_extends_false_true hxf hv_ext
      rcases hphi_min u x hxS hxu with rfl | hux
      · exact hlt_xv
      · exact lex_trans hux hlt_xv
    · -- Clause 3: v ++ [false] is a prefix of u
      have hu_vf : Extends (phi u).val (v.val ++ [false]) := by
        rw [extends_append_mem]
        refine ⟨fun j => ?_, ?_⟩
        · have hju : j.val < u.val.length := lt_trans j.isLt hlen
          have h1 := hagr j.val j.isLt
          rw [List.getElem?_eq_getElem hju, List.getElem?_eq_getElem j.isLt] at h1
          exact (Option.some.inj h1).symm.trans (hu_w ⟨j.val, hju⟩)
        · rw [List.getElem?_eq_getElem hlen] at huv'
          exact (hu_w ⟨v.val.length, hlen⟩).symm.trans (Option.some.inj huv')
      exact lex_of_extends_false_true hu_vf hv_ext
  -- Step 8: treeLt is trichotomous on List Bool
  have htree_trich : ∀ u v : List Bool, treeLt u v ∨ u = v ∨ treeLt v u := by
    intro u v
    by_cases hdiff : ∃ i < min u.length v.length, u[i]? ≠ v[i]?
    · let i := Nat.find hdiff
      have hi_spec := Nat.find_spec hdiff
      have hiu : i < u.length := lt_of_lt_of_le hi_spec.1 (Nat.min_le_left _ _)
      have hiv : i < v.length := lt_of_lt_of_le hi_spec.1 (Nat.min_le_right _ _)
      have hi_min : ∀ j < i, u[j]? = v[j]? := fun j hj => by
        by_contra hne
        exact Nat.find_min hdiff hj ⟨lt_trans hj hi_spec.1, hne⟩
      have hne : u[i] ≠ v[i] := by
        intro heq
        apply hi_spec.2
        rw [List.getElem?_eq_getElem hiu, List.getElem?_eq_getElem hiv, heq]
      cases hu : u[i] <;> cases hv : v[i]
      · exact absurd (hu.trans hv.symm) hne
      · left; left
        exact ⟨i, hiu, hi_min, by rw [List.getElem?_eq_getElem hiu, hu],
          by rw [List.getElem?_eq_getElem hiv, hv]⟩
      · right; right; left
        exact ⟨i, hiv, fun j hj => (hi_min j hj).symm,
          by rw [List.getElem?_eq_getElem hiv, hv],
          by rw [List.getElem?_eq_getElem hiu, hu]⟩
      · exact absurd (hu.trans hv.symm) hne
    · push Not at hdiff
      rcases lt_trichotomy u.length v.length with hlt | heq | hgt
      · cases hv : v[u.length]
        · right; right; right; right
          refine ⟨hlt, fun j hj => (hdiff j (lt_min hj (lt_trans hj hlt))).symm, ?_⟩
          rw [List.getElem?_eq_getElem hlt, hv]
        · left; right; left
          refine ⟨hlt, fun j hj => hdiff j (lt_min hj (lt_trans hj hlt)), ?_⟩
          rw [List.getElem?_eq_getElem hlt, hv]
      · right; left
        apply List.ext_getElem heq
        intro j h1 h2
        have h := hdiff j (by omega)
        rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at h
        exact Option.some.inj h
      · cases hu : u[v.length]
        · left; right; right
          refine ⟨hgt, fun j hj => hdiff j (lt_min (lt_trans hj hgt) hj), ?_⟩
          rw [List.getElem?_eq_getElem hgt, hu]
        · right; right; right; left
          refine ⟨hgt, fun j hj => (hdiff j (lt_min (lt_trans hj hgt) hj)).symm, ?_⟩
          rw [List.getElem?_eq_getElem hgt, hu]
  -- Step 9: phi is injective and reflects order
  have hphi_inj : Function.Injective phi := by
    intro u v heq
    rcases htree_trich u.val v.val with h | h | h
    · exact absurd (heq ▸ hphi_mono u v h) (lex_irrefl _)
    · exact Subtype.ext h
    · exact absurd (heq ▸ hphi_mono v u h) (lex_irrefl _)
  have hphi_ord : ∀ u v : I_S, treeLt u.val v.val ↔ LexLess (phi u).val (phi v).val := by
    intro u v
    refine ⟨hphi_mono u v, fun hlt => ?_⟩
    rcases htree_trich u.val v.val with h | h | h
    · exact h
    · have : u = v := Subtype.ext h
      subst this
      exact absurd hlt (lex_irrefl _)
    · exact absurd (hphi_mono v u h) (lex_asymm hlt)
  -- Step 10: phi is surjective onto S_above
  have hphi_surj : Function.Surjective phi := by
    rintro ⟨y, hyS, x0, hx0S, hx0y⟩
    obtain ⟨_, wy, hwy_ext, hwy_uniq⟩ := hyS.1
    let N := wy.length
    have hlcp_lt : ∀ x ∈ S, LexLess x y →
        ∃ k < N, (∀ i < k, x i = y i) ∧ x k = false ∧ y k = true := by
      intro x hxS hxy
      obtain ⟨k, hkagr, hxk, hyk⟩ := hxy
      have hkN : k < N := by
        by_contra hge
        have hxy_w : Extends x wy := fun i =>
          (hwy_ext i).trans (hkagr i.val (by omega)).symm
        have heq := hwy_uniq x hxS.1.1 hxy_w
        rw [heq, hyk] at hxk
        exact Bool.noConfusion hxk
      exact ⟨k, hkN, hkagr, hxk, hyk⟩
    let Kset : Finset ℕ := (Finset.range N).filter fun k =>
      ∃ x ∈ S, (∀ i < k, x i = y i) ∧ x k = false ∧ y k = true
    have hKne : Kset.Nonempty := by
      obtain ⟨k0, hk0N, hk0⟩ := hlcp_lt x0 hx0S hx0y
      exact ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0N, x0, hx0S, hk0⟩⟩
    let kmax := Kset.max' hKne
    have hkmax_mem := Finset.max'_mem Kset hKne
    obtain ⟨x, hxS, hxy_agr, hxk, hyk⟩ := (Finset.mem_filter.mp hkmax_mem).2
    let w : List Bool := List.ofFn (fun i : Fin kmax => y i)
    have hxf : Extends x (w ++ [false]) := by
      rw [extends_append_mem]
      refine ⟨fun i => ?_, by simpa [w] using hxk⟩
      have hi : i.val < kmax := by simpa [w] using i.isLt
      change (List.ofFn (fun j : Fin kmax => y j))[i.val]'i.isLt = x i.val
      rw [List.getElem_ofFn]
      exact (hxy_agr i.val hi).symm
    have hyt : Extends y (w ++ [true]) := by
      rw [extends_append_mem]
      refine ⟨fun i => ?_, by simpa [w] using hyk⟩
      simp [w]
    have hwI : w ∈ I_S := hmem_I_of_sep w x y hxS hyS hxf hyt
    refine ⟨⟨w, hwI⟩, Subtype.ext ?_⟩
    rcases hphi_min ⟨w, hwI⟩ y hyS hyt with hyeq | hlt
    · exact hyeq.symm
    · exfalso
      obtain ⟨k', hk'N, hk'agr, hk'1, hk'2⟩ := hlcp_lt (phi ⟨w, hwI⟩).val (phi ⟨w, hwI⟩).property.1 hlt
      have hk'gt : kmax < k' := by
        by_contra hle
        have hphit := hphi_ext ⟨w, hwI⟩
        have hphiw : Extends (phi ⟨w, hwI⟩).val w := (extends_append_mem.mp hphit).1
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt' | rfl
        · have hk'w : k' < w.length := by simpa [w] using hlt'
          have h1 : (List.ofFn (fun j : Fin kmax => y j))[k']'hk'w = (phi ⟨w, hwI⟩).val k' :=
            hphiw ⟨k', hk'w⟩
          rw [List.getElem_ofFn] at h1
          rw [hk'2, hk'1] at h1
          exact Bool.noConfusion h1
        · have h1 := (extends_append_mem.mp hphit).2
          simp only [w, List.length_ofFn] at h1
          rw [h1] at hk'1
          exact Bool.noConfusion hk'1
      have hk'_mem : k' ∈ Kset :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk'N,
          (phi ⟨w, hwI⟩).val, (phi ⟨w, hwI⟩).property.1, hk'agr, hk'1, hk'2⟩
      have := Finset.le_max' Kset k' hk'_mem
      omega
  -- Step 11: Conclude Presentable S_above, then prepend min S if it exists
  let e_iso : S_above ≃ I_S := (Equiv.ofBijective phi ⟨hphi_inj, hphi_surj⟩).symm
  have hS_above : Presentable S_above := by
    refine presentable_of_computable_list_order hI_comp e_iso ?_
    intro x y
    have h1 := hphi_ord (e_iso x) (e_iso y)
    have hx : phi (e_iso x) = x := Equiv.apply_symm_apply (Equiv.ofBijective phi ⟨hphi_inj, hphi_surj⟩) x
    have hy : phi (e_iso y) = y := Equiv.apply_symm_apply (Equiv.ofBijective phi ⟨hphi_inj, hphi_surj⟩) y
    rw [hx, hy] at h1
    exact h1.symm
  by_cases hmin : ∃ q0 ∈ S, ∀ q ∈ S, q = q0 ∨ LexLess q0 q
  · obtain ⟨q0, hq0S, hq0min⟩ := hmin
    have hdecomp : S = {q0} ∪ S_above := by
      ext q
      constructor
      · intro hqS
        rcases hq0min q hqS with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hqS, q0, hq0S, hlt⟩
      · rintro (rfl | ⟨hqS, _⟩)
        · exact hq0S
        · exact hqS
    rw [hdecomp]
    refine finite_concat {q0} S_above ?_ (small_copy {q0} Set.subsingleton_singleton) hS_above
    rintro a rfl c ⟨hcS, d, hdS, hdc⟩
    rcases hq0min c hcS with rfl | hlt
    · rcases hq0min d hdS with rfl | hq0d
      · exact absurd hdc (lex_irrefl _)
      · exact absurd (lex_trans hq0d hdc) (lex_irrefl _)
    · exact hlt
  · have heq : S = S_above := by
      ext q
      constructor
      · intro hqS
        refine ⟨hqS, ?_⟩
        by_contra hnone
        push Not at hnone
        apply hmin
        refine ⟨q, hqS, fun r hrS => ?_⟩
        rcases lex_trichotomy r q with hlt | rfl | hgt
        · exact absurd hlt (hnone r hrS)
        · exact Or.inl rfl
        · exact Or.inr hgt
      · exact fun h => h.1
    rw [heq]
    exact hS_above
