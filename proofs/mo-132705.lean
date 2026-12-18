import OMAStatements.S_mo_132705

open Set
open scoped ENat

namespace OMA.S_mo_132705

private def Near (k a b : ℕ∞) : Prop := a = b ∨ k ≤ a ∧ k ≤ b

private theorem Near.symm {k a b : ℕ∞} (h : Near k a b) : Near k b a :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr ⟨e.2, e.1⟩)

private theorem Near.mono {j k a b : ℕ∞} (h : Near k a b) (hj : j ≤ k) :
    Near j a b :=
  h.elim Or.inl (fun e => Or.inr ⟨hj.trans e.1, hj.trans e.2⟩)

private theorem Near.transfer {j k a b : ℕ∞} (h : Near k a b) (hj : j ≤ k)
    (ha : j ≤ a) : j ≤ b :=
  h.elim (fun e => e ▸ ha) (fun e => hj.trans e.2)

/-- Remove a prescribed small part of a cell and compare the remainders. -/
private theorem cut {β : Type} {k a b : ℕ∞} {t : Set β}
    (ha : a ≤ k) (hk : k ≠ ⊤) (h : Near (k + k) (b + a) t.encard) :
    ∃ q, q ⊆ t ∧ q.encard = a ∧ Near k b (t \ q).encard := by
  have hat : a ≤ t.encard := by
    rcases h with e | e
    · rw [← e]
      exact le_add_of_nonneg_left zero_le
    · exact ha.trans ((le_add_of_nonneg_left zero_le).trans e.2)
  obtain ⟨q, hq, hqa⟩ := Set.exists_subset_encard_eq hat
  have hsum := Set.encard_sdiff_add_encard_of_subset hq
  rw [hqa] at hsum
  refine ⟨q, hq, hqa, ?_⟩
  have hfinite : a ≠ ⊤ := ne_top_of_le_ne_top hk ha
  rcases h with e | e
  · left
    exact (ENat.addLECancellable_of_ne_top hfinite).inj_left.mp (e.trans hsum.symm)
  · right
    constructor
    · apply (ENat.add_le_add_iff_right hk).mp
      calc
        k + k ≤ b + a := e.1
        _ ≤ b + k := by gcongr
    · apply (ENat.add_le_add_iff_right hfinite).mp
      calc
        k + a ≤ k + k := by gcongr
        _ ≤ t.encard := e.2
        _ = (t \ q).encard + a := hsum.symm

/-- Agreement at twice the threshold lets every cell split be matched. -/
private theorem split_cell {α β : Type} {k : ℕ∞} {s p : Set α} {t : Set β}
    (hp : p ⊆ s) (hk : k ≠ ⊤) (h : Near (k + k) s.encard t.encard) :
    ∃ q, q ⊆ t ∧ Near k p.encard q.encard ∧ Near k (s \ p).encard (t \ q).encard := by
  have hs := Set.encard_sdiff_add_encard_of_subset hp
  by_cases hsmall : p.encard ≤ k
  · obtain ⟨q, hq, he, hr⟩ := cut hsmall hk (hs.symm ▸ h)
    exact ⟨q, hq, Or.inl he.symm, hr⟩
  by_cases hsmall' : (s \ p).encard ≤ k
  · have hs' : p.encard + (s \ p).encard = s.encard := by simpa [add_comm] using hs
    obtain ⟨q, hq, he, hr⟩ := cut hsmall' hk (hs'.symm ▸ h)
    have hcomp : t \ (t \ q) = q := by
      ext x
      have hxt : x ∈ q → x ∈ t := fun hx => hq hx
      simp only [Set.mem_sdiff]
      tauto
    refine ⟨t \ q, Set.sdiff_subset, hr, ?_⟩
    exact Or.inl (he.symm.trans (congrArg Set.encard hcomp).symm)
  · have ha : k ≤ p.encard := le_of_lt (lt_of_not_ge hsmall)
    have hb : k ≤ (s \ p).encard := le_of_lt (lt_of_not_ge hsmall')
    have ht : k + k ≤ t.encard := h.transfer le_rfl (by rw [← hs]; gcongr)
    obtain ⟨q, hq, he⟩ := Set.exists_subset_encard_eq
      ((le_add_of_nonneg_left zero_le).trans ht)
    have hs' := Set.encard_sdiff_add_encard_of_subset hq
    rw [he] at hs'
    have hd : k ≤ (t \ q).encard := (ENat.add_le_add_iff_right hk).mp (hs' ▸ ht)
    exact ⟨q, hq, Or.inr ⟨ha, he.ge⟩, Or.inr ⟨hb, hd⟩⟩

private def color {α : Type} {n : ℕ} (v : Fin n → α → Bool) (x : α) :
    Fin n → Bool := fun i => v i x

private def cell {α : Type} {n : ℕ} (v : Fin n → α → Bool) (c : Fin n → Bool) :
    Set α := {x | color v x = c}

private def Agree {α β : Type} {n : ℕ} (k : ℕ∞)
    (v : Fin n → α → Bool) (w : Fin n → β → Bool) : Prop :=
  ∀ c, Near k (cell v c).encard (cell w c).encard

private theorem Agree.symm {α β : Type} {n : ℕ} {k : ℕ∞}
    {v : Fin n → α → Bool} {w : Fin n → β → Bool} (h : Agree k v w) :
    Agree k w v := fun c => (h c).symm

private theorem cell_extend {α : Type} {n : ℕ} (v : Fin n → α → Bool)
    (p : α → Bool) (b : Bool) (c : Fin n → Bool) :
    cell (extend p v) (Fin.cons b c) = cell v c ∩ {x | p x = b} := by
  ext x
  change (color (extend p v) x = Fin.cons b c) ↔ color v x = c ∧ p x = b
  have he : color (extend p v) x = Fin.cons (p x) (color v x) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [color, extend]
  rw [he]
  constructor
  · intro h
    refine ⟨funext (fun i => ?_), ?_⟩
    · simpa using congrFun h i.succ
    · simpa using congrFun h 0
  · rintro ⟨hc, hb⟩
    rw [hc, hb]

/-- A quantified predicate refines each old cell into two cells. -/
private theorem Agree.extend {α β : Type} {n : ℕ} {k : ℕ∞}
    {v : Fin n → α → Bool} {w : Fin n → β → Bool}
    (h : Agree (k + k) v w) (hk : k ≠ ⊤) (p : α → Bool) :
    ∃ r : β → Bool, Agree k (extend p v) (extend r w) := by
  classical
  have hs (c : Fin n → Bool) :=
    split_cell (p := cell v c ∩ {x | p x = true}) Set.inter_subset_left hk (h c)
  choose q hq hyes hno using hs
  let r (x : β) : Bool := decide (x ∈ q (color w x))
  refine ⟨r, fun d => ?_⟩
  let c : Fin n → Bool := fun i => d i.succ
  have hd : d = Fin.cons (d 0) c := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [c]
  have hpos : cell w c ∩ {x | r x = true} = q c := by
    ext x
    change (color w x = c ∧ r x = true) ↔ x ∈ q c
    constructor
    · rintro ⟨hx, hr⟩
      simpa [r, hx] using hr
    · intro hx
      have hxc : color w x = c := hq c hx
      exact ⟨hxc, by simpa [r, hxc] using hx⟩
  have hfalse {γ : Type} (s : Set γ) (f : γ → Bool) :
      s ∩ {x | f x = false} = s \ (s ∩ {x | f x = true}) := by
    ext x
    change (x ∈ s ∧ f x = false) ↔ x ∈ s ∧ ¬ (x ∈ s ∧ f x = true)
    cases f x <;> simp
  rw [hd, cell_extend, cell_extend]
  cases d 0 with
  | false => simpa only [hfalse, hpos] using hno c
  | true => simpa only [hpos] using hyes c

private theorem Agree.point {α β : Type} {n : ℕ} {k : ℕ∞}
    {v : Fin n → α → Bool} {w : Fin n → β → Bool}
    (h : Agree k v w) (hk : 1 ≤ k) (x : α) : ∃ y, color w y = color v x :=
  Set.one_le_encard_iff_nonempty.mp
    ((h (color v x)).transfer hk (Set.one_le_encard_iff_nonempty.mpr ⟨x, rfl⟩))

private theorem Agree.singleton {α β : Type} {n : ℕ} {k : ℕ∞}
    {v : Fin n → α → Bool} {w : Fin n → β → Bool}
    (h : Agree k v w) (hk : 1 < k) {i : Fin n} (hv : Single (v i)) :
    Single (w i) := by
  obtain ⟨x, hx, huniq⟩ := hv
  obtain ⟨y, hy⟩ := h.point hk.le x
  refine ⟨y, (congrFun hy i).trans hx, ?_⟩
  intro z hz
  obtain ⟨a, ha⟩ := h.symm.point hk.le z
  have hax : a = x := huniq a ((congrFun ha i).trans hz)
  subst a
  by_contra hne
  have hmany : 1 < (cell w (color v x)).encard :=
    Set.one_lt_encard_iff.mpr ⟨z, y, ha.symm, hy, hne⟩
  have hmany' : 1 < (cell v (color v x)).encard := by
    rcases h (color v x) with e | e
    · rwa [e]
    · exact hk.trans_le e.1
  obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp hmany'
  change color v a = color v x at ha
  change color v b = color v x at hb
  exact hab ((huniq a ((congrFun ha i).trans hx)).trans
    (huniq b ((congrFun hb i).trans hx)).symm)

private theorem two_le_bound {n : ℕ} (f : Formula n) : 2 ≤ f.bound := by
  induction f <;> simp only [Formula.bound] <;> omega

private theorem holds_agree {n : ℕ} (f : Formula n) :
    ∀ {α β : Type} (v : Fin n → α → Bool) (w : Fin n → β → Bool),
      Agree (f.bound : ℕ∞) v w → (f.Holds v ↔ f.Holds w) := by
  induction f with
  | incl i j =>
      intro α β v w h
      have transfer {γ δ : Type} {a : _ → γ → Bool} {b : _ → δ → Bool}
          (hab : Agree 2 a b) (hh : (Formula.incl i j).Holds a) :
          (Formula.incl i j).Holds b := by
        intro y hy
        obtain ⟨x, hx⟩ := hab.symm.point (by decide) y
        exact (congrFun hx j).symm.trans (hh x ((congrFun hx i).trans hy))
      exact ⟨transfer h, transfer h.symm⟩
  | neg f ih =>
      intro α β v w h
      exact not_congr (ih v w h)
  | conj f g ihf ihg =>
      intro α β v w h
      apply and_congr
      · apply ihf
        exact fun c => (h c).mono (by exact_mod_cast le_max_left f.bound g.bound)
      · apply ihg
        exact fun c => (h c).mono (by exact_mod_cast le_max_right f.bound g.bound)
  | exElem f ih =>
      intro α β v w h
      have hk : (f.bound : ℕ∞) ≠ ⊤ := by simp
      have htwo : (1 : ℕ∞) < (f.bound : ℕ∞) := by
        exact_mod_cast (show 1 < f.bound by have := two_le_bound f; omega)
      have h' : Agree ((f.bound : ℕ∞) + f.bound) v w := by
        simpa only [Formula.bound, Nat.cast_add] using h
      constructor
      · rintro ⟨p, hp, hf⟩
        obtain ⟨q, hq⟩ := h'.extend hk p
        refine ⟨q, ?_, (ih _ _ hq).mp hf⟩
        have hin : Single (extend p v 0) := by simpa [extend] using hp
        simpa [extend] using hq.singleton htwo hin
      · rintro ⟨q, hq, hf⟩
        obtain ⟨p, hp⟩ := h'.symm.extend hk q
        refine ⟨p, ?_, (ih _ _ hp.symm).mpr hf⟩
        have hin : Single (extend q w 0) := by simpa [extend] using hq
        simpa [extend] using hp.singleton htwo hin
  | exSet f ih =>
      intro α β v w h
      have hk : (f.bound : ℕ∞) ≠ ⊤ := by simp
      have h' : Agree ((f.bound : ℕ∞) + f.bound) v w := by
        simpa only [Formula.bound, Nat.cast_add] using h
      constructor
      · rintro ⟨p, hf⟩
        obtain ⟨q, hq⟩ := h'.extend hk p
        exact ⟨q, (ih _ _ hq).mp hf⟩
      · rintro ⟨q, hf⟩
        obtain ⟨p, hp⟩ := h'.symm.extend hk q
        exact ⟨p, (ih _ _ hp.symm).mpr hf⟩

private theorem eval_iff {n m : ℕ} (f : Formula n) (v : Fin n → Fin m → Bool) :
    f.eval v = true ↔ f.Holds v := by
  induction f with
  | incl i j => simp [Formula.eval, Formula.Holds]
  | neg f ih => simp [Formula.eval, Formula.Holds, ← ih]
  | conj f g ihf ihg => simp [Formula.eval, Formula.Holds, ihf, ihg]
  | exElem f ih => simp [Formula.eval, Formula.Holds, Single, ih]
  | exSet f ih => simp [Formula.eval, Formula.Holds, ih]

private theorem finite_model {α : Type} (hα : Nonempty α) (f : Formula 0)
    (hf : f.Holds (emptyValuation (α := α))) :
    ∃ k : ℕ, 0 < k ∧ k ≤ f.bound ∧ f.Holds (emptyValuation (α := Fin k)) := by
  let z : ℕ∞ := (Set.univ : Set α).encard
  let k := (min (f.bound : ℕ∞) z).toNat
  have hk : (k : ℕ∞) = min (f.bound : ℕ∞) z :=
    ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) (min_le_left _ _))
  have hk1 : (1 : ℕ∞) ≤ k := by
    rw [hk]
    refine le_min ?_ ?_
    · exact_mod_cast (show 1 ≤ f.bound from (two_le_bound f).trans' (by decide))
    · exact Set.one_le_encard_iff_nonempty.mpr ⟨hα.some, Set.mem_univ _⟩
  have hkb : (k : ℕ∞) ≤ f.bound := hk.trans_le (min_le_left _ _)
  refine ⟨k, by exact_mod_cast hk1, by exact_mod_cast hkb, ?_⟩
  apply (holds_agree f _ _ ?_).mp hf
  intro c
  have all {γ : Type} : cell (emptyValuation (α := γ)) c = Set.univ := by
    ext x
    exact iff_of_true (funext fun i => Fin.elim0 i) (Set.mem_univ x)
  have fincard : (Set.univ : Set (Fin k)).encard = k := by
    simp [ENat.card_eq_coe_fintype_card]
  rw [all, all, fincard, hk]
  change Near (f.bound : ℕ∞) z _
  by_cases hz : z ≤ (f.bound : ℕ∞)
  · exact Or.inl (min_eq_right hz).symm
  · have hb := le_of_not_ge hz
    exact Or.inr ⟨hb, (min_eq_left hb).ge⟩

private theorem engine_correct (f : Formula 0) :
    f.satCheck = true ↔ ∃ (α : Type) (_ : Nonempty α),
      f.Holds (emptyValuation (α := α)) := by
  change (List.range f.bound).any (fun k =>
    f.eval (m := k + 1) emptyValuation) = true ↔ _
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, _, he⟩
    exact ⟨Fin (k + 1), ⟨0⟩, (eval_iff f emptyValuation).mp he⟩
  · rintro ⟨α, hα, hf⟩
    obtain ⟨k, hk, hb, hw⟩ := finite_model hα f hf
    cases k with
    | zero => omega
    | succ k => exact ⟨k, by omega, (eval_iff f emptyValuation).mpr hw⟩

/-- The unary encoding preserves truth with arbitrary domains and valuations. -/
private theorem encode_iff {α : Type} {m n k : ℕ} (f : Monadic m n)
    (a : Fin m → Fin k) (b : Fin n → Fin k) (x : Fin m → α)
    (p : Fin n → α → Bool) (w : Fin k → α → Bool)
    (ha : ∀ i y, w (a i) y = true ↔ y = x i)
    (hb : ∀ i y, w (b i) y = true ↔ p i y = true) :
    (f.encode a b).Holds w ↔ f.Holds x p := by
  induction f generalizing k with
  | equal i j =>
      constructor
      · rintro ⟨h, _⟩
        exact (ha j _).mp (h _ ((ha i _).mpr rfl))
      · intro e
        exact ⟨fun y hy => (ha j y).mpr (((ha i y).mp hy).trans e),
          fun y hy => (ha i y).mpr (((ha j y).mp hy).trans e.symm)⟩
  | pred i j =>
      constructor
      · intro h
        exact (hb i _).mp (h _ ((ha j _).mpr rfl))
      · intro h y hy
        have he := (ha j y).mp hy
        exact (hb i y).mpr (he.symm ▸ h)
  | neg f ih =>
      exact not_congr (ih _ _ _ _ _ ha hb)
  | conj f g ihf ihg =>
      exact and_congr (ihf _ _ _ _ _ ha hb) (ihg _ _ _ _ _ ha hb)
  | exElem f ih =>
      classical
      let a' : _ → Fin (k + 1) := Fin.cons 0 (fun i => (a i).succ)
      let b' := fun i => (b i).succ
      change (∃ q, Single q ∧ (f.encode a' b').Holds (extend q w)) ↔
        ∃ u, f.Holds (Fin.cons u x) p
      have hstep (q : α → Bool) (u : α) (hq : ∀ y, q y = true ↔ y = u) :
          (f.encode a' b').Holds (extend q w) ↔ f.Holds (Fin.cons u x) p := by
        apply ih
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [a', extend] using hq
          · simpa [a', extend] using ha j
        · intro i y
          simpa [b', extend] using hb i y
      constructor
      · rintro ⟨q, ⟨u, hu, huniq⟩, h⟩
        exact ⟨u, (hstep q u (fun y => ⟨huniq y, fun e => e.symm ▸ hu⟩)).mp h⟩
      · rintro ⟨u, h⟩
        let q := fun y : α => decide (y = u)
        have hq (y : α) : q y = true ↔ y = u := by simp [q]
        exact ⟨q, ⟨u, (hq u).mpr rfl, fun y => (hq y).mp⟩, (hstep q u hq).mpr h⟩
  | exPred f ih =>
      let a' := fun i => (a i).succ
      let b' : _ → Fin (k + 1) := Fin.cons 0 (fun i => (b i).succ)
      change (∃ q, (f.encode a' b').Holds (extend q w)) ↔
        ∃ q, f.Holds x (extend q p)
      apply exists_congr
      intro q
      apply ih
      · intro i y
        simpa [a', extend] using ha i y
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [b', extend]
        · simpa [b', extend] using hb j

private theorem closeElem_iff {α : Type} {m n : ℕ}
    (f : Monadic m n) (p : Fin n → α → Bool) :
    (Monadic.closeElem m f).Holds Fin.elim0 p ↔
      ∃ x : Fin m → α, f.Holds x p := by
  induction m with
  | zero =>
      change f.Holds Fin.elim0 p ↔ _
      constructor
      · exact fun h => ⟨_, h⟩
      · rintro ⟨x, hx⟩
        have e : x = Fin.elim0 := funext fun i => Fin.elim0 i
        simpa [e] using hx
  | succ m ih =>
      change (Monadic.closeElem m (.exElem f)).Holds Fin.elim0 p ↔ _
      rw [ih]
      constructor
      · rintro ⟨x, y, h⟩
        exact ⟨Fin.cons y x, h⟩
      · rintro ⟨x, hx⟩
        have e : Fin.cons (x 0) (fun i => x i.succ) = x := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        exact ⟨fun i => x i.succ, x 0, e.symm ▸ hx⟩

private theorem closePred_iff {α : Type} {m n : ℕ}
    (f : Monadic m n) (x : Fin m → α) :
    (Monadic.closePred n f).Holds x emptyValuation ↔
      ∃ p : Fin n → α → Bool, f.Holds x p := by
  induction n with
  | zero =>
      change f.Holds x emptyValuation ↔ _
      constructor
      · exact fun h => ⟨_, h⟩
      · rintro ⟨p, hp⟩
        have e : p = emptyValuation := funext fun i => Fin.elim0 i
        simpa [e] using hp
  | succ n ih =>
      change (Monadic.closePred n (.exPred f)).Holds x emptyValuation ↔ _
      rw [ih]
      constructor
      · rintro ⟨p, q, h⟩
        exact ⟨extend q p, h⟩
      · rintro ⟨p, hp⟩
        have e : extend (p 0) (fun i => p i.succ) = p := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [extend]
        exact ⟨fun i => p i.succ, p 0, e.symm ▸ hp⟩

private theorem closed_iff {α : Type} {m n : ℕ} (f : Monadic m n) :
    ((Monadic.closePred n (Monadic.closeElem m f)).encode (k := 0) Fin.elim0 Fin.elim0).Holds
        (emptyValuation (α := α)) ↔
      ∃ (x : Fin m → α) (p : Fin n → α → Bool), f.Holds x p := by
  rw [encode_iff _ _ _ Fin.elim0 emptyValuation _ (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i), closePred_iff]
  simp only [closeElem_iff]
  exact exists_comm

end OMA.S_mo_132705

open OMA.S_mo_132705 in
theorem OMA.solution : type_of% @OMA.S_mo_132705.main := by
  intro m n f
  unfold Monadic.satCheck
  rw [engine_correct]
  apply exists_congr
  intro α
  apply exists_congr
  intro _
  exact closed_iff f
