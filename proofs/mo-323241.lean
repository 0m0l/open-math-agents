import OMAStatements.S_mo_323241
import Mathlib

-- Problem: mo-323241
-- Upstream: https://mathoverflow.net/questions/323241
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_323241
namespace OMA.Aux_mo_323241

theorem wf (T : OrdinalTheory) : WellFounded T.provLt :=
  (InvImage.wf T.val wellFounded_lt).mono (fun _ _ h => T.sound h)

theorem eqn (T : OrdinalTheory) (x : T.Form) :
    ordRank T x = ⨆ y : {y // T.provLt y x}, Order.succ (ordRank T y.val) :=
  ((wf T).apply x).rank_eq

theorem mono (T : OrdinalTheory) {x y : T.Form} (h : T.provLt x y) :
    ordRank T x < ordRank T y :=
  ((wf T).apply y).rank_lt_of_rel h

theorem bound {A : Type} {r : A → A → Prop} (w : WellFounded r)
    (v : A → Ordinal.{0}) (h : ∀ a b, r a b → v a < v b) (x : A) :
    (w.apply x).rank ≤ v x := by
  induction x using w.induction with
  | h x ih =>
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun y => Order.succ_le_iff.mpr
      ((ih y.val y.property).trans_lt (h _ _ y.property))

theorem upper (T : OrdinalTheory) (x : T.Form) : ordRank T x ≤ T.val x :=
  bound (wf T) T.val (fun _ _ => T.sound) x

theorem smallRanks (T : OrdinalTheory) [Countable T.Form] :
    (∀ x, ordRank T x < (Cardinal.aleph 1).ord) ∧
    (⨆ x, Order.succ (ordRank T x)) < (Cardinal.aleph 1).ord := by
  simp only [Cardinal.ord_aleph]
  have h : ∀ x, ordRank T x < Ordinal.omega 1 := by
    intro x
    induction x using (wf T).induction with
    | h x ih =>
      rw [eqn]
      exact Ordinal.iSup_lt_omega_one fun y =>
        (Cardinal.isSuccLimit_omega 1).succ_lt (ih y.val y.property)
  exact ⟨h, Ordinal.iSup_lt_omega_one fun x =>
    (Cardinal.isSuccLimit_omega 1).succ_lt (h x)⟩

theorem lower (T : OrdinalTheory) (b : Ordinal.{0})
    (f : {a // a < b} → T.Form) (x : {a // a < b})
    (h : ∀ i j : {a // a < b}, i.val < j.val → j.val ≤ x.val → T.provLt (f i) (f j)) :
    x.val ≤ ordRank T (f x) := by
  induction x using (InvImage.wf (fun i : {a // a < b} => i.val) wellFounded_lt).induction with
  | h x ih =>
    by_contra! hx
    let y : {a // a < b} := ⟨ordRank T (f x), hx.trans x.property⟩
    exact (ih y hx (fun i j hij hj => h i j hij (hj.trans hx.le))).not_gt
      (mono T (h y x hx le_rfl))

abbrev A := Option (ℕ ⊕ Bool)
noncomputable def value : A → Ordinal
  | none => 0
  | some (.inl n) => n
  | some (.inr false) => Ordinal.omega0
  | some (.inr true) => (Cardinal.aleph 1).ord

noncomputable def exampleT : OrdinalTheory where
  Form := A
  val := value
  provLt x y := x ≠ none ∧ value x < value y
  trans h k := ⟨h.1, h.2.trans k.2⟩
  sound h := h.2

def num (n : ℕ) : exampleT.Form := some (Sum.inl n)
def lim (b : Bool) : exampleT.Form := some (Sum.inr b)

theorem nums (n : ℕ) : ordRank exampleT (num n) = n := by
  refine le_antisymm (upper exampleT (num n)) ?_
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [Nat.cast_succ, ← Order.succ_eq_add_one]
    apply Order.succ_le_iff.mpr
    refine ih.trans_lt (mono exampleT ⟨by simp [num], ?_⟩)
    change (n : Ordinal) < ↑(n + 1)
    exact_mod_cast Nat.lt_succ_self n

theorem limitRank : ordRank exampleT (lim false) = Ordinal.omega0 := by
  refine le_antisymm (upper exampleT _) (Ordinal.omega0_le.mpr fun n => ?_)
  rw [← nums]
  exact (mono exampleT (x := num n) (y := lim false)
    ⟨by simp [num], Ordinal.natCast_lt_omega0 n⟩).le

theorem topRank : ordRank exampleT (lim true) = Ordinal.omega0 + 1 := by
  rw [← Order.succ_eq_add_one]
  apply le_antisymm
  · rw [eqn]
    apply Ordinal.iSup_le
    rintro ⟨x, hx⟩
    apply Order.succ_le_succ
    refine (upper exampleT x).trans ?_
    change value x ≤ Ordinal.omega0
    change A at x
    rcases x with _ | (n | b)
    · exact (hx.1 rfl).elim
    · exact (Ordinal.natCast_lt_omega0 n).le
    · cases b
      · exact le_rfl
      · exact (lt_irrefl _ hx.2).elim
  · rw [← limitRank]
    apply Order.succ_le_iff.mpr
    refine mono exampleT ⟨by simp [lim], ?_⟩
    change Ordinal.omega0 < (Cardinal.aleph 1).ord
    rw [Cardinal.ord_aleph]
    exact Ordinal.omega0_lt_omega_one

end OMA.Aux_mo_323241

open OMA.Aux_mo_323241

theorem OMA.solution : type_of% @OMA.S_mo_323241.main := by
  refine ⟨?_, ?_, fun T _ => smallRanks T, ?_, ?_, ?_⟩
  · intro T
    refine ⟨fun _ h => lt_irrefl _ (T.sound h),
      fun _ _ h k => (T.sound h).not_ge (T.sound k).le,
      wf T, eqn T, fun _ _ => mono T, upper T, ?_, ?_⟩
    · intro x a ha
      obtain ⟨y, _, hy⟩ := ((wf T).apply x).mem_range_rank_of_le ha
      exact ⟨y, hy⟩
    · intro N r w f h
      exact bound w (fun x => ordRank T (f x)) fun a b hab => mono T (h a b hab)
  · intro T U f
    have forward : IsOrderPreservingInterp T U f → ∀ x, ordRank T x ≤ ordRank U (f x) :=
      fun h => bound (wf T) (fun x => ordRank U (f x)) fun a b hab => mono U (h a b hab)
    refine ⟨forward, fun h x => le_antisymm (forward h.1 x) ?_⟩
    induction x using (wf T).induction with
    | h x ih =>
      rw [eqn U]
      apply Ordinal.iSup_le
      rintro ⟨y, hy⟩
      obtain ⟨z, hz, rfl⟩ := h.2 x y hy
      exact Order.succ_le_iff.mpr ((ih z hz).trans_lt (mono T hz))
  · intro T s x _ hs
    refine ⟨Ordinal.iSup_le fun n => Order.succ_le_iff.mpr (mono T (hs n)),
      fun h => le_antisymm ?_ (Ordinal.iSup_le fun n => (mono T (hs n)).le)⟩
    rw [eqn T x]
    apply Ordinal.iSup_le
    intro y
    obtain ⟨n, hn⟩ := h y.val y.property
    exact (Order.succ_le_iff.mpr (mono T hn)).trans
      (Ordinal.le_iSup (fun i => ordRank T (s i)) n)
  · intro T b f hf
    let B := ⨆ x, Order.succ (ordRank T x)
    have complete (h : ∀ i j : {a // a < b}, i.val < j.val → T.provLt (f i) (f j)) :
        (∀ i, ordRank T (f i) = i.val) ∧ b ≤ B := by
      have e : ∀ i, ordRank T (f i) = i.val := fun i =>
        le_antisymm ((upper T _).trans_eq (hf i)) (lower T b f i fun j k hjk _ => h j k hjk)
      refine ⟨e, ?_⟩
      by_contra! hB
      let i : {a // a < b} := ⟨B, hB⟩
      have hi : ordRank T (f i) < B := (Order.lt_succ _).trans_le
        (Ordinal.le_iSup (fun x => Order.succ (ordRank T x)) (f i))
      exact hi.ne (e i)
    have gap (hb : B < b) : ∃ i j, T.val (f i) < T.val (f j) ∧ ¬ T.provLt (f i) (f j) := by
      by_contra! h
      apply hb.not_ge
      exact (complete fun i j hij => h i j (by rw [hf i, hf j]; exact hij)).2
    refine ⟨complete, gap, fun _ hb => gap ((smallRanks T).2.trans_le hb), ?_⟩
    intro x hx
    by_contra! h
    apply hx.not_ge
    apply lower T b f x
    intro i j hij hj
    exact h i j hij hj (by rw [hf i, hf j]; exact hij)
  · have hc : Countable exampleT.Form := inferInstanceAs (Countable A)
    refine ⟨exampleT, num, lim false, lim true, hc, fun n => ⟨rfl, nums n⟩,
      rfl, limitRank, rfl, topRank, (smallRanks exampleT).1 _, ?_⟩
    refine ⟨(none : A), lim false, ?_, fun h => h.1 rfl⟩
    exact Ordinal.omega0_pos
