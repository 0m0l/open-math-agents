import OMAStatements.S_mo_492156
import Mathlib
-- Credit: @pankajarm

open Cardinal
open OMA.S_mo_492156

namespace OMA.P492156

universe u

/-! ### Closure properties of `H κ` -/

theorem H_trans {κ : Cardinal.{u}} {a b : ZFSet.{u}} (h : a ∈ b) (hb : b ∈ H κ) : a ∈ H κ := by
  obtain ⟨T, hT, hbT, hc⟩ := hb
  exact ⟨T, hT, hT h hbT, hc⟩

theorem H_card {κ : Cardinal.{u}} {x : ZFSet.{u}} (hx : x ∈ H κ) :
    Cardinal.mk (x : Set ZFSet.{u}) < Cardinal.lift.{u + 1} κ := by
  obtain ⟨T, hT, hxT, hc⟩ := hx
  exact (Cardinal.mk_le_mk_of_subset (fun a ha => hT ha hxT)).trans_lt hc

theorem H_mono {κ κ' : Cardinal.{u}} (h : κ ≤ κ') : H κ ⊆ H κ' := by
  rintro x ⟨T, hT, hxT, hc⟩
  exact ⟨T, hT, hxT, hc.trans_le (Cardinal.lift_le.2 h)⟩

theorem H_of_subset {κ : Cardinal.{u}} (hr : κ.IsRegular) (hu : ℵ₀ < κ) {x : ZFSet.{u}}
    (hs : ∀ a ∈ x, a ∈ H κ)
    (hc : Cardinal.mk (x : Set ZFSet.{u}) < Cardinal.lift.{u + 1} κ) : x ∈ H κ := by
  choose T hT hmem hcard using hs
  have hr' : (Cardinal.lift.{u + 1} κ).IsRegular := hr.lift
  have hu' : ℵ₀ < Cardinal.lift.{u + 1} κ := by simpa using hu
  refine ⟨insert x (⋃ a : (x : Set ZFSet.{u}), T a.1 a.2), ?_, Set.mem_insert _ _, ?_⟩
  · rintro a b hab (rfl | hb)
    · exact Or.inr (Set.mem_iUnion.2 ⟨⟨a, hab⟩, hmem a hab⟩)
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.1 hb
      exact Or.inr (Set.mem_iUnion.2 ⟨c, hT c.1 c.2 hab hc⟩)
  · refine (Cardinal.mk_insert_le).trans_lt ?_
    refine Cardinal.add_lt_of_lt hu'.le ?_ (Cardinal.one_lt_aleph0.trans hu')
    refine (Cardinal.mk_iUnion_le_sum_mk).trans_lt ?_
    exact Cardinal.sum_lt_of_isRegular hr' hc (fun a => hcard a.1 a.2)

theorem H_of_countable {κ : Cardinal.{u}} (hr : κ.IsRegular) (hu : ℵ₀ < κ) {x : ZFSet.{u}}
    (hs : ∀ a ∈ x, a ∈ H κ) (hc : (x : Set ZFSet.{u}).Countable) : x ∈ H κ := by
  refine H_of_subset hr hu hs ((Cardinal.mk_le_aleph0_iff.2 hc.to_subtype).trans_lt ?_)
  simpa using hu

theorem H_empty {κ : Cardinal.{u}} (hr : κ.IsRegular) (hu : ℵ₀ < κ) : (∅ : ZFSet.{u}) ∈ H κ :=
  H_of_countable hr hu (by simp) (by simp)

theorem H_insert {κ : Cardinal.{u}} (hr : κ.IsRegular) (hu : ℵ₀ < κ) {a b : ZFSet.{u}}
    (ha : a ∈ H κ) (hb : b ∈ H κ) : insert a b ∈ H κ := by
  have hu' : ℵ₀ < Cardinal.lift.{u + 1} κ := by simpa using hu
  refine H_of_subset hr hu ?_ ?_
  · intro c hc
    rcases ZFSet.mem_insert_iff.1 hc with rfl | hc
    · exact ha
    · exact H_trans hc hb
  · rw [ZFSet.coe_insert]
    exact (Cardinal.mk_insert_le).trans_lt
      (Cardinal.add_lt_of_lt hu'.le (H_card hb) (Cardinal.one_lt_aleph0.trans hu'))

theorem single_eq (a : ZFSet.{u}) : ({a} : ZFSet.{u}) = insert a ∅ := by
  ext z; simp

theorem pair_eq (a b : ZFSet.{u}) :
    ZFSet.pair a b = insert (insert a ∅) (insert (insert a (insert b ∅)) ∅) := by
  ext z; simp [ZFSet.pair]

theorem H_pair {κ : Cardinal.{u}} (hr : κ.IsRegular) (hu : ℵ₀ < κ) {a b : ZFSet.{u}}
    (ha : a ∈ H κ) (hb : b ∈ H κ) : ZFSet.pair a b ∈ H κ := by
  rw [pair_eq]
  have h0 := H_empty hr hu
  exact H_insert hr hu (H_insert hr hu ha h0)
    (H_insert hr hu (H_insert hr hu ha (H_insert hr hu hb h0)) h0)

theorem H_exists (x : ZFSet.{u}) : ∃ θ : Cardinal.{u}, x ∈ H θ := by
  obtain ⟨o, ho⟩ := ZFSet.exists_mem_vonNeumann x
  refine ⟨Order.succ (ZFSet.card (ZFSet.vonNeumann o)), (ZFSet.vonNeumann o : Set ZFSet.{u}), ?_, ho, ?_⟩
  · intro a b hab hb
    exact (ZFSet.isTransitive_vonNeumann o).subset_of_mem hb hab
  · have h := ZFSet.cardinalMk_coe_sort (x := ZFSet.vonNeumann o)
    exact h.trans_lt (Cardinal.lift_lt.2 (Order.lt_succ _))

/-! ### Formulas -/

def fIff (p q : Form) : Form := .and (.imp p q) (.imp q p)
def fOr (p q : Form) : Form := .imp (.imp p .bot) q

theorem eval_fIff (D E : Set ZFSet.{u}) (v) (p q : Form) :
    (fIff p q).eval D E v ↔ (p.eval D E v ↔ q.eval D E v) := by
  simp only [fIff, Form.eval]; tauto

theorem eval_fOr (D E : Set ZFSet.{u}) (v) (p q : Form) :
    (fOr p q).eval D E v ↔ (p.eval D E v ∨ q.eval D E v) := by
  simp only [fOr, Form.eval]; tauto

/-- A parameter assignment with three parameters. -/
def pv (a b c : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => a
  | 1 => b
  | _ => c

theorem ext_D {D : Set ZFSet.{u}} (hD : ∀ ⦃a b⦄, a ∈ b → b ∈ D → a ∈ D) {x y : ZFSet.{u}}
    (hx : x ∈ D) (hy : y ∈ D) (h : ∀ z ∈ D, z ∈ x ↔ z ∈ y) : x = y := by
  ext z
  exact ⟨fun hz => (h z (hD hz hx)).1 hz, fun hz => (h z (hD hz hy)).2 hz⟩

section Defin
variable {D E N : Set ZFSet.{u}}

theorem elem_tv (hN : Elem D E N) (p : Form) (i : ℕ) {a b c : ZFSet.{u}}
    (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N)
    (h : ∃ x ∈ D, p.eval D E (Function.update (pv a b c) i x)) :
    ∃ x ∈ N, p.eval D E (Function.update (pv a b c) i x) := by
  refine hN.2.2 p i _ ?_ h
  intro j
  match j with
  | 0 => exact ha
  | 1 => exact hb
  | (n + 2) => exact hc

theorem N_empty (hN : Elem D E N) (hD : ∀ ⦃a b⦄, a ∈ b → b ∈ D → a ∈ D) (h0 : (∅ : ZFSet) ∈ D) :
    (∅ : ZFSet) ∈ N := by
  obtain ⟨c, hc⟩ := hN.2.1
  obtain ⟨x, hx, h⟩ := elem_tv hN (.all 4 (.imp (.mem 4 3) .bot)) 3 hc hc hc
    ⟨∅, h0, by simp [Form.eval]⟩
  have : x = ∅ := by
    refine ext_D hD (hN.1 hx) h0 fun z hz => ?_
    have := h z hz
    simp [Form.eval, Function.update] at this
    simp [this]
  exact this ▸ hx

theorem N_insert (hN : Elem D E N) (hD : ∀ ⦃a b⦄, a ∈ b → b ∈ D → a ∈ D) {a b : ZFSet.{u}}
    (ha : a ∈ N) (hb : b ∈ N) (hab : insert a b ∈ D) : insert a b ∈ N := by
  obtain ⟨x, hx, h⟩ := elem_tv hN
    (.all 4 (fIff (.mem 4 3) (fOr (.eq 4 0) (.mem 4 1)))) 3 ha hb hb
    ⟨insert a b, hab, by simp [Form.eval, eval_fIff, eval_fOr, Function.update, pv]⟩
  have : x = insert a b := by
    refine ext_D hD (hN.1 hx) hab fun z hz => ?_
    have := h z hz
    simpa [Form.eval, eval_fIff, eval_fOr, Function.update, pv] using this
  exact this ▸ hx

theorem N_top (hN : Elem D E N) {S : ZFSet.{u}} (hD : ∀ ⦃a b⦄, a ∈ b → b ∈ D → a ∈ D)
    (hS : S ∈ D) (hSE : S ∈ E) (hE : ∀ A ∈ E, A ⊆ S) : S ∈ N := by
  obtain ⟨c, hc⟩ := hN.2.1
  obtain ⟨x, hx, h⟩ := elem_tv hN
    (.and (.family 3) (.all 4 (.imp (.family 4) (.all 5 (.imp (.mem 5 4) (.mem 5 3)))))) 3 hc hc hc
    ⟨S, hS, by
      simp only [Form.eval, Function.update]
      simp
      exact ⟨hSE, fun A _ hA z _ hz => hE A hA hz⟩⟩
  simp only [Form.eval, Function.update] at h
  simp at h
  have : x = S := by
    refine ext_D hD (hN.1 hx) hS fun z hz => ⟨fun h1 => hE x h.1 h1, fun h1 => h.2 S hS hSE z hz h1⟩
  exact this ▸ hx

theorem N_sUnion (hN : Elem D E N) (hD : ∀ ⦃a b⦄, a ∈ b → b ∈ D → a ∈ D) {S μ : ZFSet.{u}}
    (hS : S ∈ N) (hμ : μ ∈ D) (h : ∀ x, x ∈ μ ↔ ∃ s ∈ S, x ∈ s) : μ ∈ N := by
  have key : ∀ x ∈ D, ((∀ z ∈ D, (z ∈ x ↔ ∃ s ∈ D, s ∈ S ∧ z ∈ s)) ↔ x = μ) := by
    intro x hx
    constructor
    · intro h1
      refine ext_D hD hx hμ fun z hz => ?_
      rw [h1 z hz, h]
      exact ⟨fun ⟨s, _, h2, h3⟩ => ⟨s, h2, h3⟩, fun ⟨s, h2, h3⟩ => ⟨s, hD h2 (hN.1 hS), h2, h3⟩⟩
    · rintro rfl z hz
      rw [h]
      exact ⟨fun ⟨s, h2, h3⟩ => ⟨s, hD h2 (hN.1 hS), h2, h3⟩, fun ⟨s, _, h2, h3⟩ => ⟨s, h2, h3⟩⟩
  obtain ⟨x, hx, h1⟩ := elem_tv hN
    (.all 4 (fIff (.mem 4 3) (.ex 5 (.and (.mem 5 0) (.mem 4 5))))) 3 hS hS hS
    ⟨μ, hμ, by
      simp only [Form.eval, eval_fIff, Function.update, pv]
      simpa using (key μ hμ).2 rfl⟩
  simp only [Form.eval, eval_fIff, Function.update, pv] at h1
  have : x = μ := (key x (hN.1 hx)).1 (by simpa using h1)
  exact this ▸ hx

end Defin

/-! ### The trap: a small function witnessing that no suitable model exists -/

/-- `W` is a function, and every set `I` closed under the finite set operations and `W` contains
a member of `E` that omits the trace of `I` on `μ`. All quantifiers are bounded by `D`. -/
def Trap (D E : Set ZFSet.{u}) (μ W : ZFSet.{u}) : Prop :=
  (∀ k ∈ D, ∀ v ∈ D, ∀ v' ∈ D, ZFSet.pair k v ∈ W → ZFSet.pair k v' ∈ W → v = v') ∧
  ∀ I ∈ D, ∅ ∈ I → (∀ a ∈ D, ∀ b ∈ D, a ∈ I → b ∈ I → insert a b ∈ I) →
    (∀ k ∈ D, ∀ v ∈ D, k ∈ I → ZFSet.pair k v ∈ W → v ∈ I) →
    ∀ y ∈ D, (∀ x ∈ D, x ∈ y ↔ (x ∈ μ ∧ x ∈ I)) → ∃ A ∈ D, A ∈ I ∧ A ∈ E ∧ ¬ y ∈ A

def fEmpMem (I : ℕ) : Form := .ex 20 (.and (.mem 20 I) (.all 21 (.imp (.mem 21 20) .bot)))

def fInsMem (a b I : ℕ) : Form :=
  .ex 20 (.and (.mem 20 I) (.all 21 (fIff (.mem 21 20) (fOr (.eq 21 a) (.mem 21 b)))))

def fPairMem (k v W : ℕ) : Form :=
  .ex 20 (.and (.mem 20 W) (.all 21 (fIff (.mem 21 20)
    (fOr (.all 22 (fIff (.mem 22 21) (.eq 22 k)))
      (.all 22 (fIff (.mem 22 21) (fOr (.eq 22 k) (.eq 22 v))))))))

section EvalLemmas
variable {D E : Set ZFSet.{u}} (hD : ∀ ⦃a b⦄, a ∈ b → b ∈ D → a ∈ D)
include hD

theorem eval_fEmpMem (h0 : (∅ : ZFSet) ∈ D) (v : ℕ → ZFSet.{u}) {I : ℕ} (hI : I < 20) :
    (fEmpMem I).eval D E v ↔ ∅ ∈ v I := by
  have h1 : I ≠ 20 := by omega
  simp only [fEmpMem, Form.eval, Function.update]
  simp [h1]
  constructor
  · rintro ⟨x, hx, h2, h3⟩
    have : x = ∅ := ext_D hD hx h0 fun z hz => by simp [h3 z hz]
    exact this ▸ h2
  · intro h
    exact ⟨∅, h0, h, by simp⟩

theorem eval_fInsMem (hins : ∀ a ∈ D, ∀ b ∈ D, insert a b ∈ D) (v : ℕ → ZFSet.{u}) {a b I : ℕ}
    (ha : a < 20) (hb : b < 20) (hI : I < 20) (ha' : v a ∈ D) (hb' : v b ∈ D) :
    (fInsMem a b I).eval D E v ↔ insert (v a) (v b) ∈ v I := by
  have h1 : I ≠ 20 := by omega
  have h2 : a ≠ 20 := by omega
  have h3 : a ≠ 21 := by omega
  have h4 : b ≠ 20 := by omega
  have h5 : b ≠ 21 := by omega
  simp only [fInsMem, Form.eval, Function.update, eval_fIff, eval_fOr]
  simp [h1, h2, h3, h4, h5]
  constructor
  · rintro ⟨x, hx, h6, h7⟩
    have : x = insert (v a) (v b) :=
      ext_D hD hx (hins _ ha' _ hb') fun z hz => by simp [h7 z hz]
    exact this ▸ h6
  · intro h
    exact ⟨_, hins _ ha' _ hb', h, by simp⟩

theorem eval_fPairMem (h0 : (∅ : ZFSet) ∈ D) (hins : ∀ a ∈ D, ∀ b ∈ D, insert a b ∈ D)
    (v : ℕ → ZFSet.{u}) {a b I : ℕ}
    (ha : a < 20) (hb : b < 20) (hI : I < 20) (ha' : v a ∈ D) (hb' : v b ∈ D) :
    (fPairMem a b I).eval D E v ↔ ZFSet.pair (v a) (v b) ∈ v I := by
  have h1 : I ≠ 20 := by omega
  have h2 : a ≠ 20 := by omega
  have h3 : a ≠ 21 := by omega
  have h4 : b ≠ 20 := by omega
  have h5 : b ≠ 21 := by omega
  have h6 : a ≠ 22 := by omega
  have h7 : b ≠ 22 := by omega
  have k1 : insert (v a) ∅ ∈ D := hins _ ha' _ h0
  have k2 : insert (v a) (insert (v b) ∅) ∈ D := hins _ ha' _ (hins _ hb' _ h0)
  have k3 : ZFSet.pair (v a) (v b) ∈ D := by
    rw [pair_eq]; exact hins _ k1 _ (hins _ k2 _ h0)
  have e1 : ∀ w ∈ D, ((∀ u ∈ D, u ∈ w ↔ u = v a) ↔ w = insert (v a) ∅) := by
    intro w hw
    constructor
    · intro h
      exact ext_D hD hw k1 fun z hz => by simp [h z hz]
    · rintro rfl u _
      simp
  have e2 : ∀ w ∈ D, ((∀ u ∈ D, u ∈ w ↔ (u = v a ∨ u = v b)) ↔ w = insert (v a) (insert (v b) ∅)) := by
    intro w hw
    constructor
    · intro h
      exact ext_D hD hw k2 fun z hz => by simp [h z hz]
    · rintro rfl u _
      simp
  have e3 : ∀ p ∈ D, ((∀ w ∈ D, (w ∈ p ↔ ((∀ u ∈ D, u ∈ w ↔ u = v a) ∨
      (∀ u ∈ D, u ∈ w ↔ (u = v a ∨ u = v b))))) ↔ p = ZFSet.pair (v a) (v b)) := by
    intro p hp
    constructor
    · intro h
      refine ext_D hD hp k3 fun z hz => ?_
      rw [h z hz, e1 z hz, e2 z hz, pair_eq]
      simp only [ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
    · rintro rfl w hw
      rw [e1 w hw, e2 w hw, pair_eq]
      simp only [ZFSet.mem_insert_iff, ZFSet.notMem_empty, or_false]
  simp only [fPairMem, Form.eval, Function.update, eval_fIff, eval_fOr]
  simp only [h1, h2, h3, h4, h5, h6, h7, dite_eq_ite, if_true, Nat.reduceEqDiff]
  constructor
  · rintro ⟨x, hx, h8, h9⟩
    exact ((e3 x hx).1 h9) ▸ h8
  · intro h
    exact ⟨_, k3, h, (e3 _ k3).2 rfl⟩

end EvalLemmas

/-- `Trap` as a formula; variable `0` is `μ`, variable `3` is `W`. -/
def fTrap : Form :=
  .and
    (.all 5 (.all 6 (.all 7 (.imp (fPairMem 5 6 3) (.imp (fPairMem 5 7 3) (.eq 6 7))))))
    (.all 4 (.imp (fEmpMem 4) (.imp
      (.all 5 (.all 6 (.imp (.mem 5 4) (.imp (.mem 6 4) (fInsMem 5 6 4))))) (.imp
      (.all 5 (.all 6 (.imp (.mem 5 4) (.imp (fPairMem 5 6 3) (.mem 6 4))))) 
      (.all 8 (.imp (.all 5 (fIff (.mem 5 8) (.and (.mem 5 0) (.mem 5 4))))
        (.ex 9 (.and (.mem 9 4) (.and (.family 9) (.imp (.mem 8 9) .bot))))))))))

theorem eval_fTrap {D E : Set ZFSet.{u}} (hD : ∀ ⦃a b⦄, a ∈ b → b ∈ D → a ∈ D)
    (h0 : (∅ : ZFSet) ∈ D) (hins : ∀ a ∈ D, ∀ b ∈ D, insert a b ∈ D) (v : ℕ → ZFSet.{u}) :
    fTrap.eval D E v ↔ Trap D E (v 0) (v 3) := by
  unfold fTrap Trap
  simp only [Form.eval, eval_fIff]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun k hk => forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
    rw [eval_fPairMem hD h0 hins _ (by norm_num) (by norm_num) (by norm_num)
        (by simpa [Function.update] using hk) (by simpa [Function.update] using ha),
      eval_fPairMem hD h0 hins _ (by norm_num) (by norm_num) (by norm_num)
        (by simpa [Function.update] using hk) (by simpa [Function.update] using hb)]
    simp [Function.update]
  · refine forall₂_congr fun I hI => ?_
    refine imp_congr ?_ (imp_congr ?_ (imp_congr ?_ ?_))
    · rw [eval_fEmpMem hD h0 _ (by norm_num)]
      simp [Function.update]
    · refine forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
      rw [eval_fInsMem hD hins _ (by norm_num) (by norm_num) (by norm_num)
        (by simpa [Function.update] using ha) (by simpa [Function.update] using hb)]
      simp [Function.update]
    · refine forall₂_congr fun a ha => forall₂_congr fun b hb => ?_
      rw [eval_fPairMem hD h0 hins _ (by norm_num) (by norm_num) (by norm_num)
        (by simpa [Function.update] using ha) (by simpa [Function.update] using hb)]
      simp [Function.update]
    · simp [Function.update]

theorem mu_mem {κ : Cardinal.{u}} (hr : κ.IsRegular) (hu : ℵ₀ < κ) {S μ : ZFSet.{u}}
    (hμ : ∀ x, x ∈ μ ↔ ∃ s ∈ S, x ∈ s) (hS : S ∈ H κ) : μ ∈ H κ := by
  have hsub : ∀ a ∈ μ, a ∈ H κ := by
    intro a ha
    obtain ⟨s, hs, has⟩ := (hμ a).1 ha
    exact H_trans has (H_trans hs hS)
  obtain ⟨T, hT, hST, hc⟩ := hS
  refine H_of_subset hr hu hsub (lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset ?_) hc)
  intro a ha
  obtain ⟨s, hs, has⟩ := (hμ a).1 ha
  exact hT has (hT hs hST)

/-- A suitable model at `κ` rules out a trap in `H κ`. -/
theorem no_trap {μ ε : ZFSet.{u}} {b : Bool} (hF : IsFamily μ ε b) {κ : Cardinal.{u}}
    (hr : κ.IsRegular) (hu : ℵ₀ < κ) (hS : countableSubsets μ b ∈ H κ) {N : Set ZFSet.{u}}
    (hN : Suitable μ ε κ N) :
    (∀ x, x ∈ μ ↔ ∃ s ∈ countableSubsets μ b, x ∈ s) ∧
    ∀ W ∈ H κ, ¬ Trap (H κ) (ε : Set ZFSet) μ W := by
  obtain ⟨hNc, hNe, hNs⟩ := hN
  have hD : ∀ ⦃a b : ZFSet.{u}⦄, a ∈ b → b ∈ H κ → a ∈ H κ := fun a b => H_trans
  have h0 := H_empty hr hu
  have hins : ∀ a ∈ H κ, ∀ b ∈ H κ, insert a b ∈ H κ := fun a ha b hb => H_insert hr hu ha hb
  have hSN : countableSubsets μ b ∈ N :=
    N_top hNe hD hS hF.1 (fun A hA => hF.2 A hA)
  have ht := hNs _ hSN hF.1
  set t := μ.sep (· ∈ N) with htdef
  have hmemS : ∀ s, s ∈ countableSubsets μ b ↔
      s ⊆ μ ∧ (s : Set ZFSet).Countable ∧ (b = true → (s : Set ZFSet).Infinite) := by
    intro s; simp [countableSubsets]
  have hμ : ∀ x, x ∈ μ ↔ ∃ s ∈ countableSubsets μ b, x ∈ s := by
    intro x
    constructor
    · intro hx
      obtain ⟨h1, h2, h3⟩ := (hmemS t).1 ht
      refine ⟨insert x t, (hmemS _).2 ⟨?_, ?_, ?_⟩, by simp⟩
      · intro z hz
        rcases ZFSet.mem_insert_iff.1 hz with rfl | hz
        · exact hx
        · exact h1 hz
      · rw [ZFSet.coe_insert]; exact h2.insert _
      · intro hb; rw [ZFSet.coe_insert]; exact (h3 hb).mono (Set.subset_insert _ _)
    · rintro ⟨s, hs, hx⟩
      exact ((hmemS s).1 hs).1 hx
  refine ⟨hμ, ?_⟩
  have hμD : μ ∈ H κ := mu_mem hr hu hμ hS
  have hμN : μ ∈ N := N_sUnion hNe hD hSN hμD hμ
  intro W hW hT
  -- pull the trap into `N`
  obtain ⟨W', hW'N, hW'⟩ := elem_tv hNe fTrap 3 hμN hμN hμN
    ⟨W, hW, by rw [eval_fTrap hD h0 hins]; simpa [Function.update, pv] using hT⟩
  rw [eval_fTrap hD h0 hins] at hW'
  replace hW' : Trap (H κ) (ε : Set ZFSet) μ W' := by simpa [Function.update, pv] using hW'
  obtain ⟨hfun, htrap⟩ := hW'
  have hemN := N_empty hNe hD h0
  have hinsN : ∀ a ∈ N, ∀ b ∈ N, insert a b ∈ N := fun a ha b hb =>
    N_insert hNe hD ha hb (hins a (hNe.1 ha) b (hNe.1 hb))
  have : Countable N := hNc.to_subtype
  let I : ZFSet.{u} := ZFSet.range (fun x : N => x.1)
  have hI : ∀ x, x ∈ I ↔ x ∈ N := by
    intro x; simp [I]
  have hID : I ∈ H κ := by
    refine H_of_countable hr hu (fun a ha => hNe.1 ((hI a).1 ha)) ?_
    have : (I : Set ZFSet) = N := by ext x; exact hI x
    rw [this]; exact hNc
  have htD : t ∈ H κ := H_trans ht hS
  obtain ⟨A, hAD, hAI, hAE, hA⟩ := htrap I hID ((hI _).2 hemN)
    (fun a _ b _ ha hb => (hI _).2 (hinsN a ((hI a).1 ha) b ((hI b).1 hb)))
    (by
      intro k hk v hv hkI hkv
      have hkN := (hI k).1 hkI
      obtain ⟨v', hv'N, hv'⟩ := elem_tv hNe (fPairMem 0 3 1) 3 hkN hW'N hW'N
        ⟨v, hv, by
          rw [eval_fPairMem hD h0 hins _ (by norm_num) (by norm_num) (by norm_num)
            (by simpa [Function.update, pv] using hk) (by simpa [Function.update, pv] using hv)]
          simpa [Function.update, pv] using hkv⟩
      rw [eval_fPairMem hD h0 hins _ (by norm_num) (by norm_num) (by norm_num)
            (by simpa [Function.update, pv] using hk)
            (by simpa [Function.update, pv] using hNe.1 hv'N)] at hv'
      have hv2 : ZFSet.pair k v' ∈ W' := by simpa [Function.update, pv] using hv'
      rw [hfun k hk v hv v' (hNe.1 hv'N) hkv hv2]
      exact (hI _).2 hv'N)
    t htD (by intro x _; rw [hI]; simp [t])
  exact hA (hNs A ((hI A).1 hAI) hAE)

/-! ### Skolem hulls -/

theorem eval_congr (D E : Set ZFSet.{u}) (p : Form) :
    ∃ n : ℕ, ∀ v w : ℕ → ZFSet.{u}, (∀ j < n, v j = w j) → (p.eval D E v ↔ p.eval D E w) := by
  induction p with
  | bot => exact ⟨0, fun v w _ => Iff.rfl⟩
  | eq i j =>
    refine ⟨max i j + 1, fun v w h => ?_⟩
    simp only [Form.eval]
    rw [h i (by omega), h j (by omega)]
  | mem i j =>
    refine ⟨max i j + 1, fun v w h => ?_⟩
    simp only [Form.eval]
    rw [h i (by omega), h j (by omega)]
  | family i =>
    refine ⟨i + 1, fun v w h => ?_⟩
    simp only [Form.eval]
    rw [h i (by omega)]
  | and p q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨max n m, fun v w h => and_congr (hn v w fun j hj => h j (by omega))
      (hm v w fun j hj => h j (by omega))⟩
  | imp p q hp hq =>
    obtain ⟨n, hn⟩ := hp
    obtain ⟨m, hm⟩ := hq
    exact ⟨max n m, fun v w h => imp_congr (hn v w fun j hj => h j (by omega))
      (hm v w fun j hj => h j (by omega))⟩
  | all i p hp =>
    obtain ⟨n, hn⟩ := hp
    refine ⟨n, fun v w h => forall₂_congr fun x _ => hn _ _ fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, h j hj]
  | ex i p hp =>
    obtain ⟨n, hn⟩ := hp
    refine ⟨n, fun v w h => exists_congr fun x => and_congr Iff.rfl (hn _ _ fun j hj => ?_)⟩
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, h j hj]

/-- One function symbol of each arity for every formula and variable. -/
def L : FirstOrder.Language.{0, 0} := ⟨fun _ => Form × ℕ, fun _ => Empty⟩

/-- Extend a finite tuple to an assignment. -/
def asg {D : Set ZFSet.{u}} (d : D) {n : ℕ} (x : Fin n → D) : ℕ → ZFSet.{u} :=
  fun j => if h : j < n then (x ⟨j, h⟩ : ZFSet) else d

open Classical in
/-- Skolem functions. -/
noncomputable def sk (D E : Set ZFSet.{u}) (d : D) : L.Structure D where
  funMap := fun {_} (f : Form × ℕ) x =>
    if h : ∃ a : D, f.1.eval D E (Function.update (asg d x) f.2 a) then h.choose else d
  RelMap := fun r _ => r.elim

theorem sk_elem (D E : Set ZFSet.{u}) (d : D) (M : @FirstOrder.Language.Substructure L D (sk D E d))
    (hd : d ∈ M) : Elem D E (Subtype.val '' (M : Set D)) := by
  let _ := sk D E d
  refine ⟨by rintro _ ⟨x, _, rfl⟩; exact x.2, ⟨d, d, hd, rfl⟩, ?_⟩
  intro p i v hv ⟨a, haD, ha⟩
  obtain ⟨n, hn⟩ := eval_congr D E p
  choose x hxM hxv using hv
  have hag : ∀ b : ZFSet.{u}, p.eval D E (Function.update v i b) ↔
      p.eval D E (Function.update (asg d (fun j : Fin n => x j)) i b) := by
    intro b
    refine hn _ _ fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, asg, hj, hxv]
  have hex : ∃ a : D, p.eval D E (Function.update (asg d (fun j : Fin n => x j)) i a) :=
    ⟨⟨a, haD⟩, (hag a).1 ha⟩
  have hmem := M.fun_mem (n := n) (show L.Functions n from (p, i)) (fun j : Fin n => x j)
    (fun j => hxM j)
  refine ⟨_, ⟨_, hmem, rfl⟩, ?_⟩
  rw [hag]
  have : FirstOrder.Language.Structure.funMap (show L.Functions n from (p, i))
      (fun j : Fin n => x j) = hex.choose := dif_pos hex
  rw [this]
  exact hex.choose_spec

/-- Countably many finitary functions that generate elementary submodels from subsets of `m`. -/
theorem hull (D E : Set ZFSet.{u}) (α : ℕ → D) (m : Set ZFSet.{u}) (hm : m ⊆ D) :
    ∃ (T : Type) (_ : Countable T) (val : T → List m → ZFSet.{u}),
      (∀ n, ∃ t, val t [] = α n) ∧
      ∀ y ⊆ m, y.Countable → ∃ M : Set ZFSet.{u}, M.Countable ∧ Elem D E M ∧
        (∀ x ∈ M, ∃ t l, (∀ z ∈ l, z.1 ∈ y) ∧ val t l = x) ∧
        (∀ n, (α n : ZFSet) ∈ M) ∧ y ⊆ M := by
  classical
  let _ := sk D E (α 0)
  have : Countable (Σ n, L.Functions n) :=
    inferInstanceAs (Countable (Σ _ : ℕ, Form × ℕ))
  let e : m → D := fun z => ⟨z.1, hm z.2⟩
  let env : List m → ℕ ⊕ ℕ → D := fun l => Sum.elim α (fun j => (l.map e).getD j (α 0))
  have hTc : Countable (L.Term (ℕ ⊕ ℕ)) := inferInstance
  refine ⟨L.Term (ℕ ⊕ ℕ), inferInstance, fun t l => (t.realize (env l) : D), ?_, ?_⟩
  · intro n
    exact ⟨.var (.inl n), rfl⟩
  · intro y hy hyc
    let s : Set D := Set.range α ∪ {d | d.1 ∈ y}
    have hsc : s.Countable := (Set.countable_range α).union (hyc.preimage Subtype.val_injective)
    let M := FirstOrder.Language.Substructure.closure L s
    have hsM : s ⊆ M := FirstOrder.Language.Substructure.subset_closure
    have hα : ∀ n, α n ∈ M := fun n => hsM (Or.inl ⟨n, rfl⟩)
    refine ⟨Subtype.val '' (M : Set D), (Set.countable_coe_iff.1 (hsc.substructure_closure L)).image _,
      sk_elem D E (α 0) M (hα 0), ?_, fun n => ⟨_, hα n, rfl⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨t, rfl⟩ := FirstOrder.Language.Substructure.mem_closure_iff_exists_term.1 hx
      let l : List m := t.varFinset.toList.filterMap
        (fun z => if h : z.1.1 ∈ y then some ⟨z.1.1, hy h⟩ else none)
      have hl : ∀ z ∈ l, z.1 ∈ y := by
        intro z hz
        simp only [l, List.mem_filterMap] at hz
        obtain ⟨w, _, hw⟩ := hz
        split_ifs at hw with h
        · simp only [Option.some.injEq] at hw
          subst hw; exact h
      have hg : ∀ z : t.varFinset, ∃ i : ℕ ⊕ ℕ, env l i = z.1.1 := by
        intro z
        rcases z.1.2 with ⟨n, hn⟩ | hzy
        · exact ⟨.inl n, hn⟩
        · have hzy' : z.1.1.1 ∈ y := hzy
          have : (⟨z.1.1.1, hy hzy'⟩ : m) ∈ l := by
            simp only [l, List.mem_filterMap]
            exact ⟨z.1, by simp, by simp [hzy']⟩
          obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem this
          refine ⟨.inr j, ?_⟩
          simp only [env, Sum.elim_inr]
          rw [List.getD_eq_getElem _ _ (by simpa using hj)]
          simp [hj', e]
      choose g hg using hg
      refine ⟨t.restrictVar g, l, hl, ?_⟩
      exact congrArg Subtype.val
        (FirstOrder.Language.Term.realize_restrictVar (fun z : s => z.1) hg)
    · intro z hz
      exact ⟨⟨z, hm (hy hz)⟩, hsM (Or.inr hz), rfl⟩

/-! ### Coding of indices by hereditarily finite sets over `μ` -/

theorem insert_ne_empty' (a b : ZFSet.{u}) : insert a b ≠ (∅ : ZFSet.{u}) := by
  intro h
  have : a ∈ (∅ : ZFSet.{u}) := h ▸ ZFSet.mem_insert a b
  simp at this

def ncode : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (ncode n) ∅

theorem ncode_inj : ∀ n m : ℕ, ncode.{u} n = ncode m → n = m
  | 0, 0, _ => rfl
  | 0, m + 1, h => absurd h.symm (insert_ne_empty' _ _)
  | n + 1, 0, h => absurd h (insert_ne_empty' _ _)
  | n + 1, m + 1, h => by
    have h1 : ncode.{u} n ∈ insert (ncode.{u} m) (∅ : ZFSet.{u}) := by
      have h2 : ncode.{u} n ∈ ncode.{u} (n + 1) := ZFSet.mem_insert _ _
      rw [h] at h2; exact h2
    have h3 : ncode.{u} n = ncode m := by simpa using h1
    rw [ncode_inj n m h3]

def lcode : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | a :: l => ZFSet.pair a (lcode l)

theorem pair_ne_empty (a b : ZFSet.{u}) : ZFSet.pair a b ≠ ∅ := by
  rw [pair_eq]; exact insert_ne_empty' _ _

theorem lcode_inj : ∀ l m : List ZFSet.{u}, lcode l = lcode m → l = m
  | [], [], _ => rfl
  | [], b :: m, h => absurd h.symm (pair_ne_empty _ _)
  | a :: l, [], h => absurd h (pair_ne_empty _ _)
  | a :: l, b :: m, h => by
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective h
    rw [h1, lcode_inj l m h2]

section Codes
variable {I : Set ZFSet.{u}} (h0 : ∅ ∈ I) (hins : ∀ a ∈ I, ∀ b ∈ I, insert a b ∈ I)
include h0 hins

theorem pair_closed {a b : ZFSet.{u}} (ha : a ∈ I) (hb : b ∈ I) : ZFSet.pair a b ∈ I := by
  rw [pair_eq]
  exact hins _ (hins _ ha _ h0) _ (hins _ (hins _ ha _ (hins _ hb _ h0)) _ h0)

theorem ncode_closed (n : ℕ) : ncode n ∈ I := by
  induction n with
  | zero => exact h0
  | succ n ih => exact hins _ ih _ h0

theorem lcode_closed (l : List ZFSet.{u}) (hl : ∀ z ∈ l, z ∈ I) : lcode l ∈ I := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact pair_closed h0 hins (hl a (by simp)) (ih fun z hz => hl z (by simp [hz]))

end Codes

/-! ### The transfer theorem -/

theorem transfer {μ ε : ZFSet.{u}} {b : Bool} (hF : IsFamily μ ε b) {κ κ' : Cardinal.{u}}
    (hr : κ.IsRegular) (hu : ℵ₀ < κ) (hS : countableSubsets μ b ∈ H κ)
    (hr' : κ'.IsRegular) (hu' : ℵ₀ < κ') (hS' : countableSubsets μ b ∈ H κ')
    (hN : ∃ N, Suitable μ ε κ' N) (a : Set ZFSet.{u}) (hac : a.Countable) (ha : a ⊆ H κ) :
    ∃ N, Suitable μ ε κ N ∧ a ⊆ N := by
  classical
  by_contra hno
  obtain ⟨N', hN'⟩ := hN
  obtain ⟨hμ, hnt⟩ := no_trap hF hr' hu' hS' hN'
  set S := countableSubsets μ b with hSdef
  have hμκ : μ ∈ H κ := mu_mem hr hu hμ hS
  have hμκ' : μ ∈ H κ' := mu_mem hr' hu' hμ hS'
  have hins' : ∀ a ∈ H κ', ∀ b ∈ H κ', insert a b ∈ H κ' :=
    fun a ha b hb => H_insert hr' hu' ha hb
  have h0' := H_empty hr' hu'
  have hεκ' : ∀ A ∈ ε, A ∈ H κ' := by
    intro A hA
    refine H_of_subset hr' hu' (fun x hx => H_trans (hF.2 A hA hx) hS') ?_
    exact (Cardinal.mk_le_mk_of_subset (fun x hx => hF.2 A hA hx)).trans_lt (H_card hS')
  -- enumerate the parameters
  obtain ⟨α, hα⟩ : ∃ α : ℕ → H κ, insert S a ⊆ Set.range (fun n => (α n : ZFSet)) := by
    have hc : (insert S a).Countable := hac.insert _
    obtain ⟨f, hf⟩ := hc.exists_eq_range (Set.insert_nonempty _ _)
    have hsub : ∀ n, f n ∈ H κ := by
      intro n
      have : f n ∈ insert S a := by rw [hf]; exact ⟨n, rfl⟩
      rcases this with h | h
      · rw [h]; exact hS
      · exact ha h
    exact ⟨fun n => ⟨f n, hsub n⟩, by rw [hf]⟩
  obtain ⟨T, hTc, val, hval0, hhull⟩ := hull (H κ) (ε : Set ZFSet) α (μ : Set ZFSet)
    (fun x hx => H_trans hx hμκ)
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat T
  let key : T × List (μ : Set ZFSet.{u}) → ZFSet.{u} := fun p =>
    ZFSet.pair (ncode (enc p.1)) (lcode (p.2.map Subtype.val))
  have hkey : Function.Injective key := by
    rintro ⟨t, l⟩ ⟨t', l'⟩ h
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective h
    have h3 := henc (ncode_inj _ _ h1)
    have h4 := List.map_injective_iff.2 Subtype.val_injective (lcode_inj _ _ h2)
    exact Prod.ext h3 h4
  let ι := {p : T × List (μ : Set ZFSet.{u}) // val p.1 p.2 ∈ μ ∨ val p.1 p.2 ∈ ε}
  have : Small.{u} (μ : Set ZFSet.{u}) := ZFSet.small_coe μ
  have : Small.{u} ι := inferInstance
  let W : ZFSet.{u} := ZFSet.range (fun p : ι => ZFSet.pair (key p.1) (val p.1.1 p.1.2))
  have hmemW : ∀ k v, ZFSet.pair k v ∈ W ↔ ∃ p : ι, key p.1 = k ∧ val p.1.1 p.1.2 = v := by
    intro k v
    simp only [W, ZFSet.mem_range]
    exact exists_congr fun p => ZFSet.pair_inj
  have hvalκ' : ∀ p : ι, val p.1.1 p.1.2 ∈ H κ' := by
    intro p
    rcases p.2 with h | h
    · exact H_trans h hμκ'
    · exact hεκ' _ h
  have hkeyκ' : ∀ p, key p ∈ H κ' := by
    intro p
    refine pair_closed h0' hins' (ncode_closed h0' hins' _) (lcode_closed h0' hins' _ ?_)
    intro z hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hz
    exact H_trans w.2 hμκ'
  have hWκ' : W ∈ H κ' := by
    refine H_of_subset hr' hu' ?_ ?_
    · intro x hx
      obtain ⟨p, rfl⟩ := ZFSet.mem_range.1 hx
      exact H_pair hr' hu' (hkeyκ' _) (hvalκ' _)
    · have hu2 : ℵ₀ < Cardinal.lift.{u + 1} κ' := by simpa using hu'
      rw [ZFSet.coe_range]
      refine Cardinal.mk_range_le.trans_lt ((Cardinal.mk_subtype_le _).trans_lt ?_)
      rw [Cardinal.mk_prod]
      refine Cardinal.mul_lt_of_lt hu2.le ?_ ?_
      · refine lt_of_le_of_lt ?_ hu2
        rw [Cardinal.lift_le_aleph0]
        exact Cardinal.mk_le_aleph0_iff.2 hTc
      · rw [Cardinal.lift_id'.{0, u + 1}]
        refine (Cardinal.mk_list_le_max _).trans_lt (max_lt hu2 (H_card hμκ'))
  refine hnt W hWκ' ⟨?_, ?_⟩
  · intro k _ v _ v' _ h1 h2
    obtain ⟨p, hp, rfl⟩ := (hmemW _ _).1 h1
    obtain ⟨q, hq, rfl⟩ := (hmemW _ _).1 h2
    rw [hkey (hp.trans hq.symm)]
  · intro I hI hI0 hIins hIW y hy hyI
    have hIins2 : ∀ a ∈ (I : Set ZFSet.{u}), ∀ b ∈ (I : Set ZFSet.{u}),
        insert a b ∈ (I : Set ZFSet.{u}) :=
      fun a ha b hb => hIins a (H_trans ha hI) b (H_trans hb hI) ha hb
    have hyI' : ∀ x, x ∈ y ↔ x ∈ μ ∧ x ∈ I := fun x =>
      ⟨fun hx => (hyI x (H_trans hx hy)).1 hx, fun hx => (hyI x (H_trans hx.2 hI)).2 hx⟩
    have hvalI : ∀ t l, (∀ z ∈ l, z.1 ∈ I) → (val t l ∈ μ ∨ val t l ∈ ε) → val t l ∈ I := by
      intro t l hl h
      let p : ι := ⟨(t, l), h⟩
      refine hIW (key p.1) (hkeyκ' _) (val t l) (hvalκ' p) ?_ ((hmemW _ _).2 ⟨p, rfl, rfl⟩)
      refine pair_closed (I := (I : Set ZFSet.{u})) hI0 hIins2
        (ncode_closed hI0 hIins2 _) (lcode_closed hI0 hIins2 _ ?_)
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      exact hl w hw
    have hSI : S ∈ I := by
      obtain ⟨n, hn⟩ := hα (Set.mem_insert S a)
      obtain ⟨t, ht⟩ := hval0 n
      have h1 : val t [] = S := ht.trans hn
      have := hvalI t [] (by simp) (Or.inr (h1 ▸ hF.1))
      rwa [h1] at this
    by_contra hcon
    have hcon' : ∀ A ∈ I, A ∈ ε → y ∈ A := by
      intro A hA hAε
      by_contra hyA
      exact hcon ⟨A, H_trans hA hI, hA, hAε, hyA⟩
    have hyS : y ∈ S := hcon' S hSI hF.1
    have hyc : (y : Set ZFSet.{u}).Countable := by
      have : y ⊆ μ ∧ (y : Set ZFSet).Countable ∧ (b = true → (y : Set ZFSet).Infinite) := by
        simpa [hSdef, countableSubsets] using hyS
      exact this.2.1
    obtain ⟨M, hMc, hMe, hMval, hMα, hyM⟩ := hhull (y : Set ZFSet)
      (fun x hx => ((hyI' x).1 hx).1) hyc
    have hMI : ∀ x ∈ M, (x ∈ μ ∨ x ∈ ε) → x ∈ I := by
      intro x hx h
      obtain ⟨t, l, hl, rfl⟩ := hMval x hx
      exact hvalI t l (fun z hz => ((hyI' _).1 (hl z hz)).2) h
    have htr : μ.sep (· ∈ M) = y := by
      ext x
      rw [ZFSet.mem_sep, hyI']
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hMI x h2 (Or.inl h1)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hyM ((hyI' x).2 ⟨h1, h2⟩)⟩
    refine hno ⟨M, ⟨hMc, hMe, ?_⟩, ?_⟩
    · intro A hA hAε
      rw [htr]
      exact hcon' A (hMI A hA (Or.inr hAε)) hAε
    · intro x hx
      obtain ⟨n, hn⟩ := hα (Set.mem_insert_of_mem S hx)
      exact hn ▸ hMα n

/-! ### Assembly -/

theorem exists_reg (θ : Cardinal.{u}) : ∃ κ ≥ θ, κ.IsRegular ∧ ℵ₀ < κ := by
  refine ⟨Order.succ (max θ ℵ₀), (le_max_left _ _).trans (Order.le_succ _),
    Cardinal.isRegular_succ (le_max_right _ _), ?_⟩
  exact (le_max_right _ _).trans_lt (Order.lt_succ _)

theorem nontrivial_of {μ ε : ZFSet.{u}} {b : Bool} (hF : IsFamily μ ε b) {κ : Cardinal.{u}}
    (hr : κ.IsRegular) (hu : ℵ₀ < κ) (hS : countableSubsets μ b ∈ H κ)
    (hN : ∃ N, Suitable μ ε κ N) : Nontrivial μ ε := by
  obtain ⟨θ, hθ⟩ := H_exists ε
  refine ⟨θ, fun κ' hκ' hr' hu' => ?_⟩
  have hε : ε ∈ H κ' := H_mono hκ' hθ
  obtain ⟨N, h1, h2⟩ := transfer hF hr' hu' (H_trans hF.1 hε) hr hu hS hN {ε}
    (Set.countable_singleton _) (by simpa using hε)
  exact ⟨N, h1, h2 rfl⟩

theorem of_nontrivial {μ ε : ZFSet.{u}} {b : Bool} (hF : IsFamily μ ε b) {κ : Cardinal.{u}}
    (hr : κ.IsRegular) (hu : ℵ₀ < κ) (hS : countableSubsets μ b ∈ H κ)
    (hN : Nontrivial μ ε) (a : Set ZFSet.{u}) (hac : a.Countable) (ha : a ⊆ H κ) :
    ∃ N, Suitable μ ε κ N ∧ a ⊆ N := by
  obtain ⟨θ, hθ⟩ := hN
  obtain ⟨θ', hθ'⟩ := H_exists (countableSubsets μ b)
  obtain ⟨κ', hκ', hr', hu'⟩ := exists_reg (max θ θ')
  obtain ⟨N, hN, _⟩ := hθ κ' ((le_max_left _ _).trans hκ') hr' hu'
  exact transfer hF hr hu hS hr' hu' (H_mono ((le_max_right _ _).trans hκ') hθ') ⟨N, hN⟩ a hac ha

theorem final (μ ε : ZFSet.{u}) (b : Bool) (hF : IsFamily μ ε b) :
    (∀ κ : Cardinal.{u}, Cardinal.IsRegular κ → Cardinal.aleph0 < κ →
      ε ∈ H κ → Nontrivial μ ε →
        ∀ a : Set ZFSet.{u}, a.Countable → a ⊆ H κ →
          ∃ N, Suitable μ ε κ N ∧ ε ∈ N ∧ a ⊆ N) ∧
    (∀ κ : Cardinal.{u}, Cardinal.IsRegular κ → Cardinal.aleph0 < κ →
      ε ∈ H κ → (Nontrivial μ ε ↔ ∃ N, Suitable μ ε κ N ∧ ε ∈ N)) ∧
    (∀ κ : Cardinal.{u}, Cardinal.IsRegular κ → Cardinal.aleph0 < κ →
      countableSubsets μ b ∈ H κ → (Nontrivial μ ε ↔ ∃ N, Suitable μ ε κ N)) := by
  have h1 : ∀ κ : Cardinal.{u}, Cardinal.IsRegular κ → Cardinal.aleph0 < κ →
      ε ∈ H κ → Nontrivial μ ε → ∀ a : Set ZFSet.{u}, a.Countable → a ⊆ H κ →
          ∃ N, Suitable μ ε κ N ∧ ε ∈ N ∧ a ⊆ N := by
    intro κ hr hu hε hnt a hac ha
    obtain ⟨N, hN, haN⟩ := of_nontrivial hF hr hu (H_trans hF.1 hε) hnt (insert ε a)
      (hac.insert _) (Set.insert_subset hε ha)
    exact ⟨N, hN, haN (Set.mem_insert _ _), (Set.subset_insert _ _).trans haN⟩
  refine ⟨h1, ?_, ?_⟩
  · intro κ hr hu hε
    constructor
    · intro hnt
      obtain ⟨N, hN, hεN, _⟩ := h1 κ hr hu hε hnt ∅ Set.countable_empty (Set.empty_subset _)
      exact ⟨N, hN, hεN⟩
    · rintro ⟨N, hN, _⟩
      exact nontrivial_of hF hr hu (H_trans hF.1 hε) ⟨N, hN⟩
  · intro κ hr hu hS
    constructor
    · intro hnt
      obtain ⟨N, hN, _⟩ := of_nontrivial hF hr hu hS hnt ∅ Set.countable_empty
        (Set.empty_subset _)
      exact ⟨N, hN⟩
    · exact nontrivial_of hF hr hu hS

end OMA.P492156

theorem OMA.solution : type_of% @OMA.S_mo_492156.main :=
  OMA.P492156.final
