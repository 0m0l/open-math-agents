import OMAStatements.S_mo_499442
import Mathlib

namespace OMA.P499442

open MeasureTheory Computability OMA.S_mo_499442 Encodable
open scoped ENNReal

section plumbing

variable {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]
  {O : Set (ℕ →. ℕ)}

theorem ci_congr {f g : α → σ} (hf : ComputableIn O f) (h : ∀ a, f a = g a) :
    ComputableIn O g := by
  have : f = g := funext h
  subst this
  exact hf

theorem ci_of {f : α → σ} (hf : Computable f) : ComputableIn O f := hf.computableIn

theorem ci_comp {f : β → σ} {g : α → β} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) := by
  unfold ComputableIn RecursiveIn at *
  refine (Nat.RecursiveIn.comp hf hg).of_eq fun n => ?_
  simp only [PFun.coe_val, Part.map_some, Part.bind_eq_bind]
  rcases e : decode (α := α) n with - | a <;> simp [encodek]

theorem ci_pair {f : α → β} {g : α → γ} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a => (f a, g a)) := by
  unfold ComputableIn RecursiveIn at *
  refine (Nat.RecursiveIn.pair hf hg).of_eq fun n => ?_
  rcases e : decode (α := α) n with - | a <;> simp [Seq.seq]

theorem ci_comp1 {f : β → σ} (hf : Computable f) {g : α → β} (hg : ComputableIn O g) :
    ComputableIn O (fun a => f (g a)) :=
  ci_comp (ci_of hf) hg

theorem ci_comp₂ {f : β → γ → σ} (hf : Computable₂ f) {g : α → β} {h : α → γ}
    (hg : ComputableIn O g) (hh : ComputableIn O h) :
    ComputableIn O (fun a => f (g a) (h a)) :=
  ci_comp (f := fun p : β × γ => f p.1 p.2) (ci_of hf) (ci_pair hg hh)

theorem nat_prec' {f g h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hg : Nat.RecursiveIn O g)
    (hh : Nat.RecursiveIn O h) :
    Nat.RecursiveIn O fun a => (f a).bind fun n => n.rec (g a)
      fun y IH => do {let i ← IH; h (Nat.pair a (Nat.pair y i))} :=
  ((Nat.RecursiveIn.prec hg hh).comp
    (Nat.RecursiveIn.pair (Nat.Partrec.recursiveIn Nat.Partrec.some) hf)).of_eq fun a =>
    Part.ext fun s => by simp [Seq.seq]

theorem ri_nat_rec {f : α → ℕ} {g : α →. σ} {h : α → ℕ × σ →. σ} (hf : ComputableIn O f)
    (hg : RecursiveIn O g) (hh : RecursiveIn O (fun q : α × (ℕ × σ) => h q.1 q.2)) :
    RecursiveIn O fun a => (f a).rec (g a) fun y IH => IH.bind fun i => h a (y, i) :=
  (nat_prec' hf hg hh).of_eq fun n => by
    rcases e : decode (α := α) n with - | a
    · simp
    · simp only [Part.coe_some, PFun.coe_val, Part.bind_some]
      induction f a <;> simp_all

theorem ci_nat_rec {f : α → ℕ} {g : α → σ} {h : α → ℕ × σ → σ} (hf : ComputableIn O f)
    (hg : ComputableIn O g) (hh : ComputableIn O (fun q : α × (ℕ × σ) => h q.1 q.2)) :
    ComputableIn O fun a =>
      Nat.rec (motive := fun _ => σ) (g a) (fun y IH => h a (y, IH)) (f a) :=
  (ri_nat_rec (g := fun a => Part.some (g a)) (h := fun a p => Part.some (h a p)) hf hg hh).of_eq
    fun a => by simp; induction f a <;> simp [*]

theorem rfind_some_eq (p : ℕ → Bool) (hex : ∃ n, p n = true) :
    Nat.rfind (fun k => Part.some (p k)) = Part.some (Nat.find hex) := by
  refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩)
  · exact Part.mem_some_iff.2 (Nat.find_spec hex).symm
  · exact Part.mem_some_iff.2 (Bool.eq_false_iff.2 (Nat.find_min hex hm)).symm

theorem ci_find {p : α → ℕ → Bool} (hp : ComputableIn O (fun q : α × ℕ => p q.1 q.2))
    (hex : ∀ a, ∃ n, p a n = true) : ComputableIn O (fun a => Nat.find (hex a)) := by
  have hp' : ComputableIn O (fun q : α × ℕ => bif p q.1 q.2 then 0 else 1) :=
    ci_comp1 (Primrec.dom_bool fun b => bif b then 0 else 1).to_comp hp
  have hb : ∀ b : Bool, decide ((bif b then (0 : ℕ) else 1) = 0) = b := by decide
  unfold ComputableIn RecursiveIn at hp' ⊢
  refine (Nat.RecursiveIn.rfind hp').of_eq fun n => ?_
  rcases e : decode (α := α) n with - | a
  · simp [e]
    exact Nat.rfind_zero_none _ rfl
  · simp [e, hb, rfind_some_eq (p a) (hex a)]

end plumbing

/-! ## generic cylinders -/

def gcyl {γ : Type*} (w : List γ) : Set (ℕ → γ) := {x | ∀ i : Fin w.length, x i.1 = w[i.1]}

theorem gcyl_meas {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ] (w : List γ) :
    MeasurableSet (gcyl w) := by
  have : gcyl w = ⋂ i : Fin w.length, (fun x : ℕ → γ => x i.1) ⁻¹' {w[i.1]} := by
    ext x; simp [gcyl]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

theorem mem_gcyl_nil {γ : Type*} (x : ℕ → γ) : x ∈ gcyl ([] : List γ) := fun i => i.elim0

theorem mem_gcyl_cons {γ : Type*} (b : γ) (w : List γ) (x : ℕ → γ) :
    x ∈ gcyl (b :: w) ↔ x 0 = b ∧ (fun i => x (i + 1)) ∈ gcyl w := by
  simp only [gcyl, Set.mem_setOf_eq]
  constructor
  · intro h
    refine ⟨by simpa using h ⟨0, Nat.succ_pos _⟩, fun i => by simpa using h ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩⟩
  · rintro ⟨h0, h⟩ ⟨i, hi⟩
    cases i with
    | zero => simpa using h0
    | succ i => simpa using h ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem mem_enumOpen {α β : Type*} (cyl : List β → Set α) (e : ℕ × ℕ → Option (List β))
    (n : ℕ) (y : α) : y ∈ enumOpen cyl e n ↔ ∃ k w, e (n, k) = some w ∧ y ∈ cyl w := by
  unfold enumOpen
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    rcases h : e (n, k) with _ | w
    · rw [h] at hk; exact absurd hk (Set.notMem_empty y)
    · rw [h] at hk; exact ⟨k, w, h, hk⟩
  · rintro ⟨k, w, h, hy⟩
    refine ⟨k, ?_⟩
    rw [h]; exact hy

theorem enumOpen_meas {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : ℕ × ℕ → Option (List γ)) (n : ℕ) : MeasurableSet (enumOpen gcyl e n) := by
  unfold enumOpen
  refine MeasurableSet.iUnion fun k => ?_
  rcases h : e (n, k) with _ | w
  · exact MeasurableSet.empty
  · exact gcyl_meas w

/-! ## atoms are random -/

theorem atom_random {α β : Type*} [MeasurableSpace α] [Primcodable β]
    (cyl : List β → Set α) (O : Set (ℕ →. ℕ)) (μ : Measure α) (x : α) (h : 0 < μ {x}) :
    IsMLRandom cyl O μ x := by
  intro U hU hx
  obtain ⟨e, -, -, hμ⟩ := hU
  have hle : ∀ n, μ {x} ≤ (2 : ℝ≥0∞)⁻¹ ^ n := fun n =>
    (measure_mono (Set.singleton_subset_iff.2 (Set.mem_iInter.1 hx n))).trans (hμ n)
  have h0 : μ {x} ≤ 0 :=
    ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.inv_lt_one.2 (by norm_num))) hle
  exact absurd h (not_lt.2 h0)

/-! ## Dirac measures -/

def pfx {γ : Type*} [DecidableEq γ] (x : ℕ → γ) (d : γ) (w : List γ) (n : ℕ) : Bool :=
  decide (w.length ≤ n) || !(x n == w.getD n d)

theorem pfx_ex {γ : Type*} [DecidableEq γ] (x : ℕ → γ) (d : γ) (w : List γ) :
    ∃ n, pfx x d w n = true :=
  ⟨w.length, by simp [pfx]⟩

theorem mem_gcyl_iff_find {γ : Type*} [DecidableEq γ] (x : ℕ → γ) (d : γ) (w : List γ) :
    x ∈ gcyl w ↔ Nat.find (pfx_ex x d w) = w.length := by
  rw [Nat.find_eq_iff]
  constructor
  · intro h
    refine ⟨by simp [pfx], fun n hn => ?_⟩
    have h1 : x n = w.getD n d := by
      rw [List.getD_eq_getElem (l := w) (d := d) hn]; exact h ⟨n, hn⟩
    simp [pfx, Nat.not_le.mpr hn, h1]
  · rintro ⟨-, h⟩ i
    have h1 := h i.1 i.2
    have h2 : (x i.1 == w.getD i.1 d) = true := by
      cases hb : (x i.1 == w.getD i.1 d)
      · exfalso; apply h1; simp only [pfx, hb, Bool.not_false, Bool.or_true]
      · rfl
    have h3 := beq_iff_eq.1 h2
    rw [h3, List.getD_eq_getElem (l := w) (d := d) i.2]

theorem ci_pfx {γ : Type*} [Primcodable γ] [DecidableEq γ] {O : Set (ℕ →. ℕ)} (x : ℕ → γ)
    (d : γ) (hx : ComputableIn O x) :
    ComputableIn O (fun q : List γ × ℕ => pfx x d q.1 q.2) := by
  have hxq : ComputableIn O (fun q : List γ × ℕ => x q.2) := ci_comp hx (ci_of Computable.snd)
  refine ci_congr (ci_comp₂ (f := fun (q : List γ × ℕ) (v : γ) =>
    decide (q.1.length ≤ q.2) || !(v == q.1.getD q.2 d)) ?_ (ci_of Computable.id) hxq) ?_
  · exact (Primrec.or.comp
      (Primrec.nat_le.decide.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.not.comp (Primrec.beq.comp Primrec.snd
        ((Primrec.list_getD d).comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.fst))))).to_comp
  · intro q; rfl

theorem hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

open Classical in
theorem dirac_gcyl {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ] (x : ℕ → γ)
    (w : List γ) : (Measure.dirac x (gcyl w)).toReal = if x ∈ gcyl w then 1 else 0 := by
  rw [Measure.dirac_apply' x (gcyl_meas w)]
  by_cases h : x ∈ gcyl w <;> simp [h]

theorem dirac_comp {γ : Type*} [Primcodable γ] [DecidableEq γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {O : Set (ℕ →. ℕ)} (x : ℕ → γ) (d : γ)
    (hx : ComputableIn O x) :
    ∃ q : List γ × ℕ → ℕ, ComputableIn O q ∧ ∀ w k,
      |(q (w, k) : ℝ) / (2 : ℝ) ^ k - ((Measure.dirac x) (gcyl w)).toReal| ≤ (2⁻¹ : ℝ) ^ k := by
  refine ⟨fun p => bif Nat.find (pfx_ex x d p.1) == p.1.length then 2 ^ p.2 else 0, ?_, ?_⟩
  · have hF : ComputableIn O (fun p : List γ × ℕ => Nat.find (pfx_ex x d p.1)) :=
      ci_comp (ci_find (p := fun w n => pfx x d w n) (ci_pfx x d hx) (pfx_ex x d))
        (ci_of Computable.fst)
    refine ci_congr (ci_comp₂ (f := fun (v : ℕ) (p : List γ × ℕ) =>
      bif v == p.1.length then 2 ^ p.2 else 0) ?_ hF (ci_of Computable.id)) ?_
    · exact (Primrec.cond (Primrec.beq.comp Primrec.fst
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
        (hpow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)).to_comp
    · intro p; rfl
  · intro w k
    rw [dirac_gcyl]
    by_cases h : x ∈ gcyl w
    · have hf := (mem_gcyl_iff_find x d w).1 h
      have hq : (bif Nat.find (pfx_ex x d w) == w.length then 2 ^ k else 0) = 2 ^ k := by
        simp [hf]
      simp only [hq, if_pos h]
      rw [show ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k = 1 by push_cast; exact div_self (by positivity),
        sub_self, abs_zero]
      positivity
    · have hf : Nat.find (pfx_ex x d w) ≠ w.length := fun e => h ((mem_gcyl_iff_find x d w).2 e)
      have hq : (bif Nat.find (pfx_ex x d w) == w.length then 2 ^ k else 0) = 0 := by
        rw [show (Nat.find (pfx_ex x d w) == w.length) = false from beq_eq_false_iff_ne.2 hf]
        rfl
      simp only [hq, if_neg h]
      simp only [Nat.cast_zero, zero_div, sub_zero, abs_zero]
      positivity

theorem ci_cantor (y : ℕ → Bool) : ComputableIn {cantorOracle y} y := by
  have h : ComputableIn {cantorOracle y} (fun n => if y n then (1 : ℕ) else 0) :=
    RecursiveIn.oracle _ (Set.mem_singleton _)
  refine ci_congr (ci_comp1 (f := fun m : ℕ => m == 1)
    (Primrec.beq.comp Primrec.id (Primrec.const 1)).to_comp h) ?_
  intro n
  cases hn : y n <;> simp [hn]

theorem ci_baire (x : ℕ → ℕ) : ComputableIn {baireOracle x} x :=
  RecursiveIn.oracle _ (Set.mem_singleton _)

/-! ## the embedding of Baire space into Cantor space -/

theorem aux_zero_succ (x : ℕ → ℕ) (k p : ℕ) :
    baireToCantorAux x k 0 (p + 1) = baireToCantorAux x (k + 1) (x (k + 1)) p := rfl

theorem aux_succ_succ (x : ℕ → ℕ) (k r p : ℕ) :
    baireToCantorAux x k (r + 1) (p + 1) = baireToCantorAux x k r p := rfl

theorem aux_congr (p : ℕ) : ∀ (k r : ℕ) (x x' : ℕ → ℕ), (∀ i, k < i → x i = x' i) →
    baireToCantorAux x k r p = baireToCantorAux x' k r p := by
  induction p with
  | zero => intro k r x x' _; cases r <;> rfl
  | succ p ih =>
    intro k r x x' h
    cases r with
    | zero =>
      rw [aux_zero_succ, aux_zero_succ, h (k + 1) (Nat.lt_succ_self k)]
      exact ih (k + 1) _ x x' (fun i hi => h i (by omega))
    | succ r => rw [aux_succ_succ, aux_succ_succ]; exact ih k r x x' h

theorem aux_shift (p : ℕ) : ∀ (k r : ℕ) (x : ℕ → ℕ),
    baireToCantorAux x (k + 1) r p = baireToCantorAux (fun i => x (i + 1)) k r p := by
  induction p with
  | zero => intro k r x; cases r <;> rfl
  | succ p ih =>
    intro k r x
    cases r with
    | zero => rw [aux_zero_succ, aux_zero_succ]; exact ih (k + 1) _ x
    | succ r => rw [aux_succ_succ, aux_succ_succ]; exact ih k r x

theorem aux_peel (x : ℕ → ℕ) (k : ℕ) : ∀ r p,
    baireToCantorAux x k r (r + 1 + p) = baireToCantorAux x (k + 1) (x (k + 1)) p := by
  intro r; induction r with
  | zero => intro p; rw [Nat.zero_add, Nat.add_comm 1 p]; exact aux_zero_succ x k p
  | succ r ih =>
    intro p
    rw [show r + 1 + 1 + p = (r + 1 + p) + 1 by omega, aux_succ_succ]
    exact ih p

theorem aux_lt (x : ℕ → ℕ) (k : ℕ) : ∀ r i, i < r → baireToCantorAux x k r i = true := by
  intro r; induction r with
  | zero => intro i h; exact absurd h (Nat.not_lt_zero _)
  | succ r ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => rw [aux_succ_succ]; exact ih i (by omega)

theorem aux_eq (x : ℕ → ℕ) (k : ℕ) : ∀ r, baireToCantorAux x k r r = false := by
  intro r; induction r with
  | zero => rfl
  | succ r ih => rw [aux_succ_succ]; exact ih

def off (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => off x k + x k + 1

theorem b2c_off (x : ℕ → ℕ) : ∀ k p,
    baireToCantor x (off x k + p) = baireToCantorAux x k (x k) p := by
  intro k; induction k with
  | zero => intro p; show baireToCantor x (0 + p) = _; rw [Nat.zero_add]; rfl
  | succ k ih =>
    intro p
    rw [show off x (k + 1) + p = off x k + (x k + 1 + p) by simp only [off]; omega, ih, aux_peel]

theorem b2c_lt (x : ℕ → ℕ) (k j : ℕ) (h : j < x k) : baireToCantor x (off x k + j) = true := by
  rw [b2c_off]; exact aux_lt x k _ _ h

theorem b2c_end (x : ℕ → ℕ) (k : ℕ) : baireToCantor x (off x k + x k) = false := by
  rw [b2c_off]; exact aux_eq x k _

theorem off_ge (x : ℕ → ℕ) : ∀ k, k ≤ off x k := by
  intro k; induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => simp only [off]; omega

theorem blk_eq (x x' : ℕ → ℕ) (h : baireToCantor x = baireToCantor x') (k : ℕ)
    (ho : off x k = off x' k) : x k = x' k := by
  rcases lt_trichotomy (x k) (x' k) with hl | he | hg
  · have h1 := b2c_end x k
    have h2 := b2c_lt x' k (x k) hl
    rw [h, ho] at h1
    rw [h1] at h2
    exact absurd h2 Bool.false_ne_true
  · exact he
  · have h1 := b2c_end x' k
    have h2 := b2c_lt x k (x' k) hg
    rw [h, ho] at h2
    rw [h1] at h2
    exact absurd h2 Bool.false_ne_true

theorem b2c_inj : Function.Injective baireToCantor := by
  intro x x' h
  have key : ∀ k, off x k = off x' k ∧ x k = x' k := by
    intro k; induction k with
    | zero => exact ⟨rfl, blk_eq x x' h 0 rfl⟩
    | succ k ih =>
      obtain ⟨ho, hx⟩ := ih
      have ho' : off x (k + 1) = off x' (k + 1) := by simp only [off]; rw [ho, hx]
      exact ⟨ho', blk_eq x x' h (k + 1) ho'⟩
  funext k; exact (key k).2

theorem aux_meas (p : ℕ) : ∀ k r, Measurable (fun x : ℕ → ℕ => baireToCantorAux x k r p) := by
  induction p with
  | zero => intro k r; cases r <;> exact measurable_const
  | succ p ih =>
    intro k r
    cases r with
    | zero =>
      have h2 : Measurable (fun q : (ℕ → ℕ) × ℕ => baireToCantorAux q.1 (k + 1) q.2 p) :=
        measurable_from_prod_countable_left (fun r => ih (k + 1) r)
      exact h2.comp (measurable_id.prodMk (measurable_pi_apply (k + 1)))
    | succ r => exact ih k r

theorem b2c_meas : Measurable baireToCantor := by
  refine measurable_pi_lambda _ (fun n => ?_)
  have h2 : Measurable (fun q : (ℕ → ℕ) × ℕ => baireToCantorAux q.1 0 q.2 n) :=
    measurable_from_prod_countable_left (fun r => aux_meas n 0 r)
  exact h2.comp (measurable_id.prodMk (measurable_pi_apply 0))

def PreP : List Bool → (ℕ → ℕ) → Prop
  | [], _ => True
  | true :: w, y => 1 ≤ y 0 ∧ PreP w (Function.update y 0 (y 0 - 1))
  | false :: w, y => y 0 = 0 ∧ PreP w (fun i => y (i + 1))

theorem shift_update (y : ℕ → ℕ) (c : ℕ) :
    (fun i => Function.update y 0 c (i + 1)) = fun i => y (i + 1) :=
  funext fun i => Function.update_of_ne (Nat.succ_ne_zero i) _ _

theorem b2c_cyl : ∀ (w : List Bool) (y : ℕ → ℕ), baireToCantor y ∈ gcyl w ↔ PreP w y := by
  intro w
  induction w with
  | nil => intro y; simp only [PreP, iff_true]; exact mem_gcyl_nil _
  | cons b w ih =>
    intro y
    rw [mem_gcyl_cons]
    cases b with
    | true =>
      simp only [PreP]
      rcases h0 : y 0 with _ | r
      · have e1 : baireToCantor y 0 = false := by
          show baireToCantorAux y 0 (y 0) 0 = false; rw [h0]; rfl
        simp [e1]
      · have e1 : baireToCantor y 0 = true := by
          show baireToCantorAux y 0 (y 0) 0 = true; rw [h0]; rfl
        have e2 : (fun i => baireToCantor y (i + 1)) =
            baireToCantor (Function.update y 0 r) := by
          funext i
          show baireToCantorAux y 0 (y 0) (i + 1) =
            baireToCantorAux (Function.update y 0 r) 0 (Function.update y 0 r 0) i
          rw [h0, aux_succ_succ, Function.update_self]
          exact aux_congr i 0 r y _ (fun j hj => (Function.update_of_ne (by omega) _ _).symm)
        rw [e1, e2, ih]
        simp
    | false =>
      simp only [PreP]
      rcases h0 : y 0 with _ | r
      · have e1 : baireToCantor y 0 = false := by
          show baireToCantorAux y 0 (y 0) 0 = false; rw [h0]; rfl
        have e2 : (fun i => baireToCantor y (i + 1)) = baireToCantor (fun i => y (i + 1)) := by
          funext i
          show baireToCantorAux y 0 (y 0) (i + 1) =
            baireToCantorAux (fun i => y (i + 1)) 0 (y (0 + 1)) i
          rw [h0, aux_zero_succ]
          exact aux_shift i 0 _ y
        rw [e1, e2, ih]
        simp
      · have e1 : baireToCantor y 0 = true := by
          show baireToCantorAux y 0 (y 0) 0 = true; rw [h0]; rfl
        simp [e1]

def pullList (w : List Bool) (j : ℕ) : List ℕ :=
  w.foldr (fun b L => bif b then L.modifyHead Nat.succ else 0 :: L) [j]

theorem pullList_cons (b : Bool) (w : List Bool) (j : ℕ) :
    pullList (b :: w) j = bif b then (pullList w j).modifyHead Nat.succ else 0 :: pullList w j :=
  rfl

theorem pullList_form : ∀ (w : List Bool) (j : ℕ), ∃ h T, pullList w j = h :: T
  | [], j => ⟨j, [], rfl⟩
  | true :: w, j => by
    obtain ⟨h, T, e⟩ := pullList_form w j
    exact ⟨h.succ, T, by rw [pullList_cons, e]; rfl⟩
  | false :: w, j => ⟨0, pullList w j, rfl⟩

theorem preP_iff : ∀ (w : List Bool) (y : ℕ → ℕ), PreP w y ↔ ∃ j, y ∈ gcyl (pullList w j) := by
  intro w; induction w with
  | nil =>
    intro y; simp only [PreP, true_iff]
    exact ⟨y 0, (mem_gcyl_cons _ _ _).2 ⟨rfl, mem_gcyl_nil _⟩⟩
  | cons b w ih =>
    intro y
    cases b with
    | true =>
      simp only [PreP]
      rw [ih]
      constructor
      · rintro ⟨h1, j, hj⟩
        obtain ⟨h, T, e⟩ := pullList_form w j
        rw [e, mem_gcyl_cons, Function.update_self, shift_update] at hj
        obtain ⟨hj1, hj2⟩ := hj
        refine ⟨j, ?_⟩
        rw [pullList_cons, e]
        show y ∈ gcyl (h.succ :: T)
        rw [mem_gcyl_cons]
        exact ⟨by omega, hj2⟩
      · rintro ⟨j, hj⟩
        obtain ⟨h, T, e⟩ := pullList_form w j
        rw [pullList_cons, e] at hj
        change y ∈ gcyl (h.succ :: T) at hj
        rw [mem_gcyl_cons] at hj
        obtain ⟨hj1, hj2⟩ := hj
        refine ⟨by omega, j, ?_⟩
        rw [e, mem_gcyl_cons, Function.update_self, shift_update]
        exact ⟨by omega, hj2⟩
    | false =>
      simp only [PreP]
      rw [ih]
      constructor
      · rintro ⟨h0, j, hj⟩
        refine ⟨j, ?_⟩
        rw [pullList_cons]
        change y ∈ gcyl (0 :: pullList w j)
        exact (mem_gcyl_cons _ _ _).2 ⟨h0, hj⟩
      · rintro ⟨j, hj⟩
        rw [pullList_cons] at hj
        change y ∈ gcyl (0 :: pullList w j) at hj
        obtain ⟨h0, hj⟩ := (mem_gcyl_cons _ _ _).1 hj
        exact ⟨h0, j, hj⟩

theorem b2c_pre (w : List Bool) : baireToCantor ⁻¹' cantorCyl w =
    ⋃ k : ℕ, (match (some (pullList w k) : Option (List ℕ)) with
      | some u => baireCyl u
      | none => ∅) := by
  ext y
  rw [Set.mem_preimage, Set.mem_iUnion]
  exact (b2c_cyl w y).trans (preP_iff w y)

theorem pull_comp :
    Computable (fun p : List Bool × ℕ => (some (pullList p.1 p.2) : Option (List ℕ))) := by
  have h : Primrec (fun p : List Bool × ℕ => pullList p.1 p.2) := by
    refine (Primrec.list_foldr (f := fun p : List Bool × ℕ => p.1) (g := fun p => [p.2])
      (h := fun _ (q : Bool × List ℕ) => bif q.1 then q.2.modifyHead Nat.succ else 0 :: q.2)
      Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) ?_).of_eq fun p => rfl
    exact Primrec.cond (Primrec.fst.comp Primrec.snd)
      ((Primrec.list_modifyHead Primrec.succ).comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.option_some.comp h).to_comp

/-! ## pushforward of random points -/

def pullE (e : ℕ × ℕ → Option (List Bool)) (pull : List Bool × ℕ → Option (List ℕ))
    (p : ℕ × ℕ) : Option (List ℕ) :=
  bif (e (p.1, p.2.unpair.1)).isSome then pull ((e (p.1, p.2.unpair.1)).getD [], p.2.unpair.2)
  else none

theorem ci_pullE {O : Set (ℕ →. ℕ)} {e : ℕ × ℕ → Option (List Bool)}
    {pull : List Bool × ℕ → Option (List ℕ)}
    (he : ComputableIn O e) (hpull : ComputableIn O pull) : ComputableIn O (pullE e pull) := by
  have hA : ComputableIn O (fun p : ℕ × ℕ => e (p.1, p.2.unpair.1)) :=
    ci_comp he (ci_of (Computable.pair Computable.fst
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))))
  have hB : ComputableIn O (fun p : ℕ × ℕ => pull ((e (p.1, p.2.unpair.1)).getD [], p.2.unpair.2)) :=
    ci_comp hpull (ci_pair
      (ci_comp1 ((Primrec.option_getD.comp Primrec.id (Primrec.const [])).to_comp) hA)
      (ci_of (Computable.snd.comp (Computable.unpair.comp Computable.snd))))
  refine ci_congr (ci_comp₂ (f := fun (o : Option (List Bool)) (r : Option (List ℕ)) =>
    bif o.isSome then r else none)
    (Primrec.cond (Primrec.option_isSome.comp Primrec.fst) Primrec.snd
      (Primrec.const none)).to_comp hA hB) ?_
  intro p; rfl

theorem push_random (F : (ℕ → ℕ) → (ℕ → Bool)) (μ : Measure (ℕ → ℕ)) (O : Set (ℕ →. ℕ))
    (hF : Measurable F) (pull : List Bool × ℕ → Option (List ℕ)) (hpull : ComputableIn O pull)
    (hpre : ∀ w, F ⁻¹' cantorCyl w =
      ⋃ k : ℕ, match pull (w, k) with | some u => baireCyl u | none => ∅)
    (x : ℕ → ℕ) (hx : IsMLRandom baireCyl O μ x) :
    IsMLRandom cantorCyl O (Measure.map F μ) (F x) := by
  intro U hU hFx
  obtain ⟨e, he, hUe, hμ⟩ := hU
  have hset : ∀ n, F ⁻¹' U n = enumOpen baireCyl (pullE e pull) n := by
    intro n; ext y
    rw [Set.mem_preimage, hUe n, mem_enumOpen, mem_enumOpen]
    constructor
    · rintro ⟨k, w, hk, hw⟩
      have : y ∈ F ⁻¹' cantorCyl w := hw
      rw [hpre w, Set.mem_iUnion] at this
      obtain ⟨j, hj⟩ := this
      rcases hp : pull (w, j) with _ | u
      · rw [hp] at hj; exact absurd hj (Set.notMem_empty y)
      · rw [hp] at hj
        refine ⟨Nat.pair k j, u, ?_, hj⟩
        simp [pullE, hk, hp]
    · rintro ⟨m, u, hm, hu⟩
      simp only [pullE] at hm
      rcases hk : e (n, m.unpair.1) with _ | w
      · rw [hk] at hm; simp at hm
      · rw [hk] at hm
        simp only [Option.isSome_some, cond_true, Option.getD_some] at hm
        refine ⟨m.unpair.1, w, hk, ?_⟩
        show y ∈ F ⁻¹' cantorCyl w
        rw [hpre w, Set.mem_iUnion]
        exact ⟨m.unpair.2, by rw [hm]; exact hu⟩
  refine hx (fun n => F ⁻¹' U n) ⟨pullE e pull, ci_pullE he hpull, hset, fun n => ?_⟩
    (Set.mem_iInter.2 fun n => Set.mem_iInter.1 hFx n)
  have hUm : MeasurableSet (U n) := by rw [hUe n]; exact enumOpen_meas e n
  rw [← Measure.map_apply hF hUm]
  exact hμ n

/-! ## Turing equivalence -/

def stepF (x : ℕ → ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  bif s.2 == 0 then (s.1 + 1, x (s.1 + 1)) else (s.1, s.2 - 1)

theorem aux_iter (x : ℕ → ℕ) : ∀ p k r,
    baireToCantorAux x k r p = !(((stepF x)^[p] (k, r)).2 == 0) := by
  intro p; induction p with
  | zero => intro k r; cases r <;> rfl
  | succ p ih =>
    intro k r
    rw [Function.iterate_succ_apply]
    cases r with
    | zero =>
      have hs : stepF x (k, 0) = (k + 1, x (k + 1)) := by simp [stepF]
      rw [aux_zero_succ, hs]; exact ih (k + 1) (x (k + 1))
    | succ r =>
      have hs : stepF x (k, r + 1) = (k, r) := by simp [stepF]
      rw [aux_succ_succ, hs]; exact ih k r

theorem rec_eq_iter {σ : Type*} (f : σ → σ) (s : σ) (n : ℕ) :
    Nat.rec (motive := fun _ => σ) s (fun _ IH => f IH) n = f^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

theorem tr1 (x : ℕ → ℕ) :
    ComputableIn {baireOracle x} (fun n => if baireToCantor x n then (1 : ℕ) else 0) := by
  have hx := ci_baire x
  have hstep : ComputableIn {baireOracle x} (stepF x) := by
    have h1 : ComputableIn {baireOracle x} (fun s : ℕ × ℕ => x (s.1 + 1)) :=
      ci_comp hx (ci_of (Primrec.succ.comp Primrec.fst).to_comp)
    refine ci_congr (ci_comp₂ (f := fun (s : ℕ × ℕ) (v : ℕ) =>
      bif s.2 == 0 then (s.1 + 1, v) else (s.1, s.2 - 1)) ?_ (ci_of Computable.id) h1) ?_
    · exact (Primrec.cond (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
        (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))).to_comp
    · intro s; rfl
  have hrec : ComputableIn {baireOracle x}
      (fun n => Nat.rec (motive := fun _ => ℕ × ℕ) (0, x 0) (fun _ IH => stepF x IH) n) :=
    ci_nat_rec (f := fun n => n) (g := fun _ => (0, x 0)) (h := fun _ q => stepF x q.2)
      (ci_of Computable.id) (ComputableIn.const _)
      (ci_comp hstep (ci_of (Computable.snd.comp Computable.snd)))
  refine ci_congr (ci_comp1 (f := fun s : ℕ × ℕ => bif s.2 == 0 then 0 else 1)
    (Primrec.cond (Primrec.beq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.const 1)).to_comp hrec) ?_
  intro n
  rw [rec_eq_iter]
  show _ = if baireToCantorAux x 0 (x 0) n then 1 else 0
  rw [aux_iter]
  cases ((stepF x)^[n] (0, x 0)).2 == 0 <;> rfl

theorem b2c_zero_ex (x : ℕ → ℕ) (o : ℕ) : ∃ j, (!baireToCantor x (o + j)) = true := by
  refine ⟨off x o + x o - o, ?_⟩
  have h := off_ge x o
  rw [show o + (off x o + x o - o) = off x o + x o by omega, b2c_end]; rfl

def NFx (x : ℕ → ℕ) (o : ℕ) : ℕ := Nat.find (b2c_zero_ex x o)

theorem nf_off (x : ℕ → ℕ) (k : ℕ) : NFx x (off x k) = x k := by
  unfold NFx
  rw [Nat.find_eq_iff]
  refine ⟨by rw [b2c_end]; rfl, fun n hn => by rw [b2c_lt x k n hn]; decide⟩

theorem rec_off (x : ℕ → ℕ) (k : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun _ o => o + NFx x o + 1) k = off x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (Nat.rec (motive := fun _ => ℕ) 0 (fun _ o => o + NFx x o + 1) k) +
      NFx x (Nat.rec (motive := fun _ => ℕ) 0 (fun _ o => o + NFx x o + 1) k) + 1 = off x (k + 1)
    rw [ih, nf_off]; rfl

theorem tr2 (x : ℕ → ℕ) : ComputableIn {cantorOracle (baireToCantor x)} x := by
  have hy := ci_cantor (baireToCantor x)
  have hp : ComputableIn {cantorOracle (baireToCantor x)}
      (fun q : ℕ × ℕ => !(baireToCantor x (q.1 + q.2))) :=
    ci_comp1 Primrec.not.to_comp (ci_comp hy (ci_of (Primrec.nat_add.comp Primrec.fst
      Primrec.snd).to_comp))
  have hNF : ComputableIn {cantorOracle (baireToCantor x)} (NFx x) :=
    ci_find (p := fun o j => !(baireToCantor x (o + j))) hp (b2c_zero_ex x)
  have hoff : ComputableIn {cantorOracle (baireToCantor x)}
      (fun k => Nat.rec (motive := fun _ => ℕ) 0 (fun _ o => o + NFx x o + 1) k) :=
    ci_nat_rec (f := fun n => n) (g := fun _ => 0) (h := fun _ q => q.2 + NFx x q.2 + 1)
      (ci_of Computable.id) (ComputableIn.const _)
      (ci_comp1 (f := fun v : ℕ × ℕ => v.1 + v.2 + 1)
        (Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to_comp
        (ci_pair (ci_of (Computable.snd.comp Computable.snd))
          (ci_comp hNF (ci_of (Computable.snd.comp Computable.snd)))))
  refine ci_congr (ci_comp hNF hoff) ?_
  intro k
  rw [rec_off, nf_off]

/-! ## sigma-finite measures -/

theorem sigma_prob (μ : Measure (ℕ → ℕ)) (hσ : SigmaFinite μ) (hμ : μ ≠ 0) :
    ∃ μ' : Measure (ℕ → ℕ),
      IsProbabilityMeasure μ' ∧ μ ≪ μ' ∧ μ' ≪ μ ∧ (∀ x, 0 < μ {x} ↔ 0 < μ' {x}) := by
  haveI := hσ
  haveI : NeZero μ := ⟨hμ⟩
  refine ⟨μ.toFinite, inferInstance, absolutelyContinuous_toFinite μ, ?_, ?_⟩
  · intro s hs; exact toFinite_apply_eq_zero_iff.2 hs
  · intro x; simp only [pos_iff_ne_zero, ne_eq, toFinite_apply_eq_zero_iff]

/-! ## atoms of computable measures are computable -/

theorem approx_mul {Q A : ℝ} {k : ℕ} (h : |Q / (2 : ℝ) ^ k - A| ≤ (2⁻¹ : ℝ) ^ k) :
    Q ≤ A * 2 ^ k + 1 ∧ A * 2 ^ k ≤ Q + 1 := by
  have hP : (0 : ℝ) < 2 ^ k := by positivity
  rw [inv_pow, abs_sub_le_iff] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hP.le
    rw [sub_mul, div_mul_cancel₀ _ hP.ne', inv_mul_cancel₀ hP.ne'] at this
    linarith
  · have := mul_le_mul_of_nonneg_right h2 hP.le
    rw [sub_mul, div_mul_cancel₀ _ hP.ne', inv_mul_cancel₀ hP.ne'] at this
    linarith

def preL (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

theorem preL_length (x : ℕ → Bool) (n : ℕ) : (preL x n).length = n := by simp [preL]

theorem mem_preL (x y : ℕ → Bool) (n : ℕ) : y ∈ gcyl (preL x n) ↔ ∀ i < n, y i = x i := by
  simp only [gcyl, Set.mem_setOf_eq]
  constructor
  · intro h i hi
    have := h ⟨i, by simpa [preL] using hi⟩
    simpa [preL] using this
  · intro h i
    have hi : i.1 < n := by simpa [preL] using i.2
    simpa [preL] using h i.1 hi

theorem take_preL (x : ℕ → Bool) {n m : ℕ} (h : n ≤ m) : (preL x m).take n = preL x n := by
  apply List.ext_getElem
  · simp [preL]; omega
  · intro i h1 h2
    simp [preL]

def Tst (N rn d : ℕ) (pN : List Bool) (n : ℕ) (p : List Bool × ℕ) (v : ℕ) : Bool :=
  decide (N + n + 1 ≤ p.1.length) && decide (p.1.take N = pN) && decide (rn * 2 ^ p.2 + d < v * d)

theorem tst_prim (N rn d : ℕ) (pN : List Bool) {α : Type*} [Primcodable α] {fn : α → ℕ}
    {fp : α → List Bool × ℕ} {fv : α → ℕ} (hn : Primrec fn) (hp : Primrec fp) (hv : Primrec fv) :
    Primrec (fun a => Tst N rn d pN (fn a) (fp a) (fv a)) :=
  Primrec.and.comp (Primrec.and.comp
    (Primrec.nat_le.decide.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const N) hn)
      (Primrec.const 1)) (Primrec.list_length.comp (Primrec.fst.comp hp)))
    (Primrec.eq.decide.comp (Primrec.list_take.comp (Primrec.const N) (Primrec.fst.comp hp))
      (Primrec.const pN)))
    (Primrec.nat_lt.decide.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const rn)
      (hpow.comp (Primrec.const 2) (Primrec.snd.comp hp))) (Primrec.const d))
      (Primrec.nat_mul.comp hv (Primrec.const d)))

def Srch (q : List Bool × ℕ → ℕ) (N rn d : ℕ) (pN : List Bool) (n j : ℕ) : Bool :=
  bif (decode (α := List Bool × ℕ) j).isSome then
    Tst N rn d pN n ((decode (α := List Bool × ℕ) j).getD ([], 0))
      (q ((decode (α := List Bool × ℕ) j).getD ([], 0)))
  else false

theorem atom_computable (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (x : ℕ → Bool)
    (hc : IsComputableMeasure cantorCyl ∅ μ) (hx : 0 < μ {x}) : Computable x := by
  obtain ⟨q, hq, happ⟩ := hc
  have happ' : ∀ w k, |(q (w, k) : ℝ) / (2 : ℝ) ^ k - (μ (gcyl w)).toReal| ≤ (2⁻¹ : ℝ) ^ k :=
    happ
  have hanti : Antitone (fun n => gcyl (preL x n)) := by
    intro m n hmn y hy
    rw [mem_preL] at hy ⊢
    intro i hi; exact hy i (by omega)
  have hinter : (⋂ n, gcyl (preL x n)) = {x} := by
    ext y; simp only [Set.mem_iInter, Set.mem_singleton_iff, mem_preL]
    constructor
    · intro h; funext i; exact h (i + 1) i (Nat.lt_succ_self i)
    · rintro rfl n i _; rfl
  have htend : Filter.Tendsto (fun n => μ (gcyl (preL x n))) Filter.atTop (nhds (μ {x})) := by
    have := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (gcyl_meas (preL x n)).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hinter] at this
    exact this
  have htendR : Filter.Tendsto (fun n => (μ (gcyl (preL x n))).toReal) Filter.atTop
      (nhds (μ {x}).toReal) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ {x})).comp htend
  set a := (μ {x}).toReal with ha_def
  have ha : 0 < a := ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  have hxle : ∀ n, a ≤ (μ (gcyl (preL x n))).toReal := fun n =>
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Set.singleton_subset_iff.2 ((mem_preL x x n).2 fun _ _ => rfl)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (htendR.eventually (gt_mem_nhds (by linarith : a < 2 * a)))
  set b := (μ (gcyl (preL x N))).toReal with hb_def
  have hbN : b < 2 * a := hN N le_rfl
  have hab : a ≤ b := hxle N
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / (2 * a - b))
  have hd' : 1 < (d : ℝ) * (2 * a - b) := by
    rw [div_lt_iff₀ (by linarith)] at hd; linarith
  have hdpos : (0 : ℝ) < d := by
    by_contra hc0; push_neg at hc0
    have : (d : ℝ) * (2 * a - b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 (by linarith)
    linarith
  set rn := ⌊(b - a) * d⌋₊ + 1 with hrn
  have hfl1 : (b - a) * d < rn := by
    rw [hrn]; push_cast; exact Nat.lt_floor_add_one _
  have hfl2 : (rn : ℝ) ≤ (b - a) * d + 1 := by
    rw [hrn]; push_cast
    have := Nat.floor_le (a := (b - a) * (d : ℝ)) (mul_nonneg (by linarith) hdpos.le)
    linarith
  have hgap : 0 < a * d - rn := by nlinarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (2 * (d : ℝ) / (a * d - rn)) (by norm_num : (1 : ℝ) < 2)
  have hK' : 2 * (d : ℝ) < (a * d - rn) * 2 ^ K := by
    rw [div_lt_iff₀ hgap] at hK; linarith
  -- soundness of the test
  have sound : ∀ (n : ℕ) (p : List Bool × ℕ), Tst N rn d (preL x N) n p (q p) = true →
      n < p.1.length ∧ p.1.getD n false = x n := by
    intro n p hT
    obtain ⟨w, k⟩ := p
    simp only [Tst, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨⟨hlen, htake⟩, hlt⟩ := hT
    have hn : n < w.length := by omega
    refine ⟨hn, ?_⟩
    by_contra hne
    set M := w.length with hM
    have hsub1 : gcyl w ⊆ gcyl (preL x N) := by
      intro y hy
      rw [mem_preL]
      intro j hj
      have hjw : j < w.length := by omega
      have h1 : y j = w[j] := hy ⟨j, hjw⟩
      have h3 := List.getElem_of_eq htake (i := j) (by simp; omega)
      have h4 : w[j] = x j := by simpa [preL] using h3
      rw [h1, h4]
    -- w is a prefix of x
    have hpre : ∀ i < M, w.getD i false = x i := by
      by_contra hne2
      push_neg at hne2
      obtain ⟨i, hi, hwi⟩ := hne2
      have hdisj : Disjoint (gcyl w) (gcyl (preL x M)) := by
        rw [Set.disjoint_left]
        intro y hy hy'
        have h1 : y i = w[i] := hy ⟨i, hi⟩
        have h2 : y i = x i := (mem_preL x y M).1 hy' i hi
        exact hwi (by rw [List.getD_eq_getElem (l := w) (d := false) hi, ← h1, h2])
      have hunion : μ (gcyl w) + μ (gcyl (preL x M)) ≤ μ (gcyl (preL x N)) := by
        rw [← measure_union hdisj (gcyl_meas _)]
        exact measure_mono (Set.union_subset hsub1 (hanti (by omega : N ≤ M)))
      have hR : (μ (gcyl w)).toReal + (μ (gcyl (preL x M))).toReal ≤ b := by
        have := ENNReal.toReal_mono (measure_ne_top μ _) hunion
        rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at this
      have hxM := hxle M
      have hap := (approx_mul (happ' w k)).1
      have hqk : (rn : ℝ) * 2 ^ k + d < (q (w, k) : ℝ) * d := by exact_mod_cast hlt
      have hP : (0 : ℝ) < 2 ^ k := by positivity
      have e1 := mul_le_mul_of_nonneg_right hap hdpos.le
      have e2 := mul_lt_mul_of_pos_right hfl1 hP
      have e3 : ((μ (gcyl w)).toReal + a) * (2 ^ k * d) ≤ b * (2 ^ k * d) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    exact hne (hpre n hn)
  -- completeness
  have hex : ∀ n, ∃ j, Srch q N rn d (preL x N) n j = true := by
    intro n
    refine ⟨encode (preL x (N + n + 1), K), ?_⟩
    simp only [Srch, encodek, Option.isSome_some, cond_true, Option.getD_some]
    simp only [Tst, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by rw [preL_length], take_preL x (by omega)⟩, ?_⟩
    have hap := (approx_mul (happ' (preL x (N + n + 1)) K)).2
    have hA := hxle (N + n + 1)
    have hP : (0 : ℝ) < 2 ^ K := by positivity
    have e1 := mul_le_mul_of_nonneg_right hap hdpos.le
    have e2 := mul_le_mul_of_nonneg_right hA (le_of_lt (mul_pos hP hdpos))
    have : (rn : ℝ) * 2 ^ K + d < (q (preL x (N + n + 1), K) : ℝ) * d := by nlinarith
    exact_mod_cast this
  -- computability
  have hS : ComputableIn ∅ (fun z : ℕ × ℕ => Srch q N rn d (preL x N) z.1 z.2) := by
    have hD : ComputableIn ∅ (fun z : ℕ × ℕ => (decode (α := List Bool × ℕ) z.2).getD ([], 0)) :=
      ci_of (Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd)
        (Primrec.const ([], 0))).to_comp
    refine ci_congr (ci_comp₂ (f := fun (z : ℕ × ℕ) (v : ℕ) =>
      bif (decode (α := List Bool × ℕ) z.2).isSome then
        Tst N rn d (preL x N) z.1 ((decode (α := List Bool × ℕ) z.2).getD ([], 0)) v else false)
      ?_ (ci_of Computable.id) (ci_comp hq hD)) ?_
    · exact (Primrec.cond (Primrec.option_isSome.comp
        (Primrec.decode.comp (Primrec.snd.comp Primrec.fst)))
        (tst_prim N rn d (preL x N) (Primrec.fst.comp Primrec.fst)
          (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.const ([], 0))) Primrec.snd) (Primrec.const false)).to_comp
    · intro z; rfl
  have hF := ci_find (p := fun n j => Srch q N rn d (preL x N) n j) hS hex
  have hout : ComputableIn ∅ (fun n =>
      ((decode (α := List Bool × ℕ) (Nat.find (hex n))).getD ([], 0)).1.getD n false) :=
    ci_comp₂ (f := fun (n j : ℕ) => ((decode (α := List Bool × ℕ) j).getD ([], 0)).1.getD n false)
      ((Primrec.list_getD false).comp (Primrec.fst.comp (Primrec.option_getD.comp
        (Primrec.decode.comp Primrec.snd) (Primrec.const ([], 0)))) Primrec.fst).to_comp
      (ci_of Computable.id) hF
  have hxc : ComputableIn ∅ x := by
    refine ci_congr hout ?_
    intro n
    have hs : Srch q N rn d (preL x N) n (Nat.find (hex n)) = true := Nat.find_spec (hex n)
    generalize Nat.find (hex n) = j at hs ⊢
    simp only [Srch] at hs
    rcases hd : decode (α := List Bool × ℕ) j with _ | p
    · rw [hd] at hs; simp at hs
    · rw [hd] at hs
      simp only [Option.isSome_some, cond_true, Option.getD_some] at hs
      simp only [hd, Option.getD_some]
      exact (sound n p hs).2
  exact recursiveIn_empty_iff.mp hxc

/-! ## pushforward of computable measures -/

theorem pullList_prim : Primrec (fun p : List Bool × ℕ => pullList p.1 p.2) :=
  (Primrec.list_foldr (f := fun p : List Bool × ℕ => p.1) (g := fun p => [p.2])
    (h := fun _ (q : Bool × List ℕ) => bif q.1 then q.2.modifyHead Nat.succ else 0 :: q.2)
    Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      ((Primrec.list_modifyHead Primrec.succ).comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.const 0) (Primrec.snd.comp Primrec.snd)))).of_eq
    fun p => rfl

theorem pl_form : ∀ w : List Bool, ∃ (bs : List ℕ) (t : ℕ), ∀ j, pullList w j = bs ++ [t + j]
  | [] => ⟨[], 0, fun j => by simp [pullList]⟩
  | true :: w => by
    obtain ⟨bs, t, h⟩ := pl_form w
    cases bs with
    | nil => exact ⟨[], t + 1, fun j => by rw [pullList_cons, h j]; simp; omega⟩
    | cons c T => exact ⟨c.succ :: T, t, fun j => by rw [pullList_cons, h j]; rfl⟩
  | false :: w => by
    obtain ⟨bs, t, h⟩ := pl_form w
    exact ⟨0 :: bs, t, fun j => by rw [pullList_cons, h j]; rfl⟩

def bsOf (w : List Bool) : List ℕ := (pullList w 0).take ((pullList w 0).length - 1)

def tOf (w : List Bool) : ℕ := (pullList w 0).getD ((pullList w 0).length - 1) 0

theorem pl_eq (w : List Bool) (j : ℕ) : pullList w j = bsOf w ++ [tOf w + j] := by
  obtain ⟨bs, t, h⟩ := pl_form w
  have h0 : pullList w 0 = bs ++ [t] := by simpa using h 0
  have e1 : bsOf w = bs := by
    rw [bsOf, h0, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.take_left' rfl]
  have e2 : tOf w = t := by
    rw [tOf, h0, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.getD_eq_getElem (l := bs ++ [t]) (d := 0) (by simp)]
    simp
  rw [h j, e1, e2]

theorem mem_gcyl_snoc {γ : Type*} : ∀ (u : List γ) (v : γ) (y : ℕ → γ),
    y ∈ gcyl (u ++ [v]) ↔ y ∈ gcyl u ∧ y u.length = v
  | [], v, y => by
    rw [List.nil_append, mem_gcyl_cons]
    exact ⟨fun h => ⟨mem_gcyl_nil _, h.1⟩, fun h => ⟨h.2, mem_gcyl_nil _⟩⟩
  | c :: u, v, y => by
    rw [List.cons_append, mem_gcyl_cons, mem_gcyl_cons, mem_gcyl_snoc u v]
    simp only [List.length_cons]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, h2⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, h2⟩

theorem pre_split (w : List Bool) :
    gcyl (bsOf w) = baireToCantor ⁻¹' cantorCyl w ∪
      ⋃ i ∈ Finset.range (tOf w), gcyl (bsOf w ++ [i]) := by
  ext y
  have hE : y ∈ baireToCantor ⁻¹' cantorCyl w ↔ y ∈ gcyl (bsOf w) ∧ tOf w ≤ y (bsOf w).length := by
    rw [Set.mem_preimage]
    refine ((b2c_cyl w y).trans (preP_iff w y)).trans ?_
    simp only [pl_eq, mem_gcyl_snoc]
    constructor
    · rintro ⟨j, h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨y (bsOf w).length - tOf w, h1, by omega⟩
  rw [Set.mem_union, hE, Set.mem_iUnion₂]
  simp only [Finset.mem_range, mem_gcyl_snoc]
  constructor
  · intro h
    by_cases ht : tOf w ≤ y (bsOf w).length
    · exact Or.inl ⟨h, ht⟩
    · exact Or.inr ⟨y (bsOf w).length, by omega, h, rfl⟩
  · rintro (⟨h, -⟩ | ⟨i, -, h, -⟩) <;> exact h

theorem rec_sum (F : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + F i) n = ∑ i ∈ Finset.range n, F i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

def sumRec (q : List ℕ × ℕ → ℕ) (a : List Bool × ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + q (bsOf a.1 ++ [i], a.2 + tOf a.1 + 2))
    (tOf a.1)

def qPush (q : List ℕ × ℕ → ℕ) (a : List Bool × ℕ) : ℕ :=
  (q (bsOf a.1, a.2 + tOf a.1 + 2) - sumRec q a + 2 ^ (tOf a.1 + 1)) / 2 ^ (tOf a.1 + 2)

theorem push_comp (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ] (O : Set (ℕ →. ℕ))
    (hc : IsComputableMeasure baireCyl O μ) :
    IsComputableMeasure cantorCyl O (Measure.map baireToCantor μ) := by
  obtain ⟨q, hq, happ⟩ := hc
  have happ' : ∀ u k, |(q (u, k) : ℝ) / (2 : ℝ) ^ k - (μ (gcyl u)).toReal| ≤ (2⁻¹ : ℝ) ^ k :=
    happ
  refine ⟨qPush q, ?_, ?_⟩
  · have hbs : Primrec (fun a : List Bool × ℕ => bsOf a.1) := by
      have h0 : Primrec (fun a : List Bool × ℕ => pullList a.1 0) :=
        pullList_prim.comp (Primrec.pair Primrec.fst (Primrec.const 0))
      exact (Primrec.list_take.comp (Primrec.nat_sub.comp (Primrec.list_length.comp h0)
        (Primrec.const 1)) h0).of_eq fun a => rfl
    have ht : Primrec (fun a : List Bool × ℕ => tOf a.1) := by
      have h0 : Primrec (fun a : List Bool × ℕ => pullList a.1 0) :=
        pullList_prim.comp (Primrec.pair Primrec.fst (Primrec.const 0))
      exact ((Primrec.list_getD 0).comp h0 (Primrec.nat_sub.comp (Primrec.list_length.comp h0)
        (Primrec.const 1))).of_eq fun a => rfl
    have hK : Primrec (fun a : List Bool × ℕ => a.2 + tOf a.1 + 2) :=
      Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd ht) (Primrec.const 2)
    have hA0 : ComputableIn O (fun a : List Bool × ℕ => q (bsOf a.1, a.2 + tOf a.1 + 2)) :=
      ci_comp hq (ci_of (Primrec.pair hbs hK).to_comp)
    have hsum : ComputableIn O (sumRec q) := by
      refine ci_congr (ci_nat_rec (f := fun a : List Bool × ℕ => tOf a.1) (g := fun _ => 0)
        (h := fun a z => z.2 + q (bsOf a.1 ++ [z.1], a.2 + tOf a.1 + 2)) (ci_of ht.to_comp)
        (ComputableIn.const 0) ?_) ?_
      · exact ci_comp₂ (f := fun (u v : ℕ) => u + v) Primrec.nat_add.to_comp
          (ci_of (Computable.snd.comp Computable.snd))
          (ci_comp hq (ci_of (Primrec.pair (Primrec.list_concat.comp (hbs.comp Primrec.fst)
            (Primrec.fst.comp Primrec.snd)) (hK.comp Primrec.fst)).to_comp))
      · intro a; rfl
    refine ci_congr (ci_comp₂ (f := fun (v : ℕ × ℕ) (a : List Bool × ℕ) =>
      (v.1 - v.2 + 2 ^ (tOf a.1 + 1)) / 2 ^ (tOf a.1 + 2)) ?_ (ci_pair hA0 hsum)
      (ci_of Computable.id)) ?_
    · exact (Primrec.nat_div.comp (Primrec.nat_add.comp (Primrec.nat_sub.comp
        (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
        (hpow.comp (Primrec.const 2) (Primrec.succ.comp (ht.comp Primrec.snd))))
        (hpow.comp (Primrec.const 2) (Primrec.nat_add.comp (ht.comp Primrec.snd)
          (Primrec.const 2)))).to_comp
    · intro a; rfl
  · intro w k
    rw [Measure.map_apply b2c_meas (show MeasurableSet (cantorCyl w) from gcyl_meas w)]
    -- the measure identity
    have hdisj : Disjoint (baireToCantor ⁻¹' cantorCyl w)
        (⋃ i ∈ Finset.range (tOf w), gcyl (bsOf w ++ [i])) := by
      rw [Set.disjoint_left]
      intro y hy hy'
      rw [Set.mem_iUnion₂] at hy'
      obtain ⟨i, hi, hyi⟩ := hy'
      have hE : baireToCantor y ∈ cantorCyl w := hy
      obtain ⟨j, hj⟩ := ((b2c_cyl w y).trans (preP_iff w y)).1 hE
      rw [pl_eq, mem_gcyl_snoc] at hj
      rw [mem_gcyl_snoc] at hyi
      rw [Finset.mem_range] at hi
      omega
    have hmU : MeasurableSet (⋃ i ∈ Finset.range (tOf w), gcyl (bsOf w ++ [i])) :=
      Finset.measurableSet_biUnion _ fun i _ => gcyl_meas _
    have hpd : (Finset.range (tOf w) : Set ℕ).PairwiseDisjoint
        (fun i => gcyl (bsOf w ++ [i])) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro y hy hy'
      rw [mem_gcyl_snoc] at hy hy'
      exact hij (hy.2.symm.trans hy'.2)
    have hmeas : μ (gcyl (bsOf w)) = μ (baireToCantor ⁻¹' cantorCyl w) +
        ∑ i ∈ Finset.range (tOf w), μ (gcyl (bsOf w ++ [i])) := by
      rw [← measure_biUnion_finset hpd (fun i _ => gcyl_meas _), ← measure_union hdisj hmU]
      exact congrArg μ (pre_split w)
    have hmR : (μ (gcyl (bsOf w))).toReal = (μ (baireToCantor ⁻¹' cantorCyl w)).toReal +
        ∑ i ∈ Finset.range (tOf w), (μ (gcyl (bsOf w ++ [i]))).toReal := by
      rw [hmeas, ENNReal.toReal_add (measure_ne_top _ _)
        (ENNReal.sum_ne_top.2 fun i _ => measure_ne_top _ _),
        ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    have hV0 : 0 ≤ (μ (baireToCantor ⁻¹' cantorCyl w)).toReal := ENNReal.toReal_nonneg
    have hsum_eq : sumRec q (w, k) =
        ∑ i ∈ Finset.range (tOf w), q (bsOf w ++ [i], k + tOf w + 2) := by
      rw [sumRec, rec_sum]
    have hq' : qPush q (w, k) = (q (bsOf w, k + tOf w + 2) -
        ∑ i ∈ Finset.range (tOf w), q (bsOf w ++ [i], k + tOf w + 2) + 2 ^ (tOf w + 1)) /
          2 ^ (tOf w + 2) := by
      rw [qPush, hsum_eq]
    have hA0 := approx_mul (happ' (bsOf w) (k + tOf w + 2))
    have hsumU : ((∑ i ∈ Finset.range (tOf w), q (bsOf w ++ [i], k + tOf w + 2) : ℕ) : ℝ) ≤
        (∑ i ∈ Finset.range (tOf w), (μ (gcyl (bsOf w ++ [i]))).toReal) *
          2 ^ (k + tOf w + 2) + tOf w := by
      rw [Nat.cast_sum, Finset.sum_mul]
      have := Finset.sum_le_sum (s := Finset.range (tOf w))
        fun i _ => (approx_mul (happ' (bsOf w ++ [i]) (k + tOf w + 2))).1
      simpa [Finset.sum_add_distrib] using this
    have hsumL : (∑ i ∈ Finset.range (tOf w), (μ (gcyl (bsOf w ++ [i]))).toReal) *
          2 ^ (k + tOf w + 2) ≤
        ((∑ i ∈ Finset.range (tOf w), q (bsOf w ++ [i], k + tOf w + 2) : ℕ) : ℝ) + tOf w := by
      rw [Nat.cast_sum, Finset.sum_mul]
      have := Finset.sum_le_sum (s := Finset.range (tOf w))
        fun i _ => (approx_mul (happ' (bsOf w ++ [i]) (k + tOf w + 2))).2
      simpa [Finset.sum_add_distrib] using this
    rw [hq']
    -- abstract everything
    generalize hV : (μ (baireToCantor ⁻¹' cantorCyl w)).toReal = V at hmR hV0 ⊢
    generalize hA : (μ (gcyl (bsOf w))).toReal = A at hmR hA0
    generalize hB : (∑ i ∈ Finset.range (tOf w), (μ (gcyl (bsOf w ++ [i]))).toReal) = B
      at hmR hsumU hsumL
    generalize hsA : (∑ i ∈ Finset.range (tOf w), q (bsOf w ++ [i], k + tOf w + 2)) = sA
      at hsumU hsumL ⊢
    generalize ha0 : q (bsOf w, k + tOf w + 2) = a0 at hA0 ⊢
    generalize htt : tOf w = t at hA0 hsumU hsumL ⊢
    have hP : (0 : ℝ) < 2 ^ (k + t + 2) := by positivity
    have hPe : (2 : ℝ) ^ (k + t + 2) = 2 ^ (t + 2) * 2 ^ k := by
      ring
    have hmRP : A * 2 ^ (k + t + 2) = V * 2 ^ (k + t + 2) + B * 2 ^ (k + t + 2) := by
      rw [hmR]; ring
    have hX0 : 0 ≤ V * 2 ^ (k + t + 2) := by positivity
    have hSp : ((a0 - sA : ℕ) : ℝ) - V * 2 ^ (k + t + 2) ≤ t + 1 ∧
        V * 2 ^ (k + t + 2) - ((a0 - sA : ℕ) : ℝ) ≤ t + 1 := by
      by_cases hle : sA ≤ a0
      · rw [Nat.cast_sub hle]
        constructor <;> linarith [hA0.1, hA0.2]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
        have : (a0 : ℝ) < sA := by exact_mod_cast (by omega : a0 < sA)
        constructor <;> linarith [hA0.1, hA0.2]
    generalize hS : a0 - sA = S at hSp ⊢
    have hcpos : 0 < 2 ^ (t + 2) := by positivity
    have hr1 : (S + 2 ^ (t + 1)) / 2 ^ (t + 2) * 2 ^ (t + 2) ≤ S + 2 ^ (t + 1) :=
      Nat.div_mul_le_self _ _
    have hr2 : S + 2 ^ (t + 1) < (S + 2 ^ (t + 1)) / 2 ^ (t + 2) * 2 ^ (t + 2) + 2 ^ (t + 2) :=
      Nat.lt_div_mul_add hcpos
    generalize hrr : (S + 2 ^ (t + 1)) / 2 ^ (t + 2) = r at hr1 hr2 ⊢
    have ht1 : (t : ℝ) + 1 ≤ 2 ^ (t + 1) := by
      have h2 : t + 1 ≤ 2 ^ (t + 1) := by
        have := Nat.lt_two_pow_self (n := t)
        rw [pow_succ]; omega
      exact_mod_cast h2
    have hr1R : (r : ℝ) * 2 ^ (t + 2) ≤ S + 2 ^ (t + 1) := by exact_mod_cast hr1
    have hr2R : (S : ℝ) + 2 ^ (t + 1) < r * 2 ^ (t + 2) + 2 ^ (t + 2) := by exact_mod_cast hr2
    have hc2 : (2 : ℝ) ^ (t + 2) = 2 * 2 ^ (t + 1) := by ring
    have hb1 : (r : ℝ) * 2 ^ (t + 2) ≤ V * 2 ^ (k + t + 2) + 2 ^ (t + 2) := by
      linarith [hSp.1, hSp.2]
    have hb2 : V * 2 ^ (k + t + 2) ≤ (r : ℝ) * 2 ^ (t + 2) + 2 ^ (t + 2) := by
      linarith [hSp.1, hSp.2]
    rw [hPe] at hb1 hb2
    have hc0 : (0 : ℝ) < 2 ^ (t + 2) := by positivity
    have hk0 : (0 : ℝ) < 2 ^ k := by positivity
    have e1 : (r : ℝ) ≤ V * 2 ^ k + 1 :=
      le_of_mul_le_mul_right (by linarith : (r : ℝ) * 2 ^ (t + 2) ≤ (V * 2 ^ k + 1) * 2 ^ (t + 2)) hc0
    have e2 : V * 2 ^ k - 1 ≤ (r : ℝ) :=
      le_of_mul_le_mul_right (by linarith : (V * 2 ^ k - 1) * 2 ^ (t + 2) ≤ (r : ℝ) * 2 ^ (t + 2)) hc0
    rw [inv_pow, abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ hk0, add_mul, inv_mul_cancel₀ hk0.ne']
      linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hk0, sub_mul,
        inv_mul_cancel₀ hk0.ne']
      linarith

end OMA.P499442

open OMA.P499442 in
theorem OMA.solution : type_of% @OMA.S_mo_499442.main := by
  refine ⟨fun μ O x h => atom_random _ _ _ _ h, fun μ O x h => atom_random _ _ _ _ h,
    ?_, ?_, ?_, ?_, ?_, b2c_inj, b2c_meas,
    fun x => show _ ∧ _ from ⟨tr1 x, tr2 x⟩, ?_, ?_, sigma_prob⟩
  · intro μ _ x hc hx
    exact atom_computable μ x hc hx
  · intro x O
    refine ⟨atom_random _ _ _ _ ?_, dirac_comp x false (ci_cantor x)⟩
    rw [MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton x)]; exact one_pos
  · intro x O
    refine ⟨atom_random _ _ _ _ ?_, dirac_comp x 0 (ci_baire x)⟩
    rw [MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton x)]; exact one_pos
  · intro μ h x
    haveI := h
    exact MeasureTheory.measure_singleton x
  · intro F μ O hF hpull x hx
    obtain ⟨pull, hp, hpre⟩ := hpull
    exact push_random F μ O hF pull hp hpre x hx
  · intro μ O x hx
    exact push_random OMA.S_mo_499442.baireToCantor μ O b2c_meas _ (ci_of pull_comp) b2c_pre x hx
  · intro μ _ O hc
    exact push_comp μ O hc
