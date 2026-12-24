import OMAStatements.S_polyregular_equivalence
import Mathlib

namespace OMA_Helpers
open OMA.S_polyregular_equivalence

/-! Finite test sets (Ehrenfeucht) through the Hilbert basis theorem. -/

lemma noeth {α R : Type*} [DecidableEq α] [CommRing R] [IsNoetherianRing R] (D : α → R)
    (S : Set α) : ∃ F : Finset α, ↑F ⊆ S ∧ ∀ φ : R →+* ℤ, (∀ p ∈ F, φ (D p) = 0) →
      ∀ p ∈ S, φ (D p) = 0 := by
  classical
  obtain ⟨s', hs', he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (D '' S)).1
    (IsNoetherian.noetherian _)
  obtain ⟨F, hF, rfl⟩ := Finset.subset_set_image_iff.1 hs'
  refine ⟨F, hF, fun φ h p hp => ?_⟩
  have h1 : D p ∈ Submodule.span R (D '' S) := Submodule.subset_span ⟨p, hp, rfl⟩
  rw [he] at h1
  have h2 : Ideal.span (↑(F.image D) : Set R) ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact h y hy
  exact h2 h1

noncomputable def P {K : Type} (b : Bool) : List K → MvPolynomial (Bool × Bool × K) ℤ
  | [] => 1
  | x :: l => MvPolynomial.X (b, false, x) * P b l

noncomputable def V {K : Type} (b : Bool) : List K → MvPolynomial (Bool × Bool × K) ℤ
  | [] => 0
  | x :: l => MvPolynomial.X (b, true, x) + MvPolynomial.X (b, false, x) * V b l

def val {t : ℕ} (o : List (Fin t)) : ℕ := Nat.ofDigits (t + 2) (o.map fun a => a.val + 1)

lemma val_append {t : ℕ} (a b : List (Fin t)) :
    val (a ++ b) = val a + (t + 2) ^ a.length * val b := by
  simp [val, Nat.ofDigits_append]

lemma val_inj {t : ℕ} (a b : List (Fin t)) (hl : a.length = b.length) (h : val a = val b) :
    a = b := by
  have h1 := Nat.ofDigits_inj_of_len_eq (b := t + 2) (by omega) (by simpa using hl)
    (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega)
    (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega) h
  refine List.map_injective_iff.2 ?_ h1
  intro x y hxy
  apply Fin.ext
  simpa using hxy

noncomputable def ev {K : Type} {t : ℕ} (h : Bool → K → List (Fin t)) :
    MvPolynomial (Bool × Bool × K) ℤ →+* ℤ :=
  MvPolynomial.eval fun x =>
    if x.2.1 then (val (h x.1 x.2.2) : ℤ) else (t + 2 : ℤ) ^ (h x.1 x.2.2).length

lemma ev_P {K : Type} {t : ℕ} (h : Bool → K → List (Fin t)) (b : Bool) (l : List K) :
    ev h (P b l) = (t + 2 : ℤ) ^ (l.flatMap (h b)).length := by
  induction l with
  | nil => simp [P]
  | cons x l ih =>
    rw [P, map_mul, ih, List.flatMap_cons, List.length_append, pow_add]
    simp [ev]

lemma ev_V {K : Type} {t : ℕ} (h : Bool → K → List (Fin t)) (b : Bool) (l : List K) :
    ev h (V b l) = (val (l.flatMap (h b)) : ℤ) := by
  induction l with
  | nil => simp [V, val]
  | cons x l ih =>
    rw [V, map_add, map_mul, ih, List.flatMap_cons, val_append]
    simp [ev]

lemma ehrenfeucht {K : Type} [Finite K] (t : ℕ) (S : Set (List K × List K)) :
    ∃ F : Finset (List K × List K), ↑F ⊆ S ∧ ∀ h1 h2 : K → List (Fin t),
      (∀ p ∈ F, p.1.flatMap h1 = p.2.flatMap h2) → ∀ p ∈ S, p.1.flatMap h1 = p.2.flatMap h2 := by
  classical
  obtain ⟨F1, hF1, H1⟩ := noeth (fun p : List K × List K => P false p.1 - P true p.2) S
  obtain ⟨F2, hF2, H2⟩ := noeth (fun p : List K × List K => V false p.1 - V true p.2) S
  refine ⟨F1 ∪ F2, by simp [hF1, hF2], fun h1 h2 h p hp => ?_⟩
  let g : Bool → K → List (Fin t) := fun b => if b then h2 else h1
  have e1 := H1 (ev g) (fun p hp => by
    have := h p (Finset.mem_union_left _ hp)
    simp only [map_sub, ev_P]
    simp [g, this]) p hp
  have e2 := H2 (ev g) (fun p hp => by
    have := h p (Finset.mem_union_right _ hp)
    simp only [map_sub, ev_V]
    simp [g, this]) p hp
  simp only [map_sub, ev_P, ev_V, sub_eq_zero] at e1 e2
  refine val_inj _ _ ?_ ?_
  · have e3 : (t + 2) ^ (p.1.flatMap h1).length = (t + 2) ^ (p.2.flatMap h2).length := by
      exact_mod_cast e1
    exact Nat.pow_right_injective (by omega) e3
  · exact_mod_cast e2

/-! Symbolic runs. -/

abbrev Key (s n k : ℕ) := Fin n × Sym s × (Fin (k + 1) → Bool)
abbrev Ctl (s n k : ℕ) := Key s n k → Option (Fin n × Move)

def key {s n : ℕ} (k : ℕ) (w : List (Fin s)) (q : Fin n) (st : List ℕ) : Key s n k :=
  (q, tapeAt w (st.getLastD 0),
    fun i => decide (st[i.val]? = st.getLast?) && decide (i.val + 1 < st.length))

lemma pattern_eq (k : ℕ) (st : List ℕ) : pattern k st = List.ofFn (fun i : Fin (k + 1) =>
    decide (st[i.val]? = st.getLast?) && decide (i.val + 1 < st.length)) := by
  apply List.ext_getElem
  · simp [pattern]
  · intro i h1 h2
    simp [pattern, -List.ofFn_succ]

def test {s t n k : ℕ} (κ : Key s n k)
    (r : Fin n × Sym s × List Bool × Fin n × Move × List (Fin t)) : Bool :=
  decide (r.1 = κ.1) && decide (r.2.1 = κ.2.1) && decide (r.2.2.1 = List.ofFn κ.2.2)

def row {s t n k : ℕ} (M : Transducer s t n k) (κ : Key s n k) :
    Option (Fin n × Move × List (Fin t)) := (M.find? (test κ)).map fun r => r.2.2.2

def ctl {s t n k : ℕ} (M : Transducer s t n k) : Ctl s n k :=
  fun κ => (row M κ).map fun r => (r.1, r.2.1)

def out {s t n k : ℕ} (M : Transducer s t n k) (κ : Key s n k) : List (Fin t) :=
  ((row M κ).map fun r => r.2.2).getD []

lemma instr_eq {s t n k : ℕ} (M : Transducer s t n k) (w : List (Fin s)) (q : Fin n)
    (st : List ℕ) : instr M w q st = row M (key k w q st) := by
  unfold instr row
  rw [pattern_eq]
  rfl

def sstep {s n k : ℕ} (C : Ctl s n k) (w : List (Fin s))
    (c : Fin n × List ℕ × List (Key s n k)) : Option (Fin n × List ℕ × List (Key s n k)) :=
  match C (key k w c.1 c.2.1) with
  | none => none
  | some (q', mv) =>
    let o := c.2.2 ++ [key k w c.1 c.2.1]
    let h := c.2.1.getLastD 0
    if mv = 5 then none
    else if mv = 2 then some (q', c.2.1, o)
    else if mv = 0 then (if 1 ≤ h then some (q', c.2.1.dropLast ++ [h - 1], o) else none)
    else if mv = 1 then (if h < w.length + 1 then some (q', c.2.1.dropLast ++ [h + 1], o) else none)
    else if mv = 3 then (if c.2.1.length < k + 1 then some (q', c.2.1 ++ [h], o) else none)
    else (if 2 ≤ c.2.1.length then some (q', c.2.1.dropLast, o) else none)

def real {s t n k : ℕ} (M : Transducer s t n k) (c : Fin n × List ℕ × List (Key s n k)) :
    Fin n × List ℕ × List (Fin t) := (c.1, c.2.1, c.2.2.flatMap (out M))

lemma step_real {s t n k : ℕ} (M : Transducer s t n k) (w : List (Fin s))
    (c : Fin n × List ℕ × List (Key s n k)) :
    step M w (real M c) = (sstep (ctl M) w c).map (real M) := by
  obtain ⟨q, st, l⟩ := c
  rw [show real M (q, st, l) = (q, st, l.flatMap (out M)) from rfl]
  unfold step sstep
  simp only [instr_eq, ctl]
  rcases hr : row M (key k w q st) with _ | ⟨q', mv, o⟩
  · simp
  · have ho : out M (key k w q st) = o := by simp [out, hr]
    simp only [Option.map_some]
    split_ifs <;> simp [real, ho]

def srun {s n k : ℕ} (C : Ctl s n k) (hn : 0 < n) (w : List (Fin s)) (m : ℕ) :
    Fin n × List ℕ × List (Key s n k) :=
  (fun c => (sstep C w c).getD c)^[m] (⟨0, hn⟩, [0], [])

lemma run_real {s t n k : ℕ} (M : Transducer s t n k) (hn : 0 < n) (w : List (Fin s)) (m : ℕ) :
    (fun c => (step M w c).getD c)^[m] (⟨0, hn⟩, [0], []) = real M (srun (ctl M) hn w m) := by
  induction m with
  | zero => simp [srun, real]
  | succ m ih =>
    unfold srun at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_real]
    cases sstep (ctl M) w _ <;> simp

def Tr {s n k : ℕ} (C : Ctl s n k) (hn : 0 < n) (w : List (Fin s)) (l : List (Key s n k)) : Prop :=
  ∃ m q', C (key k w (srun C hn w m).1 (srun C hn w m).2.1) = some (q', (5 : Move)) ∧
    l = (srun C hn w m).2.2 ++ [key k w (srun C hn w m).1 (srun C hn w m).2.1]

lemma outputs_iff {s t n k : ℕ} (M : Transducer s t n k) (hn : 0 < n) (w : List (Fin s))
    (o : List (Fin t)) :
    Outputs M hn w o ↔ ∃ l, Tr (ctl M) hn w l ∧ o = l.flatMap (out M) := by
  unfold Outputs Tr
  constructor
  · rintro ⟨m, c, hc, q', u, hi, rfl⟩
    rw [run_real] at hc
    subst hc
    simp only [real, instr_eq] at hi
    refine ⟨_, ⟨m, q', ?_, rfl⟩, ?_⟩
    · simp [ctl, hi]
    · simp [real, out, hi]
  · rintro ⟨l, ⟨m, q', hq, rfl⟩, rfl⟩
    refine ⟨m, _, rfl, ?_⟩
    rw [run_real]
    simp only [real, instr_eq]
    unfold ctl at hq
    rcases hr : row M (key k w (srun (ctl M) hn w m).1 (srun (ctl M) hn w m).2.1)
      with _ | ⟨q2, mv, u⟩
    · erw [hr] at hq; simp at hq
    · erw [hr] at hq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨_, _, rfl, by simp [out, hr]⟩

lemma srun_halt {s n k : ℕ} (C : Ctl s n k) (hn : 0 < n) (w : List (Fin s)) (m : ℕ) (q' : Fin n)
    (h : C (key k w (srun C hn w m).1 (srun C hn w m).2.1) = some (q', (5 : Move))) (j : ℕ) :
    srun C hn w (m + j) = srun C hn w m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : srun C hn w (m + (j + 1)) =
        (sstep C w (srun C hn w (m + j))).getD (srun C hn w (m + j)) := by
      rw [← add_assoc]
      exact Function.iterate_succ_apply' _ _ _
    rw [e, ih]
    simp [sstep, h]

lemma Tr_unique {s n k : ℕ} (C : Ctl s n k) (hn : 0 < n) (w : List (Fin s))
    (l l' : List (Key s n k)) (h : Tr C hn w l) (h' : Tr C hn w l') : l = l' := by
  obtain ⟨m, q, hq, rfl⟩ := h
  obtain ⟨m', q', hq', rfl⟩ := h'
  rcases le_total m m' with hle | hle
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [srun_halt C hn w m q hq j]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [srun_halt C hn w m' q' hq' j]

/-! Computability. -/

lemma pp_const {α : Type*} [Primcodable α] (p : Prop) : PrimrecPred (fun _ : α => p) :=
  ⟨fun _ => Classical.dec _, Primrec.const _⟩

lemma pp_all {α ι : Type*} [Primcodable α] (F : Finset ι) (p : ι → α → Prop)
    (h : ∀ i, PrimrecPred (p i)) : PrimrecPred (fun a => ∀ i ∈ F, p i a) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using pp_const (α := α) True
  | insert i F _ ih =>
    simp only [Finset.forall_mem_insert]
    exact (h i).and ih

lemma pp_ex {α ι : Type*} [Primcodable α] (F : Finset ι) (p : ι → α → Prop)
    (h : ∀ i, PrimrecPred (p i)) : PrimrecPred (fun a => ∃ i ∈ F, p i a) := by
  have := (pp_all F (fun i a => ¬ p i a) (fun i => (h i).not)).not
  refine this.of_eq fun a => ?_
  push Not
  rfl

lemma find_eq {α : Type*} (p : α → Bool) (l : List α) : l.find? p = (l.filter p).head? := by
  simp

lemma row_prim {s t n k : ℕ} (κ : Key s n k) :
    Primrec (fun M : Transducer s t n k => row M κ) := by
  have h0 : PrimrecPred (fun r : Fin n × Sym s × List Bool × Fin n × Move × List (Fin t) =>
      r.1 = κ.1 ∧ r.2.1 = κ.2.1 ∧ r.2.2.1 = List.ofFn κ.2.2) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const _)).and
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const _)).and
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const _)))
  have h1 := Primrec.list_head?.comp (Primrec.listFilter h0)
  have h2 : Primrec (fun M : Transducer s t n k => M.find? (test κ)) := by
    refine h1.of_eq fun M => ?_
    rw [find_eq]
    congr 2
    funext r
    simp [test, Bool.and_assoc, -List.ofFn_succ]
  exact Primrec.option_map h2 ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp
    Primrec.snd).to₂

lemma ctl_prim {s t n k : ℕ} (κ : Key s n k) :
    Primrec (fun M : Transducer s t n k => ctl M κ) :=
  Primrec.option_map (row_prim κ)
    ((Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)).comp Primrec.snd).to₂

lemma out_prim {s t n k : ℕ} (κ : Key s n k) :
    Primrec (fun M : Transducer s t n k => out M κ) :=
  Primrec.option_getD.comp (Primrec.option_map (row_prim κ)
    ((Primrec.snd.comp Primrec.snd).comp Primrec.snd).to₂) (Primrec.const [])

lemma flat_prim {s t n k : ℕ} (l : List (Key s n k)) :
    Primrec (fun M : Transducer s t n k => l.flatMap (out M)) := by
  induction l with
  | nil => simpa using Primrec.const []
  | cons x l ih =>
    simp only [List.flatMap_cons]
    exact Primrec.list_append.comp (out_prim x) ih

end OMA_Helpers

open OMA.S_polyregular_equivalence OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_polyregular_equivalence.main := by
  intro s t n k hn
  classical
  let S : Ctl s n k × Ctl s n k → Set (List (Key s n k) × List (Key s n k)) := fun c =>
    {p | ∃ w, Tr c.1 hn w p.1 ∧ Tr c.2 hn w p.2}
  choose F hF H using fun c => ehrenfeucht t (S c)
  let good : Ctl s n k × Ctl s n k → Prop := fun c =>
    ∀ w, (∃ l, Tr c.1 hn w l) ↔ (∃ l, Tr c.2 hn w l)
  letI : Fintype (Ctl s n k × Ctl s n k) := Fintype.ofFinite _
  letI : Fintype (Key s n k) := Fintype.ofFinite _
  have hp : PrimrecPred (fun x : Transducer s t n k × Transducer s t n k =>
      ∃ c ∈ (Finset.univ : Finset (Ctl s n k × Ctl s n k)),
        (∀ κ ∈ (Finset.univ : Finset (Key s n k)), ctl x.1 κ = c.1 κ) ∧
        (∀ κ ∈ (Finset.univ : Finset (Key s n k)), ctl x.2 κ = c.2 κ) ∧ good c ∧
        ∀ p ∈ F c, p.1.flatMap (out x.1) = p.2.flatMap (out x.2)) := by
    refine pp_ex _ _ fun c => ?_
    refine (pp_all _ _ fun κ => ?_).and ((pp_all _ _ fun κ => ?_).and
      ((pp_const _).and (pp_all _ _ fun p => ?_)))
    · exact Primrec.eq.comp ((ctl_prim κ).comp Primrec.fst) (Primrec.const _)
    · exact Primrec.eq.comp ((ctl_prim κ).comp Primrec.snd) (Primrec.const _)
    · exact Primrec.eq.comp ((flat_prim p.1).comp Primrec.fst) ((flat_prim p.2).comp Primrec.snd)
  obtain ⟨_, hd⟩ := hp
  refine ⟨_, hd.to_comp, fun M N => ?_⟩
  rw [decide_eq_true_iff]
  simp only [outputs_iff]
  constructor
  · rintro ⟨c, -, h1, h2, hg, hf⟩
    obtain rfl : c = (ctl M, ctl N) :=
      Prod.ext (funext fun κ => (h1 κ (Finset.mem_univ _)).symm)
        (funext fun κ => (h2 κ (Finset.mem_univ _)).symm)
    have hall := H _ _ _ hf
    intro w o
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨l', hl'⟩ := (hg w).1 ⟨l, hl⟩
      exact ⟨l', hl', hall (l, l') ⟨w, hl, hl'⟩⟩
    · rintro ⟨l', hl', rfl⟩
      obtain ⟨l, hl⟩ := (hg w).2 ⟨l', hl'⟩
      exact ⟨l, hl, (hall (l, l') ⟨w, hl, hl'⟩).symm⟩
  · intro h
    refine ⟨(ctl M, ctl N), Finset.mem_univ _, fun _ _ => rfl, fun _ _ => rfl, fun w => ?_, ?_⟩
    · constructor
      · rintro ⟨l, hl⟩
        obtain ⟨l', hl', _⟩ := (h w _).1 ⟨l, hl, rfl⟩
        exact ⟨l', hl'⟩
      · rintro ⟨l, hl⟩
        obtain ⟨l', hl', _⟩ := (h w _).2 ⟨l, hl, rfl⟩
        exact ⟨l', hl'⟩
    · intro p hp
      obtain ⟨w, hw1, hw2⟩ := hF _ hp
      obtain ⟨l', hl', e⟩ := (h w _).1 ⟨p.1, hw1, rfl⟩
      rw [e, Tr_unique _ hn w _ _ hl' hw2]
