import OMAStatements.S_mo_218868
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_218868

namespace OMA.X218868

theorem term_code_inj : ∀ s t : Term, s.code = t.code → s = t := by
  intro s
  induction s with
  | input => intro t h; cases t <;> simp [Term.code, Nat.pair_eq_pair] at h ⊢
  | zero => intro t h; cases t <;> simp [Term.code, Nat.pair_eq_pair] at h ⊢
  | succ a ih => intro t h; cases t <;> simp [Term.code, Nat.pair_eq_pair] at h ⊢ <;> exact ih _ h
  | left a ih => intro t h; cases t <;> simp [Term.code, Nat.pair_eq_pair] at h ⊢ <;> exact ih _ h
  | right a ih => intro t h; cases t <;> simp [Term.code, Nat.pair_eq_pair] at h ⊢ <;> exact ih _ h
  | pair a b iha ihb =>
    intro t h; cases t <;> simp [Term.code, Nat.pair_eq_pair] at h ⊢
    exact ⟨iha _ h.1, ihb _ h.2⟩
  | beta a b iha ihb =>
    intro t h; cases t <;> simp [Term.code, Nat.pair_eq_pair] at h ⊢
    exact ⟨iha _ h.1, ihb _ h.2⟩

theorem formula_code_inj : ∀ p q : Formula, p.code = q.code → p = q := by
  intro p
  induction p with
  | eq a b =>
    intro t h; cases t <;> simp [Formula.code, Nat.pair_eq_pair] at h ⊢
    exact ⟨term_code_inj _ _ h.1, term_code_inj _ _ h.2⟩
  | lt a b =>
    intro t h; cases t <;> simp [Formula.code, Nat.pair_eq_pair] at h ⊢
    exact ⟨term_code_inj _ _ h.1, term_code_inj _ _ h.2⟩
  | conj a b iha ihb =>
    intro t h; cases t <;> simp [Formula.code, Nat.pair_eq_pair] at h ⊢
    exact ⟨iha _ h.1, ihb _ h.2⟩
  | neg a ih => intro t h; cases t <;> simp [Formula.code, Nat.pair_eq_pair] at h ⊢ <;> exact ih _ h
  | ex a ih => intro t h; cases t <;> simp [Formula.code, Nat.pair_eq_pair] at h ⊢ <;> exact ih _ h
  | all a ih => intro t h; cases t <;> simp [Formula.code, Nat.pair_eq_pair] at h ⊢ <;> exact ih _ h
  | subst a b ih =>
    intro t h; cases t <;> simp [Formula.code, Nat.pair_eq_pair] at h ⊢
    exact ⟨ih _ h.1, term_code_inj _ _ h.2⟩

theorem retained_iff (p : Formula) (a : ℕ) : retained (Nat.pair p.code a) ↔ p.holds a := by
  unfold retained
  simp only [Nat.unpair_pair]
  constructor
  · rintro ⟨q, hq, h⟩
    rwa [formula_code_inj _ _ hq] at h
  · intro h; exact ⟨p, rfl, h⟩

theorem beta_seq (F : ℕ → ℕ) (m : ℕ) : ∃ s, ∀ i ≤ m, Nat.beta s i = F i := by
  refine ⟨Nat.unbeta (List.ofFn fun i : Fin (m + 1) => F i), fun i hi => ?_⟩
  have := Nat.beta_unbeta_coe (List.ofFn fun i : Fin (m + 1) => F i) ⟨i, by simp; omega⟩
  rw [this]
  simp only [Fin.getElem_fin, List.getElem_ofFn]

/-- Graph of a primitive recursive function: holds at `pair x y` iff `f x = y`. -/
def Represents (φ : Formula) (f : ℕ → ℕ) : Prop := ∀ x y, φ.holds (Nat.pair x y) ↔ f x = y

theorem represent_prec (f g : ℕ → ℕ) (φ ψ : Formula) (hf : Represents φ f)
    (hg : Represents ψ g) :
    ∃ χ, Represents χ
      (Nat.unpaired fun z n => n.rec (f z) fun y IH => g <| Nat.pair z <| Nat.pair y IH) := by
  let I1 : Term := .input
  let S : Term := .right I1
  let A : Term := .left (.left (.left I1))
  let Mt : Term := .right (.left (.left I1))
  let Y : Term := .right (.left I1)
  let I2 : Term := .right .input
  let S2 : Term := .right (.left .input)
  let A2 : Term := .left (.left (.left (.left .input)))
  let M2 : Term := .right (.left (.left (.left .input)))
  let step : Formula := .neg (.conj (.lt I2 M2) (.neg (.subst ψ
    (.pair (.pair A2 (.pair I2 (.beta S2 I2))) (.beta S2 (.succ I2))))))
  refine ⟨.ex (.conj (.conj (.subst φ (.pair A (.beta S .zero))) (.all step))
    (.eq (.beta S Mt) Y)), ?_⟩
  unfold Represents at hf hg
  intro x y
  obtain ⟨a, m, rfl⟩ : ∃ a m, x = Nat.pair a m := ⟨_, _, (Nat.pair_unpair x).symm⟩
  set h : ℕ → ℕ := fun n => n.rec (f a) fun y IH => g <| Nat.pair a <| Nat.pair y IH with hh
  have hgoal : Nat.unpaired (fun z n => n.rec (f z) fun y IH => g <| Nat.pair z <| Nat.pair y IH)
      (Nat.pair a m) = h m := by simp [Nat.unpaired, h]
  rw [hgoal]
  simp only [Formula.holds, Term.value, Nat.unpair_pair, S, A, Mt, Y, I1, I2, S2, A2, M2, step, hf,
    hg]
  constructor
  · rintro ⟨s, ⟨h0, hstep⟩, hm⟩
    have key : ∀ i ≤ m, Nat.beta s i = h i := by
      intro i
      induction i with
      | zero => intro _; simp [h, h0]
      | succ i ih =>
        intro hi
        have := hstep i
        push Not at this
        rw [← this (by omega), ih (by omega)]
    rw [← key m le_rfl]; exact hm
  · intro hy
    obtain ⟨s, hs⟩ := beta_seq h m
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · rw [hs 0 (Nat.zero_le _)]; rfl
    · intro i
      push Not
      intro hi
      rw [hs i hi.le, hs (i + 1) hi]
    · rw [hs m le_rfl, hy]

theorem represent {f : ℕ → ℕ} (hf : Nat.Primrec f) : ∃ φ, Represents φ f := by
  induction hf with
  | zero =>
    exact ⟨.eq .zero (.right .input), fun x y => by simp [Formula.holds, Term.value]⟩
  | succ =>
    exact ⟨.eq (.succ (.left .input)) (.right .input), fun x y => by simp [Formula.holds, Term.value]⟩
  | left =>
    exact ⟨.eq (.left (.left .input)) (.right .input), fun x y => by
      simp [Formula.holds, Term.value]⟩
  | right =>
    exact ⟨.eq (.right (.left .input)) (.right .input), fun x y => by
      simp [Formula.holds, Term.value]⟩
  | pair _ _ ihf ihg =>
    obtain ⟨φ, hφ⟩ := ihf
    obtain ⟨ψ, hψ⟩ := ihg
    refine ⟨.conj (.subst φ (.pair (.left .input) (.left (.right .input))))
      (.subst ψ (.pair (.left .input) (.right (.right .input)))), fun x y => ?_⟩
    unfold Represents at hφ hψ
    simp only [Formula.holds, Term.value, Nat.unpair_pair, hφ, hψ]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2, Nat.pair_unpair]
    · rintro rfl; simp
  | comp _ _ ihf ihg =>
    obtain ⟨φ, hφ⟩ := ihf
    obtain ⟨ψ, hψ⟩ := ihg
    refine ⟨.ex (.conj (.subst ψ (.pair (.left (.left .input)) (.right .input)))
      (.subst φ (.pair (.right .input) (.right (.left .input))))), fun x y => ?_⟩
    unfold Represents at hφ hψ
    simp only [Formula.holds, Term.value, Nat.unpair_pair, hφ, hψ]
    constructor
    · rintro ⟨u, h1, h2⟩; rw [h1, h2]
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  | prec _ _ ihf ihg =>
    obtain ⟨φ, hφ⟩ := ihf
    obtain ⟨ψ, hψ⟩ := ihg
    exact represent_prec _ _ φ ψ hφ hψ

open Nat.Partrec in
/-- The step-bounded halting test. -/
def haltStep (n : ℕ) : ℕ :=
  bif (Code.evaln n.unpair.2 (Denumerable.ofNat Code n.unpair.1) 0).isSome then 1 else 0

open Nat.Partrec in
theorem haltStep_prim : Nat.Primrec haltStep := by
  apply Primrec.nat_iff.1
  have h1 : Primrec (fun n : ℕ => Code.evaln n.unpair.2 (Denumerable.ofNat Code n.unpair.1) 0) :=
    Code.primrec_evaln.comp (((Primrec.snd.comp Primrec.unpair).pair
      ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair))).pair (Primrec.const 0))
  exact Primrec.cond (Primrec.option_isSome.comp h1) (Primrec.const 1) (Primrec.const 0)

open Nat.Partrec in
theorem exists_halt_formula : ∃ H : Formula, ∀ c : Code,
    H.holds (Encodable.encode c) ↔ (c.eval 0).Dom := by
  obtain ⟨φ, hφ⟩ := represent haltStep_prim
  refine ⟨.ex (.subst φ (.pair .input (.succ .zero))), fun c => ?_⟩
  unfold Represents at hφ
  simp only [Formula.holds, Term.value, hφ, haltStep, Nat.unpair_pair, Denumerable.ofNat_encode]
  rw [Part.dom_iff_mem]
  simp only [Code.evaln_complete]
  constructor
  · rintro ⟨k, hk⟩
    cases h : (Code.evaln k c 0) with
    | none => simp [h] at hk
    | some v => exact ⟨v, k, by simp [h]⟩
  · rintro ⟨v, k, hk⟩
    refine ⟨k, ?_⟩
    rw [Option.mem_def] at hk
    simp [hk]

theorem digit_le (i : ℕ) : digit i ≤ 1 := by
  unfold digit; split <;> omega

theorem digit_eq_one (i : ℕ) : digit i = 1 ↔ retained i := by
  unfold digit; split <;> simp_all

theorem D_succ (n : ℕ) : digitsValue (n + 1) = 4 * digitsValue n + digit n := rfl

theorem D_mono_mul (m j : ℕ) : 4 ^ j * digitsValue m ≤ digitsValue (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, D_succ, pow_succ]
    nlinarith

theorem D_upper (N j : ℕ) : 3 * digitsValue (N + j) + 1 ≤ 4 ^ j * (3 * digitsValue N + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, D_succ, pow_succ]
    have := digit_le (N + j)
    nlinarith

theorem D_key (m N : ℕ) : 3 * digitsValue m * 4 ^ N ≤ 4 ^ m * (3 * digitsValue N + 1) := by
  rcases le_total m N with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have := D_mono_mul m j
    rw [pow_add]
    nlinarith [Nat.zero_le (4 ^ m)]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have := D_upper N j
    rw [pow_add]
    nlinarith [Nat.zero_le (4 ^ N)]

theorem length_le (m N : ℕ) : length m ≤ ((digitsValue N : ℝ) + 1 / 3) / 4 ^ N := by
  unfold length
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := D_key m N
  have h : ((3 * digitsValue m * 4 ^ N : ℕ) : ℝ) ≤ ((4 ^ m * (3 * digitsValue N + 1) : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at h
  nlinarith

theorem bdd : BddAbove (Set.range length) :=
  ⟨((digitsValue 0 : ℝ) + 1 / 3) / 4 ^ 0, by rintro _ ⟨m, rfl⟩; exact length_le m 0⟩

theorem isLUB_total : IsLUB (Set.range length) totalLength :=
  isLUB_csSup (Set.range_nonempty _) bdd

theorem total_bounds (N : ℕ) : (digitsValue N : ℝ) ≤ 4 ^ N * totalLength ∧
    4 ^ N * totalLength ≤ (digitsValue N : ℝ) + 1 / 3 := by
  have h4 : (0 : ℝ) < 4 ^ N := by positivity
  constructor
  · have : length N ≤ totalLength := le_csSup bdd ⟨N, rfl⟩
    unfold length at this
    rw [div_le_iff₀ h4] at this
    linarith
  · have : totalLength ≤ ((digitsValue N : ℝ) + 1 / 3) / 4 ^ N :=
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact length_le m N)
    rw [le_div_iff₀ h4] at this
    linarith

theorem read_digits (q : ℕ → ℕ) (hq : ∀ k, |(q k : ℝ) - (2 : ℝ) ^ k * totalLength| ≤ 1)
    (m : ℕ) : (q (2 * m + 2) + 1) / 4 = digitsValue m := by
  obtain ⟨b1, b2⟩ := total_bounds (m + 1)
  have hp : (2 : ℝ) ^ (2 * m + 2) = 4 ^ (m + 1) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; norm_num
  have hk := hq (2 * m + 2)
  rw [hp, abs_le] at hk
  have hs : (digitsValue (m + 1) : ℝ) = 4 * digitsValue m + digit m := by
    rw [D_succ]; push_cast; ring
  have hd : (digit m : ℝ) ≤ 1 := by exact_mod_cast digit_le m
  have hd0 : (0 : ℝ) ≤ digit m := by positivity
  have h1 : ((4 * digitsValue m : ℕ) : ℝ) ≤ ((q (2 * m + 2) + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have h2 : ((q (2 * m + 2) : ℕ) : ℝ) < ((4 * digitsValue m + 3 : ℕ) : ℝ) := by
    push_cast; linarith
  have h1' := (Nat.cast_le (α := ℝ)).1 h1
  have h2' := (Nat.cast_lt (α := ℝ)).1 h2
  omega

end OMA.X218868

open Nat.Partrec in
theorem OMA.solution : type_of% @OMA.S_mo_218868.main := by
  refine ⟨OMA.X218868.isLUB_total, ?_⟩
  rintro ⟨q, hqc, hq⟩
  obtain ⟨H, hH⟩ := OMA.X218868.exists_halt_formula
  have hlin : Computable fun m : ℕ => 2 * m + 2 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 2)).to_comp
  have hr : Computable fun m : ℕ => (q (2 * m + 2) + 1) / 4 :=
    Primrec.nat_div.to_comp.comp (Primrec.succ.to_comp.comp (hqc.comp hlin)) (Computable.const 4)
  let d : ℕ → ℕ := fun m => (q (2 * (m + 1) + 2) + 1) / 4 - 4 * ((q (2 * m + 2) + 1) / 4)
  have hd : Computable d :=
    Primrec.nat_sub.to_comp.comp (hr.comp Primrec.succ.to_comp)
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) hr)
  have hdig : ∀ m, d m = digit m := by
    intro m
    simp only [d, OMA.X218868.read_digits q hq, OMA.X218868.D_succ]
    omega
  apply ComputablePred.halting_problem 0
  rw [ComputablePred.computable_iff]
  refine ⟨fun c => d (Nat.pair H.code (Encodable.encode c)) == 1, ?_, ?_⟩
  · exact Primrec.beq.to_comp.comp
      (hd.comp (Primrec₂.natPair.to_comp.comp (Computable.const _) Computable.encode))
      (Computable.const 1)
  · funext c
    apply propext
    rw [← hH c, ← OMA.X218868.retained_iff, ← OMA.X218868.digit_eq_one, ← hdig]
    simp
