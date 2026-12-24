import OMAStatements.S_mo_262995

open OMA.S_mo_262995
open Nat.Partrec Encodable

namespace OMA.P_mo_262995

def flag (c : Code) (i : ℕ) : ℤ :=
  if (Code.evaln (i+1) c 0).isSome && !(Code.evaln i c 0).isSome then 1 else 0

lemma flag_comp : Computable (fun p : Code × ℕ => flag p.1 p.2) := by
  have he (f : Code × ℕ → ℕ) (hf : Primrec f) :
      Primrec (fun p : Code × ℕ => (Code.evaln (f p) p.1 0).isSome) :=
    Primrec.option_isSome.comp (Code.primrec_evaln.comp
      ((hf.pair Primrec.fst).pair (Primrec.const 0)))
  exact ((Primrec.dom_finite (fun b : Bool × Bool =>
    if b.1 && !b.2 then (1 : ℤ) else 0)).comp
    ((he _ (Primrec.succ.comp Primrec.snd)).pair (he _ Primrec.snd))).to_comp

lemma flag_code : ∃ q : Code, ∀ c i, Code.eval (Code.curry q (encode c)) (encode i) =
    Part.some (encode (flag c i)) := by
  have h := flag_comp
  unfold Computable _root_.Partrec at h
  obtain ⟨q, hq⟩ := Code.exists_code.mp h
  refine ⟨q, fun c i => ?_⟩
  rw [Code.eval_curry, ← encode_prod_val, hq]
  simp [encodek]

lemma mono_some (c : Code) {i j : ℕ} (h : i ≤ j) :
    (Code.evaln i c 0).isSome = true → (Code.evaln j c 0).isSome = true := by
  intro hi
  cases e : Code.evaln i c 0 with
  | none => simp [e] at hi
  | some x =>
    have hx : x ∈ Code.evaln i c 0 := by simp [e]
    have hy := Code.evaln_mono h hx
    cases e' : Code.evaln j c 0 <;> simp_all

lemma flag_pos (c : Code) (h : (Code.eval c 0).Dom) :
    ∃ i, flag c = fun j => if j = i then 1 else 0 := by
  classical
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
  obtain ⟨n, hn⟩ := Code.evaln_complete.mp hx
  have hex : ∃ n, (Code.evaln n c 0).isSome = true := by
    refine ⟨n, ?_⟩
    cases e : Code.evaln n c 0 <;> simp_all
  let m := Nat.find hex
  have hm : (Code.evaln m c 0).isSome = true := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro e
    simp [e, Code.evaln] at hm
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hp : (Code.evaln i c 0).isSome = false := by
    cases e : (Code.evaln i c 0).isSome
    · rfl
    · have := Nat.find_min' hex e
      omega
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst j
    have hh : (Code.evaln (i+1) c 0).isSome = true := by simpa only [hi] using hm
    simp [flag, hp, hh]
  · rcases lt_or_gt_of_ne hj with hj' | hj'
    · have hfalse : (Code.evaln (j+1) c 0).isSome = false := by
        cases e : (Code.evaln (j+1) c 0).isSome
        · rfl
        · have := Nat.find_min' hex e
          omega
      simp [flag, hfalse, hj]
    · have htrue := mono_some c (show m ≤ j by omega) hm
      simp [flag, htrue, hj]

lemma flag_neg (c : Code) (h : ¬ (Code.eval c 0).Dom) :
    flag c = fun _ => 0 := by
  funext i
  have hn : (Code.evaln (i+1) c 0).isSome = false := by
    cases e : Code.evaln (i+1) c 0 with
    | none => rfl
    | some x =>
      exfalso
      exact h (Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound (k := i+1) (by simp [e])⟩)
  simp [flag, hn]

lemma zero_norm : ∀ s, HasNorm (fun _ => 0) s ↔ s = 0 := by
  intro s
  constructor
  · rintro ⟨N, hN⟩
    simpa [eq_comm] using hN N le_rfl
  · rintro rfl
    exact ⟨0, by simp⟩

lemma singleton_norm (i : ℕ) : HasNorm (fun j => if j = i then 1 else 0) 1 := by
  refine ⟨i+1, fun n hn => ?_⟩
  have hi : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j hj hji; simp [hji]

lemma traj (v : Vector) (k : ℕ) :
    trajectory (fun _ => 0) 0 (fun _ => 0) v (k+1) = (v,v) := by
  have hs : shift 0 v = v := by funext i; simp [shift]
  induction k with
  | zero => simp [trajectory, hs]
  | succ k ih =>
    rw [trajectory, ih]
    simp [hs]

def input (q c : Code) : Input :=
  (Code.const (encode (0 : ℤ)), 0, Code.const (encode (0 : ℤ)),
    Code.curry q (encode c), 2)

lemma input_comp (q : Code) : Computable (input q) := by
  exact (Computable.const _).pair ((Computable.const _).pair
    ((Computable.const _).pair
      ((Code.primrec₂_curry.to_comp.comp (Computable.const q) Computable.encode).pair
        (Computable.const _))))

lemma valid_input (q : Code)
    (hq : ∀ c i, Code.eval (Code.curry q (encode c)) (encode i) =
      Part.some (encode (flag c i))) (c : Code) :
    Valid (input q c) (fun _ => 0) (fun _ => 0) (flag c) := by
  refine ⟨?_, ?_, hq c, Nat.prime_two, ⟨0, (zero_norm 0).2 rfl⟩, ?_⟩
  · intro i; simp [input]
  · intro i; simp [input]
  · intro k i; simp

lemma tests (c : Code) :
    (∃ k t : ℕ, HasNorm (trajectory (fun _ => 0) 0 (fun _ => 0) (flag c) k).1 (2 ^ t)) ↔
      (Code.eval c 0).Dom := by
  constructor
  · rintro ⟨k, t, h⟩
    by_contra hn
    have hz := flag_neg c hn
    cases k with
    | zero => simp [trajectory, zero_norm] at h
    | succ k => rw [traj, hz, zero_norm] at h; exact (pow_ne_zero _ (by decide)) h
  · intro h
    obtain ⟨i, hi⟩ := flag_pos c h
    exact ⟨1, 0, by simpa [traj, hi] using singleton_norm i⟩

lemma tests' (c : Code) :
    (∃ k : ℕ, HasNorm (trajectory (fun _ => 0) 0 (fun _ => 0) (flag c) k).1 1) ↔
      (Code.eval c 0).Dom := by
  constructor
  · rintro ⟨k, hk⟩
    exact (tests c).1 ⟨k, 0, by simpa using hk⟩
  · intro h
    obtain ⟨i, hi⟩ := flag_pos c h
    exact ⟨1, by simpa [traj, hi] using singleton_norm i⟩

lemma impossible (test : ℕ → (ℕ → Vector × Vector) → Prop)
    (ht : ∀ c, test 2 (trajectory (fun _ => 0) 0 (fun _ => 0) (flag c)) ↔
      (Code.eval c 0).Dom) : ¬ Decides test := by
  classical
  rintro ⟨P, hP, h⟩
  obtain ⟨q, hq⟩ := flag_code
  apply ComputablePred.halting_problem 0
  apply Computable.computablePred
  apply (hP.comp (input_comp q)).of_eq_tot
  intro c
  obtain ⟨b, hb, hbc⟩ := h (input q c) _ _ _ (valid_input q hq c)
  have hb' : b = decide ((Code.eval c 0).Dom) := by
    change (b = true ↔ test 2 (trajectory (fun _ => 0) 0 (fun _ => 0) (flag c))) at hbc
    rw [ht] at hbc
    cases b <;> simp_all
  rwa [← hb']

end OMA.P_mo_262995

theorem OMA.solution : type_of% @OMA.S_mo_262995.main := by
  exact ⟨OMA.P_mo_262995.impossible _ OMA.P_mo_262995.tests,
    OMA.P_mo_262995.impossible _ OMA.P_mo_262995.tests'⟩
