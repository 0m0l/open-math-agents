import OMAStatements.S_mo_296195
import Mathlib

namespace OMA.P_mo_296195
open OMA.S_mo_296195

def tau (a : ℕ) : ℕ := if a = 0 then 1 else if a = 1 then 0 else a

lemma tau_tau (a : ℕ) : tau (tau a) = a := by
  rcases a with _ | _ | a <;> simp [tau]

def sig (x : Play) : Play := fun n => if n = 0 then tau (x 0) else x n

lemma sig_sig (x : Play) : sig (sig x) = x := by
  funext n
  by_cases h : n = 0
  · subst h; simp [sig, tau_tau]
  · simp [sig, h]

def sigH : List ℕ → List ℕ
  | [] => []
  | a :: t => tau a :: t

lemma hist_sig (x : Play) (n : ℕ) : hist (sig x) n = sigH (hist x n) := by
  cases n with
  | zero => simp [hist, sigH]
  | succ m =>
    simp only [hist, List.ofFn_succ, sigH]
    congr 1
    all_goals simp [sig]

lemma turn_true_ne_zero {n : ℕ} (h : turn n = true) : n ≠ 0 := by
  rintro rfl; simp [turn] at h

lemma turn_false_ne_one {n : ℕ} (h : turn n = false) : n ≠ 1 := by
  rintro rfl; simp [turn] at h

def sigQ (q : Quasi true) : Quasi true :=
  ⟨sig ⁻¹' q.val, by
    obtain ⟨r, hr, hq⟩ := q.2
    refine ⟨fun h => r (sigH h), fun h => hr _, ?_⟩
    ext x
    simp only [Set.mem_preimage, hq, Allowed, Set.mem_ofPred_eq]
    apply forall_congr'
    intro n
    apply imp_congr_right
    intro hn
    rw [hist_sig]
    have : sig x n = x n := by simp [sig, turn_true_ne_zero hn]
    rw [this]⟩

lemma sigQ_sigQ (q : Quasi true) : sigQ (sigQ q) = q := by
  apply Subtype.ext
  ext x
  show sig (sig x) ∈ q.val ↔ x ∈ q.val
  rw [sig_sig]

def phi (w : World) : World := (w.1, sigQ w.2)

lemma phi_phi (w : World) : phi (phi w) = w := by
  simp [phi, sigQ_sigQ]

lemma refines_phi (i : Bool) (q r : World) : Refines i (phi q) (phi r) ↔ Refines i q r := by
  cases i
  · simp only [Refines, phi, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := congrArg sigQ h2
      rwa [sigQ_sigQ, sigQ_sigQ] at this
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h2]⟩
  · simp only [Refines, phi, ↓reduceIte]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x hx => ?_⟩
      have h3 : sig x ∈ (sigQ r.2).val := by
        show sig (sig x) ∈ r.2.val
        rwa [sig_sig]
      have h4 := h2 h3
      change sig (sig x) ∈ q.2.val at h4
      rwa [sig_sig] at h4
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x hx => h2 hx⟩

lemma holds_phi (W L : World → Prop) : ∀ (a : Formula) (q : World),
    Holds (fun w => W (phi w)) (fun w => L (phi w)) a q ↔ Holds W L a (phi q)
  | .win, _ => Iff.rfl
  | .lose, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .imp a b, q => imp_congr (holds_phi W L a q) (holds_phi W L b q)
  | .box i a, q => by
      show (∀ r, Refines i q r → Holds (fun w => W (phi w)) (fun w => L (phi w)) a r) ↔
        (∀ r, Refines i (phi q) r → Holds W L a r)
      constructor
      · intro h r' hr'
        have hr : Refines i q (phi r') := by
          rw [← refines_phi, phi_phi]; exact hr'
        have := (holds_phi W L a (phi r')).mp (h _ hr)
        rwa [phi_phi] at this
      · intro h r hr
        exact (holds_phi W L a r).mpr (h _ ((refines_phi i q r).mpr hr))

def G0 : Set Play := {x | x 1 = x 0}

def q1 : Quasi false := ⟨Allowed false (fun _ => {0}), fun _ => {0}, fun _ => ⟨0, rfl⟩, rfl⟩

def q2 : Quasi true := ⟨Allowed true (fun _ => {0}), fun _ => {0}, fun _ => ⟨0, rfl⟩, rfl⟩

def r2' : Rule := fun h => if h = [1] then {1} else {0}

def q2' : Quasi true :=
  ⟨Allowed true r2', r2', fun h => by unfold r2'; split_ifs <;> exact ⟨_, rfl⟩, rfl⟩

lemma hist_ne (x : Play) (n : ℕ) (hx : x 0 = 0) : hist x n ≠ [1] := by
  intro he
  have hl := congrArg List.length he
  simp [hist] at hl
  subst hl
  simp [hist, hx] at he

lemma out_eq : Outcomes (q1, q2) = Outcomes (q1, q2') := by
  ext x
  change ((∀ n, turn n = false → x n ∈ ({0} : Set ℕ)) ∧ (∀ n, turn n = true → x n ∈ ({0} : Set ℕ))) ↔
    ((∀ n, turn n = false → x n ∈ ({0} : Set ℕ)) ∧ (∀ n, turn n = true → x n ∈ r2' (hist x n)))
  constructor
  · rintro ⟨h1, h2⟩
    have hx0 : x 0 = 0 := h1 0 (by decide)
    refine ⟨h1, fun n hn => ?_⟩
    simp only [r2', hist_ne x n hx0, if_false]
    exact h2 n hn
  · rintro ⟨h1, h2⟩
    have hx0 : x 0 = 0 := h1 0 (by decide)
    refine ⟨h1, fun n hn => ?_⟩
    have := h2 n hn
    simp only [r2', hist_ne x n hx0, if_false] at this
    exact this

lemma win1 : Wins G0 (phi (q1, q2)) := by
  rintro y ⟨hy1, hy2⟩
  change ∀ n, turn n = false → y n ∈ ({0} : Set ℕ) at hy1
  change ∀ n, turn n = true → sig y n ∈ ({0} : Set ℕ) at hy2
  have h0 : y 0 = 0 := hy1 0 (by decide)
  have h1 : sig y 1 = 0 := hy2 1 (by decide)
  simp only [sig, one_ne_zero, if_false] at h1
  show y 1 = y 0
  rw [h0, h1]

lemma notwin2 : ¬ Wins G0 (phi (q1, q2')) := by
  intro h
  let y : Play := fun n => if n = 1 then 1 else 0
  have hy : y ∈ Outcomes (phi (q1, q2')) := by
    constructor
    · change ∀ n, turn n = false → y n ∈ ({0} : Set ℕ)
      intro n hn
      have : n ≠ 1 := turn_false_ne_one hn
      simp [y, this]
    · change ∀ n, turn n = true → sig y n ∈ r2' (hist (sig y) n)
      intro n hn
      by_cases h1 : n = 1
      · subst h1
        simp [sig, y, r2', hist, tau]
      · have hne : hist (sig y) n ≠ [1] := by
          intro he
          have hl := congrArg List.length he
          simp [hist] at hl
          exact h1 hl
        simp only [r2', hne, if_false]
        have hn0 : n ≠ 0 := turn_true_ne_zero hn
        simp [sig, y, hn0, h1]
  have := h hy
  simp [G0, y] at this

lemma notGame : ¬ GameValuation (fun w => Wins G0 (phi w)) (fun w => Loses G0 (phi w)) := by
  rintro ⟨G', hG'⟩
  have a := (hG' (q1, q2)).1
  have b := (hG' (q1, q2')).1
  have hw : Wins G' (q1, q2) := a.mp win1
  have hw' : Wins G' (q1, q2') := by
    unfold Wins
    rw [← out_eq]
    exact hw
  exact notwin2 (b.mpr hw')

end OMA.P_mo_296195

open OMA.P_mo_296195 OMA.S_mo_296195 in
theorem OMA.solution : type_of% @OMA.S_mo_296195.main := by
  refine ⟨G0, fun w => Wins G0 (phi w), fun w => Loses G0 (phi w), notGame, fun a => ?_⟩
  constructor
  · intro h q
    have := (holds_phi (Wins G0) (Loses G0) a (phi q)).mp (h (phi q))
    rwa [phi_phi] at this
  · intro h q
    exact (holds_phi (Wins G0) (Loses G0) a q).mpr (h (phi q))
