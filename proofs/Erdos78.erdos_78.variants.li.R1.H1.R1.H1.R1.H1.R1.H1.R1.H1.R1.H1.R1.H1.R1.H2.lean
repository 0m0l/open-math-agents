import OMAReductions.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Compiles any bounded-time 8-register bit-memory RAM program into the rich bitvector algebra. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open BitstringEncoding
open List (replicate zipWith foldr foldl tail reverse take drop headD)

private structure RichHyp (P : (List Bool → List Bool) → Prop) : Prop where
  id : P (fun x => x)
  const : ∀ l, P (fun _ => l)
  del : P delimit
  ufst : P (fun x => (undelimit x).elim [] Prod.fst)
  usnd : P (fun x => (undelimit x).elim [] Prod.snd)
  take : ∀ {f b}, P f → P b → P (fun x => List.take (b x).length (f x))
  drop : ∀ {f b}, P f → P b → P (fun x => List.drop (b x).length (f x))
  cond : ∀ {c t e}, P c → P t → P e → P (fun x => if headD (c x) false then t x else e x)
  rep : ∀ {b} (c : Bool), P b → P (fun x => replicate (b x).length c)
  zxor : ∀ {f g}, P f → P g → P (fun x => zipWith xor (f x) (g x))
  zand : ∀ {f g}, P f → P g → P (fun x => zipWith and (f x) (g x))
  le : ∀ {f g}, P f → P g → P (fun x => [decide ((f x).length ≤ (g x).length)])
  mul : ∀ {f g}, P f → P g → P (fun x => replicate ((f x).length * (g x).length) false)
  div : ∀ {f g}, P f → P g → P (fun x => replicate ((f x).length / (g x).length) false)
  mod : ∀ {f g}, P f → P g → P (fun x => replicate ((f x).length % (g x).length) false)
  set : ∀ {v i b}, P v → P i → P b → P (fun x => (v x).set (i x).length (headD (b x) false))
  forIdx : ∀ {n b s bd}, P n → P b → P s → P bd → P (fun x =>
    (List.range (n x).length).foldl
      (fun a i => List.take (bd x).length (s (delimit (replicate i false) ++ delimit a ++ x)))
      (List.take (bd x).length (b x)))
  bits : ∀ {f}, P f → P (fun x => Nat.bits (f x).length)
  b2u : ∀ {b bd}, P b → P bd → P (fun x =>
    replicate (min (foldr (fun t a => 2 * a + if t then 1 else 0) 0 (b x)) (bd x).length) false)
  comp : ∀ {g f}, P g → P f → P (fun x => g (f x))
  app : ∀ {f g}, P f → P g → P (fun x => f x ++ g x)

private lemma rich_ext {P : (List Bool → List Bool) → Prop} {f g : List Bool → List Bool}
    (hf : P f) (h : ∀ x, f x = g x) : P g := by
  have : f = g := funext h
  exact this ▸ hf

private lemma rich_add {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    {f g : List Bool → List Bool} (hf : P f) (hg : P g) :
    P (fun x => replicate ((f x).length + (g x).length) false) := by
  refine rich_ext (hP.rep false (hP.app hf hg)) fun x => ?_
  simp

private lemma rich_sub {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    {f g : List Bool → List Bool} (hf : P f) (hg : P g) :
    P (fun x => replicate ((f x).length - (g x).length) false) := by
  refine rich_ext (hP.drop (hP.rep false hf) hg) fun x => ?_
  simp

private lemma rich_minU {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    {f g : List Bool → List Bool} (hf : P f) (hg : P g) :
    P (fun x => replicate (min (f x).length (g x).length) false) := by
  refine rich_ext (hP.cond (hP.le hf hg) (hP.rep false hf) (hP.rep false hg)) fun x => ?_
  by_cases h : (f x).length ≤ (g x).length
  · simp [h]
  · have hlt : (g x).length ≤ (f x).length := by omega
    simp [h, min_eq_right hlt]

private lemma rich_eqB {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    {f g : List Bool → List Bool} (hf : P f) (hg : P g) :
    P (fun x => [decide ((f x).length = (g x).length)]) := by
  refine rich_ext (hP.zand (hP.le hf hg) (hP.le hg hf)) fun x => ?_
  by_cases h1 : (f x).length ≤ (g x).length <;> by_cases h2 : (g x).length ≤ (f x).length
  · have heq : (f x).length = (g x).length := by omega
    simp [heq]
  · have hne : (f x).length ≠ (g x).length := by omega
    simp [h1, h2, hne]
  · have hne : (f x).length ≠ (g x).length := by omega
    simp [h1, h2, hne]
  · have hne : (f x).length ≠ (g x).length := by omega
    simp [h1, h2, hne]

private lemma rich_nonzero {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    {f : List Bool → List Bool} (hf : P f) :
    P (fun x => [decide ((f x).length ≠ 0)]) := by
  refine rich_ext (hP.cond (hP.rep true hf) (hP.const [true]) (hP.const [false])) fun x => ?_
  cases hlen : (f x).length with
  | zero => simp
  | succ n => simp [List.replicate_succ]

private lemma rich_getBit {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    {v i : List Bool → List Bool} (hv : P v) (hi : P i) :
    P (fun x => [if (v x).getD (i x).length false then true else false]) := by
  refine rich_ext (hP.cond (hP.drop hv hi) (hP.const [true]) (hP.const [false])) fun x => ?_
  have hhd : headD ((v x).drop (i x).length) false = (v x).getD (i x).length false := by
    by_cases h : (i x).length < (v x).length
    · simp [List.getD, h]
    · have hge : (v x).length ≤ (i x).length := by omega
      simp [List.getD, h, List.drop_eq_nil_of_le hge]
  rw [hhd]
  cases (v x).getD (i x).length false <;> rfl

private lemma rich_powK {P : (List Bool → List Bool) → Prop} (hP : RichHyp P) (K : ℕ) :
    P (fun x => replicate (x.length ^ K) false) := by
  induction K with
  | zero =>
    refine rich_ext (hP.const [false]) fun x => ?_
    simp
  | succ k ih =>
    refine rich_ext (hP.mul ih hP.id) fun x => ?_
    simp [pow_succ]

private lemma rich_cap {P : (List Bool → List Bool) → Prop} (hP : RichHyp P) (K : ℕ) :
    P (fun x => replicate (x.length ^ K + x.length) false) :=
  rich_ext (rich_add hP (rich_powK hP K) hP.id) fun x => by simp

private def encState (s : ℕ × List ℕ × List Bool) : List Bool :=
  delimit (replicate s.1 false) ++
  delimit (replicate (s.2.1.getD 0 0) false) ++
  delimit (replicate (s.2.1.getD 1 0) false) ++
  delimit (replicate (s.2.1.getD 2 0) false) ++
  delimit (replicate (s.2.1.getD 3 0) false) ++
  delimit (replicate (s.2.1.getD 4 0) false) ++
  delimit (replicate (s.2.1.getD 5 0) false) ++
  delimit (replicate (s.2.1.getD 6 0) false) ++
  delimit (replicate (s.2.1.getD 7 0) false) ++
  s.2.2

private def stepRAM (p : List (ℕ × ℕ × ℕ × ℕ)) (c : ℕ) (s : ℕ × List ℕ × List Bool) :
    ℕ × List ℕ × List Bool :=
  match p[s.1]? with
  | none => s
  | some (o, d, a, b) =>
    let ra := s.2.1.getD (a % 8) 0
    let rb := s.2.1.getD (b % 8) 0
    let w v := (s.1 + 1, s.2.1.set (d % 8) (min v c), s.2.2)
    match o with
    | 0 => w a
    | 1 => w (ra + rb)
    | 2 => w (ra - rb)
    | 3 => w (ra * rb)
    | 4 => w (ra / rb)
    | 5 => w (ra % rb)
    | 6 => w (if ra ≤ rb then 1 else 0)
    | 7 => w (if s.2.2.getD ra false then 1 else 0)
    | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
    | _ => (if ra = 0 then min b p.length else s.1 + 1, s.2.1, s.2.2)

private lemma encState_length_le (p : List (ℕ × ℕ × ℕ × ℕ)) (c w : ℕ)
    (s : ℕ × List ℕ × List Bool)
    (hpc : s.1 ≤ p.length)
    (hregs : ∀ j < 8, s.2.1.getD j 0 ≤ c)
    (hmem : s.2.2.length ≤ w + c) :
    (encState s).length ≤ 2 * p.length + 9 + 18 * c + w := by
  have h0 := hregs 0 (by omega)
  have h1 := hregs 1 (by omega)
  have h2 := hregs 2 (by omega)
  have h3 := hregs 3 (by omega)
  have h4 := hregs 4 (by omega)
  have h5 := hregs 5 (by omega)
  have h6 := hregs 6 (by omega)
  have h7 := hregs 7 (by omega)
  simp only [encState, List.length_append, length_delimit, List.length_replicate]
  omega

private lemma stepRAM_inv (p : List (ℕ × ℕ × ℕ × ℕ)) (c w : ℕ)
    (s : ℕ × List ℕ × List Bool)
    (hpc : s.1 ≤ p.length)
    (hlen : s.2.1.length = 8)
    (hregs : ∀ j < 8, s.2.1.getD j 0 ≤ c)
    (hmem : s.2.2.length ≤ w + c) :
    (stepRAM p c s).1 ≤ p.length ∧
    (stepRAM p c s).2.1.length = 8 ∧
    (∀ j < 8, (stepRAM p c s).2.1.getD j 0 ≤ c) ∧
    (stepRAM p c s).2.2.length ≤ w + c := by
  change (stepRAM p c s).1 ≤ p.length ∧ (stepRAM p c s).2.1.length = 8 ∧
    (∀ j < 8, (stepRAM p c s).2.1.getD j 0 ≤ c) ∧ (stepRAM p c s).2.2.length ≤ w + c
  generalize hr : stepRAM p c s = res
  have hstep : res = stepRAM p c s := hr.symm
  unfold stepRAM at hstep
  cases hp : p[s.1]? with
  | none =>
    rw [hp] at hstep
    dsimp only at hstep
    subst hstep
    exact ⟨hpc, hlen, hregs, hmem⟩
  | some ins =>
    rcases ins with ⟨o, d, a, b⟩
    rw [hp] at hstep
    dsimp only at hstep
    have hlt : s.1 < p.length := List.getElem?_eq_some_iff.mp hp |>.1
    have hd8 : d % 8 < 8 := Nat.mod_lt _ (by omega)
    have hset : ∀ v, (s.2.1.set (d % 8) (min v c)).length = 8 ∧
        ∀ j < 8, (s.2.1.set (d % 8) (min v c)).getD j 0 ≤ c := by
      intro v
      refine ⟨by simpa using hlen, fun j hj => ?_⟩
      by_cases hjd : j = d % 8
      · subst hjd
        simp [List.getD, hlen, hd8]
      · have hj' : j < s.2.1.length := hlen.symm ▸ hj
        have hget : (s.2.1.set (d % 8) (min v c)).getD j 0 = s.2.1.getD j 0 := by
          simp [List.getD, hlen, hj, List.getElem_set_ne (Ne.symm hjd)]
        rw [hget]
        exact hregs j hj
    split at hstep <;> subst hstep
    · exact ⟨by omega, (hset _).1, (hset _).2, hmem⟩
    · exact ⟨by omega, (hset _).1, (hset _).2, hmem⟩
    · exact ⟨by omega, (hset _).1, (hset _).2, hmem⟩
    · exact ⟨by omega, (hset _).1, (hset _).2, hmem⟩
    · exact ⟨by omega, (hset _).1, (hset _).2, hmem⟩
    · exact ⟨by omega, (hset _).1, (hset _).2, hmem⟩
    · exact ⟨by omega, (hset _).1, (hset _).2, hmem⟩
    · exact ⟨by omega, (hset _).1, (hset _).2, hmem⟩
    · exact ⟨by omega, hlen, hregs, by simpa using hmem⟩
    · exact ⟨by split_ifs <;> omega, hlen, hregs, hmem⟩

private def tailFn : ℕ → List Bool → List Bool
  | 0 => fun x => x
  | k + 1 => fun x => (undelimit (tailFn k x)).elim [] Prod.snd

private def fieldFn (k : ℕ) : List Bool → List Bool :=
  fun x => (undelimit (tailFn k x)).elim [] Prod.fst

private lemma rich_tailFn {P : (List Bool → List Bool) → Prop} (hP : RichHyp P) (k : ℕ) :
    P (tailFn k) := by
  induction k with
  | zero => exact hP.id
  | succ k ih =>
    change P (fun x => (undelimit (tailFn k x)).elim [] Prod.snd)
    exact hP.comp hP.usnd ih

private lemma rich_fieldFn {P : (List Bool → List Bool) → Prop} (hP : RichHyp P) (k : ℕ) :
    P (fieldFn k) := by
  unfold fieldFn
  exact hP.comp hP.ufst (rich_tailFn hP k)

private lemma tailFn_encState (s : ℕ × List ℕ × List Bool) :
    tailFn 0 (encState s) = encState s ∧
    tailFn 1 (encState s) =
      delimit (replicate (s.2.1.getD 0 0) false) ++
      delimit (replicate (s.2.1.getD 1 0) false) ++
      delimit (replicate (s.2.1.getD 2 0) false) ++
      delimit (replicate (s.2.1.getD 3 0) false) ++
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 ∧
    tailFn 2 (encState s) =
      delimit (replicate (s.2.1.getD 1 0) false) ++
      delimit (replicate (s.2.1.getD 2 0) false) ++
      delimit (replicate (s.2.1.getD 3 0) false) ++
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 ∧
    tailFn 3 (encState s) =
      delimit (replicate (s.2.1.getD 2 0) false) ++
      delimit (replicate (s.2.1.getD 3 0) false) ++
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 ∧
    tailFn 4 (encState s) =
      delimit (replicate (s.2.1.getD 3 0) false) ++
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 ∧
    tailFn 5 (encState s) =
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 ∧
    tailFn 6 (encState s) =
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 ∧
    tailFn 7 (encState s) =
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 ∧
    tailFn 8 (encState s) =
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 ∧
    tailFn 9 (encState s) = s.2.2 := by
  have t0 : tailFn 0 (encState s) = encState s := rfl
  have t1 : tailFn 1 (encState s) =
      delimit (replicate (s.2.1.getD 0 0) false) ++
      delimit (replicate (s.2.1.getD 1 0) false) ++
      delimit (replicate (s.2.1.getD 2 0) false) ++
      delimit (replicate (s.2.1.getD 3 0) false) ++
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 := by
    simp [tailFn, encState, List.append_assoc, undelimit_delimit]
  have t2 : tailFn 2 (encState s) =
      delimit (replicate (s.2.1.getD 1 0) false) ++
      delimit (replicate (s.2.1.getD 2 0) false) ++
      delimit (replicate (s.2.1.getD 3 0) false) ++
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 := by
    change (undelimit (tailFn 1 (encState s))).elim [] Prod.snd = _; rw [t1]; simp [List.append_assoc, undelimit_delimit]
  have t3 : tailFn 3 (encState s) =
      delimit (replicate (s.2.1.getD 2 0) false) ++
      delimit (replicate (s.2.1.getD 3 0) false) ++
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 := by
    change (undelimit (tailFn 2 (encState s))).elim [] Prod.snd = _; rw [t2]; simp [List.append_assoc, undelimit_delimit]
  have t4 : tailFn 4 (encState s) =
      delimit (replicate (s.2.1.getD 3 0) false) ++
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 := by
    change (undelimit (tailFn 3 (encState s))).elim [] Prod.snd = _; rw [t3]; simp [List.append_assoc, undelimit_delimit]
  have t5 : tailFn 5 (encState s) =
      delimit (replicate (s.2.1.getD 4 0) false) ++
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 := by
    change (undelimit (tailFn 4 (encState s))).elim [] Prod.snd = _; rw [t4]; simp [List.append_assoc, undelimit_delimit]
  have t6 : tailFn 6 (encState s) =
      delimit (replicate (s.2.1.getD 5 0) false) ++
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 := by
    change (undelimit (tailFn 5 (encState s))).elim [] Prod.snd = _; rw [t5]; simp [List.append_assoc, undelimit_delimit]
  have t7 : tailFn 7 (encState s) =
      delimit (replicate (s.2.1.getD 6 0) false) ++
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 := by
    change (undelimit (tailFn 6 (encState s))).elim [] Prod.snd = _; rw [t6]; simp [List.append_assoc, undelimit_delimit]
  have t8 : tailFn 8 (encState s) =
      delimit (replicate (s.2.1.getD 7 0) false) ++
      s.2.2 := by
    change (undelimit (tailFn 7 (encState s))).elim [] Prod.snd = _; rw [t7]; simp [List.append_assoc, undelimit_delimit]
  have t9 : tailFn 9 (encState s) = s.2.2 := by
    change (undelimit (tailFn 8 (encState s))).elim [] Prod.snd = _; rw [t8]; simp [undelimit_delimit]
  exact ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩

private lemma fieldFn_encState (s : ℕ × List ℕ × List Bool) :
    fieldFn 0 (encState s) = replicate s.1 false ∧
    fieldFn 1 (encState s) = replicate (s.2.1.getD 0 0) false ∧
    fieldFn 2 (encState s) = replicate (s.2.1.getD 1 0) false ∧
    fieldFn 3 (encState s) = replicate (s.2.1.getD 2 0) false ∧
    fieldFn 4 (encState s) = replicate (s.2.1.getD 3 0) false ∧
    fieldFn 5 (encState s) = replicate (s.2.1.getD 4 0) false ∧
    fieldFn 6 (encState s) = replicate (s.2.1.getD 5 0) false ∧
    fieldFn 7 (encState s) = replicate (s.2.1.getD 6 0) false ∧
    fieldFn 8 (encState s) = replicate (s.2.1.getD 7 0) false := by
  rcases tailFn_encState s with ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fieldFn, t0, encState]; simp [List.append_assoc]
  · rw [fieldFn, t1]; simp [List.append_assoc]
  · rw [fieldFn, t2]; simp [List.append_assoc]
  · rw [fieldFn, t3]; simp [List.append_assoc]
  · rw [fieldFn, t4]; simp [List.append_assoc]
  · rw [fieldFn, t5]; simp [List.append_assoc]
  · rw [fieldFn, t6]; simp [List.append_assoc]
  · rw [fieldFn, t7]; simp [List.append_assoc]
  · rw [fieldFn, t8]; simp

private lemma regField_encState (s : ℕ × List ℕ × List Bool) (j : ℕ) (hj : j < 8) :
    fieldFn (j + 1) (encState s) = replicate (s.2.1.getD j 0) false := by
  rcases fieldFn_encState s with ⟨_, f1, f2, f3, f4, f5, f6, f7, f8⟩
  interval_cases j <;> simp [f1, f2, f3, f4, f5, f6, f7, f8]

private def packFns (pcF : List Bool → List Bool) (rF : ℕ → List Bool → List Bool)
    (memF : List Bool → List Bool) : List Bool → List Bool :=
  fun z =>
    delimit (pcF z) ++
    delimit (rF 0 z) ++ delimit (rF 1 z) ++ delimit (rF 2 z) ++ delimit (rF 3 z) ++
    delimit (rF 4 z) ++ delimit (rF 5 z) ++ delimit (rF 6 z) ++ delimit (rF 7 z) ++
    memF z

private lemma rich_packFns {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    {pcF memF : List Bool → List Bool} {rF : ℕ → List Bool → List Bool}
    (hpc : P pcF) (hr : ∀ j < 8, P (rF j)) (hmem : P memF) :
    P (packFns pcF rF memF) := by
  have hd (f : List Bool → List Bool) (hf : P f) : P (fun z => delimit (f z)) :=
    hP.comp hP.del hf
  unfold packFns
  refine hP.app (hP.app (hP.app (hP.app (hP.app (hP.app (hP.app (hP.app (hP.app
    (hd pcF hpc) (hd (rF 0) (hr 0 (by omega)))) (hd (rF 1) (hr 1 (by omega))))
    (hd (rF 2) (hr 2 (by omega)))) (hd (rF 3) (hr 3 (by omega))))
    (hd (rF 4) (hr 4 (by omega)))) (hd (rF 5) (hr 5 (by omega))))
    (hd (rF 6) (hr 6 (by omega)))) (hd (rF 7) (hr 7 (by omega)))) hmem

private lemma packFns_eq_encState (pcF : List Bool → List Bool) (rF : ℕ → List Bool → List Bool)
    (memF : List Bool → List Bool) (z : List Bool)
    (pc : ℕ) (regs : List ℕ) (mem : List Bool)
    (hpc : pcF z = replicate pc false)
    (hr : ∀ j < 8, rF j z = replicate (regs.getD j 0) false)
    (hmem : memF z = mem) :
    packFns pcF rF memF z = encState (pc, regs, mem) := by
  simp [packFns, encState, hpc, hmem, hr 0 (by omega), hr 1 (by omega), hr 2 (by omega),
    hr 3 (by omega), hr 4 (by omega), hr 5 (by omega), hr 6 (by omega), hr 7 (by omega)]

private def stPart (z : List Bool) : List Bool := (undelimit ((undelimit z).elim [] Prod.snd)).elim [] Prod.fst
private def xPart (z : List Bool) : List Bool := (undelimit ((undelimit z).elim [] Prod.snd)).elim [] Prod.snd

private lemma rich_stPart {P : (List Bool → List Bool) → Prop} (hP : RichHyp P) : P stPart := by
  unfold stPart
  exact hP.comp hP.ufst hP.usnd

private lemma rich_xPart {P : (List Bool → List Bool) → Prop} (hP : RichHyp P) : P xPart := by
  unfold xPart
  exact hP.comp hP.usnd hP.usnd

private lemma stPart_loop (i : ℕ) (a x : List Bool) :
    stPart (delimit (replicate i false) ++ delimit a ++ x) = a := by
  simp [stPart, List.append_assoc, undelimit_delimit]

private lemma xPart_loop (i : ℕ) (a x : List Bool) :
    xPart (delimit (replicate i false) ++ delimit a ++ x) = x := by
  simp [xPart, List.append_assoc, undelimit_delimit]

private lemma rich_wrCase {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    (K d : ℕ) (valF : List Bool → List Bool) (hval : P valF)
    (valNat : ℕ × List ℕ × List Bool → List Bool → ℕ)
    (hvalNat : ∀ i s x, s.2.1.length = 8 →
      (valF (delimit (replicate i false) ++ delimit (encState s) ++ x)).length = valNat s x) :
    ∃ stepF : List Bool → List Bool, P stepF ∧
      ∀ (i : ℕ) (s : ℕ × List ℕ × List Bool) (x : List Bool), s.2.1.length = 8 →
        stepF (delimit (replicate i false) ++ delimit (encState s) ++ x) =
          encState (s.1 + 1, s.2.1.set (d % 8) (min (valNat s x) (x.length ^ K + x.length)), s.2.2) := by
  have hst : P stPart := rich_stPart hP
  have hx : P xPart := rich_xPart hP
  let capF : List Bool → List Bool := fun z => (fun y => replicate (y.length ^ K + y.length) false) (xPart z)
  have hcap : P capF := hP.comp (rich_cap hP K) hx
  let pcF : List Bool → List Bool := fun z => fieldFn 0 (stPart z)
  have hpc : P pcF := hP.comp (rich_fieldFn hP 0) hst
  let regF (j : ℕ) : List Bool → List Bool := fun z => fieldFn (j + 1) (stPart z)
  have hreg (j : ℕ) : P (regF j) := hP.comp (rich_fieldFn hP (j + 1)) hst
  let memF : List Bool → List Bool := fun z => tailFn 9 (stPart z)
  have hmem : P memF := hP.comp (rich_tailFn hP 9) hst
  let pcNextF := fun z => replicate ((pcF z).length + ([false] : List Bool).length) false
  have hpcNext : P pcNextF := rich_add hP hpc (hP.const [false])
  let minValF := fun z => replicate (min (valF z).length (capF z).length) false
  have hminVal : P minValF := rich_minU hP hval hcap
  let rF' (j : ℕ) := if j = d % 8 then minValF else regF j
  have hr' : ∀ j < 8, P (rF' j) := fun j _ => by
    by_cases hj : j = d % 8 <;> simp [rF', hj, hminVal, hreg]
  refine ⟨packFns pcNextF rF' memF, rich_packFns hP hpcNext hr' hmem, fun i s x hs => ?_⟩
  apply packFns_eq_encState
  · dsimp only [pcNextF, pcF]
    rw [stPart_loop, (fieldFn_encState s).1, List.length_replicate, List.length_cons, List.length_nil]
  · intro j hj
    by_cases hjd : j = d % 8
    · subst hjd
      dsimp only [rF', minValF, capF]
      rw [if_pos rfl, xPart_loop, List.length_replicate, hvalNat i s x hs]
      have hdlt : d % 8 < s.2.1.length := hs.symm ▸ Nat.mod_lt d (by decide)
      simp [List.getD, hdlt]
    · have hj' : j < s.2.1.length := hs.symm ▸ hj
      have hget : (s.2.1.set (d % 8) (min (valNat s x) (x.length ^ K + x.length))).getD j 0 = s.2.1.getD j 0 := by
        simp [List.getD, hs, hj, List.getElem_set_ne (Ne.symm hjd)]
      dsimp only [rF', regF]
      rw [if_neg hjd, stPart_loop, regField_encState s j hj, hget]
  · dsimp only [memF]
    rw [stPart_loop, (tailFn_encState s).2.2.2.2.2.2.2.2.2]

private lemma compile_ins_8 {P : (List Bool → List Bool) → Prop} (hP : RichHyp P) (d a : ℕ) :
    ∃ stepF : List Bool → List Bool, P stepF ∧
      ∀ (i : ℕ) (s : ℕ × List ℕ × List Bool) (x : List Bool),
        stepF (delimit (replicate i false) ++ delimit (encState s) ++ x) =
          encState (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (s.2.1.getD (a % 8) 0 ≠ 0)) := by
  have hst : P stPart := rich_stPart hP
  let pcF : List Bool → List Bool := fun z => fieldFn 0 (stPart z)
  have hpc : P pcF := hP.comp (rich_fieldFn hP 0) hst
  let regF (j : ℕ) : List Bool → List Bool := fun z => fieldFn (j + 1) (stPart z)
  have hreg (j : ℕ) : P (regF j) := hP.comp (rich_fieldFn hP (j + 1)) hst
  let memF : List Bool → List Bool := fun z => tailFn 9 (stPart z)
  have hmem : P memF := hP.comp (rich_tailFn hP 9) hst
  let pcNextF := fun z => replicate ((pcF z).length + ([false] : List Bool).length) false
  have hpcNext : P pcNextF := rich_add hP hpc (hP.const [false])
  let raF := regF (a % 8)
  have hra : P raF := hreg (a % 8)
  let nz := fun z => [decide ((raF z).length ≠ 0)]
  have hnz : P nz := rich_nonzero hP hra
  let memF' := fun z => (memF z).set (regF (d % 8) z).length (headD (nz z) false)
  have hmem' : P memF' := hP.set hmem (hreg (d % 8)) hnz
  refine ⟨packFns pcNextF regF memF', rich_packFns hP hpcNext (fun j _ => hreg j) hmem',
    fun i s x => ?_⟩
  apply packFns_eq_encState
  · dsimp only [pcNextF, pcF]
    rw [stPart_loop, (fieldFn_encState s).1, List.length_replicate, List.length_cons, List.length_nil]
  · intro j hj
    dsimp only [regF]
    rw [stPart_loop, regField_encState s j hj]
  · simp only [memF', memF, nz, raF, regF, stPart_loop, (tailFn_encState s).2.2.2.2.2.2.2.2.2,
      regField_encState s (d % 8) (Nat.mod_lt _ (by omega)),
      regField_encState s (a % 8) (Nat.mod_lt _ (by omega)),
      List.length_replicate, List.headD_cons]

private lemma compile_ins_9 {P : (List Bool → List Bool) → Prop} (hP : RichHyp P) (pLen a b : ℕ) :
    ∃ stepF : List Bool → List Bool, P stepF ∧
      ∀ (i : ℕ) (s : ℕ × List ℕ × List Bool) (x : List Bool),
        stepF (delimit (replicate i false) ++ delimit (encState s) ++ x) =
          encState (if s.2.1.getD (a % 8) 0 = 0 then min b pLen else s.1 + 1, s.2.1, s.2.2) := by
  have hst : P stPart := rich_stPart hP
  let pcF : List Bool → List Bool := fun z => fieldFn 0 (stPart z)
  have hpc : P pcF := hP.comp (rich_fieldFn hP 0) hst
  let regF (j : ℕ) : List Bool → List Bool := fun z => fieldFn (j + 1) (stPart z)
  have hreg (j : ℕ) : P (regF j) := hP.comp (rich_fieldFn hP (j + 1)) hst
  let memF : List Bool → List Bool := fun z => tailFn 9 (stPart z)
  have hmem : P memF := hP.comp (rich_tailFn hP 9) hst
  let pcNextF := fun z => replicate ((pcF z).length + ([false] : List Bool).length) false
  have hpcNext : P pcNextF := rich_add hP hpc (hP.const [false])
  let raF := regF (a % 8)
  have hra : P raF := hreg (a % 8)
  let nz := fun z => [decide ((raF z).length ≠ 0)]
  have hnz : P nz := rich_nonzero hP hra
  let pcJmp := fun z => if headD (nz z) false then pcNextF z else replicate (min b pLen) false
  have hpcJmp : P pcJmp := hP.cond hnz hpcNext (hP.const (replicate (min b pLen) false))
  refine ⟨packFns pcJmp regF memF, rich_packFns hP hpcJmp (fun j _ => hreg j) hmem,
    fun i s x => ?_⟩
  apply packFns_eq_encState
  · simp only [pcJmp, nz, pcNextF, pcF, raF, regF, stPart_loop,
      regField_encState s (a % 8) (Nat.mod_lt _ (by omega)), (fieldFn_encState s).1,
      List.length_replicate, List.length_cons, List.length_nil, List.headD_cons]
    split_ifs <;> simp_all
  · intro j hj
    dsimp only [regF]
    rw [stPart_loop, regField_encState s j hj]
  · dsimp only [memF]
    rw [stPart_loop, (tailFn_encState s).2.2.2.2.2.2.2.2.2]

private lemma compile_ins_7 {P : (List Bool → List Bool) → Prop} (hP : RichHyp P) (K d a : ℕ) :
    ∃ stepF : List Bool → List Bool, P stepF ∧
      ∀ (i : ℕ) (s : ℕ × List ℕ × List Bool) (x : List Bool), s.2.1.length = 8 →
        stepF (delimit (replicate i false) ++ delimit (encState s) ++ x) =
          encState (s.1 + 1, s.2.1.set (d % 8)
            (min (if s.2.2.getD (s.2.1.getD (a % 8) 0) false then 1 else 0) (x.length ^ K + x.length)), s.2.2) := by
  have hst : P stPart := rich_stPart hP
  let raF : List Bool → List Bool := fun z => fieldFn (a % 8 + 1) (stPart z)
  have hra : P raF := hP.comp (rich_fieldFn hP (a % 8 + 1)) hst
  let memF : List Bool → List Bool := fun z => tailFn 9 (stPart z)
  have hmem : P memF := hP.comp (rich_tailFn hP 9) hst
  let gb := fun z => [if (memF z).getD (raF z).length false then true else false]
  have hgb : P gb := rich_getBit hP hmem hra
  let f7 := fun z => if headD (gb z) false then [false] else []
  have hf7 : P f7 := hP.cond hgb (hP.const [false]) (hP.const [])
  refine rich_wrCase hP K d f7 hf7 (fun s _ => if s.2.2.getD (s.2.1.getD (a % 8) 0) false then 1 else 0)
    (fun i s x _ => ?_)
  have hraVal : (raF (delimit (replicate i false) ++ delimit (encState s) ++ x)).length = s.2.1.getD (a % 8) 0 := by
    dsimp only [raF]
    rw [stPart_loop, regField_encState s (a % 8) (Nat.mod_lt _ (by omega)), List.length_replicate]
  have hmemVal : memF (delimit (replicate i false) ++ delimit (encState s) ++ x) = s.2.2 := by
    dsimp only [memF]
    rw [stPart_loop, (tailFn_encState s).2.2.2.2.2.2.2.2.2]
  have hb : (memF (delimit (replicate i false) ++ delimit (encState s) ++ x)).getD
      (raF (delimit (replicate i false) ++ delimit (encState s) ++ x)).length false =
      s.2.2.getD (s.2.1.getD (a % 8) 0) false :=
    congrArg₂ (fun m n => List.getD m n false) hmemVal hraVal
  simp only [f7, gb, hb, List.headD_cons]
  cases s.2.2.getD (s.2.1.getD (a % 8) 0) false <;> rfl

private lemma compile_ins {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    (K pLen : ℕ) (ins : ℕ × ℕ × ℕ × ℕ) :
    ∃ stepF : List Bool → List Bool, P stepF ∧
      ∀ (i : ℕ) (s : ℕ × List ℕ × List Bool) (x : List Bool),
        s.2.1.length = 8 →
        stepF (delimit (replicate i false) ++ delimit (encState s) ++ x) =
          encState (
            let c := x.length ^ K + x.length
            let o := ins.1; let d := ins.2.1; let a := ins.2.2.1; let b := ins.2.2.2
            let ra := s.2.1.getD (a % 8) 0
            let rb := s.2.1.getD (b % 8) 0
            let w v := (s.1 + 1, s.2.1.set (d % 8) (min v c), s.2.2)
            match o with
            | 0 => w a
            | 1 => w (ra + rb)
            | 2 => w (ra - rb)
            | 3 => w (ra * rb)
            | 4 => w (ra / rb)
            | 5 => w (ra % rb)
            | 6 => w (if ra ≤ rb then 1 else 0)
            | 7 => w (if s.2.2.getD ra false then 1 else 0)
            | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
            | _ => (if ra = 0 then min b pLen else s.1 + 1, s.2.1, s.2.2)) := by
  rcases ins with ⟨o, d, a, b⟩
  have hst : P stPart := rich_stPart hP
  let regF (j : ℕ) : List Bool → List Bool := fun z => fieldFn (j + 1) (stPart z)
  have hreg (j : ℕ) : P (regF j) := hP.comp (rich_fieldFn hP (j + 1)) hst
  let raF := regF (a % 8)
  let rbF := regF (b % 8)
  have hra : P raF := hreg (a % 8)
  have hrb : P rbF := hreg (b % 8)
  have hraLen : ∀ i s x, (raF (delimit (replicate i false) ++ delimit (encState s) ++ x)).length = s.2.1.getD (a % 8) 0 := by
    intro i s x
    dsimp only [raF, regF]
    rw [stPart_loop, regField_encState s (a % 8) (Nat.mod_lt _ (by omega)), List.length_replicate]
  have hrbLen : ∀ i s x, (rbF (delimit (replicate i false) ++ delimit (encState s) ++ x)).length = s.2.1.getD (b % 8) 0 := by
    intro i s x
    dsimp only [rbF, regF]
    rw [stPart_loop, regField_encState s (b % 8) (Nat.mod_lt _ (by omega)), List.length_replicate]
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact rich_wrCase hP K d (fun _ => replicate a false) (hP.const _) (fun _ _ => a) (fun _ _ _ _ => by simp)
  · exact rich_wrCase hP K d (fun z => replicate ((raF z).length + (rbF z).length) false) (rich_add hP hra hrb)
      (fun s _ => s.2.1.getD (a % 8) 0 + s.2.1.getD (b % 8) 0) (fun i s x _ => by rw [List.length_replicate, hraLen, hrbLen])
  · exact rich_wrCase hP K d (fun z => replicate ((raF z).length - (rbF z).length) false) (rich_sub hP hra hrb)
      (fun s _ => s.2.1.getD (a % 8) 0 - s.2.1.getD (b % 8) 0) (fun i s x _ => by rw [List.length_replicate, hraLen, hrbLen])
  · exact rich_wrCase hP K d (fun z => replicate ((raF z).length * (rbF z).length) false) (hP.mul hra hrb)
      (fun s _ => s.2.1.getD (a % 8) 0 * s.2.1.getD (b % 8) 0) (fun i s x _ => by rw [List.length_replicate, hraLen, hrbLen])
  · exact rich_wrCase hP K d (fun z => replicate ((raF z).length / (rbF z).length) false) (hP.div hra hrb)
      (fun s _ => s.2.1.getD (a % 8) 0 / s.2.1.getD (b % 8) 0) (fun i s x _ => by rw [List.length_replicate, hraLen, hrbLen])
  · exact rich_wrCase hP K d (fun z => replicate ((raF z).length % (rbF z).length) false) (hP.mod hra hrb)
      (fun s _ => s.2.1.getD (a % 8) 0 % s.2.1.getD (b % 8) 0) (fun i s x _ => by rw [List.length_replicate, hraLen, hrbLen])
  · let f6 := fun z => if headD [decide ((raF z).length ≤ (rbF z).length)] false then [false] else []
    have hf6 : P f6 := hP.cond (hP.le hra hrb) (hP.const [false]) (hP.const [])
    exact rich_wrCase hP K d f6 hf6 (fun s _ => if s.2.1.getD (a % 8) 0 ≤ s.2.1.getD (b % 8) 0 then 1 else 0)
      (fun i s x _ => by
        by_cases h : s.2.1.getD (a % 8) 0 ≤ s.2.1.getD (b % 8) 0
        · simp only [f6, hraLen, hrbLen, List.headD_cons, h, decide_true, ↓reduceIte, List.length_cons, List.length_nil]
        · simp only [f6, hraLen, hrbLen, List.headD_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_nil])
  · exact compile_ins_7 hP K d a
  · obtain ⟨f, hf, hspec⟩ := compile_ins_8 hP d a
    exact ⟨f, hf, fun i s x _ => (hspec i s x).trans (congrArg encState rfl)⟩
  · obtain ⟨f, hf, hspec⟩ := compile_ins_9 hP pLen a b
    exact ⟨f, hf, fun i s x _ => (hspec i s x).trans (congrArg encState rfl)⟩

private lemma compile_step_aux {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    (K pLen : ℕ) : ∀ (rem : List (ℕ × ℕ × ℕ × ℕ)) (idx : ℕ),
    ∃ stepF : List Bool → List Bool, P stepF ∧
      ∀ (i : ℕ) (s : ℕ × List ℕ × List Bool) (x : List Bool),
        s.2.1.length = 8 → idx ≤ s.1 →
        stepF (delimit (replicate i false) ++ delimit (encState s) ++ x) =
          encState (
            let c := x.length ^ K + x.length
            match rem[s.1 - idx]? with
            | none => s
            | some (o, d, a, b) =>
              let ra := s.2.1.getD (a % 8) 0
              let rb := s.2.1.getD (b % 8) 0
              let w v := (s.1 + 1, s.2.1.set (d % 8) (min v c), s.2.2)
              match o with
              | 0 => w a
              | 1 => w (ra + rb)
              | 2 => w (ra - rb)
              | 3 => w (ra * rb)
              | 4 => w (ra / rb)
              | 5 => w (ra % rb)
              | 6 => w (if ra ≤ rb then 1 else 0)
              | 7 => w (if s.2.2.getD ra false then 1 else 0)
              | 8 => (s.1 + 1, s.2.1, s.2.2.set (s.2.1.getD (d % 8) 0) (ra ≠ 0))
              | _ => (if ra = 0 then min b pLen else s.1 + 1, s.2.1, s.2.2))
  | [], idx => by
    refine ⟨stPart, rich_stPart hP, fun i s x _ _ => ?_⟩
    exact stPart_loop i (encState s) x
  | ins :: rest, idx => by
    rcases ins with ⟨o, d, a, b⟩
    obtain ⟨fHead, hfHead, hSpecHead⟩ := compile_ins hP K pLen (o, d, a, b)
    obtain ⟨fTail, hfTail, hSpecTail⟩ := compile_step_aux hP K pLen rest (idx + 1)
    let pcF : List Bool → List Bool := fun z => fieldFn 0 (stPart z)
    have hpc : P pcF := hP.comp (rich_fieldFn hP 0) (rich_stPart hP)
    let condEq := fun z => [decide ((pcF z).length = (replicate idx false).length)]
    have hcond : P condEq := rich_eqB hP hpc (hP.const (replicate idx false))
    let stepF := fun z => if headD (condEq z) false then fHead z else fTail z
    refine ⟨stepF, hP.cond hcond hfHead hfTail, fun i s x hs hidx => ?_⟩
    have hpcLen : (pcF (delimit (replicate i false) ++ delimit (encState s) ++ x)).length = s.1 := by
      dsimp only [pcF]
      rw [stPart_loop, (fieldFn_encState s).1, List.length_replicate]
    by_cases hEq : s.1 = idx
    · have hcondTrue : headD (condEq (delimit (replicate i false) ++ delimit (encState s) ++ x)) false = true := by
        simp only [condEq, hpcLen, hEq, List.length_replicate, decide_true, List.headD_cons]
      simp only [stepF, hcondTrue, ↓reduceIte, hEq, Nat.sub_self, List.getElem?_cons_zero]
      have h' := hSpecHead i s x hs
      rw [hEq] at h'
      exact h'
    · have hgt : idx + 1 ≤ s.1 := by omega
      have hcondFalse : headD (condEq (delimit (replicate i false) ++ delimit (encState s) ++ x)) false = false := by
        simp only [condEq, hpcLen, List.length_replicate, decide_eq_false hEq, List.headD_cons]
      have hsub : s.1 - idx = (s.1 - (idx + 1)) + 1 := by omega
      simp only [stepF, hcondFalse, Bool.false_eq_true, ↓reduceIte, hsub, List.getElem?_cons_succ]
      exact hSpecTail i s x hs hgt

private lemma compile_step {P : (List Bool → List Bool) → Prop} (hP : RichHyp P)
    (K : ℕ) (p : List (ℕ × ℕ × ℕ × ℕ)) :
    ∃ stepF : List Bool → List Bool, P stepF ∧
      ∀ (i : ℕ) (s : ℕ × List ℕ × List Bool) (x : List Bool),
        s.2.1.length = 8 →
        stepF (delimit (replicate i false) ++ delimit (encState s) ++ x) =
          encState (stepRAM p (x.length ^ K + x.length) s) := by
  obtain ⟨stepF, hstep, hspec⟩ := compile_step_aux hP K p.length p 0
  refine ⟨stepF, hstep, fun i s x hs => ?_⟩
  simpa [stepRAM] using hspec i s x hs (Nat.zero_le _)

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro K p F P L U h A B h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  dsimp only [F, L, U, h, A, B] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 ⊢
  let hP : OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.RichHyp P :=
    ⟨h0, h1, h2, h3, h4,
     fun hf hb => h5 _ _ hf hb, fun hf hb => h6 _ _ hf hb,
     fun hc ht he => h7 _ _ _ hc ht he, fun c hb => h8 _ c hb,
     fun hf hg => h9 _ _ hf hg, fun hf hg => h10 _ _ hf hg,
     fun hf hg => h11 _ _ hf hg, fun hf hg => h12 _ _ hf hg,
     fun hf hg => h13 _ _ hf hg, fun hf hg => h14 _ _ hf hg,
     fun hv hi hb => h15 _ _ _ hv hi hb, fun hn hb hs hbd => h16 _ _ _ _ hn hb hs hbd,
     fun hf => h17 _ hf, fun hb hbd => h18 _ _ hb hbd,
     fun hg hf => h19 _ _ hg hf, fun hf hg => h20 _ _ hf hg⟩
  obtain ⟨stepF, hstep, hspec⟩ :=
    OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.compile_step hP K p
  let capF := fun x : List Bool => List.replicate (x.length ^ K + x.length) false
  have hcap : P capF := OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.rich_cap hP K
  let initF : List Bool → List Bool :=
    OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.packFns
      (fun _ => [])
      (fun j x => if j = 0 then List.replicate x.length false else [])
      (fun x => x ++ capF x)
  have hinit : P initF :=
    OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.rich_packFns
      hP (h1 []) (fun j _ => by by_cases hj : j = 0 <;> simp [hj, hP.rep false hP.id, h1 []]) (hP.app hP.id hcap)
  let bdF : List Bool → List Bool := fun x =>
    List.replicate (2 * p.length + 9 + 18 * (x.length ^ K + x.length) + x.length) false
  have hbd : P bdF := by
    have h18 : P (fun x : List Bool => List.replicate (18 * (x.length ^ K + x.length)) false) :=
      OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.rich_ext
        (hP.mul (h1 (List.replicate 18 false)) hcap) (fun x => by simp [capF])
    have hc18 : P (fun x : List Bool => List.replicate (2 * p.length + 9 + 18 * (x.length ^ K + x.length)) false) :=
      OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.rich_ext
        (OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.rich_add hP (h1 (List.replicate (2 * p.length + 9) false)) h18)
        (fun x => by simp)
    exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.rich_ext
      (OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.rich_add hP hc18 hP.id)
      (fun x => by simp [bdF])
  let loopF : List Bool → List Bool := fun x =>
    (List.range (capF x).length).foldl
      (fun a i => List.take (bdF x).length (stepF (BitstringEncoding.delimit (List.replicate i false) ++ BitstringEncoding.delimit a ++ x)))
      (List.take (bdF x).length (initF x))
  have hloop : P loopF := hP.forIdx hcap hinit hstep hbd
  let outF : List Bool → List Bool := fun x =>
    if (OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.tailFn 9 (loopF x)).headD false then
      [true]
    else [false]
  have hout : P outF :=
    hP.cond (hP.comp (OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.rich_tailFn hP 9) hloop)
      (h1 [true]) (h1 [false])
  refine OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.rich_ext hout fun x => ?_
  let c := x.length ^ K + x.length
  let s0 : ℕ × List ℕ × List Bool := (0, x.length :: List.replicate 7 0, x ++ List.replicate c false)
  have hs0_init : initF x = OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.encState s0 := by
    apply OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.packFns_eq_encState
    · rfl
    · intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simp
      · interval_cases j <;> simp [hj0]
    · rfl
  have hs0_inv : s0.1 ≤ p.length ∧ s0.2.1.length = 8 ∧ (∀ j < 8, s0.2.1.getD j 0 ≤ c) ∧ s0.2.2.length ≤ x.length + c := by
    refine ⟨Nat.zero_le _, by simp [s0], fun j hj => ?_, by simp [s0, c]⟩
    interval_cases j <;> simp [s0, c]
  have hfold_inv : ∀ n : ℕ,
      let st := (List.range n).foldl (fun s _ => OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.stepRAM p c s) s0
      (List.range n).foldl
        (fun a i => List.take (bdF x).length (stepF (BitstringEncoding.delimit (List.replicate i false) ++ BitstringEncoding.delimit a ++ x)))
        (List.take (bdF x).length (initF x)) =
      OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.encState st ∧
      st.1 ≤ p.length ∧ st.2.1.length = 8 ∧ (∀ j < 8, st.2.1.getD j 0 ≤ c) ∧ st.2.2.length ≤ x.length + c := by
    intro n
    induction n with
    | zero =>
      have hlen0 : (initF x).length ≤ (bdF x).length := by
        rw [hs0_init]
        simpa [bdF, c] using OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.encState_length_le p c x.length s0 hs0_inv.1 hs0_inv.2.2.1 hs0_inv.2.2.2
      simp only [List.range_zero, List.foldl_nil]
      rw [List.take_of_length_le hlen0, hs0_init]
      exact ⟨rfl, hs0_inv⟩
    | succ k ih =>
      rcases ih with ⟨iha, ih1, ih2, ih3, ih4⟩
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [iha, hspec k _ x ih2]
      have hnext := OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.stepRAM_inv p c x.length _ ih1 ih2 ih3 ih4
      have hlen1 : (OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.encState
          (OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.stepRAM p c
            ((List.range k).foldl (fun s _ => OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.stepRAM p c s) s0))).length ≤ (bdF x).length := by
        simpa [bdF, c] using OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.encState_length_le p c x.length _ hnext.1 hnext.2.2.1 hnext.2.2.2
      refine ⟨List.take_of_length_le hlen1, hnext⟩
  have hloop_eq := (hfold_inv c).1
  have hcap_len : (capF x).length = c := by simp [capF, c]
  have hloop_final : loopF x = OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.encState
      ((List.range c).foldl (fun s _ => OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.stepRAM p c s) s0) := by
    simpa [loopF, hcap_len] using hloop_eq
  have htail9 := (OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.tailFn_encState
    ((List.range c).foldl (fun s _ => OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.stepRAM p c s) s0)).2.2.2.2.2.2.2.2.2
  simp only [outF, hloop_final, htail9]
  change (if ((List.range c).foldl (fun s _ => OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.stepRAM p c s) s0).2.2.headD false = true then [true] else [false]) =
    [((List.range c).foldl (fun s _ => OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.stepRAM p c s) s0).2.2.headD false]
  cases ((List.range c).foldl (fun s _ => OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.stepRAM p c s) s0).2.2.headD false <;> rfl
