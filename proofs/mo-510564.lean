import OMAStatements.S_mo_510564
import Mathlib

namespace OMA.Aux510564
open OMA.S_mo_510564

/-! ## Encoding of machine states (ported from the merged mo-371362 proof) -/

abbrev Mode := Option (Sum (List Bool) (List Bool))

def readMode (r : List Bool) : Mode := some (.inl r)
def writeMode (r : List Bool) : Mode := some (.inr r)

private lemma coding :
    ∃ e : Mode → ℕ, Function.Injective e ∧ e (readMode []) = 0 ∧ ∀ q, e q ≠ 1 := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Mode
  set g : Mode → ℕ := (Equiv.swap (f (readMode [])) 0) ∘ f with hg
  have hg_inj : Function.Injective g := (Equiv.injective _).comp hf
  have hg0 : g (readMode []) = 0 := by simp [hg]
  refine ⟨(fun n => if n = 0 then 0 else 2 * n) ∘ g,
    ?_, ?_, ?_⟩
  · have hh_inj : Function.Injective (fun n : ℕ => if n = 0 then 0 else 2 * n) := by
      intro a b hab
      simp only at hab
      split_ifs at hab <;> omega
    exact hh_inj.comp hg_inj
  · simp [Function.comp_apply, hg0]
  · intro q
    simp only [Function.comp_apply]
    split_ifs with hq <;> omega

noncomputable def code : Mode → ℕ := coding.choose

private lemma decode (q : Mode) : Function.invFun code (code q) = q :=
  Function.leftInverse_invFun coding.choose_spec.1 q

def command (F : List Bool → List Bool) : Mode → Sym → Option (Mode × Sym × Dir)
  | none, _ => none
  | some (.inl r), .blank => some (writeMode (F r.reverse).reverse, .blank, .L)
  | some (.inl r), .one => some (readMode (true :: r), .one, .R)
  | some (.inl r), .zero => some (readMode (false :: r), .zero, .R)
  | some (.inr []), s => some (none, s, .R)
  | some (.inr (b::r)), _ => some (writeMode r, symOf b, .L)

noncomputable def machine (F : List Bool → List Bool) : TM :=
  ⟨fun n s => (command F (Function.invFun code n) s).map fun v => (code v.1, v.2)⟩

private lemma atCode (F : List Bool → List Bool) (q : Mode) (s : Sym) :
    (machine F).trans (code q) s = (command F q s).map (fun v => (code v.1, v.2)) := by
  simp [machine, decode]

private def cfg (q : ℕ) (l : List Sym) : List Sym → Cfg
  | [] => ⟨q, l, .blank, []⟩
  | h::t => ⟨q, l, h, t⟩

/-- Local definition of `halted` (mo-510564 does not export it). -/
def halted (M : TM) (c : Cfg) : Prop := M.trans c.st c.head = none

private lemma run_split (M : TM) (a b : ℕ) (c : Cfg) :
    run M (a+b) c = run M b (run M a c) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih => simpa only [Nat.succ_add, run] using ih (step M c)

private lemma stay (M : TM) (c : Cfg) (hc : halted M c) (n : ℕ) : run M n c = c := by
  have hs : step M c = c := by simp [step, show M.trans c.st c.head = none from hc]
  induction n with
  | zero => rfl
  | succ n ih => simpa only [run, hs] using ih

private lemma readBits (F : List Bool → List Bool) (x r : List Bool) (l tail : List Sym) :
    run (machine F) x.length (cfg (code (readMode r)) l (symsOf x ++ tail)) =
      cfg (code (readMode (x.reverse ++ r))) ((symsOf x).reverse ++ l) tail := by
  induction x generalizing r l with
  | nil => rfl
  | cons a x ih =>
    cases a <;> simp only [symsOf, List.map_cons, List.cons_append, List.length_cons,
      run, cfg, step, atCode, readMode, command, symOf, Option.map_some, List.reverse_cons,
      List.append_assoc, List.singleton_append] <;>
      exact ih _ _

private lemma out_prefix (s : List Bool) (tail : List Sym) :
    bitsOf ((symsOf s ++ Sym.blank :: tail).takeWhile nonBlank) = s := by
  induction s with
  | nil => rfl
  | cons b l ih => cases b <;> exact congrArg (List.cons _) ih

private lemma stopCfg (q : ℕ) (l : List Sym) (done : List Bool) (tail : List Sym) :
    outBits (cfg q l (symsOf done ++ .blank :: tail)) = done := by
  cases done with
  | nil => rfl
  | cons b d => exact out_prefix (b::d) tail

private lemma writeBits (F : List Bool → List Bool) (r done : List Bool)
    (l tail : List Sym) (s : Sym) :
    let M := machine F
    let c := run M (r.length + 1) ⟨code (writeMode r), l, s, symsOf done ++ .blank :: tail⟩
    halted M c ∧ outBits c = r.reverse ++ done := by
  induction r generalizing done l s with
  | nil =>
    change halted _ (step _ _) ∧ outBits (step _ _) = _
    have hs : step (machine F) ⟨code (writeMode []), l, s, symsOf done ++ .blank :: tail⟩ =
        cfg (code none) (s::l) (symsOf done ++ .blank :: tail) := by
      cases done <;> simp [step, atCode, writeMode, command, symsOf, cfg]
    change halted _ (step (machine F) ⟨_, l, s, _⟩) ∧ outBits (step (machine F) ⟨_, l, s, _⟩) = _
    rw [hs]
    refine ⟨?_, stopCfg ..⟩
    cases done <;> simp [halted, cfg, symsOf, atCode, command]
  | cons b r ih =>
    change halted _ (run _ ((r.length + 1)+1) _) ∧ outBits (run _ ((r.length + 1)+1) _) = _
    have unfoldStep (c : Cfg) : run (machine F) ((r.length+1)+1) c = run (machine F) (r.length+1) (step (machine F) c) := rfl
    simp only [unfoldStep, List.reverse_cons, List.append_assoc, List.singleton_append]
    cases l with
    | nil => cases s <;> simpa only [step, atCode, writeMode, command, Option.map_some, symsOf, List.map_cons, List.cons_append] using ih (b::done) [] .blank
    | cons a l => cases s <;> simpa only [step, atCode, writeMode, command, Option.map_some, symsOf, List.map_cons, List.cons_append] using ih (b::done) l a

private lemma afterRead (F : List Bool → List Bool) (x : List Bool) (l tail : List Sym) :
    let M := machine F
    let c := run M ((F x).length + 2) ⟨code (readMode x.reverse), l, .blank, tail⟩
    halted M c ∧ outBits c = F x := by
  have H := writeBits F (F x).reverse []
  cases l with
  | nil =>
    simpa only [run, step, atCode, readMode, command, List.reverse_reverse, Option.map_some,
      List.length_reverse, List.append_nil, symsOf, List.map_nil, List.nil_append] using H [] tail .blank
  | cons s l =>
    simpa only [run, step, atCode, readMode, command, List.reverse_reverse, Option.map_some,
      List.length_reverse, List.append_nil, symsOf, List.map_nil, List.nil_append] using H l tail s

private lemma generalRun (F : List Bool → List Bool) (x : List Bool) (tail : List Sym)
    (ht : tail = [] ∨ ∃ t, tail = .blank :: t) (T : ℕ) (hT : x.length + ((F x).length + 2) ≤ T) :
    let M := machine F
    let c := run M T (initCfg (symsOf x ++ tail))
    halted M c ∧ outBits c = F x := by
  have hi : initCfg (symsOf x ++ tail) = cfg (code (readMode [])) [] (symsOf x ++ tail) := by
    rw [show code (readMode []) = 0 from coding.choose_spec.2.1]
    cases (symsOf x ++ tail) <;> rfl
  have H := readBits F x [] [] tail
  simp only [List.append_nil] at H
  let t := x.length + ((F x).length + 2)
  have h : let c := run (machine F) t (initCfg (symsOf x ++ tail))
      halted (machine F) c ∧ outBits c = F x := by
    simp only [t, hi, run_split _ x.length ((F x).length+2), H]
    rcases ht with rfl | ⟨z, rfl⟩
    · exact afterRead F x _ []
    · exact afterRead F x _ z
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hT
  dsimp only
  rw [hk, run_split _ (x.length + ((F x).length+2)) k, stay _ _ h.1 k]
  exact h

/-! ## Decoding the encodings -/

private lemma natBits_zero : natBits 0 = [] := by simp only [natBits]

private lemma natBits_succ (n : ℕ) :
    natBits (n + 1) = natBits ((n + 1) / 2) ++ [(n + 1) % 2 == 1] := by
  simp only [natBits]

private lemma natBits_len_mono :
    ∀ a b : ℕ, a ≤ b → (natBits a).length ≤ (natBits b).length := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hab
    rcases a with _ | m
    · rw [natBits_zero]; simp
    · rcases b with _ | k
      · omega
      · rw [natBits_succ m, natBits_succ k]
        simp only [List.length_append, List.length_cons, List.length_nil]
        have := ih ((m + 1) / 2) (by omega) ((k + 1) / 2) (by omega)
        omega

private lemma dec_natBits (n : ℕ) :
    (natBits n).foldl (fun a b => 2 * a + cond b 1 0) 0 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · rw [natBits_zero]; rfl
    · rw [natBits_succ m, List.foldl_append, ih ((m + 1) / 2) (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have key : cond ((m + 1) % 2 == 1) (1 : ℕ) 0 = (m + 1) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h <;> rw [h] <;> rfl
      rw [key]; omega

private lemma natBits_injective : Function.Injective natBits := by
  intro a b hab
  have h := congrArg (fun l => l.foldl (fun a b => 2 * a + cond b 1 0) 0) hab
  simpa only [dec_natBits] using h

private lemma replicate_prefix :
    ∀ (m n : ℕ) (s t : List Bool),
      List.replicate m false ++ true :: s = List.replicate n false ++ true :: t →
        m = n ∧ s = t := by
  intro m
  induction m with
  | zero =>
    intro n s t h
    cases n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, h⟩
    | succ n => simp [List.replicate_succ] at h
  | succ m ih =>
    intro n s t h
    cases n with
    | zero => simp [List.replicate_succ] at h
    | succ n =>
      rw [List.replicate_succ, List.replicate_succ] at h
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hmn, hst⟩ := ih n s t h.2
      exact ⟨by omega, hst⟩

private lemma encNat_injective : Function.Injective encNat := by
  intro m n h
  rw [encNat, encNat] at h
  obtain ⟨hlen, hbits⟩ := replicate_prefix _ _ _ _ h
  exact natBits_injective hbits

private lemma encInt_injective : Function.Injective encInt := by
  intro i j h
  rw [encInt, encInt] at h
  simp only [List.singleton_append, List.cons.injEq] at h
  obtain ⟨hsign, hnat⟩ := h
  have hab := encNat_injective hnat
  have hiff : (i < 0) ↔ (j < 0) := by simpa using hsign
  omega

private lemma encInt_length (i : ℤ) :
    (encInt i).length = 2 * (natBits i.natAbs).length + 2 := by
  simp only [encInt, encNat, List.length_append, List.length_cons, List.length_replicate,
    List.length_nil]
  omega

/-! ## The decoding reduction function -/

noncomputable def recover : List Bool → ℤ := Function.invFun encInt

noncomputable def decodeF : List Bool → List Bool :=
  fun s => encInt (((recover s).toNat).minFac : ℤ)

/-! ## The oracle run never enters the query state -/

private lemma st_step_some (M : TM) (c : Cfg) (q : ℕ) (s : Sym) (d : Dir)
    (h : M.trans c.st c.head = some (q, s, d)) : (step M c).st = q := by
  unfold step
  rw [h]
  cases d <;> cases c.left <;> cases c.right <;> rfl

private lemma st_step_none (M : TM) (c : Cfg) (h : M.trans c.st c.head = none) :
    (step M c).st = c.st := by
  unfold step
  rw [h]

private lemma step_st_mem (F : List Bool → List Bool) (c : Cfg)
    (h : c.st ∈ Set.range code) : (step (machine F) c).st ∈ Set.range code := by
  obtain ⟨q, hq⟩ := h
  cases hw : command F (Function.invFun code c.st) c.head with
  | none =>
    have hn : (machine F).trans c.st c.head = none := by
      show ((command F (Function.invFun code c.st) c.head).map (fun v => (code v.1, v.2))) = none
      rw [hw]; rfl
    rw [st_step_none _ _ hn]; exact ⟨q, hq⟩
  | some w =>
    obtain ⟨m, sy, dr⟩ := w
    have hs : (machine F).trans c.st c.head = some (code m, sy, dr) := by
      show ((command F (Function.invFun code c.st) c.head).map (fun v => (code v.1, v.2)))
        = some (code m, sy, dr)
      rw [hw]; rfl
    rw [st_step_some _ _ _ _ _ hs]; exact ⟨m, rfl⟩

private lemma orun_eq_run (F : List Bool → List Bool) (A : List Bool → Bool) :
    ∀ (n : ℕ) (c : Cfg), c.st ∈ Set.range code →
      orun (machine F) A n c = run (machine F) n c := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hc
    have hne : c.st ≠ 1 := by
      obtain ⟨q, hq⟩ := hc
      rw [← hq]; exact coding.choose_spec.2.2 q
    have hostep : ostep (machine F) A c = step (machine F) c := by
      unfold ostep; rw [if_neg hne]
    change orun (machine F) A n (ostep (machine F) A c)
      = run (machine F) n (step (machine F) c)
    rw [hostep]
    exact ih (step (machine F) c) (step_st_mem F c hc)

/-! ## The reduction -/

theorem reduction : factoringReducesToECDLP := by
  classical
  refine ⟨2, 1, 0, machine decodeF, ?_⟩
  intro A _ N hN hcomp
  -- the single empty random tape succeeds
  have hNpos : (0 : ℤ) ≤ N := by omega
  have hNcast : ((N.toNat : ℤ)) = N := Int.toNat_of_nonneg hNpos
  have hne1 : N.toNat ≠ 1 := by omega
  have hprime : Nat.Prime (N.toNat.minFac) := Nat.minFac_prime hne1
  have h1d0 : 1 < N.toNat.minFac := hprime.one_lt
  have hdvd0 : N.toNat.minFac ∣ N.toNat := Nat.minFac_dvd _
  -- N.toNat is not prime, using the supplied nontrivial divisor
  obtain ⟨e, he1, heN, hediv⟩ := hcomp
  have hnp : ¬ Nat.Prime N.toNat := by
    intro hp
    have h0e : (0 : ℤ) ≤ e := by omega
    have hdvd_nat : e.toNat ∣ N.toNat := by
      have hh : ((e.toNat : ℤ)) ∣ ((N.toNat : ℤ)) := by
        rw [Int.toNat_of_nonneg h0e, Int.toNat_of_nonneg hNpos]; exact hediv
      exact_mod_cast hh
    have h2e : 2 ≤ e.toNat := by omega
    have heltN : e.toNat < N.toNat := by omega
    rcases hp.eq_one_or_self_of_dvd e.toNat hdvd_nat with h | h <;> omega
  have hle0 : N.toNat.minFac ≤ N.toNat := Nat.minFac_le (by omega)
  have hlt0 : N.toNat.minFac < N.toNat := by
    rcases lt_or_eq_of_le hle0 with h | h
    · exact h
    · exact absurd (Nat.prime_def_minFac.mpr ⟨by omega, h⟩) hnp
  -- cast the divisor facts to ℤ
  have hd_gt1 : (1 : ℤ) < ((N.toNat.minFac : ℤ)) := by exact_mod_cast h1d0
  have hd_ltN : ((N.toNat.minFac : ℤ)) < N := by
    have h : ((N.toNat.minFac : ℤ)) < ((N.toNat : ℤ)) := by exact_mod_cast hlt0
    rwa [hNcast] at h
  have hd_dvdN : ((N.toNat.minFac : ℤ)) ∣ N := by
    have h : ((N.toNat.minFac : ℤ)) ∣ ((N.toNat : ℤ)) := by exact_mod_cast hdvd0
    rwa [hNcast] at h
  -- the machine computes the minimal factor
  have hrec : recover (encInt N) = N := Function.leftInverse_invFun encInt_injective N
  have hdecF : decodeF (encInt N) = encInt ((N.toNat.minFac : ℤ)) := by
    show encInt ((((recover (encInt N)).toNat).minFac : ℤ)) = encInt ((N.toNat.minFac : ℤ))
    rw [hrec]
  -- output length bound
  have hFlen : (decodeF (encInt N)).length ≤ (encInt N).length := by
    rw [hdecF, encInt_length, encInt_length]
    have h1 : ((N.toNat.minFac : ℤ)).natAbs = N.toNat.minFac := Int.natAbs_natCast _
    have h2 : N.natAbs = N.toNat := by omega
    rw [h1, h2]
    have hmono := natBits_len_mono (N.toNat.minFac) N.toNat (Nat.minFac_le (by omega))
    omega
  -- init state is in range code
  have hinit_st : ∀ l : List Sym, (initCfg l).st ∈ Set.range code := by
    intro l
    have h0 : (initCfg l).st = 0 := by cases l <;> rfl
    rw [h0]; exact ⟨readMode [], coding.choose_spec.2.1⟩
  -- the success statement for the empty tape
  have hpt : pairTape (encInt N) [] = symsOf (encInt N) ++ [Sym.blank] := by
    simp only [pairTape, symsOf, List.map_nil, List.append_nil]
  have hT : (encInt N).length + ((decodeF (encInt N)).length + 2)
      ≤ 2 * ((encInt N).length + 1 + ([] : List Bool).length) ^ 1 + 2 := by
    simp only [List.length_nil, Nat.add_zero, pow_one]
    omega
  have hsucc : successOn (machine decodeF) A 2 1 N [] := by
    refine ⟨(N.toNat.minFac : ℤ), ?_, hd_gt1, hd_ltN, hd_dvdN⟩
    rw [hpt, orun_eq_run decodeF A _ _ (hinit_st _)]
    rw [(generalRun decodeF (encInt N) [Sym.blank] (Or.inr ⟨[], rfl⟩) _ hT).2]
    exact hdecF
  -- the counting over the tape space (which has a single element, since e = 0)
  have key : ∀ r : Fin (0 * (encInt N).length + 0) → Bool,
      successOn (machine decodeF) A 2 1 N (List.ofFn r) := by
    intro r
    have hlen : (List.ofFn r).length = 0 := by rw [List.length_ofFn]; omega
    rw [List.length_eq_zero_iff.mp hlen]
    exact hsucc
  have hcard : (Finset.univ : Finset (Fin (0 * (encInt N).length + 0) → Bool)).card
      = 2 ^ (0 * (encInt N).length + 0) := by
    simp [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool]
  rw [Finset.filter_true_of_mem (fun r _ => key r), hcard]
  omega

end OMA.Aux510564

theorem OMA.solution : type_of% @OMA.S_mo_510564.main :=
  OMA.Aux510564.reduction
