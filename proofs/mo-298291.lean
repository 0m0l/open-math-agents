import OMAStatements.S_mo_298291

open OMA.S_mo_298291
namespace Proof298291

theorem det {M : ITTM} {i : Nat → Bool} {a : WOrd} {x y : Config}
    (h : RunsTo M i a x) (g : RunsTo M i a y) : x = y := by
  induction h generalizing y with
  | zero => cases g; rfl
  | succ _ ih =>
    cases g with
    | succ p => rw [ih p]
  | @lim f cs x _ s z t ih =>
    cases g with
    | @lim _ ds _ p u v w =>
      have e : cs = ds := funext fun n => ih n (p n)
      subst ds
      have b : x.tape = y.tape := funext fun c =>
        Bool.eq_iff_iff.mpr ((t c).trans (w c).symm)
      cases x
      cases y
      simp_all

def machine : ITTM :=
  ⟨fun q b => if q = 0 ∧ b = false then (0, false, .right)
              else (3, true, .left)⟩

def run (i : Nat → Bool) : Nat → Config
  | 0 => ⟨0, 0, i⟩
  | n+1 => step machine (run i n)

theorem scan (i : Nat → Bool) (n : Nat) (h : ∀ j, j < n → i j = false) :
    run i n = ⟨0, n, i⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    have e := h n (Nat.lt_succ_self n)
    simp [step, machine, e]
    funext c
    by_cases hc : c = n <;> simp [hc, e]

theorem back (i : Nat → Bool) (n : Nat) (h : ∀ j, j < n → i j = false)
    (b : i n = true) (m : Nat) :
    (run i (n+1+m)).state = 3 ∧ (run i (n+1+m)).head = n-1-m ∧
    (n ≤ m → (run i (n+1+m)).tape 0 = true) := by
  induction m with
  | zero =>
    rw [Nat.add_zero, run, scan i n h]
    simp [step, machine, b]
    intros
    simp_all
  | succ m ih =>
    rw [Nat.add_succ, run]
    simp [step, machine, ih.1, ih.2.1]
    omega

noncomputable def limitCfg (i : Nat → Bool) : Config := by
  classical
  exact ⟨2, 0, fun c => decide (∀ k, ∃ n, k ≤ n ∧ (run i n).tape c = true)⟩

theorem reaches (i : Nat → Bool) : RunsTo machine i omegaOrd (limitCfg i) := by
  apply RunsTo.lim (cs := run i)
  · intro n
    induction n with
    | zero => exact .zero
    | succ n ih => exact .succ ih
  · rfl
  · rfl
  · simp [limitCfg]

open IFormula
variable {a b c : IFormula} {Γ : List IFormula} {p : Bool}

inductive D (p : Bool) (Γ : List IFormula) : IFormula → Prop
  | ax {a : IFormula} : IProv a → D p Γ a
  | dne (a : IFormula) : p = true → D p Γ (imp (ineg (ineg a)) a)
  | hyp {a : IFormula} : a ∈ Γ → D p Γ a
  | app {a b : IFormula} : D p Γ (imp a b) → D p Γ a → D p Γ b

theorem D.top : D p (a :: Γ) a := .hyp (by simp)

theorem D.wk (h : D p Γ a) : D p (b :: Γ) a := by
  induction h with
  | ax e => exact .ax e
  | dne x e => exact .dne x e
  | hyp e => exact .hyp (List.mem_cons_of_mem _ e)
  | app _ _ f x => exact .app f x

theorem D.const (h : D p Γ a) : D p Γ (imp b a) :=
  .app (.ax (.axK _ _)) h

theorem ded (h : D p (a :: Γ) b) : D p Γ (imp a b) := by
  induction h with
  | ax e => exact D.const (.ax e)
  | dne x e => exact D.const (.dne x e)
  | hyp e =>
    rcases List.mem_cons.mp e with eq | m
    · subst_vars
      exact .app (.app (.ax (.axS _ (imp bot _) _)) (.ax (.axK _ _))) (.ax (.axK _ _))
    · exact D.const (.hyp m)
  | app _ _ f x => exact .app (.app (.ax (.axS _ _ _)) f) x

theorem ipc (h : D false [] a) : IProv a := by
  induction h with
  | ax e => exact e
  | dne _ e => cases e
  | hyp e => simp at e
  | app _ _ f x => exact .mp f x

theorem cpc (h : D true [] a) : CProv a := by
  induction h with
  | ax e => exact .ofIProv e
  | dne x _ => exact .axDNE x
  | hyp e => simp at e
  | app _ _ f x => exact .mp f x

theorem D.pair (x : D p Γ a) (y : D p Γ b) : D p Γ (and a b) :=
  .app (.app (.ax (.axAndI _ _)) x) y

theorem D.left (h : D p Γ (and a b)) : D p Γ a := .app (.ax (.axAndEL _ _)) h
theorem D.right (h : D p Γ (and a b)) : D p Γ b := .app (.ax (.axAndER _ _)) h

theorem casesD (f : D p Γ (imp a c)) (g : D p Γ (imp b c)) :
    D p Γ (imp (or a b) c) := .app (.app (.ax (.axOrE _ _ _)) f) g

theorem D.nn (x : D p Γ a) : D p Γ (ineg (ineg a)) :=
  ded (.app .top x.wk)

theorem D.mt (f : D p Γ (imp a b)) (y : D p Γ (ineg b)) : D p Γ (ineg a) :=
  ded (.app y.wk (.app f.wk .top))

theorem D.mapNN (f : D p Γ (imp a b)) (x : D p Γ (ineg (ineg a))) :
    D p Γ (ineg (ineg b)) := ded (.app x.wk (f.wk.mt .top))

theorem stable (a : IFormula) : D false Γ (imp (ineg (ineg (dnTrans a))) (dnTrans a)) := by
  induction a generalizing Γ with
  | bot => exact ded (.app .top (ded .top))
  | atom _ | or _ _ _ _ => exact ded (ded (.app (D.wk .top) (D.nn .top)))
  | and a b ha hb =>
    exact ded (.pair (.app ha (D.mapNN (.ax (.axAndEL _ _)) .top))
      (.app hb (D.mapNN (.ax (.axAndER _ _)) .top)))
  | imp a b _ hb =>
    exact ded (ded (.app hb (D.mapNN (ded (.app .top (D.wk .top))) (D.wk .top))))

theorem injL : D p Γ (imp a (ineg (and (ineg a) (ineg b)))) :=
  ded (ded (.app (D.left .top) (D.wk .top)))

theorem injR : D p Γ (imp b (ineg (and (ineg a) (ineg b)))) :=
  ded (ded (.app (D.right .top) (D.wk .top)))

theorem elimDN (f : D p Γ (imp a c)) (g : D p Γ (imp b c))
    (x : D p Γ (ineg (and (ineg a) (ineg b)))) : D p Γ (ineg (ineg c)) :=
  ded (.app x.wk (.pair (f.wk.mt .top) (g.wk.mt .top)))

theorem translateI (h : IProv a) : D false Γ (dnTrans a) := by
  induction h with
  | axK => exact .ax (.axK _ _)
  | axS => exact .ax (.axS _ _ _)
  | axEFQ => exact .ax (.axEFQ _)
  | axAndI => exact .ax (.axAndI _ _)
  | axAndEL => exact .ax (.axAndEL _ _)
  | axAndER => exact .ax (.axAndER _ _)
  | axOrIL => exact injL
  | axOrIR => exact injR
  | axOrE x y z =>
    exact ded (ded (ded (.app (stable z)
      (elimDN (D.wk (D.wk .top)) (D.wk .top) .top))))
  | mp _ _ f x => exact .app f x

theorem translate (h : CProv a) : IProv (dnTrans a) := by
  induction h with
  | ofIProv e => exact ipc (translateI e)
  | axDNE x => exact ipc (stable x)
  | mp _ _ f x => exact .mp f x

theorem impMap {x y : IFormula} (f : D p Γ (imp x a)) (g : D p Γ (imp b y)) :
    D p Γ (imp (imp a b) (imp x y)) :=
  ded (ded (.app g.wk.wk (.app (D.wk .top) (.app f.wk.wk .top))))

theorem andMap {x y : IFormula} (f : D p Γ (imp a x)) (g : D p Γ (imp b y)) :
    D p Γ (imp (and a b) (and x y)) :=
  ded (.pair (.app f.wk (D.left .top)) (.app g.wk (D.right .top)))

theorem equivD (a : IFormula) :
    D true Γ (imp a (dnTrans a)) ∧ D true Γ (imp (dnTrans a) a) := by
  induction a with
  | atom n => exact ⟨ded (D.nn .top), .dne _ rfl⟩
  | bot => exact ⟨ded .top, ded .top⟩
  | imp _ _ f g => exact ⟨impMap f.2 g.1, impMap f.1 g.2⟩
  | and _ _ f g => exact ⟨andMap f.1 g.1, andMap f.2 g.2⟩
  | or x y f g =>
    constructor
    · exact casesD (ded (.app injL (.app f.1.wk .top)))
        (ded (.app injR (.app g.1.wk .top)))
    · exact ded (.app (.dne _ rfl) (elimDN
        (ded (.app (.ax (.axOrIL _ _)) (.app f.2.wk.wk .top)))
        (ded (.app (.ax (.axOrIR _ _)) (.app g.2.wk.wk .top))) .top))

theorem em (a : IFormula) : IProv (ineg (ineg (or a (ineg a)))) :=
  ipc (ded (.app .top (.app (.ax (.axOrIR _ _))
    (D.mt (.ax (.axOrIL _ _)) .top))))

theorem firstBit (i : Nat → Bool) (k : Nat) (h : i k = true) :
    ∃ n, (∀ j, j < n → i j = false) ∧ i n = true := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases e : ∃ j, j < k ∧ i j = true
    · obtain ⟨j, l, b⟩ := e
      exact ih j l b
    · refine ⟨k, fun j l => ?_, h⟩
      cases b : i j with
      | false => rfl
      | true => exact (e ⟨j, l, b⟩).elim

end Proof298291

open Proof298291

theorem OMA.solution : type_of% @OMA.S_mo_298291.main := by
  refine ⟨fun _ _ _ _ _ => det, ⟨machine, ?_, ?_⟩, ?_, ?_, ?_, em⟩
  · intro i z h
    refine ⟨limitCfg i, reaches i, ?_⟩
    have e : ∀ j, i j = false := by
      rintro (_ | j)
      · exact z
      · exact h j
    simp [limitCfg, fun n => scan i n (fun j _ => e j), z]
  · rintro i _ ⟨k, b⟩
    obtain ⟨n, h, t⟩ := firstBit i _ b
    refine ⟨limitCfg i, reaches i, ?_⟩
    classical
    apply decide_eq_true
    intro j
    exact ⟨n+1+(n+j), by omega, (back i n h t (n+j)).2.2 (by omega)⟩
  · rintro φ diag ct ⟨h, e⟩
    obtain ⟨d, g⟩ := diag h (ct h)
    by_cases b : h d = 0
    · obtain ⟨y, hy⟩ := (e d).mpr b
      simp [g d, b] at hy
    · exact b ((e d).mp ⟨0, by simp [g d, b]⟩)
  · intro a
    exact ⟨cpc (equivD a).1, cpc (equivD a).2⟩
  · intro a
    exact ⟨translate, fun h => .mp (cpc (equivD a).2) (.ofIProv h)⟩
